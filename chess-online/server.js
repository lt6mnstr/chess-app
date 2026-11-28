/* ============================================================================
 * server.js — сервер онлайн-шахмат. Только встроенные модули Node 18+.
 *   node server.js            (порт из PORT, по умолчанию 8080)
 * HTTP:  GET /  -> index.html (рядом с server.js или на уровень выше), GET /health -> JSON
 * WS:    /ws    -> JSON-протокол (см. docs/PROTOCOL.md), свой WebSocket по RFC 6455
 * Правила проверяет ядро (core.js): сервер авторитарен — ходы, часы, результат, Elo.
 * ========================================================================== */
'use strict';
const http = require('http');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');

let Chess;
try { Chess = require('./core.js'); } catch (e) {
  if (!e || e.code !== 'MODULE_NOT_FOUND' || !/core\.js/.test(String(e.message))) throw e;
  Chess = require('../src/core.js');
}

const GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
const PROTOCOL_VERSION = 1;
// белый список реакций (сравнение без U+FE0F)
const EMOJI = ['👍', '👎', '😀', '😂', '😮', '😢', '😡', '🔥', '👏', '🤝', '🤔', '🙏', '🎉', '❤', '🏆', '⏱', 'GG'];
const stripVS = s => String(s).replace(/️/g, '');
const utf8 = new TextDecoder('utf-8', { fatal: true });

// ----------------------------------------------------------------- WebSocket
const VALID_CLOSE = c => (c >= 1000 && c <= 1003) || (c >= 1007 && c <= 1011) || (c >= 3000 && c <= 4999);

/** Одно WebSocket-соединение (серверная сторона RFC 6455). */
class WSConn {
  constructor(socket, info, maxMsg) {
    this.socket = socket;
    this.host = info.host; this.proto = info.proto; this.ip = info.ip;
    this.maxMsg = maxMsg;
    this.buf = Buffer.alloc(0);
    this.frag = null;                 // незавершённое фрагментированное сообщение
    this.state = 'open';              // open | closing | closed
    this.alive = true;
    // прикладное состояние
    this.playerId = null; this.name = 'Гость'; this.rating = 1000; this.games = 0; this.hello = false;
    this.msgTimes = []; this.chatTimes = []; this.lastReact = 0;
    this.onMessage = null; this.onClose = null;
    socket.setNoDelay(true);
    socket.setTimeout(0);
    socket.on('data', d => this._onData(d));
    socket.on('end', () => { try { socket.end(); } catch (e) { /* ignore */ } });
    socket.on('close', () => this._closed());
    socket.on('error', () => { /* 'close' последует */ });
  }
  isOpen() { return this.state === 'open' && !this.socket.destroyed; }
  _closed() {
    if (this.state === 'closed') return;
    this.state = 'closed';
    if (this.onClose) this.onClose(this);
  }
  _onData(chunk) {
    this.alive = true;
    if (this.state === 'closed') return;
    this.buf = this.buf.length ? Buffer.concat([this.buf, chunk]) : chunk;
    try { while (this.state !== 'closed' && this._parse()) { /* цикл разбора кадров */ } }
    catch (e) { this.close(1002, 'protocol'); }
  }
  _fail(code, reason) { this.close(code, reason); this.buf = Buffer.alloc(0); return false; }
  _parse() {
    const b = this.buf;
    if (b.length < 2) return false;
    const b0 = b[0], b1 = b[1];
    const fin = !!(b0 & 0x80), op = b0 & 0x0f, masked = !!(b1 & 0x80);
    if (b0 & 0x70) return this._fail(1002, 'rsv');
    if (!masked) return this._fail(1002, 'unmasked');
    let len = b1 & 0x7f, off = 2;
    if (len === 126) { if (b.length < 4) return false; len = b.readUInt16BE(2); off = 4; }
    else if (len === 127) {
      if (b.length < 10) return false;
      const hi = b.readUInt32BE(2), lo = b.readUInt32BE(6);
      if (hi || (lo & 0x80000000)) return this._fail(1009, 'too big');
      len = lo; off = 10;
    }
    if (op >= 8 && (len > 125 || !fin)) return this._fail(1002, 'bad control');
    if (len > this.maxMsg) return this._fail(1009, 'too big');     // не ждём тело огромного кадра
    if (b.length < off + 4 + len) return false;
    const mask = b.subarray(off, off + 4); off += 4;
    const payload = Buffer.allocUnsafe(len);
    for (let i = 0; i < len; i++) payload[i] = b[off + i] ^ mask[i & 3];
    this.buf = b.subarray(off + len);
    this._frame(fin, op, payload);
    return true;
  }
  _frame(fin, op, payload) {
    if (op === 8) {                                                // close
      let code = 1000;
      if (payload.length === 1) code = 1002;
      else if (payload.length >= 2) { code = payload.readUInt16BE(0); if (!VALID_CLOSE(code)) code = 1002; }
      if (this.state === 'closing') { try { this.socket.end(); } catch (e) { /* ignore */ } }
      else this.close(code, '');
      return;
    }
    if (op === 9) { if (this.state === 'open') this._sendFrame(10, payload); return; }   // ping -> pong
    if (op === 10) { this.alive = true; return; }                                         // pong
    if (this.state !== 'open') return;                             // после close данные игнорируем
    if (op === 1 || op === 2) {
      if (this.frag) { this.close(1002, 'frag'); return; }
      if (op === 2) { this.close(1003, 'binary'); return; }
      if (fin) { this._deliver(payload); return; }
      this.frag = { chunks: [payload], size: payload.length };
      return;
    }
    if (op === 0) {
      if (!this.frag) { this.close(1002, 'cont'); return; }
      this.frag.chunks.push(payload); this.frag.size += payload.length;
      if (this.frag.size > this.maxMsg) { this.close(1009, 'too big'); return; }
      if (fin) { const full = Buffer.concat(this.frag.chunks); this.frag = null; this._deliver(full); }
      return;
    }
    this.close(1002, 'opcode');
  }
  _deliver(payload) {
    let text;
    try { text = utf8.decode(payload); } catch (e) { this.close(1007, 'utf8'); return; }
    if (this.onMessage) this.onMessage(this, text);
  }
  _sendFrame(op, payload) {
    if (this.state === 'closed' || this.socket.destroyed) return;
    const len = payload.length;
    let header;
    if (len < 126) header = Buffer.from([0x80 | op, len]);
    else if (len < 65536) { header = Buffer.alloc(4); header[0] = 0x80 | op; header[1] = 126; header.writeUInt16BE(len, 2); }
    else { header = Buffer.alloc(10); header[0] = 0x80 | op; header[1] = 127; header.writeUInt32BE(0, 2); header.writeUInt32BE(len, 6); }
    this.socket.write(Buffer.concat([header, payload]));
    if (this.socket.writableLength > 4 * 1024 * 1024) this.terminate();   // клиент не читает
  }
  send(obj) { if (this.state === 'open') this._sendFrame(1, Buffer.from(JSON.stringify(obj), 'utf8')); }
  ping() { if (this.state === 'open') this._sendFrame(9, Buffer.alloc(0)); }
  close(code, reason) {
    if (this.state !== 'open') return;
    const rb = Buffer.from(String(reason || '').slice(0, 100), 'utf8');
    const p = Buffer.alloc(2 + rb.length);
    p.writeUInt16BE(code || 1000, 0); rb.copy(p, 2);
    this._sendFrame(8, p);
    this.state = 'closing';
    // ждём ответный close-кадр клиента; если не пришёл — закрываем сами
    const t = setTimeout(() => { try { this.socket.end(); } catch (e) { /* ignore */ } }, 300);
    const t2 = setTimeout(() => { try { this.socket.destroy(); } catch (e) { /* ignore */ } }, 1500);
    if (t.unref) t.unref(); if (t2.unref) t2.unref();
  }
  terminate() { try { this.socket.destroy(); } catch (e) { /* ignore */ } }
}

// ------------------------------------------------------------------- Утилиты
function rid(n, alphabet) {
  const a = alphabet || 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  const bytes = crypto.randomBytes(n);
  let s = '';
  for (let i = 0; i < n; i++) s += a[bytes[i] % a.length];
  return s;
}
function clamp(v, lo, hi) { return Math.max(lo, Math.min(hi, v)); }
function cleanName(n) { return String(n == null ? '' : n).replace(/[\u0000-\u001f\u007f<>]/g, '').trim().slice(0, 24) || 'Гость'; }
function numRating(r) { const n = typeof r === 'number' ? r : Number(r); return clamp(Math.round(isFinite(n) ? n : 1000), 100, 3500); }
function numGames(g) { const n = Number(g); return isFinite(n) && n > 0 ? Math.min(Math.floor(n), 1e6) : 0; }
function other(c) { return c === 'w' ? 'b' : 'w'; }
function categoryFor(tc, variant) {
  if (variant === 'chess960') return 'chess960';
  if (!tc) return 'classical';
  const est = tc.base + 40 * tc.inc;
  return est < 180 ? 'bullet' : est < 480 ? 'blitz' : est < 1500 ? 'rapid' : 'classical';
}
/** {base,inc} в секундах -> нормализованный объект, либо null (без часов) */
function normTC(tc) {
  if (!tc || typeof tc !== 'object') return null;
  let base = Number(tc.base), inc = Number(tc.inc);
  if (!isFinite(base)) base = 0;
  if (!isFinite(inc)) inc = 0;
  base = Math.floor(base); inc = Math.floor(inc);
  if (base <= 0 && inc <= 0) return null;
  return { base: clamp(base, 1, 10800), inc: clamp(inc, 0, 180) };
}
function eloExpected(r, o) { return 1 / (1 + Math.pow(10, (o - r) / 400)); }
/** Elo: K=40 при games<30, иначе 20; рейтинг зажимается в 100..3500. scoreA — очки игрока A (1/0.5/0). */
function eloCalc(rA, gA, rB, gB, scoreA) {
  const eA = eloExpected(rA, rB);
  const kA = gA < 30 ? 40 : 20, kB = gB < 30 ? 40 : 20;
  const nA = clamp(Math.round(rA + kA * (scoreA - eA)), 100, 3500);
  const nB = clamp(Math.round(rB + kB * ((1 - scoreA) - (1 - eA))), 100, 3500);
  return { dA: nA - rA, dB: nB - rB };
}
const REASON_TEXT = {
  checkmate: 'Мат', stalemate: 'Пат', insufficient: 'Недостаточный материал', fivefold: 'Пятикратное повторение',
  seventyfive: 'Правило 75 ходов', threefold: 'Троекратное повторение', fifty: 'Правило 50 ходов', resign: 'Сдача',
  timeout: 'Время вышло', timeout_insufficient: 'Время вышло (у соперника недостаточно материала)',
  agreement: 'Ничья по соглашению', abandoned: 'Игрок покинул партию', aborted: 'Партия прервана',
};

// ---------------------------------------------------------------- Сервер
function createServer(opts) {
  opts = opts || {};
  const env = process.env;
  const num = (v, d) => (v != null && v !== '' && isFinite(+v)) ? +v : d;
  const cfg = {
    port: num(opts.port != null ? opts.port : env.PORT, 8080),
    host: opts.host || env.HOST || '0.0.0.0',
    graceMs: num(opts.reconnectGraceMs != null ? opts.reconnectGraceMs : env.RECONNECT_GRACE_MS, 45000),
    firstMoveMs: num(opts.firstMoveMs != null ? opts.firstMoveMs : env.FIRST_MOVE_MS, 60000),
    roomTtlMs: num(opts.roomTtlMs != null ? opts.roomTtlMs : env.ROOM_TTL_MS, 600000),
    pingMs: num(opts.pingIntervalMs != null ? opts.pingIntervalMs : env.PING_INTERVAL_MS, 15000),
    idleMs: num(opts.idleMs != null ? opts.idleMs : env.IDLE_MS, 30 * 60 * 1000),   // партия без часов: нет хода столько — поражение
    finishedTtlMs: num(opts.finishedTtlMs, 600000),
    windowPerSec: num(opts.matchWindowPerSec != null ? opts.matchWindowPerSec : env.MATCH_WINDOW_PER_SEC, 50),
    dataDir: opts.dataDir || env.DATA_DIR || path.join(__dirname, 'data'),
    quiet: !!opts.quiet,
    maxConns: num(opts.maxConns, 5000),
    maxMessage: num(opts.maxMessage, 16 * 1024),
    // только для разработки/тестов: разрешить create_room с произвольным FEN
    allowCustomFen: opts.allowCustomFen != null ? !!opts.allowCustomFen : env.ALLOW_CUSTOM_FEN === '1',
  };
  const log = (...a) => { if (!cfg.quiet) console.log(new Date().toISOString().slice(11, 19), ...a); };
  // обёртка: ошибка в одном обработчике не должна ронять весь сервер
  const safe = fn => function () {
    try { return fn.apply(this, arguments); } catch (e) { console.error('[server] внутренняя ошибка:', e && e.stack || e); }
  };

  const conns = new Set();
  const byPlayer = new Map();      // playerId -> conn
  const queue = [];                // записи поиска
  const rooms = new Map();         // id -> комната
  const games = new Map();         // id -> партия
  const playerGame = new Map();    // playerId -> gameId (последняя партия игрока)
  let dataReady = false;
  try { fs.mkdirSync(cfg.dataDir, { recursive: true }); dataReady = true; } catch (e) { log('Не удалось создать каталог данных:', e.message); }

  // ---------------------------------------------------------- HTTP
  function findIndex() {
    const c = [path.join(__dirname, 'index.html'), path.join(__dirname, '..', 'index.html')];
    for (const p of c) { try { if (fs.statSync(p).isFile()) return p; } catch (e) { /* дальше */ } }
    return null;
  }

  // ---------------------------------------------------------------- Новости (RSS/Atom с кешем)
  const https = require('https');
  const NEWS_FEEDS = [
    { name: 'Chess.com', url: 'https://www.chess.com/rss/news' },
    { name: 'FIDE', url: 'https://www.fide.com/feed/' },
    { name: 'ChessBase', url: 'https://en.chessbase.com/feed' },
    { name: 'Lichess', url: 'https://lichess.org/blog.atom' },
  ];
  function xmlText(s) {
    return String(s || '').replace(/<!\[CDATA\[([\s\S]*?)\]\]>/g, '$1').replace(/<[^>]+>/g, ' ')
      .replace(/&#(\d+);/g, (m, n) => String.fromCodePoint(+n)).replace(/&#x([0-9a-f]+);/gi, (m, n) => String.fromCodePoint(parseInt(n, 16)))
      .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&apos;/g, "'").replace(/&nbsp;/g, ' ').replace(/&amp;/g, '&').replace(/\s+/g, ' ').trim();
  }
  function parseFeed(xml, name) {
    const out = [], blocks = String(xml).match(/<(item|entry)[\s>][\s\S]*?<\/\1>/g) || [];
    for (const b of blocks) {
      const tag = t => { const m = b.match(new RegExp('<' + t + '(?:\\s[^>]*)?>([\\s\\S]*?)</' + t + '>', 'i')); return m ? m[1] : ''; };
      const title = xmlText(tag('title'));
      let link = xmlText(tag('link')); if (!link) { const m = b.match(/<link[^>]*href="([^"]+)"/i); link = m ? m[1] : ''; }
      const d = new Date(xmlText(tag('pubDate')) || xmlText(tag('published')) || xmlText(tag('updated')) || xmlText(tag('dc:date')));
      let summary = xmlText(tag('description') || tag('summary') || tag('content:encoded')); if (summary.length > 260) summary = summary.slice(0, 257).replace(/\s+\S*$/, '') + '…';
      if (!title || !/^https?:\/\//.test(link) || isNaN(d)) continue;
      out.push({ date: d.toISOString(), src: name, title, summary, url: link });
    }
    return out;
  }
  function httpGet(url, redirects, allow) {
    return new Promise((resolve, reject) => {
      const req = https.get(url, { headers: { 'User-Agent': 'ChessPlatformNews/1.0', Accept: 'application/rss+xml, application/atom+xml, application/xml, text/xml' }, timeout: 8000 }, res => {
        if (res.statusCode >= 300 && res.statusCode < 400 && res.headers.location && (redirects || 0) < 3) { res.resume(); const nx = new URL(res.headers.location, url).href; if (allow && !allow(nx)) { reject(new Error('redirect')); return; } resolve(httpGet(nx, (redirects || 0) + 1, allow)); return; }
        if (res.statusCode !== 200) { res.resume(); reject(new Error('HTTP ' + res.statusCode)); return; }
        const chunks = []; let n = 0;
        res.on('data', c => { n += c.length; if (n > 3e6) { req.destroy(new Error('too big')); } else chunks.push(c); });
        res.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
      });
      req.on('timeout', () => req.destroy(new Error('timeout'))); req.on('error', reject);
    });
  }

  const ART_HOSTS = ['chess.com', 'fide.com', 'chessbase.com', 'lichess.org'];
  const okHost = u => { try { const x = new URL(u); return x.protocol === 'https:' && ART_HOSTS.some(h => x.hostname === h || x.hostname.endsWith('.' + h)); } catch (e) { return false; } };
  const artCache = new Map();
  function extractArticle(html) {
    const body = (html.match(/<article[\s\S]*?<\/article>/i) || html.match(/<main[\s\S]*?<\/main>/i) || [html])[0]
      .replace(/<(script|style|nav|header|footer|aside|form|svg|figure)[\s\S]*?<\/\1>/gi, '');
    const paras = (body.match(/<(p|h2|h3|li)[\s>][\s\S]*?<\/\1>/gi) || []).map(x => ({ h: /^<h/i.test(x), t: xmlText(x) })).filter(x => x.t.length > (x.h ? 3 : 40));
    const seen = new Set(), out = [];
    for (const x of paras) { if (seen.has(x.t)) continue; seen.add(x.t); out.push(x); if (out.length >= 60) break; }
    return out;
  }
  async function getArticle(u) {
    const c = artCache.get(u); if (c && Date.now() - c.t < 3600000) return c.v;
    const html = await httpGet(u, 0, okHost); const v = { url: u, blocks: extractArticle(html) };
    if (artCache.size > 200) artCache.delete(artCache.keys().next().value);
    artCache.set(u, { t: Date.now(), v }); return v;
  }

  // ---------------------------------------------------------- ChessTV: прямые эфиры (YouTube/Twitch через официальные API, нужны ключи)
  function httpJson(method, url, headers, body) {
    return new Promise((resolve, reject) => {
      const u = new URL(url);
      const req = https.request({ method, hostname: u.hostname, path: u.pathname + u.search, headers: Object.assign({ 'User-Agent': 'ChessPlatform/1.0' }, headers || {}), timeout: 8000 }, res => {
        const ch = []; res.on('data', c => ch.push(c));
        res.on('end', () => { try { const j = JSON.parse(Buffer.concat(ch).toString('utf8')); if (res.statusCode >= 400) reject(new Error('HTTP ' + res.statusCode)); else resolve(j); } catch (e) { reject(e); } });
      });
      req.on('timeout', () => req.destroy(new Error('timeout'))); req.on('error', reject); if (body) req.write(body); req.end();
    });
  }
  const liveCache = { t: 0, data: null }; let twTok = null;
  async function fetchLive() {
    const items = [], src = { youtube: 'нет ключа YT_API_KEY', twitch: 'нет TWITCH_CLIENT_ID / TWITCH_CLIENT_SECRET' };
    const env = process.env;
    if (env.YT_API_KEY) {
      try {
        const j = await httpJson('GET', 'https://www.googleapis.com/youtube/v3/search?part=snippet&eventType=live&type=video&videoEmbeddable=true&maxResults=12&q=' + encodeURIComponent('chess шахматы') + '&key=' + encodeURIComponent(env.YT_API_KEY));
        for (const it of j.items || []) items.push({ platform: 'youtube', id: it.id.videoId, title: it.snippet.title, channel: it.snippet.channelTitle, thumb: (it.snippet.thumbnails.medium || {}).url || '', viewers: null });
        src.youtube = 'ok';
      } catch (e) { src.youtube = 'ошибка: ' + e.message; }
    }
    if (env.TWITCH_CLIENT_ID && env.TWITCH_CLIENT_SECRET) {
      try {
        if (!twTok || twTok.exp < Date.now()) { const t = await httpJson('POST', 'https://id.twitch.tv/oauth2/token', { 'Content-Type': 'application/x-www-form-urlencoded' }, 'client_id=' + encodeURIComponent(env.TWITCH_CLIENT_ID) + '&client_secret=' + encodeURIComponent(env.TWITCH_CLIENT_SECRET) + '&grant_type=client_credentials'); twTok = { v: t.access_token, exp: Date.now() + (t.expires_in - 60) * 1000 }; }
        const j = await httpJson('GET', 'https://api.twitch.tv/helix/streams?game_id=743&first=12', { 'Client-Id': env.TWITCH_CLIENT_ID, Authorization: 'Bearer ' + twTok.v });
        for (const it of j.data || []) items.push({ platform: 'twitch', id: it.user_login, title: it.title, channel: it.user_name, thumb: String(it.thumbnail_url || '').replace('{width}', '320').replace('{height}', '180'), viewers: it.viewer_count });
        src.twitch = 'ok';
      } catch (e) { src.twitch = 'ошибка: ' + e.message; }
    }
    items.sort((a, b) => (b.viewers || 0) - (a.viewers || 0));
    return { updated: new Date().toISOString(), items, sources: src, configured: !!(env.YT_API_KEY || (env.TWITCH_CLIENT_ID && env.TWITCH_CLIENT_SECRET)) };
  }
  async function getLive() {
    if (liveCache.data && Date.now() - liveCache.t < 60000) return liveCache.data;
    const d = await fetchLive(); liveCache.data = d; liveCache.t = Date.now(); return d;
  }
  const newsCache = { t: 0, data: null, busy: null };
  async function getNews() {
    if (newsCache.data && Date.now() - newsCache.t < 600000) return newsCache.data;
    if (newsCache.busy) return newsCache.busy;
    newsCache.busy = (async () => {
      const sources = [], items = [];
      await Promise.all(NEWS_FEEDS.map(async f => {
        try { const list = parseFeed(await httpGet(f.url), f.name); items.push(...list.slice(0, 40)); sources.push({ name: f.name, ok: true, count: list.length }); }
        catch (e) { sources.push({ name: f.name, ok: false, error: e.message }); }
      }));
      items.sort((a, b) => (a.date < b.date ? 1 : -1));
      const prev = newsCache.data;
      const data = (items.length || !prev) ? { updated: new Date().toISOString(), sources, items: items.slice(0, 120) } : prev;
      newsCache.data = data; newsCache.t = items.length ? Date.now() : Date.now() - 540000; newsCache.busy = null; return data;
    })();
    return newsCache.busy;
  }
  
  const httpServer = http.createServer((req, res) => {
    const url = (req.url || '/').split('?')[0];
    if (req.method !== 'GET' && req.method !== 'HEAD') { res.writeHead(405, { Allow: 'GET, HEAD' }); res.end(); return; }
    if (url === '/health') {
      const body = JSON.stringify({
        ok: true, online: conns.size, searching: queue.length, rooms: rooms.size,
        games: Array.from(games.values()).filter(g => g.status === 'active').length,
        uptime: Math.round(process.uptime()), version: PROTOCOL_VERSION,
      });
      res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' });
      res.end(req.method === 'HEAD' ? undefined : body); return;
    }
    const STATIC = { '/manifest.webmanifest': 'application/manifest+json', '/sw.js': 'application/javascript', '/icon-192.png': 'image/png', '/icon-512.png': 'image/png' };
    if (STATIC[url]) {
      fs.readFile(path.join(__dirname, url.slice(1)), (err, data) => { if (err) { res.writeHead(404); res.end(); return; } res.writeHead(200, { 'Content-Type': STATIC[url], 'Cache-Control': 'no-cache' }); res.end(req.method === 'HEAD' ? undefined : data); });
      return;
    }
    if (url === '/api/leaderboard' || url === '/api/player' || url === '/api/tournaments' || url === '/api/tournament') {
      const q = new URL(req.url, 'http://x').searchParams, H = { 'Content-Type': 'application/json; charset=utf-8', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' };
      let out = null;
      if (url === '/api/leaderboard') out = leaderboard(q.get('cat'));
      else if (url === '/api/player') out = playerView(String(q.get('id') || ''));
      else if (url === '/api/tournaments') { const pid = String(q.get('me') || ''); ensureTours(); tourTick(); out = { now: Date.now(), items: Array.from(tours.values()).sort((a, b) => a.start - b.start).map(t => tourBrief(t, pid)) }; }
      else { const t = tours.get(String(q.get('id') || '')); out = t ? Object.assign(tourBrief(t, String(q.get('me') || '')), { standings: standings(t).slice(0, 100), now: Date.now() }) : null; }
      if (!out) { res.writeHead(404, H); res.end('{"error":"not_found"}'); return; }
      res.writeHead(200, H); res.end(JSON.stringify(out)); return;
    }
    if (url === '/api/live') {
      getLive().then(d => { res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' }); res.end(JSON.stringify(d)); }).catch(() => { res.writeHead(502, { 'Access-Control-Allow-Origin': '*' }); res.end(); });
      return;
    }
    if (url === '/api/article') {
      const u = new URL(req.url, 'http://x').searchParams.get('u') || '';
      const H = { 'Content-Type': 'application/json; charset=utf-8', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' };
      if (!okHost(u)) { res.writeHead(400, H); res.end('{"error":"host"}'); return; }
      getArticle(u).then(v => { res.writeHead(200, H); res.end(JSON.stringify(v)); }).catch(e => { res.writeHead(502, H); res.end(JSON.stringify({ error: e.message })); });
      return;
    }
    if (url === '/api/news') {
      getNews().then(d => { res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' }); res.end(req.method === 'HEAD' ? undefined : JSON.stringify(d)); })
        .catch(() => { res.writeHead(502, { 'Access-Control-Allow-Origin': '*' }); res.end(); });
      return;
    }
    if (url === '/' || url === '/index.html') {
      const f = findIndex();
      if (f) {
        fs.readFile(f, (err, data) => {
          if (err) { res.writeHead(500); res.end('read error'); return; }
          res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache' });
          res.end(req.method === 'HEAD' ? undefined : data);
        });
      } else {
        res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
        res.end('Chess server is running.\nWebSocket endpoint: /ws\nПоложите index.html рядом с server.js, чтобы открывать клиент отсюда.\n');
      }
      return;
    }
    res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Not found');
  });
  httpServer.on('upgrade', (req, socket, head) => {
    const url = (req.url || '').split('?')[0];
    const key = req.headers['sec-websocket-key'];
    const up = String(req.headers.upgrade || '').toLowerCase();
    const bad = (line) => { try { socket.write('HTTP/1.1 ' + line + '\r\nConnection: close\r\nContent-Length: 0\r\n\r\n'); } catch (e) { /* ignore */ } socket.destroy(); };
    if (url !== '/ws' || up !== 'websocket' || !key || req.headers['sec-websocket-version'] !== '13') { bad('400 Bad Request'); return; }
    if (conns.size >= cfg.maxConns) { bad('503 Service Unavailable'); return; }
    const accept = crypto.createHash('sha1').update(key + GUID).digest('base64');
    socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
    socket.setKeepAlive(true, 30000);
    const proto = String(req.headers['x-forwarded-proto'] || (socket.encrypted ? 'https' : 'http')).split(',')[0].trim() || 'http';
    const host = String(req.headers['x-forwarded-host'] || req.headers.host || ('localhost:' + cfg.port)).split(',')[0].trim();
    const conn = new WSConn(socket, { host, proto, ip: socket.remoteAddress }, cfg.maxMessage);
    conn.onMessage = safe(onMessage); conn.onClose = safe(onClose);
    conns.add(conn);
    if (head && head.length) conn._onData(head);       // данные, пришедшие вместе с handshake
  });

  // ---------------------------------------------------------- Отправка
  function send(conn, obj) { if (conn && conn.isOpen()) conn.send(obj); }

  // ---------------------------------------------------------- Реестр игроков, лидерборд, профили
  const REG_FILE = path.join(cfg.dataDir, 'players.json');
  const reg = new Map();           // playerId -> {id,name,avatar,bio,created,seen,r:{cat:{r,g,w,l,d,peak}},recent:[]}
  try { if (dataReady && fs.existsSync(REG_FILE)) for (const p of JSON.parse(fs.readFileSync(REG_FILE, 'utf8'))) if (p && p.id) reg.set(p.id, p); } catch (e) { log('Не удалось прочитать players.json:', e.message); }
  let regTimer = null;
  function regSave() {
    if (!dataReady || regTimer) return;
    regTimer = setTimeout(() => { regTimer = null; fs.writeFile(REG_FILE + '.tmp', JSON.stringify(Array.from(reg.values())), e => { if (!e) fs.rename(REG_FILE + '.tmp', REG_FILE, () => { }); }); }, 2000);
    if (regTimer.unref) regTimer.unref();
  }
  const AV_RE = /^(u\d{1,2}|data:image\/jpeg;base64,[A-Za-z0-9+\/=]{20,14000})$/;
  const cleanAvatar = a => (typeof a === 'string' && AV_RE.test(a) ? a : null);
  const cleanBio = b => String(b == null ? '' : b).replace(/[\u0000-\u001f\u007f<>]/g, ' ').trim().slice(0, 240);
  function regTouch(conn, m) {
    let p = reg.get(conn.playerId);
    if (!p) { p = { id: conn.playerId, name: conn.name, avatar: null, bio: '', created: Date.now(), seen: Date.now(), r: {}, recent: [] }; reg.set(conn.playerId, p); }
    p.name = conn.name; p.seen = Date.now();
    if (m && m.avatar !== undefined) { conn.avatar = cleanAvatar(m.avatar); if (conn.avatar) p.avatar = conn.avatar; }
    else if (!conn.avatar && p.avatar) conn.avatar = p.avatar;
    if (m && m.bio !== undefined) p.bio = cleanBio(m.bio);
    regSave(); return p;
  }
  function regGameOver(g) {
    if (!g.counted) return;
    for (const c of ['w', 'b']) {
      const s = g.seats[c], p = reg.get(s.playerId); if (!p) continue;
      const R = p.r[g.category] || (p.r[g.category] = { r: clamp(s.rating, 100, 2200), g: 0, w: 0, l: 0, d: 0, peak: clamp(s.rating, 100, 2200) });
      const score = g.result === '1-0' ? (c === 'w' ? 1 : 0) : g.result === '0-1' ? (c === 'b' ? 1 : 0) : 0.5;
      R.r = clamp(R.r + g.delta[c], 100, 3500); R.g++; if (score === 1) R.w++; else if (score === 0) R.l++; else R.d++; R.peak = Math.max(R.peak, R.r);
      const o = g.seats[other(c)];
      (p.recent = p.recent || []).unshift({ ts: g.endedAt, opp: o.name, oppId: o.playerId, res: score === 1 ? 'W' : score === 0 ? 'L' : 'D', cat: g.category, delta: g.delta[c], reason: g.reason });
      p.recent.length = Math.min(p.recent.length, 12);
    }
    regSave();
  }
  const isOnline = pid => { const c = byPlayer.get(pid); return !!(c && c.isOpen()); };
  const LB_CATS = ['bullet', 'blitz', 'rapid', 'classical', 'chess960'];
  function leaderboard(cat) {
    if (LB_CATS.indexOf(cat) < 0) cat = 'blitz';
    const rows = [];
    for (const p of reg.values()) { const R = p.r && p.r[cat]; if (R && R.g > 0) rows.push({ id: p.id, name: p.name, avatar: p.avatar, rating: R.r, games: R.g, w: R.w, l: R.l, d: R.d, online: isOnline(p.id) }); }
    rows.sort((a, b) => b.rating - a.rating || b.games - a.games);
    return { cat, cats: LB_CATS, total: rows.length, rows: rows.slice(0, 100) };
  }
  function playerView(id) {
    const p = reg.get(id); if (!p) return null;
    return { id: p.id, name: p.name, avatar: p.avatar, bio: p.bio || '', created: p.created, seen: p.seen, online: isOnline(p.id), ratings: p.r || {}, recent: p.recent || [] };
  }

  // ---------------------------------------------------------- Турниры (арена)
  const tours = new Map(); let tourSeq = 0;
  const PRESETS = [
    { key: 'bullet', name: 'Пуля-арена 1+0', tc: { base: 60, inc: 0 }, min: 20 },
    { key: 'blitz', name: 'Блиц-арена 3+0', tc: { base: 180, inc: 0 }, min: 30 },
    { key: 'rapid', name: 'Рапид-арена 10+0', tc: { base: 600, inc: 0 }, min: 45 },
  ];
  function mkTour(o) {
    const t = { id: 't' + (++tourSeq) + rid(4, 'abcdefghijklmnopqrstuvwxyz0123456789'), key: o.key || null, name: o.name, tc: o.tc, variant: o.variant || 'standard', start: o.start, end: o.start + o.min * 60000, minutes: o.min, creator: o.creator || null, status: 'upcoming', players: new Map(), games: 0 };
    tours.set(t.id, t); return t;
  }
  function ensureTours() {
    const now = Date.now(), slot = 15 * 60000;
    for (const pr of PRESETS) {
      if ([...tours.values()].some(t => t.key === pr.key && t.status !== 'finished' && (t.status === 'upcoming'))) continue;
      const start = Math.ceil((now + 3 * 60000) / slot) * slot + PRESETS.indexOf(pr) * slot;
      mkTour({ key: pr.key, name: pr.name, tc: pr.tc, min: pr.min, start });
    }
    for (const t of [...tours.values()]) if (t.status === 'finished' && now - t.end > 6 * 3600000) tours.delete(t.id);
  }
  function standings(t) {
    const rows = Array.from(t.players.values()).map(x => ({ id: x.id, name: x.name, avatar: x.avatar, rating: x.rating, score: x.score, games: x.games, wins: x.wins, online: isOnline(x.id), playing: !!x.playing }));
    rows.sort((a, b) => b.score - a.score || b.wins - a.wins || a.games - b.games || b.rating - a.rating);
    return rows;
  }
  function tourBrief(t, pid) {
    return { id: t.id, name: t.name, tc: t.tc, variant: t.variant, start: t.start, end: t.end, minutes: t.minutes, status: t.status, players: t.players.size, joined: !!(pid && t.players.has(pid)), creator: t.creator ? t.creator.name : null, games: t.games };
  }
  function tourTick() {
    const now = Date.now();
    ensureTours();
    for (const t of tours.values()) {
      if (t.status === 'upcoming' && now >= t.start) t.status = 'running';
      if (t.status === 'running' && now >= t.end) {
        const busy = Array.from(t.players.values()).some(x => x.playing);
        if (!busy || now > t.end + 15 * 60000) t.status = 'finished';
        continue;
      }
      if (t.status !== 'running') continue;
      if (t.end - now < Math.max(20000, (t.tc.base || 60) * 700)) continue;      // поздно начинать новую партию
      const free = Array.from(t.players.values()).filter(x => { const c = byPlayer.get(x.id); return c && c.isOpen() && !x.playing && !activeGameOf(x.id); });
      free.sort((a, b) => b.score - a.score || a.since - b.since);
      const used = new Set();
      for (let i = 0; i < free.length; i++) {
        const a = free[i]; if (used.has(a.id)) continue;
        let pick = null;
        for (let j = i + 1; j < free.length; j++) { const b = free[j]; if (used.has(b.id)) continue; if (b.id !== a.last || now - a.since > 12000) { pick = b; break; } }
        if (!pick) continue;
        used.add(a.id); used.add(pick.id);
        const mk = x => { const c = byPlayer.get(x.id), p = reg.get(x.id), R = p && p.r && p.r[categoryFor(t.tc, t.variant)]; return { playerId: x.id, name: x.name, rating: R ? R.r : x.rating, games: R ? R.g : 0, conn: c }; };
        releaseFinished(a.id); releaseFinished(pick.id);
        const aw = Math.random() < 0.5;
        const g = startGame(mk(aw ? a : pick), mk(aw ? pick : a), { tc: t.tc, variant: t.variant, rated: true, tour: t.id });
        if (g) { t.games++; a.playing = pick.playing = g.id; }
      }
    }
  }
  function tourGameOver(g) {
    if (!g.tour) return;
    const t = tours.get(g.tour); if (!t) return;
    for (const c of ['w', 'b']) {
      const x = t.players.get(g.seats[c].playerId); if (!x) continue;
      x.playing = null; x.since = Date.now(); x.last = g.seats[other(c)].playerId;
      if (g.reason === 'aborted' || g.moves.length < 2) continue;
      const score = g.result === '1-0' ? (c === 'w' ? 1 : 0) : g.result === '0-1' ? (c === 'b' ? 1 : 0) : 0.5;
      x.games++;
      if (score === 1) { x.wins++; x.streak++; x.score += x.streak >= 3 ? 4 : 2; }
      else if (score === 0.5) { x.streak = 0; x.score += 1; }
      else x.streak = 0;
    }
  }
  function onTourJoin(conn, m) {
    const t = tours.get(String(m.id));
    if (!t || t.status === 'finished') { err(conn, 'no_tournament', 'Турнир не найден или уже завершён'); return; }
    if (!t.players.has(conn.playerId)) t.players.set(conn.playerId, { id: conn.playerId, name: conn.name, avatar: conn.avatar || null, rating: conn.rating, score: 0, games: 0, wins: 0, streak: 0, since: Date.now(), last: null, playing: null });
    send(conn, { t: 'tour_joined', id: t.id });
    tourTick();
  }
  function onTourLeave(conn, m) {
    const t = tours.get(String(m.id)); if (!t) return;
    const x = t.players.get(conn.playerId); if (!x) return;
    if (x.playing) { err(conn, 'in_game', 'Сначала завершите партию'); return; }
    t.players.delete(conn.playerId); send(conn, { t: 'tour_left', id: t.id });
  }
  function onTourCreate(conn, m) {
    const mine = Array.from(tours.values()).filter(t => t.creator && t.creator.id === conn.playerId && t.status !== 'finished').length;
    if (mine >= 2) { err(conn, 'limit', 'Не больше двух ваших активных турниров'); return; }
    const tc = normTC(m.tc); if (!tc || tc.base < 30 || tc.base > 1800) { err(conn, 'bad_message', 'Контроль времени: от 30 секунд до 30 минут'); return; }
    const min = clamp(Math.round(Number(m.minutes) || 20), 5, 90), startIn = clamp(Math.round(Number(m.startIn) || 5), 1, 120);
    const t = mkTour({ name: cleanName(m.name) === 'Гость' && !m.name ? 'Турнир ' + conn.name : String(cleanName(m.name)), tc, min, start: Date.now() + startIn * 60000, creator: { id: conn.playerId, name: conn.name }, variant: m.variant === 'chess960' ? 'chess960' : 'standard' });
    onTourJoin(conn, { id: t.id });
  }

  function sendSeat(seat, obj) { if (seat && seat.conn) send(seat.conn, obj); }
  function err(conn, code, message, extra) { send(conn, Object.assign({ t: 'error', code, message }, extra || {})); }

  // ---------------------------------------------------------- Сообщения
  function onMessage(conn, text) {
    const now = Date.now();
    conn.msgTimes.push(now);
    while (conn.msgTimes.length && now - conn.msgTimes[0] > 5000) conn.msgTimes.shift();
    if (conn.msgTimes.length > 120) { conn.close(1008, 'rate'); return; }
    let m;
    try { m = JSON.parse(text); } catch (e) { err(conn, 'bad_json', 'Некорректный JSON'); return; }
    if (!m || typeof m !== 'object' || typeof m.t !== 'string') { err(conn, 'bad_message', 'Нет поля t'); return; }
    if (m.t === 'ping') { send(conn, { t: 'pong', ts: m.ts, serverTime: now, online: conns.size }); return; }
    if (m.t === 'hello') { onHello(conn, m); return; }
    if (!conn.hello) { err(conn, 'not_hello', 'Сначала отправьте hello'); return; }
    switch (m.t) {
      case 'profile': onProfile(conn, m); break;
      case 'find_game': onFind(conn, m); break;
      case 't_join': onTourJoin(conn, m); break;
      case 't_leave': onTourLeave(conn, m); break;
      case 't_create': onTourCreate(conn, m); break;
      case 'cancel_search': removeFromQueue(conn.playerId, true); break;
      case 'create_room': onCreateRoom(conn, m); break;
      case 'cancel_room': cancelRooms(conn.playerId, 'cancelled'); break;
      case 'join_room': onJoinRoom(conn, m); break;
      case 'move': onMove(conn, m); break;
      case 'resign': onResign(conn); break;
      case 'offer_draw': onOfferDraw(conn); break;
      case 'accept_draw': onAcceptDraw(conn); break;
      case 'decline_draw': onDeclineDraw(conn); break;
      case 'offer_rematch': onOfferRematch(conn); break;
      case 'accept_rematch': onAcceptRematch(conn); break;
      case 'decline_rematch': onDeclineRematch(conn); break;
      case 'chat': onChat(conn, m); break;
      case 'react': onReact(conn, m); break;
      case 'sync': onSync(conn); break;
      case 'leave_game': onLeaveGame(conn); break;
      default: err(conn, 'bad_message', 'Неизвестный тип: ' + String(m.t).slice(0, 30));
    }
  }

  function onProfile(conn, m) {
    if (m.name != null) conn.name = cleanName(m.name);
    if (m.rating != null) conn.rating = numRating(m.rating);
    if (m.games != null) conn.games = numGames(m.games);
    if (conn.hello) regTouch(conn, m);
  }

  function onHello(conn, m) {
    const pid = typeof m.playerId === 'string' && /^[\w.-]{6,64}$/.test(m.playerId) ? m.playerId : null;
    if (!pid) { err(conn, 'bad_message', 'playerId: 6–64 символов [A-Za-z0-9_.-]'); return; }
    if (conn.hello && conn.playerId !== pid) { err(conn, 'bad_message', 'playerId нельзя менять'); return; }
    const prev = byPlayer.get(pid);
    if (prev && prev !== conn) {
      // вторая вкладка или зависшее соединение: старое вытесняем (клиент с кодом 4000 не переподключается)
      prev.close(4000, 'replaced');
      detachConn(prev);
    }
    conn.hello = true; conn.playerId = pid;
    conn.name = cleanName(m.name); conn.rating = numRating(m.rating); conn.games = numGames(m.games);
    byPlayer.set(pid, conn); regTouch(conn, m);
    send(conn, { t: 'welcome', playerId: pid, serverTime: Date.now(), online: conns.size, version: PROTOCOL_VERSION });
    // возобновление партии по токену
    const rs = m.resume;
    if (rs && typeof rs === 'object') {
      const g = games.get(String(rs.gameId));
      let color = null;
      if (g) {
        for (const c of ['w', 'b']) if (g.seats[c].playerId === pid && typeof rs.token === 'string' && g.seats[c].token === rs.token) color = c;
      }
      const cur = games.get(playerGame.get(pid));
      // старую (оконченную) партию нельзя «воскресить» поверх новой активной
      if (!g || !color || (cur && cur !== g && cur.status === 'active')) send(conn, { t: 'resume_failed', gameId: String(rs.gameId) });
      else attachSeat(g, color, conn);
    }
    // ожидающие комнаты этого игрока
    for (const room of rooms.values()) {
      if (room.owner.playerId === pid) { room.owner.conn = conn; send(conn, roomMsg(room, conn)); }
    }
  }

  // ---------------------------------------------------------- Отключения
  function onClose(conn) {
    conns.delete(conn);
    detachConn(conn);
  }
  // убрать соединение из очередей/комнат; места в партиях — в режим ожидания возврата
  function detachConn(conn) {
    if (conn.playerId && byPlayer.get(conn.playerId) === conn) byPlayer.delete(conn.playerId);
    for (let i = queue.length - 1; i >= 0; i--) if (queue[i].conn === conn) queue.splice(i, 1);
    for (const room of rooms.values()) if (room.owner.conn === conn) room.owner.conn = null;
    for (const g of games.values()) {
      for (const c of ['w', 'b']) if (g.seats[c].conn === conn) seatDisconnected(g, c);
    }
  }

  function seatDisconnected(g, color) {
    const seat = g.seats[color];
    seat.conn = null; seat.connected = false;
    if (g.status !== 'active') return;
    sendSeat(g.seats[other(color)], { t: 'opponent_state', gameId: g.id, state: 'disconnected', graceMs: cfg.graceMs });
    clearTimeout(seat.discTimer);
    seat.discTimer = setTimeout(safe(() => {
      if (g.status !== 'active' || seat.connected) return;
      if (g.moves.length < 2) finish(g, '*', 'aborted');
      else finish(g, color === 'w' ? '0-1' : '1-0', 'abandoned');
    }), cfg.graceMs);
  }

  function attachSeat(g, color, conn) {
    const seat = g.seats[color];
    clearTimeout(seat.discTimer);
    const wasConnected = seat.connected;
    seat.conn = conn; seat.connected = true;
    playerGame.set(seat.playerId, g.id);
    if (g.status === 'active') {
      send(conn, startMsg(g, color, true));
      send(conn, Object.assign({ t: 'clock', gameId: g.id }, clockPayload(g)));
      sendSeat(g.seats[other(color)], { t: 'opponent_state', gameId: g.id, state: 'reconnected' });
      void wasConnected;
    } else {
      send(conn, gameOverMsg(g, color));
    }
  }

  // ---------------------------------------------------------- Очередь
  function removeFromQueue(pid, notify) {
    let had = false;
    for (let i = queue.length - 1; i >= 0; i--) if (queue[i].playerId === pid) { queue.splice(i, 1); had = true; }
    if (had && notify) send(byPlayer.get(pid), { t: 'queue_cancelled' });
    return had;
  }
  function activeGameOf(pid) {
    const g = games.get(playerGame.get(pid));
    return g && g.status === 'active' ? g : null;
  }
  function releaseFinished(pid) {
    const g = games.get(playerGame.get(pid));
    if (g && g.status === 'over') onLeaveGameFor(pid);
  }
  function parseSettings(conn, m) {
    return {
      variant: m.variant === 'chess960' ? 'chess960' : 'standard',
      tc: normTC(m.tc),
      rated: m.rated !== false,
      rating: m.rating != null ? numRating(m.rating) : conn.rating,
      games: m.games != null ? numGames(m.games) : conn.games,
    };
  }
  function onFind(conn, m) {
    if (activeGameOf(conn.playerId)) { err(conn, 'already_in_game', 'Вы уже в партии'); return; }
    releaseFinished(conn.playerId);
    removeFromQueue(conn.playerId, false);
    const s = parseSettings(conn, m);
    // очередь — по тайм-контролю и варианту (и по признаку рейтинговой партии)
    const key = (s.tc ? s.tc.base + '+' + s.tc.inc : 'none') + '|' + s.variant + '|' + (s.rated ? 'r' : 'c');
    queue.push({ conn, playerId: conn.playerId, name: conn.name, tc: s.tc, variant: s.variant, rated: s.rated, rating: s.rating, games: s.games, since: Date.now(), key });
    send(conn, { t: 'queue', status: 'searching', seconds: 0, size: queue.length, online: conns.size });
    tryMatch();
  }
  // окно допустимой разницы рейтингов: 100 + windowPerSec за каждую секунду ожидания (берётся большее из двух)
  function winOf(e, now) { return 100 + cfg.windowPerSec * Math.floor((now - e.since) / 1000); }
  function tryMatch() {
    const now = Date.now();
    for (let i = 0; i < queue.length; i++) {
      const a = queue[i];
      let best = -1, bestDiff = Infinity;
      for (let j = i + 1; j < queue.length; j++) {
        const b = queue[j];
        if (a.key !== b.key || a.playerId === b.playerId) continue;
        const diff = Math.abs(a.rating - b.rating);
        if (diff <= Math.max(winOf(a, now), winOf(b, now)) && diff < bestDiff) { best = j; bestDiff = diff; }
      }
      if (best >= 0) {
        const b = queue[best];
        queue.splice(best, 1); queue.splice(i, 1); i--;
        const aWhite = Math.random() < 0.5;
        startGame(aWhite ? a : b, aWhite ? b : a, { tc: a.tc, variant: a.variant, rated: a.rated });
      }
    }
  }

  // ---------------------------------------------------------- Комнаты
  function roomLink(room, conn) {
    const host = (conn && conn.host) || ('localhost:' + cfg.port);
    const proto = (conn && conn.proto) || 'http';
    return proto + '://' + host + '/?room=' + room.id;
  }
  function roomMsg(room, conn) {
    return { t: 'room', id: room.id, link: roomLink(room, conn), status: 'waiting', tc: room.tc, variant: room.variant, rated: room.rated, color: room.color, expiresIn: Math.max(0, room.expires - Date.now()) };
  }
  function onCreateRoom(conn, m) {
    if (activeGameOf(conn.playerId)) { err(conn, 'already_in_game', 'Вы уже в партии'); return; }
    releaseFinished(conn.playerId);
    removeFromQueue(conn.playerId, false);
    let mine = 0;
    for (const r of rooms.values()) if (r.owner.playerId === conn.playerId) mine++;
    if (mine >= 3) { err(conn, 'too_many_rooms', 'Не более 3 открытых комнат'); return; }
    const s = parseSettings(conn, m);
    const color = m.color === 'white' || m.color === 'black' ? m.color : 'random';
    let id; do { id = rid(6); } while (rooms.has(id));
    const room = {
      id, owner: { conn, playerId: conn.playerId, name: conn.name, rating: s.rating, games: s.games },
      tc: s.tc, variant: s.variant, rated: s.rated, color, expires: Date.now() + cfg.roomTtlMs, timer: null,
      fen: cfg.allowCustomFen && typeof m.fen === 'string' ? m.fen : null,
    };
    room.timer = setTimeout(safe(() => closeRoom(room, 'expired')), cfg.roomTtlMs);
    if (room.timer.unref) room.timer.unref();
    rooms.set(id, room);
    send(conn, roomMsg(room, conn));
  }
  function closeRoom(room, reason) {
    clearTimeout(room.timer);
    if (rooms.delete(room.id)) send(room.owner.conn, { t: 'room_closed', id: room.id, reason });
  }
  function cancelRooms(pid, reason) {
    for (const room of Array.from(rooms.values())) if (room.owner.playerId === pid) closeRoom(room, reason);
  }
  function onJoinRoom(conn, m) {
    let raw = String(m.id || '').trim();
    const mm = /[?&]room=([A-Za-z0-9]+)/.exec(raw);       // допускаем и полную ссылку
    if (mm) raw = mm[1];
    const id = raw.toUpperCase();
    const room = rooms.get(id);
    if (!room) { err(conn, 'room_not_found', 'Комната не найдена или истекла', { id }); return; }
    if (room.owner.playerId === conn.playerId) { err(conn, 'own_room', 'Это ваша собственная комната', { id }); return; }
    if (activeGameOf(conn.playerId)) { err(conn, 'already_in_game', 'Вы уже в партии'); return; }
    if (!room.owner.conn || !room.owner.conn.isOpen() || activeGameOf(room.owner.playerId)) { err(conn, 'room_unavailable', 'Создатель комнаты сейчас недоступен', { id }); return; }
    releaseFinished(conn.playerId);
    removeFromQueue(conn.playerId, false);
    removeFromQueue(room.owner.playerId, false);
    clearTimeout(room.timer); rooms.delete(id);
    const guest = { conn, playerId: conn.playerId, name: conn.name, rating: m.rating != null ? numRating(m.rating) : conn.rating, games: m.games != null ? numGames(m.games) : conn.games };
    const owner = room.owner;
    const ownerWhite = room.color === 'white' ? true : room.color === 'black' ? false : Math.random() < 0.5;
    startGame(ownerWhite ? owner : guest, ownerWhite ? guest : owner, { tc: room.tc, variant: room.variant, rated: room.rated, fen: room.fen });
  }

  // ---------------------------------------------------------- Партия
  function mkSeat(p) {
    return {
      playerId: p.playerId, name: p.name, avatar: p.conn ? p.conn.avatar || null : null, rating: numRating(p.rating), games: numGames(p.games),
      token: rid(24, 'abcdefghijklmnopqrstuvwxyz0123456789'), conn: p.conn, connected: !!p.conn, discTimer: null,
    };
  }
  function startGame(white, black, o) {
    const id = rid(10, 'abcdefghijklmnopqrstuvwxyz0123456789');
    const chess960 = o.variant === 'chess960';
    let chess = null;
    if (o.fen) { try { chess = new Chess(o.fen, { chess960 }); } catch (e) { chess = null; } }   // свой FEN — только dev-режим
    if (!chess) chess = new Chess(chess960 ? Chess.chess960Fen() : Chess.START_FEN, { chess960 });
    const g = {
      id, chess, startFen: chess.fen(), chess960, variant: o.variant, tc: o.tc, rated: o.rated !== false,
      category: categoryFor(o.tc, o.variant),
      seats: { w: mkSeat(white), b: mkSeat(black) },
      moves: [], clocks: o.tc ? { w: o.tc.base * 1000, b: o.tc.base * 1000 } : null,
      running: false, turnStart: 0, status: 'active', drawOffer: null, offerBlock: { w: -1, b: -1 },
      tour: o.tour || null, created: Date.now(), lastMoveAt: Date.now(), flagTimer: null, firstTimer: null,
      rematch: null, rematchDone: false, result: null, reason: null, delta: { w: 0, b: 0 }, counted: false, pgn: '', endedAt: 0,
    };
    games.set(id, g);
    for (const c of ['w', 'b']) {
      const pid = g.seats[c].playerId;
      removeFromQueue(pid, false);
      playerGame.set(pid, id);
    }
    log('Партия', id, g.variant, g.tc ? g.tc.base + '+' + g.tc.inc : 'без часов', g.seats.w.name, 'vs', g.seats.b.name);
    sendSeat(g.seats.w, startMsg(g, 'w', false));
    sendSeat(g.seats.b, startMsg(g, 'b', false));
    schedule(g);
    return g;
  }
  function currentClocks(g) {
    if (!g.clocks) return null;
    const c = { w: g.clocks.w, b: g.clocks.b };
    if (g.running && g.status === 'active') { const t = g.chess.turn(); c[t] = Math.max(0, c[t] - (Date.now() - g.turnStart)); }
    return c;
  }
  function clockPayload(g) {
    const c = currentClocks(g);
    return { w: c ? c.w : null, b: c ? c.b : null, turn: g.chess.turn(), running: !!(g.running && g.clocks && g.status === 'active'), ts: Date.now() };
  }
  function startMsg(g, color, resumed) {
    const seat = g.seats[color], opp = g.seats[other(color)];
    const m = {
      t: 'game_start', gameId: g.id, color: color === 'w' ? 'white' : 'black',
      opponent: { id: opp.playerId, name: opp.name, rating: opp.rating, connected: opp.connected, avatar: opp.avatar || null },
      you: { name: seat.name, rating: seat.rating },
      tc: g.tc, variant: g.variant, chess960: g.chess960, category: g.category, tournament: g.tour || null,
      fen: g.chess.fen(), startFen: g.startFen, clocks: currentClocks(g), rated: g.rated,
      token: seat.token, firstMoveMs: cfg.firstMoveMs, resumed: !!resumed,
      ply: g.moves.length, turn: g.chess.turn(), ts: Date.now(),
    };
    if (resumed) {
      m.moves = g.moves.map(x => ({ uci: x.uci, san: x.san }));
      m.running = !!(g.running && g.clocks);
      m.drawOffer = g.drawOffer ? (g.drawOffer === color ? 'you' : 'opponent') : null;
    }
    return m;
  }
  function schedule(g) {
    clearTimeout(g.flagTimer); clearTimeout(g.firstTimer);
    if (g.status !== 'active') return;
    if (g.moves.length < 2) {
      // первый ход каждой стороны — не позже firstMoveMs, иначе партия отменяется без рейтинга
      g.firstTimer = setTimeout(safe(() => { if (g.status === 'active' && g.moves.length < 2) finish(g, '*', 'aborted'); }), cfg.firstMoveMs);
    } else if (g.clocks) {
      const t = g.chess.turn();
      const left = Math.max(0, g.clocks[t] - (Date.now() - g.turnStart));
      g.flagTimer = setTimeout(safe(() => onFlagTimer(g, t)), left + 5);
    }
  }
  function onFlagTimer(g, color) {
    if (g.status !== 'active' || g.chess.turn() !== color || !g.running) return;
    const left = g.clocks[color] - (Date.now() - g.turnStart);
    if (left > 20) { g.flagTimer = setTimeout(safe(() => onFlagTimer(g, color)), left + 5); return; }
    flagFall(g, color);
  }
  // у `color` упал флаг: если у соперника есть шанс на мат — он побеждает, иначе ничья
  function flagFall(g, color) {
    g.clocks[color] = 0;
    const winnerIdx = color === 'w' ? Chess.BLACK : Chess.WHITE;
    if (g.chess.canMate(winnerIdx)) finish(g, color === 'w' ? '0-1' : '1-0', 'timeout');
    else finish(g, '1/2-1/2', 'timeout_insufficient');
  }

  function seatOf(conn) {
    const g = games.get(playerGame.get(conn.playerId));
    if (!g) return null;
    for (const c of ['w', 'b']) if (g.seats[c].playerId === conn.playerId) return { g, color: c, seat: g.seats[c] };
    return null;
  }
  function reject(conn, g, reason) {
    send(conn, { t: 'move_rejected', gameId: g.id, reason, fen: g.chess.fen(), ply: g.moves.length });
  }

  function onMove(conn, m) {
    const s = seatOf(conn);
    if (!s) { err(conn, 'not_in_game', 'Нет активной партии'); return; }
    const g = s.g, color = s.color;
    const uci = typeof m.uci === 'string' ? m.uci.trim().toLowerCase() : '';
    const ply = Number.isInteger(m.ply) ? m.ply : null;
    // дубликат/устаревший ход: номер полухода уже занят
    if (ply !== null && ply >= 0 && ply < g.moves.length) {
      const rec = g.moves[ply];
      if (rec.color === color && (rec.uci === uci || rec.uciIn === uci)) send(conn, { t: 'ack', gameId: g.id, ply, dup: true });
      else reject(conn, g, 'stale_ply');
      return;
    }
    if (g.status !== 'active') { err(conn, 'game_over', 'Партия уже окончена'); return; }
    if (!/^[a-h][1-8][a-h][1-8][qrbn]?$/.test(uci)) { reject(conn, g, 'bad_format'); return; }
    if (ply !== null && ply !== g.moves.length) { reject(conn, g, 'bad_ply'); return; }
    if (g.chess.turn() !== color) { reject(conn, g, 'not_your_turn'); return; }
    const now = Date.now();
    if (g.running && g.clocks && now - g.turnStart >= g.clocks[color]) { flagFall(g, color); return; }
    const mi = g.chess.findMove({ from: uci.slice(0, 2), to: uci.slice(2, 4), promotion: uci[4] });
    if (!mi || (uci.length === 5 && !((mi >> 14) & 7))) { reject(conn, g, 'illegal'); return; }
    const mv = g.chess.move(mi);
    if (!mv) { reject(conn, g, 'illegal'); return; }
    // часы: списываем время хода и добавляем инкремент (до того как идут часы обеих сторон — ходы бесплатны)
    if (g.clocks && g.running) g.clocks[color] = g.clocks[color] - (now - g.turnStart) + g.tc.inc * 1000;
    const idx = g.moves.length;
    g.moves.push({ uci: mv.uci, uciIn: uci, san: mv.san, color, ts: now });
    g.lastMoveAt = now;
    if (g.moves.length >= 2) { g.running = true; g.turnStart = now; }
    // ход адресата снимает предложение ничьей (молчаливый отказ); ход самого предлагающего — нет
    if (g.drawOffer && g.drawOffer !== color) {
      const offerer = g.drawOffer; g.drawOffer = null;
      g.offerBlock[offerer] = g.moves.length;
      sendSeat(g.seats[offerer], { t: 'draw_declined', gameId: g.id, reason: 'move' });
      sendSeat(g.seats[color], { t: 'draw_declined', gameId: g.id, reason: 'move' });
    }
    const cp = clockPayload(g);
    for (const c of ['w', 'b']) {
      sendSeat(g.seats[c], {
        t: 'move', gameId: g.id, uci: mv.uci, san: mv.san, fen: g.chess.fen(), ply: idx, color, mine: c === color,
        clocks: g.clocks ? { w: cp.w, b: cp.b } : null, turn: cp.turn, running: cp.running, ts: cp.ts,
      });
    }
    const st = g.chess.status();
    if (st.over) { finish(g, st.result, st.reason); return; }
    schedule(g);
  }

  function activeSeat(conn) {
    const s = seatOf(conn);
    if (!s || s.g.status !== 'active') { err(conn, 'not_in_game', 'Нет активной партии'); return null; }
    return s;
  }
  function onResign(conn) {
    const s = activeSeat(conn); if (!s) return;
    if (s.g.moves.length < 2) finish(s.g, '*', 'aborted');       // до двух полуходов — просто отмена партии
    else finish(s.g, s.color === 'w' ? '0-1' : '1-0', 'resign');
  }
  function onOfferDraw(conn) {
    const s = activeSeat(conn); if (!s) return;
    const g = s.g;
    if (g.moves.length < 2) { err(conn, 'too_early', 'Ничью можно предложить после первых ходов'); return; }
    if (g.drawOffer === s.color) return;                               // уже предложено
    if (g.drawOffer) { g.drawOffer = null; finish(g, '1/2-1/2', 'agreement'); return; }   // встречное предложение = согласие
    if (g.offerBlock[s.color] >= g.moves.length - 1) { err(conn, 'offer_blocked', 'Сделайте ход, прежде чем предлагать ничью снова'); return; }
    g.drawOffer = s.color;
    sendSeat(g.seats[other(s.color)], { t: 'draw_offer', gameId: g.id, from: 'opponent' });
    send(conn, { t: 'draw_offer', gameId: g.id, from: 'you' });
  }
  function onAcceptDraw(conn) {
    const s = activeSeat(conn); if (!s) return;
    if (!s.g.drawOffer || s.g.drawOffer === s.color) { err(conn, 'no_offer', 'Нет предложения ничьей'); return; }
    s.g.drawOffer = null;
    finish(s.g, '1/2-1/2', 'agreement');
  }
  function onDeclineDraw(conn) {
    const s = activeSeat(conn); if (!s) return;
    const g = s.g;
    if (!g.drawOffer || g.drawOffer === s.color) { err(conn, 'no_offer', 'Нет предложения ничьей'); return; }
    const offerer = g.drawOffer; g.drawOffer = null;
    g.offerBlock[offerer] = g.moves.length;
    sendSeat(g.seats[offerer], { t: 'draw_declined', gameId: g.id, reason: 'declined' });
    send(conn, { t: 'draw_declined', gameId: g.id, reason: 'declined' });
  }

  // ---------------------------------------------------------- Завершение
  function gameOverMsg(g, color) {
    const seat = g.seats[color], opp = g.seats[other(color)];
    const res = g.result;
    const clocks = g.clocks ? { w: g.clocks.w, b: g.clocks.b } : null;
    return {
      t: 'game_over', gameId: g.id, result: res, reason: g.reason,
      winner: res === '1-0' ? 'white' : res === '0-1' ? 'black' : null,
      rated: g.rated, counted: g.counted, moves: g.moves.length, clocks,
      ratingChange: {
        you: g.delta[color], opponent: g.delta[other(color)],
        oldRating: seat.rating, newRating: clamp(seat.rating + g.delta[color], 100, 3500),
        opponentNewRating: clamp(opp.rating + g.delta[other(color)], 100, 3500),
      },
      pgn: g.pgn,
    };
  }
  function finish(g, result, reason) {
    if (g.status !== 'active') return;
    g.status = 'over'; g.result = result; g.reason = reason; g.endedAt = Date.now();
    clearTimeout(g.flagTimer); clearTimeout(g.firstTimer);
    clearTimeout(g.seats.w.discTimer); clearTimeout(g.seats.b.discTimer);
    g.drawOffer = null; g.running = false;
    // рейтинг меняется только в рейтинговой партии, которая не отменена и где сыграно хотя бы по ходу
    g.counted = g.rated && reason !== 'aborted' && g.moves.length >= 2 && result !== '*';
    if (g.counted) {
      const score = result === '1-0' ? 1 : result === '0-1' ? 0 : 0.5;
      const r = eloCalc(g.seats.w.rating, g.seats.w.games, g.seats.b.rating, g.seats.b.games, score);
      g.delta = { w: r.dA, b: r.dB };
    }
    const d = new Date(g.created);
    const pad = n => String(n).padStart(2, '0');
    try {
      g.pgn = g.chess.pgn({
        Event: g.rated ? 'Online rated game' : 'Online casual game', Site: 'Chess Platform Online',
        Date: d.getUTCFullYear() + '.' + pad(d.getUTCMonth() + 1) + '.' + pad(d.getUTCDate()),
        Round: '-', White: g.seats.w.name, Black: g.seats.b.name, Result: result,
        WhiteElo: String(g.seats.w.rating), BlackElo: String(g.seats.b.rating),
        TimeControl: g.tc ? g.tc.base + (g.tc.inc ? '+' + g.tc.inc : '') : '-',
        Termination: REASON_TEXT[reason] || reason,
      });
    } catch (e) { g.pgn = ''; }
    sendSeat(g.seats.w, gameOverMsg(g, 'w'));
    sendSeat(g.seats.b, gameOverMsg(g, 'b'));
    log('Партия', g.id, 'окончена', result, reason);
    persist(g); regGameOver(g); tourGameOver(g);
  }
  function persist(g) {
    if (!dataReady) return;
    const rec = {
      id: g.id, ended: new Date(g.endedAt).toISOString(), result: g.result, reason: g.reason, rated: g.rated, counted: g.counted,
      variant: g.variant, tc: g.tc, category: g.category, plies: g.moves.length, startFen: g.startFen,
      white: { id: g.seats.w.playerId, name: g.seats.w.name, rating: g.seats.w.rating, delta: g.delta.w },
      black: { id: g.seats.b.playerId, name: g.seats.b.name, rating: g.seats.b.rating, delta: g.delta.b },
      pgn: g.pgn,
    };
    fs.appendFile(path.join(cfg.dataDir, 'games.jsonl'), JSON.stringify(rec) + '\n', e => { if (e) log('Ошибка записи игры:', e.message); });
  }

  // ---------------------------------------------------------- Реванш / выход / синхронизация
  function overSeat(conn) {
    const s = seatOf(conn);
    if (!s || s.g.status !== 'over') { err(conn, 'not_over', 'Реванш доступен после окончания партии'); return null; }
    return s;
  }
  function onOfferRematch(conn) {
    const s = overSeat(conn); if (!s) return;
    const g = s.g;
    if (g.rematchDone || g.rematch === s.color) return;
    const opp = g.seats[other(s.color)];
    if (!opp.conn || !opp.conn.isOpen() || playerGame.get(opp.playerId) !== g.id) { err(conn, 'opponent_gone', 'Соперник уже ушёл'); return; }
    if (g.rematch && g.rematch !== s.color) { onAcceptRematch(conn); return; }     // встречное предложение = согласие
    g.rematch = s.color;
    sendSeat(opp, { t: 'rematch_offer', gameId: g.id, from: 'opponent' });
    send(conn, { t: 'rematch_offer', gameId: g.id, from: 'you' });
  }
  function onAcceptRematch(conn) {
    const s = overSeat(conn); if (!s) return;
    const g = s.g;
    if (!g.rematch || g.rematch === s.color || g.rematchDone) { err(conn, 'no_offer', 'Нет предложения реванша'); return; }
    const a = g.seats.w, b = g.seats.b;
    if (!a.conn || !b.conn || !a.conn.isOpen() || !b.conn.isOpen() || playerGame.get(a.playerId) !== g.id || playerGame.get(b.playerId) !== g.id) {
      err(conn, 'opponent_gone', 'Соперник уже ушёл'); return;
    }
    g.rematchDone = true; g.rematch = null;
    // цвета меняются: бывший чёрный играет белыми; рейтинги — уже с учётом прошлой партии
    const upd = (seat, color) => ({ conn: seat.conn, playerId: seat.playerId, name: seat.name, rating: clamp(seat.rating + g.delta[color], 100, 3500), games: seat.games + (g.counted ? 1 : 0) });
    startGame(upd(b, 'b'), upd(a, 'w'), { tc: g.tc, variant: g.variant, rated: g.rated, fen: g.chess960 ? g.startFen : null });
  }
  function onDeclineRematch(conn) {
    const s = seatOf(conn);
    if (!s || s.g.status !== 'over') return;
    const g = s.g;
    if (g.rematch && g.rematch !== s.color) {
      const from = g.rematch; g.rematch = null;
      sendSeat(g.seats[from], { t: 'rematch_declined', gameId: g.id });
    }
  }
  function onLeaveGame(conn) { onLeaveGameFor(conn.playerId); }
  function onLeaveGameFor(pid) {
    const g = games.get(playerGame.get(pid));
    if (!g || g.status === 'active') return;          // из активной партии не выходят: сдайтесь или отключитесь
    playerGame.delete(pid);
    const color = g.seats.w.playerId === pid ? 'w' : 'b';
    sendSeat(g.seats[other(color)], { t: 'opponent_state', gameId: g.id, state: 'left' });
    if (g.rematch === color) g.rematch = null;
    if (g.rematch === other(color)) { const from = g.rematch; g.rematch = null; sendSeat(g.seats[from], { t: 'rematch_declined', gameId: g.id }); }
    if (playerGame.get(g.seats.w.playerId) !== g.id && playerGame.get(g.seats.b.playerId) !== g.id) games.delete(g.id);
  }
  function onSync(conn) {
    const s = seatOf(conn);
    if (!s) { err(conn, 'not_in_game', 'Нет партии'); return; }
    if (s.g.status === 'active') { send(conn, startMsg(s.g, s.color, true)); send(conn, Object.assign({ t: 'clock', gameId: s.g.id }, clockPayload(s.g))); }
    else send(conn, gameOverMsg(s.g, s.color));
  }

  // ---------------------------------------------------------- Чат и реакции
  function onChat(conn, m) {
    const s = seatOf(conn);
    if (!s) { err(conn, 'not_in_game', 'Нет партии'); return; }
    const text = Array.from(String(m.text == null ? '' : m.text).replace(/[\u0000-\u001f\u007f]/g, ' ').trim()).slice(0, 200).join('');
    if (!text) { err(conn, 'bad_message', 'Пустое сообщение'); return; }
    const now = Date.now();
    conn.chatTimes.push(now);
    while (conn.chatTimes.length && now - conn.chatTimes[0] > 10000) conn.chatTimes.shift();
    if (conn.chatTimes.length > 5) { err(conn, 'rate_limited', 'Слишком много сообщений'); return; }
    send(conn, { t: 'chat', gameId: s.g.id, from: 'you', text });
    sendSeat(s.g.seats[other(s.color)], { t: 'chat', gameId: s.g.id, from: 'opponent', text });
  }
  function onReact(conn, m) {
    const s = seatOf(conn);
    if (!s) { err(conn, 'not_in_game', 'Нет партии'); return; }
    const emoji = stripVS(m.emoji);
    if (EMOJI.indexOf(emoji) < 0) { err(conn, 'bad_message', 'Эмодзи не из списка'); return; }
    const now = Date.now();
    if (now - conn.lastReact < 700) { err(conn, 'rate_limited', 'Слишком часто'); return; }
    conn.lastReact = now;
    send(conn, { t: 'reaction', gameId: s.g.id, from: 'you', emoji });
    sendSeat(s.g.seats[other(s.color)], { t: 'reaction', gameId: s.g.id, from: 'opponent', emoji });
  }

  // ---------------------------------------------------------- Тики
  let tickN = 0;
  ensureTours();
  const tourTimer = setInterval(safe(tourTick), 2000); if (tourTimer.unref) tourTimer.unref();
  const tickTimer = setInterval(safe(() => {
    tickN++;
    const now = Date.now();
    for (const e of queue) send(e.conn, { t: 'queue', status: 'searching', seconds: Math.floor((now - e.since) / 1000), size: queue.length, online: conns.size });
    tryMatch();
    for (const g of Array.from(games.values())) {
      if (g.status === 'active') {
        if (tickN % 5 === 0 && g.clocks) {                    // периодическая синхронизация часов
          const cp = Object.assign({ t: 'clock', gameId: g.id }, clockPayload(g));
          sendSeat(g.seats.w, cp); sendSeat(g.seats.b, cp);
        }
        if (!g.clocks && g.moves.length >= 2 && now - g.lastMoveAt > cfg.idleMs) {   // партия без часов зависла
          finish(g, g.chess.turn() === 'w' ? '0-1' : '1-0', 'abandoned');
        }
      } else if (now - g.endedAt > cfg.finishedTtlMs) {
        for (const c of ['w', 'b']) if (playerGame.get(g.seats[c].playerId) === g.id) playerGame.delete(g.seats[c].playerId);
        games.delete(g.id);
      }
    }
  }), 1000);
  const pingTimer = setInterval(safe(() => {
    for (const c of conns) {
      if (!c.alive) { c.terminate(); continue; }
      c.alive = false; c.ping();
    }
  }), cfg.pingMs);
  if (tickTimer.unref) tickTimer.unref();
  if (pingTimer.unref) pingTimer.unref();

  // ---------------------------------------------------------- Управление
  function listen() {
    return new Promise((resolve, reject) => {
      httpServer.once('error', reject);
      httpServer.listen(cfg.port, cfg.host, () => {
        const port = httpServer.address().port;
        log('Сервер запущен: http://localhost:' + port + '  (WebSocket: ws://localhost:' + port + '/ws)');
        resolve({ port, close, server: api });
      });
    });
  }
  function close() {
    clearInterval(tickTimer); clearInterval(pingTimer); clearInterval(tourTimer);
    for (const r of rooms.values()) clearTimeout(r.timer);
    for (const g of games.values()) { clearTimeout(g.flagTimer); clearTimeout(g.firstTimer); clearTimeout(g.seats.w.discTimer); clearTimeout(g.seats.b.discTimer); }
    for (const c of conns) c.terminate();
    if (httpServer.closeAllConnections) httpServer.closeAllConnections();
    return new Promise(res => httpServer.close(() => res()));
  }
  const api = { listen, close, config: cfg, _state: { conns, queue, rooms, games, playerGame, tours, reg } };
  return api;
}

function start(opts) { return createServer(opts).listen(); }

if (require.main === module) {
  start().then(h => {
    const stop = () => { h.close().then(() => process.exit(0)); setTimeout(() => process.exit(0), 1500).unref(); };
    process.on('SIGINT', stop); process.on('SIGTERM', stop);
  }).catch(e => { console.error('Не удалось запустить сервер:', e.message); process.exit(1); });
  process.on('uncaughtException', e => console.error('[server] необработанная ошибка:', e && e.stack || e));
}
module.exports = { start, createServer, eloCalc, categoryFor, normTC, WSConn };
