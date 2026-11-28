/* ============================================================================
 * core.js — шахматное ядро: правила, генерация ходов, FEN / SAN / PGN, ничьи.
 * Без зависимостей. Работает в браузере, Web Worker и Node.js.
 * Поддерживает обычные шахматы и Chess960 (Фишера).
 * Доска: 0x88, фигуры: тип 1..6 (P N B R Q K), чёрные = тип + 8.
 * Ход (int): from | to<<7 | promo<<14 | flags<<17
 *   flags: 1 = взятие, 2 = на проходе, 4 = рокировка, 8 = двойной ход пешки
 *   для рокировки to = конечная клетка короля (g/c), ладья определяется правами.
 * ========================================================================== */
const Chess = (function () {
  'use strict';

  const WHITE = 0, BLACK = 1;
  const P = 1, N = 2, B = 3, R = 4, Q = 5, K = 6;
  const FILES = 'abcdefgh';
  const TYPE_CHAR = ' pnbrqk';
  const START_FEN = 'rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1';
  const F_CAP = 1, F_EP = 2, F_CASTLE = 4, F_DOUBLE = 8;

  const KN = [33, 31, 18, 14, -14, -18, -31, -33];
  const KG = [1, -1, 16, -16, 17, 15, -15, -17];
  const DB = [17, 15, -15, -17];
  const DR = [1, -1, 16, -16];

  // ---------- Zobrist ----------
  let seed = 0x9E3779B9;
  function rnd() {
    seed = (seed + 0x6D2B79F5) | 0;
    let t = seed;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return (t ^ (t >>> 14)) | 0;
  }
  const ZPL = new Int32Array(16 * 128), ZPH = new Int32Array(16 * 128);
  for (let i = 0; i < ZPL.length; i++) { ZPL[i] = rnd(); ZPH[i] = rnd(); }
  const ZSL = rnd(), ZSH = rnd();
  const ZCL = new Int32Array(16), ZCH = new Int32Array(16);
  for (let i = 0; i < 16; i++) { ZCL[i] = rnd(); ZCH[i] = rnd(); }
  const ZEL = new Int32Array(8), ZEH = new Int32Array(8);
  for (let i = 0; i < 8; i++) { ZEL[i] = rnd(); ZEH[i] = rnd(); }

  function sqName(s) { return FILES[s & 7] + ((s >> 4) + 1); }
  function sqIdx(n) {
    if (!n || n.length < 2) return -1;
    const f = n.charCodeAt(0) - 97, r = n.charCodeAt(1) - 49;
    if (f < 0 || f > 7 || r < 0 || r > 7) return -1;
    return r * 16 + f;
  }
  function colorOf(p) { return (p & 8) ? BLACK : WHITE; }
  function pieceFromChar(ch) {
    const lower = ch.toLowerCase();
    const t = TYPE_CHAR.indexOf(lower);
    if (t < 1) return 0;
    return t | (ch === lower ? 8 : 0);
  }
  function pieceToChar(p) {
    const c = TYPE_CHAR[p & 7];
    return (p & 8) ? c : c.toUpperCase();
  }

  class Chess {
    constructor(fen, opts) {
      this.chess960 = !!(opts && opts.chess960);
      this.b = new Int8Array(128);
      this.kingSq = [4, 116];
      this.rook = [-1, -1, -1, -1];     // клетки ладей для прав [WK, WQ, BK, BQ]
      this.crMask = new Int8Array(128);
      this.uM = []; this.uCap = []; this.uCr = []; this.uEp = []; this.uHalf = [];
      this.uHL = []; this.uHH = []; this.uRook = [];
      this.hist = [];
      this._buf = new Int32Array(256);
      this.load(fen || START_FEN);
    }

    // ------------------------------------------------------------------ FEN
    load(fen) {
      const parts = String(fen).trim().split(/\s+/);
      if (parts.length < 2) throw new Error('Неверный FEN');
      const b = this.b;
      b.fill(0);
      const rows = parts[0].split('/');
      if (rows.length !== 8) throw new Error('Неверный FEN: ряды');
      const kings = [-1, -1];
      for (let r = 0; r < 8; r++) {
        let f = 0;
        const row = rows[7 - r];
        for (const ch of row) {
          if (ch >= '1' && ch <= '8') { f += +ch; continue; }
          const p = pieceFromChar(ch);
          if (!p || f > 7) throw new Error('Неверный FEN: фигура');
          const s = r * 16 + f;
          b[s] = p;
          if ((p & 7) === K) kings[colorOf(p)] = s;
          f++;
        }
        if (f !== 8) throw new Error('Неверный FEN: ширина ряда');
      }
      if (kings[0] < 0 || kings[1] < 0) throw new Error('Неверный FEN: нет короля');
      this.kingSq = kings;
      this.side = parts[1] === 'b' ? BLACK : WHITE;
      this.cr = 0;
      this.rook = [-1, -1, -1, -1];
      const cs = parts[2] || '-';
      if (cs !== '-') {
        for (const ch of cs) {
          const white = ch >= 'A' && ch <= 'Z';
          const color = white ? WHITE : BLACK;
          const base = color * 0x70;
          const ks = kings[color];
          if ((ks >> 4) !== (color ? 7 : 0)) continue;
          const lc = ch.toLowerCase();
          let rsq = -1, kside = false;
          if (lc === 'k') {
            for (let f = 7; f > (ks & 7); f--) if (b[base + f] === (R | (color << 3))) { rsq = base + f; break; }
            kside = true;
          } else if (lc === 'q') {
            for (let f = 0; f < (ks & 7); f++) if (b[base + f] === (R | (color << 3))) { rsq = base + f; break; }
          } else if (lc >= 'a' && lc <= 'h') {
            const f = lc.charCodeAt(0) - 97;
            if (b[base + f] === (R | (color << 3))) { rsq = base + f; kside = f > (ks & 7); }
          }
          if (rsq < 0) continue;
          const idx = color * 2 + (kside ? 0 : 1);
          this.rook[idx] = rsq;
          this.cr |= 1 << idx;
        }
      }
      // маски прав
      this.crMask.fill(15);
      for (let c = 0; c < 2; c++) {
        this.crMask[kings[c]] &= ~(3 << (c * 2));
        for (let k = 0; k < 2; k++) {
          const rs = this.rook[c * 2 + k];
          if (rs >= 0) this.crMask[rs] &= ~(1 << (c * 2 + k));
        }
      }
      this.half = parseInt(parts[4], 10) || 0;
      this.full = parseInt(parts[5], 10) || 1;
      this.ep = -1;
      if (parts[3] && parts[3] !== '-') {
        const e = sqIdx(parts[3]);
        if (e >= 0) this.ep = e;
      }
      this._normEp();
      this.sp = 0;
      this.uM.length = 0; this.hist = [];
      this._computeHash();
      this.startFen = this.fen();
    }

    _normEp() {
      // En passant хранится, только если есть пешка, способная бить
      if (this.ep < 0) return;
      const e = this.ep, us = this.side, b = this.b;
      const pawn = P | (us << 3);
      const dir = us === WHITE ? -16 : 16; // откуда пешка бьёт: e+dir±1
      let ok = false;
      for (const d of [-1, 1]) {
        const s = e + dir + d;
        if (!(s & 0x88) && b[s] === pawn) ok = true;
      }
      if (!ok) this.ep = -1;
    }

    _computeHash() {
      let hl = 0, hh = 0;
      const b = this.b;
      for (let s = 0; s < 128; s++) {
        if (s & 0x88) { s += 7; continue; }
        const p = b[s];
        if (p) { hl ^= ZPL[(p << 7) | s]; hh ^= ZPH[(p << 7) | s]; }
      }
      if (this.side) { hl ^= ZSL; hh ^= ZSH; }
      hl ^= ZCL[this.cr]; hh ^= ZCH[this.cr];
      if (this.ep >= 0) { hl ^= ZEL[this.ep & 7]; hh ^= ZEH[this.ep & 7]; }
      this.hl = hl; this.hh = hh;
    }

    fen() {
      const b = this.b;
      let out = '';
      for (let r = 7; r >= 0; r--) {
        let empty = 0;
        for (let f = 0; f < 8; f++) {
          const p = b[r * 16 + f];
          if (!p) { empty++; continue; }
          if (empty) { out += empty; empty = 0; }
          out += pieceToChar(p);
        }
        if (empty) out += empty;
        if (r) out += '/';
      }
      let cs = '';
      const letters = ['K', 'Q', 'k', 'q'];
      for (let i = 0; i < 4; i++) {
        if (!(this.cr & (1 << i))) continue;
        const color = i >> 1, kside = (i & 1) === 0;
        const rs = this.rook[i];
        const base = color * 0x70;
        let outer = true;
        if (kside) { for (let f = (rs & 7) + 1; f < 8; f++) if (this.b[base + f] === (R | (color << 3))) outer = false; }
        else { for (let f = 0; f < (rs & 7); f++) if (this.b[base + f] === (R | (color << 3))) outer = false; }
        if (outer) cs += letters[i];
        else { const ch = FILES[rs & 7]; cs += color ? ch : ch.toUpperCase(); }
      }
      return out + ' ' + (this.side ? 'b' : 'w') + ' ' + (cs || '-') + ' ' +
        (this.ep >= 0 ? sqName(this.ep) : '-') + ' ' + this.half + ' ' + this.full;
    }

    reset() { this.load(START_FEN); }
    clone() {
      return new Chess(this.fen(), { chess960: this.chess960 });
    }

    // ------------------------------------------------------------- Атаки
    attacked(sq, by) {
      const b = this.b, cb = by << 3;
      let s;
      // пешки
      if (by === WHITE) {
        s = sq - 15; if (!(s & 0x88) && b[s] === P) return true;
        s = sq - 17; if (!(s & 0x88) && b[s] === P) return true;
      } else {
        s = sq + 15; if (!(s & 0x88) && b[s] === (P | 8)) return true;
        s = sq + 17; if (!(s & 0x88) && b[s] === (P | 8)) return true;
      }
      const kn = N | cb, kg = K | cb;
      for (let i = 0; i < 8; i++) {
        s = sq + KN[i]; if (!(s & 0x88) && b[s] === kn) return true;
        s = sq + KG[i]; if (!(s & 0x88) && b[s] === kg) return true;
      }
      const bi = B | cb, ro = R | cb, qu = Q | cb;
      for (let i = 0; i < 4; i++) {
        const d = DB[i];
        s = sq + d;
        while (!(s & 0x88)) {
          const p = b[s];
          if (p) { if (p === bi || p === qu) return true; break; }
          s += d;
        }
        const e = DR[i];
        s = sq + e;
        while (!(s & 0x88)) {
          const p = b[s];
          if (p) { if (p === ro || p === qu) return true; break; }
          s += e;
        }
      }
      return false;
    }

    /** Все клетки (индексы) фигур цвета `by`, атакующих sq */
    attackers(sq, by) {
      const b = this.b, cb = by << 3, res = [];
      let s;
      if (by === WHITE) {
        s = sq - 15; if (!(s & 0x88) && b[s] === P) res.push(s);
        s = sq - 17; if (!(s & 0x88) && b[s] === P) res.push(s);
      } else {
        s = sq + 15; if (!(s & 0x88) && b[s] === (P | 8)) res.push(s);
        s = sq + 17; if (!(s & 0x88) && b[s] === (P | 8)) res.push(s);
      }
      for (let i = 0; i < 8; i++) {
        s = sq + KN[i]; if (!(s & 0x88) && b[s] === (N | cb)) res.push(s);
        s = sq + KG[i]; if (!(s & 0x88) && b[s] === (K | cb)) res.push(s);
      }
      for (let i = 0; i < 4; i++) {
        let d = DB[i]; s = sq + d;
        while (!(s & 0x88)) { const p = b[s]; if (p) { if (p === (B | cb) || p === (Q | cb)) res.push(s); break; } s += d; }
        d = DR[i]; s = sq + d;
        while (!(s & 0x88)) { const p = b[s]; if (p) { if (p === (R | cb) || p === (Q | cb)) res.push(s); break; } s += d; }
      }
      return res;
    }

    inCheckRaw() { return this.attacked(this.kingSq[this.side], this.side ^ 1); }

    // ---------------------------------------------------------- Генерация
    _canCastle(us, ri) {
      const b = this.b;
      const kf = this.kingSq[us], rf = this.rook[ri];
      if (rf < 0) return false;
      const rank = us * 0x70;
      const kt = rank | ((ri & 1) ? 2 : 6), rt = rank | ((ri & 1) ? 3 : 5);
      const lo = Math.min(kf, kt, rf, rt), hi = Math.max(kf, kt, rf, rt);
      for (let s = lo; s <= hi; s++) if (s !== kf && s !== rf && b[s]) return false;
      const step = kt > kf ? 1 : -1;
      const them = us ^ 1;
      for (let s = kf; ; s += step) {
        if (this.attacked(s, them)) return false;
        if (s === kt) break;
      }
      return true;
    }

    /** Псевдолегальные ходы в массив out, возвращает количество */
    gen(out, caps) {
      const b = this.b, us = this.side, cb = us << 3;
      let n = 0;
      const dir = us === 0 ? 16 : -16, startR = us === 0 ? 1 : 6, promR = us === 0 ? 6 : 1;
      for (let s = 0; s < 128; s++) {
        if (s & 0x88) { s += 7; continue; }
        const p = b[s];
        if (!p || (p & 8) !== cb) continue;
        const t = p & 7;
        if (t === P) {
          const r = s >> 4;
          const one = s + dir;
          if ((!caps || r === promR) && !b[one]) {
            if (r === promR) {
              out[n++] = s | (one << 7) | (Q << 14);
              out[n++] = s | (one << 7) | (R << 14);
              out[n++] = s | (one << 7) | (B << 14);
              out[n++] = s | (one << 7) | (N << 14);
            } else {
              out[n++] = s | (one << 7);
              if (r === startR && !b[one + dir]) out[n++] = s | ((one + dir) << 7) | (F_DOUBLE << 17);
            }
          }
          for (let k = -1; k <= 1; k += 2) {
            const to = s + dir + k;
            if (to & 0x88) continue;
            const tp = b[to];
            if (tp && (tp & 8) !== cb) {
              if (r === promR) {
                const base = s | (to << 7) | (F_CAP << 17);
                out[n++] = base | (Q << 14); out[n++] = base | (R << 14);
                out[n++] = base | (B << 14); out[n++] = base | (N << 14);
              } else out[n++] = s | (to << 7) | (F_CAP << 17);
            } else if (to === this.ep) {
              out[n++] = s | (to << 7) | ((F_CAP | F_EP) << 17);
            }
          }
        } else if (t === N || t === K) {
          const offs = t === N ? KN : KG;
          for (let i = 0; i < 8; i++) {
            const to = s + offs[i];
            if (to & 0x88) continue;
            const tp = b[to];
            if (!tp) { if (!caps) out[n++] = s | (to << 7); }
            else if ((tp & 8) !== cb) out[n++] = s | (to << 7) | (F_CAP << 17);
          }
        } else {
          const start = t === R ? 4 : 0, end = t === B ? 4 : 8;
          for (let i = start; i < end; i++) {
            const d = i < 4 ? DB[i] : DR[i - 4];
            let to = s + d;
            while (!(to & 0x88)) {
              const tp = b[to];
              if (!tp) { if (!caps) out[n++] = s | (to << 7); }
              else { if ((tp & 8) !== cb) out[n++] = s | (to << 7) | (F_CAP << 17); break; }
              to += d;
            }
          }
        }
      }
      if (!caps && (this.cr & (3 << (us * 2)))) {
        const ks = this.kingSq[us];
        for (let k = 0; k < 2; k++) {
          const ri = us * 2 + k;
          if (this.cr & (1 << ri) && this._canCastle(us, ri)) {
            const kt = us * 0x70 | (k === 0 ? 6 : 2);
            out[n++] = ks | (kt << 7) | (F_CASTLE << 17);
          }
        }
      }
      return n;
    }

    // ------------------------------------------------------------- Ход/откат
    make(m) {
      const from = m & 127, to = (m >> 7) & 127, promo = (m >> 14) & 7, fl = (m >> 17) & 15;
      const b = this.b, us = this.side;
      const sp = this.sp++;
      this.uM[sp] = m; this.uCap[sp] = 0; this.uCr[sp] = this.cr; this.uEp[sp] = this.ep;
      this.uHalf[sp] = this.half; this.uHL[sp] = this.hl; this.uHH[sp] = this.hh; this.uRook[sp] = -1;
      let hl = this.hl, hh = this.hh;
      if (this.ep >= 0) { hl ^= ZEL[this.ep & 7]; hh ^= ZEH[this.ep & 7]; }
      hl ^= ZCL[this.cr]; hh ^= ZCH[this.cr];
      this.ep = -1;

      if (fl & F_CASTLE) {
        const k = (to & 7) === 6 ? 0 : 1;
        const rf = this.rook[us * 2 + k];
        const rt = (us * 0x70) | (k === 0 ? 5 : 3);
        const kp = K | (us << 3), rp = R | (us << 3);
        this.uRook[sp] = rf;
        hl ^= ZPL[(kp << 7) | from] ^ ZPL[(rp << 7) | rf] ^ ZPL[(kp << 7) | to] ^ ZPL[(rp << 7) | rt];
        hh ^= ZPH[(kp << 7) | from] ^ ZPH[(rp << 7) | rf] ^ ZPH[(kp << 7) | to] ^ ZPH[(rp << 7) | rt];
        b[from] = 0; b[rf] = 0; b[to] = kp; b[rt] = rp;
        this.kingSq[us] = to;
        this.half++;
        this.cr &= ~(3 << (us * 2));
      } else {
        const piece = b[from];
        let cap = 0;
        if (fl & F_EP) {
          const cs = to + (us === 0 ? -16 : 16);
          cap = b[cs]; b[cs] = 0;
          hl ^= ZPL[(cap << 7) | cs]; hh ^= ZPH[(cap << 7) | cs];
        } else if (b[to]) {
          cap = b[to];
          hl ^= ZPL[(cap << 7) | to]; hh ^= ZPH[(cap << 7) | to];
        }
        this.uCap[sp] = cap;
        hl ^= ZPL[(piece << 7) | from]; hh ^= ZPH[(piece << 7) | from];
        const np = promo ? (promo | (us << 3)) : piece;
        hl ^= ZPL[(np << 7) | to]; hh ^= ZPH[(np << 7) | to];
        b[from] = 0; b[to] = np;
        if ((piece & 7) === K) this.kingSq[us] = to;
        if ((piece & 7) === P || cap) this.half = 0; else this.half++;
        this.cr &= this.crMask[from] & this.crMask[to];
        if (fl & F_DOUBLE) {
          // ep только если соседняя вражеская пешка может бить
          const ep = (from + to) >> 1;
          const ep_pawn = P | ((us ^ 1) << 3);
          const a = to - 1, c = to + 1;
          if ((!(a & 0x88) && b[a] === ep_pawn) || (!(c & 0x88) && b[c] === ep_pawn)) {
            this.ep = ep; hl ^= ZEL[ep & 7]; hh ^= ZEH[ep & 7];
          }
        }
      }
      hl ^= ZCL[this.cr]; hh ^= ZCH[this.cr];
      hl ^= ZSL; hh ^= ZSH;
      this.hl = hl; this.hh = hh;
      if (us === BLACK) this.full++;
      this.side = us ^ 1;
    }

    unmake() {
      const sp = --this.sp;
      const m = this.uM[sp];
      const from = m & 127, to = (m >> 7) & 127, promo = (m >> 14) & 7, fl = (m >> 17) & 15;
      const b = this.b;
      const us = this.side ^ 1;
      this.side = us;
      if (us === BLACK) this.full--;
      if (fl & F_CASTLE) {
        const rf = this.uRook[sp];
        const k = (to & 7) === 6 ? 0 : 1;
        const rt = (us * 0x70) | (k === 0 ? 5 : 3);
        b[to] = 0; b[rt] = 0;
        b[from] = K | (us << 3); b[rf] = R | (us << 3);
        this.kingSq[us] = from;
      } else {
        const piece = promo ? (P | (us << 3)) : b[to];
        b[from] = piece;
        const cap = this.uCap[sp];
        if (fl & F_EP) { b[to] = 0; b[to + (us === 0 ? -16 : 16)] = cap; }
        else b[to] = cap;
        if ((piece & 7) === K) this.kingSq[us] = from;
      }
      this.cr = this.uCr[sp]; this.ep = this.uEp[sp]; this.half = this.uHalf[sp];
      this.hl = this.uHL[sp]; this.hh = this.uHH[sp];
    }

    makeNull() {
      const sp = this.sp++;
      this.uM[sp] = 0; this.uCap[sp] = 0; this.uCr[sp] = this.cr; this.uEp[sp] = this.ep;
      this.uHalf[sp] = this.half; this.uHL[sp] = this.hl; this.uHH[sp] = this.hh; this.uRook[sp] = -1;
      if (this.ep >= 0) { this.hl ^= ZEL[this.ep & 7]; this.hh ^= ZEH[this.ep & 7]; this.ep = -1; }
      this.hl ^= ZSL; this.hh ^= ZSH;
      this.half++;
      this.side ^= 1;
    }
    unmakeNull() {
      const sp = --this.sp;
      this.side ^= 1;
      this.cr = this.uCr[sp]; this.ep = this.uEp[sp]; this.half = this.uHalf[sp];
      this.hl = this.uHL[sp]; this.hh = this.uHH[sp];
    }

    /** Список легальных ходов (int) */
    legalMoves() {
      const buf = new Int32Array(256);
      const n = this.gen(buf, false);
      const res = [];
      const us = this.side;
      for (let i = 0; i < n; i++) {
        const m = buf[i];
        this.make(m);
        if (!this.attacked(this.kingSq[us], us ^ 1)) res.push(m);
        this.unmake();
      }
      return res;
    }

    perft(depth) {
      if (depth === 0) return 1;
      const buf = (this._pbuf || (this._pbuf = []))[depth] || (this._pbuf[depth] = new Int32Array(256));
      const n = this.gen(buf, false);
      const us = this.side;
      let total = 0;
      for (let i = 0; i < n; i++) {
        const m = buf[i];
        this.make(m);
        if (!this.attacked(this.kingSq[us], us ^ 1)) total += depth === 1 ? 1 : this.perft(depth - 1);
        this.unmake();
      }
      return total;
    }

    // ----------------------------------------------- Описание хода (объект)
    _describe(m, legal) {
      const from = m & 127, to = (m >> 7) & 127, promo = (m >> 14) & 7, fl = (m >> 17) & 15;
      const b = this.b, us = this.side;
      const piece = b[from];
      const t = piece & 7;
      const o = {
        color: us === 0 ? 'w' : 'b',
        from: sqName(from), to: sqName(to),
        piece: TYPE_CHAR[t],
        flags: '', m: m,
      };
      if (fl & F_CASTLE) {
        const k = (to & 7) === 6;
        const rf = this.rook[us * 2 + (k ? 0 : 1)];
        o.castle = k ? 'k' : 'q';
        o.rookFrom = sqName(rf);
        o.rookTo = sqName((us * 0x70) | (k ? 5 : 3));
        o.flags = k ? 'k' : 'q';
        o.uci = this.chess960 ? o.from + o.rookFrom : o.from + o.to;
      } else {
        if (fl & F_EP) { o.captured = 'p'; o.flags = 'e'; o.epSquare = sqName(to + (us === 0 ? -16 : 16)); }
        else if (b[to]) { o.captured = TYPE_CHAR[b[to] & 7]; o.flags = 'c'; }
        if (fl & F_DOUBLE) o.flags = 'b';
        if (promo) { o.promotion = TYPE_CHAR[promo]; o.flags += 'p'; }
        if (!o.flags) o.flags = 'n';
        o.uci = o.from + o.to + (promo ? TYPE_CHAR[promo] : '');
      }
      o.san = this._san(m, legal, o);
      return o;
    }

    _san(m, legal, o) {
      const from = m & 127, to = (m >> 7) & 127, promo = (m >> 14) & 7, fl = (m >> 17) & 15;
      const t = this.b[from] & 7;
      let s;
      if (fl & F_CASTLE) s = o.castle === 'k' ? 'O-O' : 'O-O-O';
      else if (t === P) {
        s = '';
        if (fl & F_CAP) s += FILES[from & 7] + 'x';
        s += sqName(to);
        if (promo) s += '=' + TYPE_CHAR[promo].toUpperCase();
      } else {
        s = TYPE_CHAR[t].toUpperCase();
        let sameFile = false, sameRank = false, amb = false;
        for (const mm of legal) {
          if (mm === m) continue;
          const f2 = mm & 127;
          if (((mm >> 7) & 127) !== to || f2 === from) continue;
          if (((mm >> 17) & F_CASTLE)) continue;
          if ((this.b[f2] & 7) !== t) continue;
          amb = true;
          if ((f2 & 7) === (from & 7)) sameFile = true;
          if ((f2 >> 4) === (from >> 4)) sameRank = true;
        }
        if (amb) {
          if (!sameFile) s += FILES[from & 7];
          else if (!sameRank) s += (from >> 4) + 1;
          else s += FILES[from & 7] + ((from >> 4) + 1);
        }
        if (fl & F_CAP) s += 'x';
        s += sqName(to);
      }
      // шах / мат
      const us = this.side;
      this.make(m);
      if (this.attacked(this.kingSq[us ^ 1], us)) {
        s += this._hasLegal() ? '+' : '#';
      }
      this.unmake();
      return s;
    }

    _hasLegal() {
      const buf = this._buf;
      const n = this.gen(buf, false);
      const us = this.side;
      for (let i = 0; i < n; i++) {
        this.make(buf[i]);
        const ok = !this.attacked(this.kingSq[us], us ^ 1);
        this.unmake();
        if (ok) return true;
      }
      return false;
    }

    // -------------------------------------------------------- Высокий уровень
    turn() { return this.side === WHITE ? 'w' : 'b'; }
    moveNumber() { return this.full; }
    halfmoves() { return this.half; }
    inCheck() { return this.inCheckRaw(); }

    get(sq) {
      const i = sqIdx(sq);
      if (i < 0) return null;
      const p = this.b[i];
      if (!p) return null;
      return { type: TYPE_CHAR[p & 7], color: (p & 8) ? 'b' : 'w' };
    }

    board() {
      const res = [];
      for (let r = 7; r >= 0; r--) {
        const row = [];
        for (let f = 0; f < 8; f++) {
          const p = this.b[r * 16 + f];
          row.push(p ? { type: TYPE_CHAR[p & 7], color: (p & 8) ? 'b' : 'w', square: FILES[f] + (r + 1) } : null);
        }
        res.push(row);
      }
      return res;
    }

    /** Список ходов. opts: {square, verbose} */
    moves(opts) {
      opts = opts || {};
      const legal = this.legalMoves();
      let list = legal;
      if (opts.square) {
        const sq = sqIdx(opts.square);
        list = legal.filter(m => (m & 127) === sq);
      }
      const objs = list.map(m => this._describe(m, legal));
      return opts.verbose ? objs : objs.map(o => o.san);
    }

    /** Найти ход по SAN / UCI / {from,to,promotion} / int. Возвращает int или 0 */
    findMove(arg) {
      const legal = this.legalMoves();
      if (typeof arg === 'number') return legal.indexOf(arg) >= 0 ? arg : 0;
      if (arg && typeof arg === 'object') {
        const from = sqIdx(arg.from), to = sqIdx(arg.to);
        const promo = arg.promotion ? TYPE_CHAR.indexOf(String(arg.promotion).toLowerCase()) : 0;
        let cand = legal.filter(m => (m & 127) === from && ((m >> 7) & 127) === to && !((m >> 17) & F_CASTLE));
        // рокировка: король -> клетка рокировки или король -> своя ладья
        const cm = legal.filter(m => (m & 127) === from && ((m >> 17) & F_CASTLE));
        for (const m of cm) {
          const kt = (m >> 7) & 127;
          const k = (kt & 7) === 6 ? 0 : 1;
          const rf = this.rook[this.side * 2 + k];
          if (to === rf || (!this.chess960 && to === kt) || (this.chess960 && to === kt && kt !== from && !this.b[to])) cand.push(m);
        }
        if (cand.length === 0) return 0;
        const withPromo = cand.filter(m => ((m >> 14) & 7) !== 0);
        if (withPromo.length) {
          const want = promo || Q;
          const f = withPromo.find(m => ((m >> 14) & 7) === want);
          return f || 0;
        }
        return cand[0];
      }
      if (typeof arg !== 'string') return 0;
      const str = arg.trim();
      // UCI
      const um = /^([a-h][1-8])([a-h][1-8])([qrbnQRBN])?$/.exec(str);
      if (um) {
        const r = this.findMove({ from: um[1], to: um[2], promotion: um[3] });
        if (r) return r;
      }
      // SAN
      const norm = s => s.replace(/[+#!?]+$/g, '').replace(/0/g, 'O').replace(/=/g, '').replace(/x/g, '').replace(/-/g, m2 => '-');
      const target = norm(str);
      for (const m of legal) {
        const o = this._describe(m, legal);
        if (norm(o.san) === target) return m;
      }
      // мягкий разбор
      const rm = /^([NBRQK])?([a-h])?([1-8])?x?([a-h][1-8])(?:=?([NBRQnbrq]))?[+#]?$/.exec(str.replace(/[!?]+$/g, ''));
      if (rm) {
        const type = rm[1] ? TYPE_CHAR.indexOf(rm[1].toLowerCase()) : P;
        const cands = legal.filter(m => {
          const f = m & 127, t = (m >> 7) & 127;
          if ((m >> 17) & F_CASTLE) return false;
          if ((this.b[f] & 7) !== type) return false;
          if (sqName(t) !== rm[4]) return false;
          if (rm[2] && FILES[f & 7] !== rm[2]) return false;
          if (rm[3] && String((f >> 4) + 1) !== rm[3]) return false;
          if (rm[5]) { if (((m >> 14) & 7) !== TYPE_CHAR.indexOf(rm[5].toLowerCase())) return false; }
          else if ((m >> 14) & 7) { if (((m >> 14) & 7) !== Q) return false; }
          return true;
        });
        if (cands.length === 1) return cands[0];
      }
      return 0;
    }

    /** Сделать ход; возвращает описание хода или null */
    move(arg) {
      const m = this.findMove(arg);
      if (!m) return null;
      const legal = this.legalMoves();
      const o = this._describe(m, legal);
      o.fenBefore = this.fen();
      this.make(m);
      o.fenAfter = this.fen();
      this.hist.push(o);
      return o;
    }

    undo() {
      if (!this.hist.length) return null;
      this.unmake();
      return this.hist.pop();
    }

    history(opts) {
      if (opts && opts.verbose) return this.hist.slice();
      return this.hist.map(h => h.san);
    }

    // ----------------------------------------------------------- Окончание
    isCheckmate() { return this.inCheckRaw() && !this._hasLegal(); }
    isStalemate() { return !this.inCheckRaw() && !this._hasLegal(); }

    isInsufficientMaterial() {
      const b = this.b;
      let minors = 0, bishopsLight = 0, bishopsDark = 0, knights = 0;
      for (let s = 0; s < 128; s++) {
        if (s & 0x88) { s += 7; continue; }
        const p = b[s];
        if (!p) continue;
        const t = p & 7;
        if (t === P || t === R || t === Q) return false;
        if (t === N) { knights++; minors++; }
        else if (t === B) { minors++; if ((((s >> 4) + (s & 7)) & 1) === 0) bishopsDark++; else bishopsLight++; }
      }
      if (minors === 0) return true;
      if (minors === 1) return true;
      if (knights === 0 && (bishopsLight === 0 || bishopsDark === 0)) return true; // все слоны одного цвета
      return false;
    }

    /** Может ли цвет вообще поставить мат (для победы по времени) */
    canMate(color) {
      const b = this.b, cb = color << 3;
      let minors = 0, knights = 0, bl = 0, bd = 0;
      for (let s = 0; s < 128; s++) {
        if (s & 0x88) { s += 7; continue; }
        const p = b[s];
        if (!p || (p & 8) !== cb) continue;
        const t = p & 7;
        if (t === P || t === R || t === Q) return true;
        if (t === N) { knights++; minors++; }
        if (t === B) { minors++; if ((((s >> 4) + (s & 7)) & 1) === 0) bd++; else bl++; }
      }
      if (minors >= 2) return !(knights === 0 && (bl === 0 || bd === 0));
      return false;
    }

    repetitionCount() {
      let count = 1;
      const lim = Math.max(0, this.sp - this.half);
      for (let i = this.sp - 2; i >= lim; i -= 2) {
        if (this.uHL[i] === this.hl && this.uHH[i] === this.hh) count++;
      }
      return count;
    }
    isThreefoldRepetition() { return this.repetitionCount() >= 3; }
    isFivefoldRepetition() { return this.repetitionCount() >= 5; }
    isFiftyMoves() { return this.half >= 100; }
    isSeventyFiveMoves() { return this.half >= 150; }

    isDraw() {
      return this.half >= 100 || this.isStalemate() || this.isInsufficientMaterial() || this.isThreefoldRepetition();
    }
    isGameOver() { return this.isCheckmate() || this.isDraw(); }

    /**
     * Состояние партии по правилам.
     * opts.autoDraw (по умолчанию true): 3-кратное повторение и 50 ходов фиксируются автоматически.
     * Возвращает {over, result, reason, winner, claimable}
     */
    status(opts) {
      const auto = !opts || opts.autoDraw !== false;
      if (!this._hasLegal()) {
        if (this.inCheckRaw()) {
          const winner = this.side === WHITE ? 'b' : 'w';
          return { over: true, result: winner === 'w' ? '1-0' : '0-1', reason: 'checkmate', winner: winner };
        }
        return { over: true, result: '1/2-1/2', reason: 'stalemate', winner: null };
      }
      if (this.isInsufficientMaterial()) return { over: true, result: '1/2-1/2', reason: 'insufficient', winner: null };
      if (this.isFivefoldRepetition()) return { over: true, result: '1/2-1/2', reason: 'fivefold', winner: null };
      if (this.isSeventyFiveMoves()) return { over: true, result: '1/2-1/2', reason: 'seventyfive', winner: null };
      const claimable = [];
      if (this.isThreefoldRepetition()) claimable.push('threefold');
      if (this.isFiftyMoves()) claimable.push('fifty');
      if (claimable.length && auto) {
        return { over: true, result: '1/2-1/2', reason: claimable[0], winner: null };
      }
      return { over: false, result: '*', reason: null, winner: null, claimable: claimable };
    }

    // ---------------------------------------------------------------- PGN
    pgn(headers, opts) {
      headers = headers || {};
      const h = Object.assign({}, headers);
      const std = START_FEN;
      if (this.startFen && this.startFen !== std) {
        h.SetUp = '1'; h.FEN = this.startFen;
      }
      if (this.chess960) h.Variant = 'Chess960';
      const order = ['Event', 'Site', 'Date', 'Round', 'White', 'Black', 'Result'];
      const keys = order.filter(k => k in h).concat(Object.keys(h).filter(k => order.indexOf(k) < 0));
      let out = '';
      for (const k of keys) out += '[' + k + ' "' + String(h[k]).replace(/\\/g, '\\\\').replace(/"/g, '\\"') + '"]\n';
      out += '\n';
      const startFull = parseInt(String(this.startFen).split(' ')[5], 10) || 1;
      const startBlack = String(this.startFen).split(' ')[1] === 'b';
      const toks = [];
      this.hist.forEach((mv, i) => {
        const plyIndex = i + (startBlack ? 1 : 0);
        const num = startFull + Math.floor(plyIndex / 2);
        if (plyIndex % 2 === 0) toks.push(num + '.');
        else if (i === 0) toks.push(num + '...');
        toks.push(mv.san);
      });
      const result = h.Result || '*';
      toks.push(result);
      let line = '', text = '';
      for (const t of toks) {
        if ((line + ' ' + t).trim().length > 80) { text += line + '\n'; line = t; }
        else line = line ? line + ' ' + t : t;
      }
      text += line;
      return out + text;
    }

    loadPGN(text) {
      const games = Chess.parsePGN(text);
      if (!games.length) throw new Error('PGN не содержит партий');
      return this.loadParsedGame(games[0]);
    }

    loadParsedGame(g) {
      const c960 = !!g.headers.Variant && /960|fischer/i.test(g.headers.Variant);
      this.chess960 = c960;
      this.load(g.headers.FEN || START_FEN);
      for (let i = 0; i < g.moves.length; i++) {
        if (!this.move(g.moves[i])) throw new Error('Недопустимый ход в PGN: ' + g.moves[i] + ' (ход ' + (i + 1) + ')');
      }
      return g;
    }

    ascii() {
      let s = '';
      for (let r = 7; r >= 0; r--) {
        s += (r + 1) + ' ';
        for (let f = 0; f < 8; f++) { const p = this.b[r * 16 + f]; s += (p ? pieceToChar(p) : '.') + ' '; }
        s += '\n';
      }
      return s + '  a b c d e f g h\n';
    }

    /** Материал: {w:{p,n,b,r,q}, b:{...}, diff} в пешках */
    material() {
      const vals = [0, 1, 3, 3, 5, 9, 0];
      const res = { w: { p: 0, n: 0, b: 0, r: 0, q: 0 }, b: { p: 0, n: 0, b: 0, r: 0, q: 0 }, diff: 0 };
      let sum = 0;
      for (let s = 0; s < 128; s++) {
        if (s & 0x88) { s += 7; continue; }
        const p = this.b[s];
        if (!p || (p & 7) === K) continue;
        const c = (p & 8) ? 'b' : 'w';
        res[c][TYPE_CHAR[p & 7]]++;
        sum += ((p & 8) ? -1 : 1) * vals[p & 7];
      }
      res.diff = sum;
      return res;
    }

    // -------------------------------------------------------------- UCI
    /** Строка UCI -> ход в текущей позиции (учитывает режим 960) */
    uciToMove(uci) { return this.findMove(uci); }
  }

  // ---------------------------------------------------------- Статические
  Chess.START_FEN = START_FEN;
  Chess.sqName = sqName;
  Chess.sqIdx = sqIdx;
  Chess.WHITE = WHITE; Chess.BLACK = BLACK;
  Chess.FILES = FILES;
  Chess.F_CAP = F_CAP; Chess.F_EP = F_EP; Chess.F_CASTLE = F_CASTLE; Chess.F_DOUBLE = F_DOUBLE;

  /** Стартовая позиция Chess960 по номеру 0..959 (518 = обычная) */
  Chess.chess960Fen = function (n) {
    if (n == null) n = Math.floor(Math.random() * 960);
    n = ((n % 960) + 960) % 960;
    const row = new Array(8).fill(null);
    let n2 = Math.floor(n / 4), b1 = n % 4;
    row[[1, 3, 5, 7][b1]] = 'b';
    let n3 = Math.floor(n2 / 4), b2 = n2 % 4;
    row[[0, 2, 4, 6][b2]] = 'b';
    let n4 = Math.floor(n3 / 6), q = n3 % 6;
    let idx = 0;
    for (let i = 0; i < 8; i++) if (!row[i]) { if (idx === q) { row[i] = 'q'; break; } idx++; }
    const KT = [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]];
    const empties = [];
    for (let i = 0; i < 8; i++) if (!row[i]) empties.push(i);
    const kt = KT[n4];
    row[empties[kt[0]]] = 'n'; row[empties[kt[1]]] = 'n';
    const rest = [];
    for (let i = 0; i < 8; i++) if (!row[i]) rest.push(i);
    row[rest[0]] = 'r'; row[rest[1]] = 'k'; row[rest[2]] = 'r';
    const black = row.join('');
    const white = black.toUpperCase();
    // X-FEN: K/Q допустимы, когда ладьи крайние — так и есть в позициях 960 (ладьи вокруг короля)
    return black + '/pppppppp/8/8/8/8/PPPPPPPP/' + white + ' w KQkq - 0 1';
  };

  /** Разбор PGN: возвращает массив {headers, moves:[san], result} */
  Chess.parsePGN = function (text) {
    const games = [];
    text = String(text).replace(/\r/g, '');
    // разбиваем на партии по блокам заголовков
    const re = /(\[\s*\w+\s+"(?:[^"\\]|\\.)*"\s*\]\s*)+/g;
    let m, lastEnd = 0, chunks = [];
    const starts = [];
    while ((m = re.exec(text)) !== null) { starts.push({ idx: m.index, end: m.index + m[0].length, head: m[0] }); }
    if (!starts.length) {
      chunks.push({ head: '', body: text });
    } else {
      for (let i = 0; i < starts.length; i++) {
        const bodyEnd = i + 1 < starts.length ? starts[i + 1].idx : text.length;
        chunks.push({ head: starts[i].head, body: text.slice(starts[i].end, bodyEnd) });
      }
    }
    for (const ch of chunks) {
      const headers = {};
      const hr = /\[\s*(\w+)\s+"((?:[^"\\]|\\.)*)"\s*\]/g;
      let hm;
      while ((hm = hr.exec(ch.head)) !== null) headers[hm[1]] = hm[2].replace(/\\"/g, '"').replace(/\\\\/g, '\\');
      let body = ch.body;
      body = body.replace(/\{[^}]*\}/g, ' ').replace(/;[^\n]*/g, ' ').replace(/^%.*$/gm, ' ');
      // убрать вариации (с вложенностью)
      let depth = 0, clean = '';
      for (const c of body) {
        if (c === '(') depth++;
        else if (c === ')') { if (depth > 0) depth--; }
        else if (depth === 0) clean += c;
      }
      clean = clean.replace(/\$\d+/g, ' ').replace(/\d+\s*\.(\.\.)?/g, ' ');
      const tokens = clean.split(/\s+/).filter(Boolean);
      const moves = [];
      let result = headers.Result || '*';
      for (const t of tokens) {
        if (/^(1-0|0-1|1\/2-1\/2|\*)$/.test(t)) { result = t; continue; }
        moves.push(t.replace(/[!?]+$/g, ''));
      }
      if (moves.length || Object.keys(headers).length) games.push({ headers, moves, result });
    }
    return games;
  };

  return Chess;
})();

if (typeof module !== 'undefined' && module.exports) module.exports = Chess;
