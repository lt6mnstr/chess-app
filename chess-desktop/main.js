// Оболочка для ПК: поднимает локальный сервер на 127.0.0.1 и показывает index.html
// (адрес http://127.0.0.1 нужен, чтобы работали встроенные плееры YouTube/Twitch и сохранение данных).
const { app, BrowserWindow, shell, Menu } = require('electron');
const http = require('http'), fs = require('fs'), path = require('path');
let srv, win;
function startServer() {
  return new Promise(res => {
    srv = http.createServer((req, rs) => {
      fs.readFile(path.join(__dirname, 'index.html'), (e, d) => { if (e) { rs.writeHead(500); rs.end(); return; } rs.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' }); rs.end(d); });
    }).listen(47831, '127.0.0.1', res).on('error', () => { srv = http.createServer((q, r) => fs.createReadStream(path.join(__dirname, 'index.html')).pipe(r)).listen(0, '127.0.0.1', res); });
  });
}
app.whenReady().then(async () => {
  await startServer(); Menu.setApplicationMenu(null);
  win = new BrowserWindow({ width: 1280, height: 860, backgroundColor: '#262421', title: 'Chess Platform', icon: path.join(__dirname, 'build/icon.png'), webPreferences: { contextIsolation: true } });
  win.loadURL('http://127.0.0.1:' + srv.address().port + '/');
  win.webContents.setWindowOpenHandler(({ url }) => { shell.openExternal(url); return { action: 'deny' }; });
  win.webContents.on('will-navigate', (e, url) => { if (!url.startsWith('http://127.0.0.1')) { e.preventDefault(); shell.openExternal(url); } });
});
app.on('window-all-closed', () => { if (srv) srv.close(); app.quit(); });
