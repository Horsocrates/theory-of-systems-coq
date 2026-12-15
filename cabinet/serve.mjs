import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { buildCabinet, DEFAULT_DIST_HTML, REPO_DIR } from './src/builder.mjs';

const HOST = '127.0.0.1';
const PORT = Number(process.env.PORT) || 8095;
const REBUILD_INTERVAL_MS = Math.max(1000, Number(process.env.CABINET_INTERVAL_MS) || 60_000);
const OPEN_BROWSER = process.argv.includes('--open');
const SKIP_STATUS = process.argv.includes('--no-status') || process.env.CABINET_SKIP_STATUS === '1';

// Страница ссылается только на эти папки; скрытые папки и настройки не отдаются.
const ALLOWED_ROOTS = new Set(['Книги', 'src', 'site', 'docs', 'tools', 'cabinet']);
const ALLOWED_HOSTS = new Set([`localhost:${PORT}`, `127.0.0.1:${PORT}`]);
const ALLOWED_TEXT_EXT = new Set(['.md', '.txt', '.json', '.tsv', '.v', '.yml', '.yaml']);

let latestSerializedPayload = '';
let latestBuiltAt = '';
let isBuilding = false;
const sseClients = new Set();

function openUrlInBrowser(url) {
  if (process.platform === 'win32') {
    const child = spawn('cmd.exe', ['/c', 'start', '', url], {
      detached: true,
      stdio: 'ignore'
    });
    child.unref();
  }
}

function rebuildNow(reason) {
  if (isBuilding) return;
  isBuilding = true;
  try {
    const res = buildCabinet({ skipStatusScript: SKIP_STATUS });
    const prev = latestSerializedPayload;
    latestSerializedPayload = res.serializedPayload;
    latestBuiltAt = res.payload.builtAt;

    if (prev && prev !== latestSerializedPayload) {
      for (const client of sseClients) {
        try {
          client.write(`event: update\ndata: ${latestBuiltAt}\n\n`);
        } catch (_) {
          sseClients.delete(client);
        }
      }
    }
    if (reason === 'startup') {
      console.log(`Сборка выполнена (${latestBuiltAt})`);
    }
  } catch (err) {
    console.error('Ошибка пересборки кабинета:', err && err.message ? err.message : err);
  } finally {
    isBuilding = false;
  }
}

function tryServeReadOnlyRepoFile(reqUrl, res) {
  let decodedPath = '';
  try {
    decodedPath = decodeURIComponent(reqUrl.pathname);
  } catch (_) {
    return false;
  }

  const ext = path.extname(decodedPath).toLowerCase();
  if (!ALLOWED_TEXT_EXT.has(ext)) return false;

  const segments = decodedPath.split(/[\\/]+/).filter(Boolean);
  if (!ALLOWED_ROOTS.has(segments[0]) || segments.some((seg) => seg.startsWith('.'))) return false;

  const resolved = path.resolve(REPO_DIR, '.' + decodedPath);
  const repoPrefix = REPO_DIR.endsWith(path.sep) ? REPO_DIR : (REPO_DIR + path.sep);
  if (!resolved.startsWith(repoPrefix)) return false;
  if (!fs.existsSync(resolved)) return false;

  const stat = fs.statSync(resolved);
  if (!stat.isFile()) return false;

  const content = fs.readFileSync(resolved, 'utf8');
  res.writeHead(200, {
    'Content-Type': 'text/plain; charset=utf-8',
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff'
  });
  res.end(content);
  return true;
}

rebuildNow('startup');

const server = http.createServer((req, res) => {
  // Чужое имя узла: страница из интернета не должна читать кабинет через подмену адреса.
  if (!ALLOWED_HOSTS.has(String(req.headers.host || '').toLowerCase())) {
    res.writeHead(403, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Кабинет отвечает только по адресу http://localhost:' + PORT + '.');
    return;
  }

  if (req.method !== 'GET' && req.method !== 'HEAD') {
    res.writeHead(405, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Кабинет работает только для чтения.');
    return;
  }

  let reqUrl;
  try {
    reqUrl = new URL(req.url || '/', `http://${HOST}:${PORT}`);
  } catch (_) {
    res.writeHead(400, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Неверный адрес.');
    return;
  }

  if (reqUrl.pathname === '/' || reqUrl.pathname === '/index.html') {
    try {
      const html = fs.readFileSync(DEFAULT_DIST_HTML, 'utf8');
      res.writeHead(200, {
        'Content-Type': 'text/html; charset=utf-8',
        'Cache-Control': 'no-store'
      });
      res.end(req.method === 'HEAD' ? undefined : html);
    } catch (err) {
      res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' });
      res.end('Не удалось прочитать dist/index.html: ' + (err && err.message ? err.message : err));
    }
    return;
  }

  if (reqUrl.pathname === '/api/payload') {
    res.writeHead(200, {
      'Content-Type': 'application/json; charset=utf-8',
      'Cache-Control': 'no-store'
    });
    res.end(req.method === 'HEAD' ? undefined : latestSerializedPayload);
    return;
  }

  if (reqUrl.pathname === '/events') {
    res.writeHead(200, {
      'Content-Type': 'text/event-stream; charset=utf-8',
      'Cache-Control': 'no-cache, no-transform',
      'Connection': 'keep-alive'
    });
    res.write(`: connected ${latestBuiltAt}\n\n`);
    sseClients.add(res);
    req.on('close', () => {
      sseClients.delete(res);
    });
    return;
  }

  if (reqUrl.pathname === '/favicon.ico') {
    res.writeHead(204);
    res.end();
    return;
  }

  if (tryServeReadOnlyRepoFile(reqUrl, res)) {
    return;
  }

  res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('Страница не найдена.');
});

const timer = setInterval(() => {
  rebuildNow('interval');
}, REBUILD_INTERVAL_MS);
timer.unref();

server.on('error', (err) => {
  if (err && err.code === 'EADDRINUSE') {
    console.log(`Кабинет уже запущен на http://localhost:${PORT}`);
    if (OPEN_BROWSER) {
      openUrlInBrowser(`http://localhost:${PORT}`);
    }
    process.exit(0);
  }
  console.error('Ошибка запуска сервера кабинета:', err);
  process.exit(1);
});

server.listen(PORT, HOST, () => {
  console.log(`Кабинет автора доступен по адресу: http://localhost:${PORT} (слушает только ${HOST})`);
  console.log('Пересборка данных выполняется автоматически раз в минуту. Для остановки нажмите Ctrl+C.');
  if (OPEN_BROWSER) {
    openUrlInBrowser(`http://localhost:${PORT}`);
  }
});

function shutdown() {
  clearInterval(timer);
  for (const client of sseClients) {
    try {
      client.end();
    } catch (_) {
      // ignore
    }
  }
  sseClients.clear();
  server.close(() => {
    process.exit(0);
  });
}

process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
