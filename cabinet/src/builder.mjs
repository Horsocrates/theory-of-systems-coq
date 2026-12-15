import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const SRC_DIR = path.dirname(fileURLToPath(import.meta.url));
export const CABINET_DIR = path.resolve(SRC_DIR, '..');
export const REPO_DIR = path.resolve(CABINET_DIR, '..');
export const AUDIT_COMMON_DIR = path.join(REPO_DIR, 'Книги', 'audit-common');
export const DEFAULT_STATUS_SCRIPT = path.join(AUDIT_COMMON_DIR, 'tools', 'status.cjs');
export const DEFAULT_STATUS_JSON = path.join(AUDIT_COMMON_DIR, 'данные', 'status.json');
export const DEFAULT_DIST_HTML = path.join(CABINET_DIR, 'dist', 'index.html');

function readUtf8(filePath) {
  return fs.readFileSync(filePath, 'utf8').replace(/^\uFEFF/, '');
}

function writeFileResilient(filePath, content) {
  fs.mkdirSync(path.dirname(filePath), { recursive: true });
  let lastErr = null;
  for (let i = 0; i < 8; i++) {
    try {
      fs.writeFileSync(filePath, content, 'utf8');
      return;
    } catch (err) {
      lastErr = err;
      Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 200);
    }
  }
  throw lastErr;
}

export function serializeForHtmlScript(data) {
  return JSON.stringify(data)
    .replace(/</g, '\\u003c')
    .replace(/>/g, '\\u003e')
    .replace(/&/g, '\\u0026')
    .replace(/\u2028/g, '\\u2028')
    .replace(/\u2029/g, '\\u2029');
}

export function extractBriefPrompt(markdownText) {
  const normalized = String(markdownText || '').replace(/\r\n/g, '\n');
  const match = normalized.match(/^---\s*$/m);
  if (!match || match.index === undefined) {
    return normalized.trim();
  }
  return normalized.slice(match.index + match[0].length).trim();
}

function toEncodedRelativeFromDist(repoDir, absTarget) {
  const rel = path.relative(repoDir, absTarget);
  if (!rel || rel.startsWith('..') || path.isAbsolute(rel)) return null;
  const segments = rel.split(path.sep);
  return '../../' + segments.map((seg) => encodeURIComponent(seg)).join('/');
}

function buildFileLinks(repoDir, auditCommonDir, statusObj) {
  const links = {};
  const questions = Array.isArray(statusObj.questions) ? statusObj.questions : [];
  for (const q of questions) {
    const raw = q && q.file ? String(q.file).trim() : '';
    if (!raw || links[raw]) continue;
    const fromRepo = path.resolve(repoDir, raw);
    const fromAudit = path.resolve(auditCommonDir, raw);
    let target = null;
    if (fs.existsSync(fromRepo)) {
      target = fromRepo;
    } else if (fs.existsSync(fromAudit)) {
      target = fromAudit;
    } else if (raw.startsWith('Книги/') || raw.startsWith('src/') || raw.startsWith('site/')) {
      target = fromRepo;
    } else {
      target = fromAudit;
    }
    const href = toEncodedRelativeFromDist(repoDir, target);
    if (href) links[raw] = href;
  }

  const mail = Array.isArray(statusObj.mail) ? statusObj.mail : [];
  for (const m of mail) {
    const fileName = m && m.file ? String(m.file).trim() : '';
    if (!fileName) continue;
    const key = 'почта/' + fileName;
    const target = path.join(auditCommonDir, 'почта', fileName);
    const href = toEncodedRelativeFromDist(repoDir, target);
    if (href) links[key] = href;
  }

  return links;
}

function loadBriefs(repoDir, auditCommonDir, directions) {
  const briefs = {};
  for (const d of directions) {
    if (!d || !d.id) continue;
    const relBrief = d.brief ? String(d.brief).trim() : ('Книги/audit-common/запуск/' + d.id + '.md');
    const candidateRepo = path.resolve(repoDir, relBrief);
    const candidateAudit = path.join(auditCommonDir, 'запуск', d.id + '.md');
    const briefPath = fs.existsSync(candidateRepo) ? candidateRepo : candidateAudit;
    if (fs.existsSync(briefPath)) {
      try {
        briefs[d.id] = extractBriefPrompt(readUtf8(briefPath));
      } catch (_) {
        briefs[d.id] = '';
      }
    }
  }
  return briefs;
}

export function buildCabinet(options = {}) {
  const repoDir = options.repoDir ? path.resolve(options.repoDir) : REPO_DIR;
  const auditCommonDir = options.auditCommonDir
    ? path.resolve(options.auditCommonDir)
    : path.join(repoDir, 'Книги', 'audit-common');
  const statusScript = options.statusScript
    ? path.resolve(options.statusScript)
    : path.join(auditCommonDir, 'tools', 'status.cjs');
  const statusJsonPath = options.statusJsonPath
    ? path.resolve(options.statusJsonPath)
    : path.join(auditCommonDir, 'данные', 'status.json');
  const outHtmlPath = options.outHtmlPath
    ? path.resolve(options.outHtmlPath)
    : DEFAULT_DIST_HTML;
  const skipStatusScript = Boolean(options.skipStatusScript);

  let statusRunWarning = '';
  if (!skipStatusScript) {
    if (fs.existsSync(statusScript)) {
      try {
        execFileSync(process.execPath, [statusScript], {
          cwd: repoDir,
          encoding: 'utf8',
          stdio: ['ignore', 'pipe', 'pipe']
        });
      } catch (err) {
        statusRunWarning = err && err.message ? err.message : String(err);
      }
    } else {
      statusRunWarning = 'Скрипт status.cjs не найден по пути ' + statusScript;
    }
  }

  let payload;
  if (!fs.existsSync(statusJsonPath)) {
    payload = {
      ok: false,
      builtAt: new Date().toISOString(),
      errorTitle: 'Файл данных status.json не найден',
      errorMessage: 'По пути Книги/audit-common/данные/status.json нет файла состояния.',
      errorDetail: statusRunWarning || ('Путь: ' + statusJsonPath)
    };
  } else {
    try {
      const rawText = readUtf8(statusJsonPath);
      if (!rawText.trim()) {
        throw new Error('Файл status.json пуст.');
      }
      const parsed = JSON.parse(rawText);
      if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) {
        throw new Error('Корень status.json должен быть JSON-объектом.');
      }
      if (!Array.isArray(parsed.directions)) {
        throw new Error('В status.json отсутствует массив направлений (directions).');
      }

      const briefs = loadBriefs(repoDir, auditCommonDir, parsed.directions);
      const fileLinks = buildFileLinks(repoDir, auditCommonDir, parsed);

      payload = {
        ok: true,
        builtAt: new Date().toISOString(),
        // status.cjs не переписывает файл, если изменилось только время: время сбора берётся отсюда.
        collectedAt: skipStatusScript || statusRunWarning ? '' : new Date().toISOString(),
        statusRunWarning,
        status: parsed,
        briefs,
        fileLinks
      };
    } catch (err) {
      payload = {
        ok: false,
        builtAt: new Date().toISOString(),
        errorTitle: 'Файл данных status.json повреждён',
        errorMessage: 'Кабинет не смог разобрать Книги/audit-common/данные/status.json. Проверьте файл или пересоберите его скриптом status.cjs.',
        errorDetail: (err && err.message ? err.message : String(err))
      };
    }
  }

  const templateHtml = readUtf8(path.join(SRC_DIR, 'template.html'));
  const stylesCss = readUtf8(path.join(SRC_DIR, 'styles.css'));
  const appJs = readUtf8(path.join(SRC_DIR, 'app.js'));
  const safeJson = serializeForHtmlScript(payload);

  const finalHtml = templateHtml
    .replace('/*__CABINET_CSS__*/', () => stylesCss)
    .replace('/*__CABINET_JSON__*/', () => safeJson)
    .replace('/*__CABINET_JS__*/', () => appJs);

  writeFileResilient(outHtmlPath, finalHtml);

  return {
    ok: payload.ok,
    outHtmlPath,
    statusJsonPath,
    statusRunWarning,
    payload,
    serializedPayload: safeJson
  };
}
