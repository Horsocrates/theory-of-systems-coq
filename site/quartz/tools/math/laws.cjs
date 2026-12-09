// laws.cjs — срез базы формализации для ветки «Логика» (слово автора 38-А, 09.12.2026): файлы по законам Логики.
//
// Описание ветки — site/logic/taxonomy.yaml (раздел db) в рабочей копии репозитория формализации, как и site/math/.
// Состав среза — таблица разметки db.source (сейчас Книги/Код-формализации-законы-Логики.md, 06.12.2026, срез ab5cae3):
// разделы «## <имя>», в разделе таблица «| Файл | Связь | …»; строка — `путь` и степень связи (ядро, опора, приложение).
// Раздел без столбца «Связь» («Философия») — один список. Раздел «Файлы без закона» размечает файлы, к законам не
// относящиеся: в срез они не идут. Файлы папки db.unmarked, которых в таблице нет вовсе (появились после её среза), —
// группа «Без разметки» на странице /db/logic/. Из таблицы берётся только состав: строки страниц (Qed, заголовок
// файла, уникальность, аудит) — по текущей сборке, как везде в базе.
'use strict';
const fs = require('fs');
const path = require('path');
const YAML = require('yaml');

const CONFIG = 'site/logic/taxonomy.yaml';
const NO_LAW = 'Файлы без закона';
const cmpPath = (a, b) => a.localeCompare(b, 'en', { sensitivity: 'base', numeric: true });

function loadConfig(repoPath) {
  const p = path.join(repoPath, CONFIG);
  return fs.existsSync(p) ? YAML.parse(fs.readFileSync(p, 'utf8')) : null;
}

// Таблица разметки: Map(раздел → строки { path, grade }) и коммит среза из шапки.
function parseTable(text) {
  const sections = new Map();
  let cur = null;
  let cols = null;
  for (const line of text.split(/\r?\n/)) {
    const h = line.match(/^##\s+(.+?)\s*$/);
    if (h) { cur = h[1]; cols = null; if (!sections.has(cur)) sections.set(cur, []); continue; }
    if (!cur) continue;
    if (!line.startsWith('|')) { cols = null; continue; } // таблица кончилась
    const cells = line.split('|').slice(1, -1).map((c) => c.trim());
    if (!cols) { cols = cells.map((c) => c.toLowerCase()); continue; }
    if (cells.every((c) => /^:?-+:?$/.test(c))) continue;
    const m = cells[0].match(/^`([^`]+)`$/);
    if (!m) continue;
    const gi = cols.indexOf('связь');
    sections.get(cur).push({ path: m[1], grade: gi >= 0 ? (cells[gi] || '').toLowerCase() : '' });
  }
  const snap = text.match(/коммит `([0-9a-f]{7,})`/);
  return { sections, snapshot: snap ? snap[1] : '' };
}

// Срез: узлы с группами по степени связи; files — файлы сборки (math-cards.cjs loadModel).
function buildSlice(repoPath, files) {
  const cfg = loadConfig(repoPath);
  if (!cfg || !cfg.db) return null;
  const db = cfg.db;
  const warnings = [];
  const grades = (db.grades || ['ядро', 'опора', 'приложение']).map((g) => String(g).toLowerCase());
  const byPath = new Map(files.map((f) => [f.path, f]));
  const srcPath = path.join(repoPath, db.source);
  let table = { sections: new Map(), snapshot: '' };
  if (fs.existsSync(srcPath)) table = parseTable(fs.readFileSync(srcPath, 'utf8'));
  else warnings.push(`срез «Логики»: таблицы ${db.source} нет — страницы среза пустые`);
  const named = new Set();   // файлы, которые таблица называет в любом разделе
  const missing = new Set(); // названы, но в сборке ветки их нет
  const nodes = (db.nodes || []).map((n) => {
    const rows = table.sections.get(n.section);
    if (!rows && table.sections.size) warnings.push(`срез «Логики»: раздела «${n.section}» в ${db.source} нет`);
    const groups = new Map();
    for (const r of rows || []) {
      named.add(r.path);
      const f = byPath.get(r.path);
      if (!f) { missing.add(r.path); continue; }
      // степень — первое слово ячейки: в таблице бывает «опора (сверка: …)»
      const g = grades.find((x) => r.grade.startsWith(x)) || '';
      if (!groups.has(g)) groups.set(g, []);
      if (!groups.get(g).includes(f)) groups.get(g).push(f);
    }
    const ordered = [...grades, ''].filter((g) => groups.has(g))
      .map((g) => ({ grade: g, files: groups.get(g).sort((a, b) => cmpPath(a.path, b.path)) }));
    return {
      section: n.section, slug: n.slug || '', page: n.page || '', page_en: n.page_en || '', title: n.title || { ru: n.section, en: n.section },
      branch: cfg.slug || 'logic', groups: ordered, all: [...new Set(ordered.flatMap((g) => g.files))],
    };
  });
  for (const r of table.sections.get(NO_LAW) || []) named.add(r.path.includes('/') ? r.path : `${db.unmarked || 'src/foundation'}/${r.path}`);
  const unmarked = db.unmarked
    ? files.filter((f) => f.path.startsWith(`${db.unmarked}/`) && !named.has(f.path)).sort((a, b) => cmpPath(a.path, b.path)) : [];
  if (missing.size) {
    const list = [...missing].sort(cmpPath);
    warnings.push(`срез «Логики»: ${list.length} файлов таблицы нет в сборке ветки — пропущены (${list.slice(0, 4).join(', ')}${list.length > 4 ? ', …' : ''})`);
  }
  return {
    cfg, branch: cfg.slug || 'logic', nodes, root: nodes.find((n) => !n.slug) || null, unmarked, unmarkedDir: db.unmarked || '', grades, warnings,
    source: db.source, snapshot: table.snapshot, menuTitle: db.title || { ru: 'Код формализации', en: 'Formalization Code' },
  };
}

module.exports = { CONFIG, NO_LAW, loadConfig, parseTable, buildSlice };
