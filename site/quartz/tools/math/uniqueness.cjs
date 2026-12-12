// uniqueness.cjs — уникальность файлов и избранные результаты раздела /math/ (слово автора 24–28 от 08.12.2026).
//
//   • Оценка уникальности файла — из аналитической базы репозитория формализации (docs/database/<кластер>.json,
//     поле uniqueness {score 0–5, level, claim, caveat}); читается из HEAD, как ведомость tom-links.json (tome.cjs).
//     На сайте: звёзды и вид новизны в шапке карточки, пункт «Уникальность ★N» в строке разделов, раздел
//     «Уникальность», столбец «★» в таблицах базы (24-А); оценка 0 — без звёзд, плашка «инфраструктура» (25-А);
//     звёзды — только из базы (26-А); до аудита карточки оценка предварительная (27-А).
//   • Записи HIGHLIGHTS (Книги/HIGHLIGHTS.md): номер, заголовок, самооценка «Уровень», упомянутые файлы — только для
//     сверки (команда uniqueness) и черновика карточки (команда new); на сайт самооценка не выходит (26-А).
//   • Витрина избранных результатов (tools/highlights-vitrina.md копии сайта — источник блока хаба
//     highlights2md.ps1): записи с show="…registry…" — страница «Реестр результатов» /math/results (28-А). Английский
//     текст — блок «Selected Results» английского хаба: тот же порядок, что у русского блока.
'use strict';
const fs = require('fs');
const path = require('path');
const { execFileSync } = require('child_process');
const repo = require('./repo.cjs');

const DB_DIR = 'docs/database';
const HIGHLIGHTS = 'Книги/HIGHLIGHTS.md';
const VITRINA = 'tools/highlights-vitrina.md';
const HUB = { ru: 'content/math/index.md', en: 'content-en/math/index.md' };
const HUB_HEAD = { ru: 'Избранные результаты', en: 'Selected Results' };
const RESULTS = 'math/results';

// Вид новизны: ключ базы (поле level) → слово на сайте.
const KINDS = {
  'new-theorem': { ru: 'новая теорема', en: 'new theorem' },
  'synthesis+observation': { ru: 'синтез и наблюдение', en: 'synthesis and observation' },
  synthesis: { ru: 'синтез', en: 'synthesis' },
  'new-framing': { ru: 'новая рамка', en: 'new framing' },
  methods: { ru: 'методы', en: 'methods' },
  exposition: { ru: 'изложение', en: 'exposition' },
  infrastructure: { ru: 'инфраструктура', en: 'infrastructure' },
};
const kindWord = (kind, lang) => (KINDS[kind] ? KINDS[kind][lang] : String(kind || ''));

const norm = (s) => String(s).toLowerCase().replace(/ё/g, 'е').replace(/[«»“”"'’.:]/g, '').replace(/\s+/g, ' ').trim();
const cap = (s) => (s ? s[0].toUpperCase() + s.slice(1) : s);

function gitText(repoPath, args) {
  try { return execFileSync('git', ['-C', repoPath, ...args], { maxBuffer: 512 << 20, stdio: ['ignore', 'pipe', 'ignore'] }).toString('utf8'); } catch (e) { return null; }
}

// ── аналитическая база ───────────────────────────────────────────────────────
// byPath: путь файла → { score, kind, claim, caveat, counterpart }.
function loadDb(repoPath, ref = 'HEAD') {
  const out = { byPath: new Map(), shards: 0, errors: [], ref };
  const list = gitText(repoPath, ['ls-tree', ref, `${DB_DIR}/`]);
  if (list === null) { out.errors.push(`${DB_DIR} нет в ${ref}`); return out; }
  const items = [];
  for (const line of list.split('\n')) {
    const m = line.match(/^\d+ blob ([0-9a-f]{40})\t(.+\.json)$/);
    if (m && !/tom-links\.json$/.test(m[2])) items.push({ id: m[1], rel: m[2] });
  }
  const blobs = repo.catBlobs(repoPath, items.map((x) => x.id));
  for (const it of items) {
    let arr;
    try { arr = JSON.parse(blobs.get(it.id).toString('utf8')); } catch (e) { out.errors.push(`${it.rel}: не разбирается (${String(e.message).split('\n')[0]})`); continue; }
    if (!Array.isArray(arr)) continue;
    out.shards++;
    for (const r of arr) {
      const u = r && r.uniqueness;
      if (!r || !r.path || !u || !Number.isInteger(u.score) || u.score < 0 || u.score > 5) continue;
      out.byPath.set(r.path, { score: u.score, kind: String(u.level || ''), claim: String(u.claim || ''), caveat: String(u.caveat || ''),
        counterpart: String(r.classical_counterpart || '') });
    }
  }
  return out;
}

// Оценка на сайте: аудит карточки (поле uniqueness видимой карточки) или база — тогда предварительная (27-А).
function rating(f) {
  const c = f.show && f.card && f.card.fm.uniqueness;
  if (c) return { score: c.score, kind: c.kind, audited: true };
  if (f.uq) return { score: f.uq.score, kind: f.uq.kind, audited: false };
  return null;
}

// ── упоминания файлов ────────────────────────────────────────────────────────
// ix: файлы сборки по имени (X.v), по модулю (X), папки, объявления (имя → [путь]).
function makeIndex(files) {
  const byBase = new Map();
  const byMod = new Map();
  const decls = new Map();
  const dirs = new Set();
  const add = (map, k, v) => { const l = map.get(k); if (l) { if (!l.includes(v)) l.push(v); } else map.set(k, [v]); };
  for (const f of files) {
    const base = path.posix.basename(f.path);
    add(byBase, base.toLowerCase(), f.path);
    add(byMod, base.replace(/\.v$/, ''), f.path);
    for (let d = path.posix.dirname(f.path); d && d !== '.'; d = path.posix.dirname(d)) dirs.add(d);
    for (const d of (f.parsed && f.parsed.decls) || []) add(decls, d.name, f.path);
  }
  return { byBase, byMod, decls, dirs };
}

// Знаки в обратных кавычках и голые имена X.v: файлы, папки, объявления. Объявление, которое есть в нескольких
// файлах, берётся из названных рядом файлов или папок; иначе остаётся нераспознанным. strict — имя вида
// идентификатора, которого нет среди объявлений сборки, тоже идёт в unresolved (опора записи реестра).
function resolveMentions(text, ix, { decls = true, modules = false, strict = false } = {}) {
  const files = [];
  const dirs = [];
  const unresolved = [];
  const ambiguous = [];
  const push = (list, v) => { if (!list.includes(v)) list.push(v); };
  const tokens = [];
  for (const m of String(text).matchAll(/`([^`\n]+)`/g)) tokens.push(m[1].trim());
  for (const m of String(text).replace(/`[^`\n]*`/g, ' ').matchAll(/(?:^|[\s(,;:«])((?:[\w-]+\/)*[\w']+\.v)\b/g)) tokens.push(m[1]);
  const pending = [];
  for (const raw of tokens) {
    for (const t of raw.split(/[\s,;]+/).map((x) => x.replace(/^[(«]+|[)».:]+$/g, '')).filter(Boolean)) {
      if (/\.v$/.test(t)) {
        const full = t.includes('/') ? [t] : null;
        const list = full && ix.byBase.get(path.posix.basename(t).toLowerCase())
          ? ix.byBase.get(path.posix.basename(t).toLowerCase()).filter((p) => p.endsWith(t)) : ix.byBase.get(t.toLowerCase()) || [];
        if (list.length === 1) push(files, list[0]);
        else if (list.length > 1) pending.push({ t, list, kind: 'file' });
        else push(unresolved, t);
      } else if (t.includes('/') && ix.dirs.has(t.replace(/\/$/, ''))) {
        push(dirs, t.replace(/\/$/, ''));
      } else if (modules && ix.byMod.has(t)) {
        const list = ix.byMod.get(t);
        if (list.length === 1) push(files, list[0]); else pending.push({ t, list, kind: 'file' });
      } else if (decls && /^[A-Za-z_][\w']*$/.test(t) && ix.decls.has(t)) {
        pending.push({ t, list: ix.decls.get(t), kind: 'decl' });
      } else if (strict && /^[A-Za-z_][\w']*$/.test(t)) {
        push(unresolved, t);
      }
    }
  }
  // неоднозначное — по названным файлам и папкам
  for (const p of pending) {
    const near = p.list.filter((x) => files.includes(x) || dirs.some((d) => x.startsWith(d + '/')));
    if (p.list.length === 1) push(files, p.list[0]);
    else if (near.length === 1) push(files, near[0]);
    else if (near.length > 1) near.forEach((x) => push(files, x));
    else push(ambiguous, p.t);
  }
  return { files, dirs, unresolved, ambiguous };
}

// ── HIGHLIGHTS ───────────────────────────────────────────────────────────────
// Записи «## H<n> [★] Заголовок»; «Уровень: `…`» — самооценка (может стоять несколько раз).
function parseHighlights(text) {
  const lines = String(text).replace(/\r\n?/g, '\n').split('\n');
  const entries = [];
  let cur = null;
  lines.forEach((ln, i) => {
    const h = ln.match(/^##\s+H(\d+)\b\s*(.*)$/);
    if (h) {
      const rest = h[2].trim();
      cur = { num: Number(h[1]), star: rest.startsWith('★'), title: rest.replace(/^[\s★—–-]+/, '').trim(), line: i + 1, body: [] };
      entries.push(cur);
      return;
    }
    if (/^#{1,2}\s/.test(ln)) { cur = null; return; }
    if (cur) cur.body.push(ln);
  });
  for (const e of entries) {
    e.text = e.body.join('\n');
    delete e.body;
    // уровень в обратных кавычках бывает перенесён на следующую строку («`новая\nтеорема`»)
    e.levels = [...e.text.matchAll(/Уровень[^:\n]{0,24}:\s*\**\s*(`[^`]{1,120}`|[^\n]+)/g)].map((m) => {
      const s = m[1].replace(/\s+/g, ' ');
      return s.startsWith('`') ? s.replace(/`/g, '').trim() : s.split(/[(;—]|\.\s/)[0].replace(/[*`]/g, '').trim();
    }).filter(Boolean);
    e.newTheorem = e.levels.some((l) => /нов\S*\s+теорем/i.test(l) && !/(^|\s)не\s+нов/i.test(l));
  }
  return entries;
}

function loadHighlights(repoPath, ref = 'HEAD') {
  const text = gitText(repoPath, ['show', `${ref}:${HIGHLIGHTS}`]);
  return text === null ? null : parseHighlights(text);
}

// ── витрина и реестр результатов ─────────────────────────────────────────────
function parseVitrina(text) {
  const src = String(text).replace(/\r\n?/g, '\n');
  const out = [];
  const seen = new Map();
  for (const b of src.split(/^(?=## H\d)/m)) {
    const h = b.match(/^## H(\d+)/);
    if (!h) continue;
    const cm = b.match(/<!--\s*ВИТРИНА([\s\S]*?)-->/);
    if (!cm) continue;
    const a = {};
    for (const m of cm[1].matchAll(/(\w+)="([^"]*)"/g)) a[m[1]] = m[2];
    const phrase = b.slice(b.indexOf(cm[0]) + cm[0].length).split('\n').map((s) => s.trim()).find(Boolean) || '';
    const num = Number(h[1]);
    const k = (seen.get(num) || 0) + 1;
    seen.set(num, k);
    out.push({ num, anchor: k === 1 ? `h${num}` : `h${num}-${k}`, theme: a.theme || '', part: a.part || '', show: a.show || '',
      level: a.level || '', // только для сверки (команда uniqueness); на сайт не выходит — слово автора 26-А
      support: a.support || '', ...splitPhrase(phrase) });
  }
  return out;
}
// «**Заголовок.** продолжение» → head без точки или двоеточия в конце; после двоеточия продолжение — с заглавной.
function splitPhrase(s) {
  const m = String(s).match(/^\*\*(.+?)\*\*\s*(.*)$/);
  if (!m) return { head: String(s).trim(), rest: '' };
  const colon = /:\s*$/.test(m[1]);
  return { head: m[1].replace(/[.:]\s*$/, '').trim(), rest: colon ? cap(m[2].trim()) : m[2].trim() };
}

// Блок избранных результатов хаба: темы (**Тема.**) и пункты (- **Заголовок.** текст *([[часть|Часть X]])*).
function hubResults(text, head) {
  const lines = String(text).replace(/\r\n?/g, '\n').split('\n');
  const i = lines.findIndex((l) => /^##\s+/.test(l) && norm(l.replace(/^##\s+/, '')) === norm(head));
  if (i < 0) return null;
  const themes = [];
  const items = [];
  for (let j = i + 1; j < lines.length && !/^##\s/.test(lines[j]); j++) {
    const l = lines[j].trim();
    const t = l.match(/^\*\*(.+?)\*\*$/);
    if (t) { themes.push(t[1].replace(/\.\s*$/, '').trim()); continue; }
    const it = l.match(/^[-*]\s+(.*)$/);
    if (!it) continue;
    let body = it[1];
    let part = '';
    const pm = body.match(/\s*\*\(\s*(\[\[[^\]]+\]\])\s*\)\*\s*$/);
    if (pm) { part = pm[1]; body = body.slice(0, pm.index).trim(); }
    items.push({ theme: themes.length - 1, part, ...splitPhrase(body) });
  }
  return { themes, items };
}

// Реестр: записи витрины с show="registry", темы — в порядке первого появления (как в блоке хаба); у записи —
// файлы сборки и папки из её опоры (support). en — текст английского хаба по тому же порядку, что у русского блока
// (записи с show="index"); пункта нет — английская страница покажет русский заголовок с пометкой.
function loadResults(quartz, files) {
  const warnings = [];
  const vp = path.join(quartz, VITRINA);
  if (!fs.existsSync(vp)) return { themes: [], entries: [], byFile: new Map(), warnings: [`${VITRINA} нет: реестр результатов пуст`] };
  const all = parseVitrina(fs.readFileSync(vp, 'utf8'));
  const order = [];
  for (const e of all) if (!order.includes(e.theme)) order.push(e.theme);
  const grouped = order.flatMap((t) => all.filter((e) => e.theme === t));
  // английский текст: пункты блока хаба идут в порядке русских записей с show="index"
  const enHub = fs.existsSync(path.join(quartz, HUB.en)) ? hubResults(fs.readFileSync(path.join(quartz, HUB.en), 'utf8'), HUB_HEAD.en) : null;
  const shown = grouped.filter((e) => /index/.test(e.show));
  const shownThemes = [];
  for (const e of shown) if (!shownThemes.includes(e.theme)) shownThemes.push(e.theme);
  const themeEn = new Map();
  if (enHub && enHub.items.length === shown.length && enHub.themes.length === shownThemes.length) {
    shown.forEach((e, i) => { const it = enHub.items[i]; e.en = { head: it.head, rest: it.rest, part: it.part }; });
    shownThemes.forEach((t, i) => themeEn.set(t, enHub.themes[i]));
  } else if (enHub) {
    warnings.push(`английский блок «${HUB_HEAD.en}» хаба не совпал с русским по числу пунктов или тем — английский реестр покажет русские заголовки`);
  }
  const ix = makeIndex(files);
  const entries = grouped.filter((e) => /registry/.test(e.show));
  const byFile = new Map();
  for (const e of entries) {
    const r = resolveMentions(e.support, ix, { strict: true });
    e.files = r.files;
    e.dirs = r.dirs;
    if (r.unresolved.length) warnings.push(`реестр, H${e.num} (${e.head}): в опоре не найдены в сборке — ${r.unresolved.join(', ')}`);
    if (r.ambiguous.length) warnings.push(`реестр, H${e.num}: объявление в нескольких файлах — ${r.ambiguous.join(', ')}`);
    for (const p of e.files) { const l = byFile.get(p) || []; l.push(e); byFile.set(p, l); }
  }
  const themes = order.filter((t) => entries.some((e) => e.theme === t))
    .map((t) => ({ ru: t, en: themeEn.get(t) || '', entries: entries.filter((e) => e.theme === t) }));
  return { themes, entries, byFile, warnings };
}

module.exports = { DB_DIR, HIGHLIGHTS, VITRINA, RESULTS, KINDS, kindWord, loadDb, rating, makeIndex, resolveMentions,
  parseHighlights, loadHighlights, parseVitrina, hubResults, loadResults };
