// tome.cjs — том «Математика» как сборник тем; общий модуль topics.cjs и math-cards.cjs.
//
// Что здесь:
//   • главы и разделы тома (content/math/Том Математика) и их английские пары (content-en/math/Volume, по translationOf);
//   • якоря заголовков — так же, как их ставит Quartz (github-slugger, счётчик повторов на странице);
//   • дерево раздела /math/ из site/math/taxonomy.yaml: направления → темы (sub) → подтемы (items) с местами в томе;
//   • места подтем в томе: «IV.4» — глава целиком, «IV.4 §Начало заголовка» — раздел, «00» — введение;
//   • файлы формализации, на которые ссылаются места тома: ведомость аудита docs/database/tom-links.json (из git,
//     HEAD репозитория формализации) и упоминания в тексте глав (`X.v`, `Модуль`, Require Import).
'use strict';
const fs = require('fs');
const path = require('path');
const YAML = require('yaml');
const { execFileSync } = require('child_process');
const cards = require('./cards.cjs');

const QUARTZ = path.join(__dirname, '..', '..');
const TOM_REL = 'math/Том Математика';   // папка тома внутри content/
const TOM_EN_REL = 'math/Volume';        // папка английского тома внутри content-en/
const TAXONOMY = 'site/math/taxonomy.yaml';
const LEDGER = 'docs/database/tom-links.json';
const ROMAN = ['00', 'I', 'II', 'III', 'IV', 'V', 'VI', 'VII', 'VIII', 'IX', 'X', 'XI', 'XII', 'XIII', 'XIV', 'XV',
  'XVI', 'XVII', 'XVIII', 'XIX', 'XX'];
// заголовки-каркас глав («Где стоит глава», «Итог и переход» …): в счёт покрытия не входят
const FRAME = /^(где стоит|e\/r\/r|разбор|постановка|замысел|итог|что (глава|эта|прошла|даёт|предстоит|построено|построили|отсюда|доказано|осталось)|проверка|содержательный смысл|оговорка о статусе|формулировка|откуда мы пришли|установка раздела|отложенный вопрос|главная теорема|три формы теоремы)/i;

const posix = (p) => p.split(path.sep).join('/');
const norm = (s) => String(s).toLowerCase().replace(/ё/g, 'е').replace(/[*_`$\\{}«»"„“”]/g, '').replace(/\s+/g, ' ').trim();

// ── заголовки с формулами — в читаемый текст ─────────────────────────────────
const TEX = [[/\\to(?![a-z])/g, '→'], [/\^\{\\mathsf\s*T\}/g, 'ᵀ'], [/\\exists/g, '∃'], [/\\forall/g, '∀'],
  [/\\FF_?p/g, 'F_p'], [/\\cong/g, '≅'], [/\\Pi\^\{?1\}?(_?1|₁)/g, 'Π¹₁'], [/\\(so|su|SO|SU)\b/g, '$1'],
  [/\^\{([^{}]{2,})\}/g, '^($1)'],
  [/\\mapsto/g, '↦'], [/\\FFp/g, 'F_p'], [/\\mathcal\{(\w)\}/g, '$1'], [/\\varepsilon/g, 'ε'], [/\\delta/g, 'δ'],
  [/\\sqrt\{\\phantom\{[^}]*\}\}/g, '√'], [/\\sqrt\{?(\w)\}?/g, '√$1'], [/\\zeta/g, 'ζ'], [/\\Re\b/g, 'Re'], [/\\bar\s*s/g, 's̄'], [/\\tfrac1\{12\}/g, '1/12'],
  [/\\ge\b/g, '≥'], [/\\neq/g, '≠'], [/\\dashv/g, '⊣'], [/\\(texttt|mathrm|mathsf)\{?([^}]*)\}?/g, '$2'],
  [/\\exp/g, 'exp'], [/\\negbb/g, 'negb'], [/\\neg\b/g, '¬'], [/\\phantom\{[^}]*\}/g, ''], [/\\subset/g, '⊂'],
  [/\\leftrightarrow/g, '↔'], [/\\cdot/g, '·'], [/\\infty/g, '∞'], [/\\omega/g, 'ω'], [/\\psi/g, 'ψ'],
  [/\\Sys/g, 'Sys'], [/\\SetoidCat/g, 'SetoidCat'], [/\\sigma/g, 'σ'], [/\\mathbb\{?R\}?/g, 'ℝ'], [/_0\b|0\$/g, '₀']];
function pretty(h) {
  let s = String(h);
  // цифровые индексы внутри формул: $S_3$ → S₃, ATR$_0$ → ATR₀
  s = s.replace(/\$([^$]*)\$/g, (m, f) =>
    '$' + f.replace(/(?<!\\)_\{?(\d+)\}?/g, (x, d) => [...d].map((c) => '₀₁₂₃₄₅₆₇₈₉'[c]).join('')) + '$');
  for (const [re, to] of TEX) s = s.replace(re, to);
  return s.replace(/\\_/g, '_').replace(/[`$*\\]/g, '').replace(/[{}]/g, '').replace(/\s+/g, ' ').trim();
}

function frontField(text, key) {
  const fm = text.match(/^---\r?\n([\s\S]*?)\r?\n---/);
  const t = fm && fm[1].match(new RegExp(`^${key}:\\s*"?(.*?)"?\\s*$`, 'm'));
  return t ? t[1] : null;
}

// ── адреса Quartz ────────────────────────────────────────────────────────────
// Слаг пути файла внутри content/ — как slugifyFilePath у @quartz-community/utils: пробел → «-», «&» → «-and-»,
// «%» → «-percent», без «?#<>:"|*», строчными буквами; расширение .md отбрасывается.
const slugSeg = (s) => s.replace(/\s/g, '-').replace(/&/g, '-and-').replace(/%/g, '-percent').replace(/[?#<>:"|*]/g, '').toLowerCase();
const pageSlug = (rel) => rel.replace(/\.md$/, '').split('/').map(slugSeg).join('/');
// адрес страницы: «a/b/index» → «/a/b» (без косой черты в конце — как в меню прода)
function pageUrl(rel) { const s = pageSlug(rel); return s === 'index' ? '/' : `/${s.replace(/\/index$/, '')}`; }

// Якорь заголовка — github-slugger: строчные буквы, без знаков препинания и символов, пробел → «-»;
// повтор на странице получает суффикс -1, -2 …
// Берётся сам github-slugger из node_modules сайта (тот же, что у rehype-slug Quartz): его таблица символов
// выбрасывает и подстрочные цифры (S₃ → s), которые простое правило по классам Юникода оставляло.
// Без него — приближение: буквы, метки, десятичные и буквенные цифры, «_», «-», пробел.
const GH = (() => { try { return require('github-slugger'); } catch { return null; } })();
const ghSlug = GH && typeof GH.slug === 'function' ? (text) => GH.slug(String(text))
  : (text) => String(text).toLowerCase().replace(/[^\p{L}\p{M}\p{Nd}\p{Nl}\p{Pc}\- ]/gu, '').replace(/ /g, '-');
function makeSlugger() {
  const seen = new Map();
  return (text) => {
    let s = ghSlug(text);
    const base = s;
    while (seen.has(s)) { seen.set(base, seen.get(base) + 1); s = `${base}-${seen.get(base)}`; }
    seen.set(s, 0);
    return s;
  };
}
// текст заголовка, каким его видит rehype-slug: без разметки ссылок, кода, формул и выделения
const headingPlain = (raw) => String(raw)
  .replace(/\[\[(?:[^\]|]*\|)?([^\]]*)\]\]/g, '$1').replace(/\[([^\]]*)\]\([^)]*\)/g, '$1')
  .replace(/[`$]/g, '').replace(/\*\*|__/g, '').replace(/(^|[^\w])\*([^*\s][^*]*)\*/g, '$1$2');

// ── страница тома: строки и заголовки ────────────────────────────────────────
function readPage(text) {
  const lines = String(text).replace(/\r/g, '').split('\n');
  let start = 0;
  if (lines[0] === '---') { const e = lines.indexOf('---', 1); if (e > 0) start = e + 1; }
  const all = [];
  const slug = makeSlugger();
  let inCode = false;
  for (let i = start; i < lines.length; i++) {
    const line = lines[i];
    if (/^```/.test(line)) { inCode = !inCode; continue; }
    if (inCode) continue;
    const m = line.match(/^(#{1,6})\s+(.*)$/);
    if (!m) continue;
    all.push({ level: m[1].length, text: m[2].trim(), line: i, id: slug(headingPlain(m[2].trim())) });
  }
  for (let k = 0; k < all.length; k++) {
    all[k].end = lines.length;
    for (let j = k + 1; j < all.length; j++) if (all[j].level <= all[k].level) { all[k].end = all[j].line; break; }
  }
  // разделы для мест дерева — заголовки второго и третьего уровня; у третьего — его раздел второго уровня
  const heads = [];
  let h2 = -1;
  for (const h of all) {
    if (h.level !== 2 && h.level !== 3) continue;
    if (h.level === 2) h2 = heads.length;
    heads.push({ ...h, norm: norm(h.text), parent: h.level === 2 ? null : h2 });
  }
  return { lines, heads, all };
}

// ── том ──────────────────────────────────────────────────────────────────────
function loadTome(quartz = QUARTZ) {
  const root = path.join(quartz, 'content', TOM_REL);
  if (!fs.existsSync(root)) throw new Error(`нет тома: ${root}`);
  const chapters = new Map();
  const parts = [];
  const byName = (a, b) => a.name.localeCompare(b.name, 'ru');
  const page = (rel, fallback) => {
    const text = fs.readFileSync(path.join(quartz, 'content', rel), 'utf8');
    return { rel, title: frontField(text, 'title') || fallback, ...readPage(text) };
  };
  for (const e of fs.readdirSync(root, { withFileTypes: true }).sort(byName)) {
    if (e.isFile() && /^00 .*\.md$/.test(e.name)) {
      const ch = { id: '00', part: 0, num: 0, ...page(`${TOM_REL}/${e.name}`, 'Методологическое введение') };
      chapters.set('00', ch);
      parts.push({ num: 0, roman: '00', title: ch.title, rel: null, chapters: [ch] });
    } else if (e.isDirectory()) {
      const m = e.name.match(/^(\d\d) (.*)$/);
      if (!m) continue;
      const num = +m[1];
      const dir = `${TOM_REL}/${e.name}`;
      const part = { num, roman: ROMAN[num], title: m[2], name: m[2], rel: null, chapters: [] };
      for (const f of fs.readdirSync(path.join(root, e.name), { withFileTypes: true }).sort(byName)) {
        if (!f.isFile() || !f.name.endsWith('.md')) continue;
        if (f.name === 'index.md') {
          part.rel = `${dir}/index.md`;
          part.title = frontField(fs.readFileSync(path.join(root, e.name, f.name), 'utf8'), 'title') || part.title;
          continue;
        }
        const mm = f.name.match(/^(\d\d) /);
        if (!mm) continue;
        const id = `${ROMAN[num]}.${+mm[1]}`;
        const ch = { id, part: num, num: +mm[1], ...page(`${dir}/${f.name}`, f.name.replace(/\.md$/, '')) };
        chapters.set(id, ch);
        part.chapters.push(ch);
      }
      parts.push(part);
    }
  }
  return { quartz, chapters, parts };
}

// Языконезависимые метки собственного текста раздела (от его заголовка до следующего заголовка любого уровня):
// файлы X.v, код в обратных кавычках, метки сносок, формулы, числа — по ним русский раздел узнаёт свой перевод.
function sectionMarks(lines, h, all) {
  const next = all.find((x) => x.line > h.line);
  const text = lines.slice(h.line + 1, next ? next.line : lines.length).join('\n');
  const marks = new Set();
  for (const m of text.matchAll(/[A-Za-z_][\w']*\.v\b/g)) marks.add(`v:${m[0]}`);
  for (const m of text.matchAll(/`([^`\n]+)`/g)) marks.add(`c:${m[1].trim()}`);
  for (const m of text.matchAll(/\[\^([^\]\s]+)\]/g)) marks.add(`f:${m[1]}`);
  for (const m of text.matchAll(/\$([^$\n]+)\$/g)) marks.add(`m:${m[1].replace(/\s+/g, '')}`);
  for (const m of text.matchAll(/\b\d+(?:[.,/]\d+)*\b/g)) marks.add(`n:${m[0]}`);
  return marks;
}
// Пары разделов главы: idx[i] — номер английского раздела для русского heads[i] или -1. Английский том — перевод
// русского; глава, дописанная по-русски после перевода, получает разделы без пары. Выравнивание: пара — только
// заголовки одного уровня (вес 1 + сходство меток по Жаккару), пропуск — 0; из равных по числу пар вариантов
// побеждает тот, где тексты разделов сходятся по меткам. Совпал строй заголовков целиком — пары по порядку.
function alignHeads(ru, en) {
  const n = ru.heads.length, m = en.heads.length;
  if (n === m && ru.heads.every((h, i) => h.level === en.heads[i].level)) return ru.heads.map((h, i) => i);
  const A = ru.heads.map((h) => sectionMarks(ru.lines, h, ru.all));
  const B = en.heads.map((h) => sectionMarks(en.lines, h, en.all));
  const sim = (a, b) => {
    let k = 0;
    for (const x of a) if (b.has(x)) k++;
    return a.size + b.size - k ? k / (a.size + b.size - k) : 0;
  };
  const best = Array.from({ length: n + 1 }, () => new Float64Array(m + 1));
  const step = Array.from({ length: n + 1 }, () => new Uint8Array(m + 1)); // 1 — пара, 2 — пропуск русского, 3 — английского
  for (let i = 1; i <= n; i++) step[i][0] = 2;
  for (let j = 1; j <= m; j++) step[0][j] = 3;
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= m; j++) {
      let b = best[i - 1][j], s = 2;
      if (best[i][j - 1] > b) { b = best[i][j - 1]; s = 3; }
      if (ru.heads[i - 1].level === en.heads[j - 1].level) {
        const w = best[i - 1][j - 1] + 1 + sim(A[i - 1], B[j - 1]);
        if (w > b) { b = w; s = 1; }
      }
      best[i][j] = b;
      step[i][j] = s;
    }
  }
  const idx = new Array(n).fill(-1);
  for (let i = n, j = m; i > 0 || j > 0;) {
    const s = step[i][j];
    if (s === 1) { idx[i - 1] = j - 1; i--; j--; } else if (s === 2) i--; else j--;
  }
  return idx;
}

// Английские пары страниц тома (по translationOf). У главы — ch.en = { rel, title, heads, all, lines, idx, map, full }:
// idx[i] — номер английского раздела для русского heads[i] (-1 — пары нет: раздел дописан после перевода),
// map[i] — сам английский заголовок или null, full — пары есть у всех разделов, и лишних английских нет.
function attachEnglish(tome) {
  const root = path.join(tome.quartz, 'content-en', TOM_EN_REL);
  if (!fs.existsSync(root)) return { pages: 0, matched: 0 };
  const walk = (d) => fs.readdirSync(d, { withFileTypes: true }).flatMap((e) => (e.isDirectory()
    ? walk(path.join(d, e.name)) : e.name.endsWith('.md') ? [path.join(d, e.name)] : []));
  const byRu = new Map();
  for (const abs of walk(root)) {
    const text = fs.readFileSync(abs, 'utf8');
    const of = frontField(text, 'translationOf');
    if (!of) continue;
    const rel = posix(path.relative(path.join(tome.quartz, 'content-en'), abs));
    byRu.set(of, { rel, title: frontField(text, 'title') || '', text });
  }
  let pages = 0, matched = 0, unpaired = 0;
  for (const ch of tome.chapters.values()) {
    const e = byRu.get(ch.rel);
    if (!e) continue;
    const pg = readPage(e.text);
    const idx = alignHeads(ch, pg);
    const full = pg.heads.length === ch.heads.length && idx.every((j) => j >= 0);
    ch.en = { rel: e.rel, title: e.title, status: frontField(e.text, 'status') || '', heads: pg.heads, all: pg.all,
      lines: pg.lines, idx, map: idx.map((j) => (j >= 0 ? pg.heads[j] : null)), full };
    pages++;
    if (full) matched++;
    unpaired += idx.filter((j) => j < 0).length;
  }
  for (const part of tome.parts) {
    const e = part.rel ? byRu.get(part.rel) : null;
    if (e) part.en = { rel: e.rel, title: e.title };
  }
  return { pages, matched, unpaired };
}

// ── дерево раздела ───────────────────────────────────────────────────────────
function parseRef(ref) {
  const m = String(ref).trim().match(/^(00|[IVX]+\.\d+)(?:\s+§\s*(.+))?$/);
  return m ? { ch: m[1], sec: m[2] ? m[2].trim() : null } : null;
}

// Узлы — как у cards.parseTaxonomy (tag, slug, title, about, parent, sub); у каждого ещё name, path и items —
// подтемы { name, en, refs, node, path, n }.
function loadTaxonomy(repo, reserved = []) {
  const file = path.join(repo, TAXONOMY);
  if (!fs.existsSync(file)) throw new Error(`нет ${TAXONOMY} в ${repo}`);
  const text = fs.readFileSync(file, 'utf8');
  const tax = cards.parseTaxonomy(text, reserved);
  let raw = null;
  try { raw = YAML.parse(text); } catch (e) { /* ошибку уже записал parseTaxonomy */ }
  const list = Array.isArray(raw) ? raw : (raw && raw.directions) || [];
  const outside = raw && !Array.isArray(raw) && Array.isArray(raw.outside) ? raw.outside.map(String) : [];
  const rawByTag = new Map();
  const walk = (x) => {
    if (!x || typeof x !== 'object') return;
    rawByTag.set(String(x.tag || '').replace(/^#/, '').toLowerCase(), x);
    if (Array.isArray(x.sub)) x.sub.forEach(walk);
  };
  list.forEach(walk);
  const errors = [...tax.errors];
  for (const n of tax.all) {
    n.name = n.title.ru || n.tag;
    n.path = cards.ancestry(n).map((a) => a.title.ru || a.tag);
    const x = rawByTag.get(n.tag.toLowerCase());
    // deep: true у направления — его темы получают свои страницы с текстом разделов тома (разборка тома)
    n.deep = !!(x && x.deep === true);
    if (x && x.deep !== undefined && typeof x.deep !== 'boolean') errors.push(`#${n.tag}: deep — true или false`);
    if (n.deep && n.parent) errors.push(`#${n.tag}: deep ставится у направления (узла верхнего уровня)`);
    const items = x && x.items;
    if (items !== undefined && !Array.isArray(items)) errors.push(`#${n.tag}: items — список подтем`);
    n.items = (Array.isArray(items) ? items : []).map((it, k) => {
      const o = it && typeof it === 'object' ? it : {};
      const name = o.ru === undefined ? '' : String(o.ru).trim();
      const leaf = { name, en: o.en === undefined ? '' : String(o.en).trim(), refs: Array.isArray(o.tom) ? o.tom.map(String) : [],
        node: n, path: [...n.path, name], n: k + 1 };
      const where = `#${n.tag}, подтема ${k + 1}${name ? ` «${name}»` : ''}`;
      if (!name) errors.push(`${where}: нет ru`);
      if (!leaf.en) errors.push(`${where}: нет en`);
      if (!leaf.refs.length) errors.push(`${where}: нет мест в томе (tom)`);
      return leaf;
    });
  }
  return { roots: tax.directions, all: tax.all, byTag: tax.byTag, outside, errors };
}
const leaves = (n) => [...n.items, ...n.sub.flatMap(leaves)];

// Места подтем в томе: leaf.places = [{ ch, whole, idx }]; cites — по главам, для покрытия и списка тем.
function resolvePlaces(tree, tome) {
  const errors = [];
  const cites = new Map(); // id главы -> [{ leaf | null, whole, idx }]
  const add = (id, entry) => { if (!cites.has(id)) cites.set(id, []); cites.get(id).push(entry); };
  const one = (ref, leaf) => {
    const r = parseRef(ref);
    const where = leaf ? `«${leaf.path.join(' › ')}»` : 'outside';
    if (!r) { errors.push(`${where}: место «${ref}» записано не по форме (IV.4 или IV.4 §Начало заголовка)`); return null; }
    const ch = tome.chapters.get(r.ch);
    if (!ch) { errors.push(`${where}: в томе нет главы ${r.ch}`); return null; }
    if (!r.sec) { const e = { leaf, ch, whole: true, idx: [] }; add(r.ch, e); return e; }
    const key = norm(r.sec);
    const idx = ch.heads.map((h, i) => (h.norm.startsWith(key) ? i : -1)).filter((i) => i >= 0);
    if (!idx.length) { errors.push(`${where}: в главе ${r.ch} нет заголовка, начинающегося с «${r.sec}»`); return null; }
    const e = { leaf, ch, whole: false, idx };
    add(r.ch, e);
    return e;
  };
  for (const leaf of tree.roots.flatMap(leaves)) leaf.places = leaf.refs.map((ref) => one(ref, leaf)).filter(Boolean);
  for (const ref of tree.outside) one(ref, null);
  return { errors, cites };
}

function coverage(tome, cites) {
  const rows = [];
  let h2all = 0, h2in = 0, h2out = 0, chIn = 0;
  for (const ch of tome.chapters.values()) {
    const list = cites.get(ch.id) || [];
    const whole = list.some((c) => c.whole && c.leaf);
    const covered = new Set(), outside = new Set();
    for (const c of list) for (const i of c.idx) (c.leaf ? covered : outside).add(i);
    const subst = ch.heads.map((h, i) => ({ h, i })).filter((x) => x.h.level === 2 && !FRAME.test(x.h.norm));
    const missing = whole ? [] : subst.filter((x) => !covered.has(x.i) && !outside.has(x.i));
    h2all += subst.length;
    h2out += subst.filter((x) => outside.has(x.i)).length;
    h2in += whole ? subst.length : subst.filter((x) => covered.has(x.i)).length;
    if (list.some((c) => c.leaf)) chIn++;
    rows.push({ ch, whole, missing, cited: list.some((c) => c.leaf) });
  }
  return { rows, h2all, h2in, h2out, chIn };
}

// ── текст разделов: разборка тома по темам ───────────────────────────────────
// Конец текста главы — разделитель «---» перед сносками и строками «Часть: … · Том: …», «Навигация: …»
// (или первая строка определения сноски). Раздел, который стоит в главе последним, кончается здесь.
const TAIL = /^(\[\^[^\]]+\]:|(Часть|Part|Навигация|Navigation|Том|Volume):\s)/;
function bodyEnd(lines, from = 0) {
  for (let i = from; i < lines.length; i++) {
    if (/^\[\^[^\]]+\]:/.test(lines[i])) return i;
    if (lines[i].trim() !== '---') continue;
    let j = i + 1;
    while (j < lines.length && !lines[j].trim()) j++;
    if (j >= lines.length || TAIL.test(lines[j])) return i;
  }
  return lines.length;
}
// Строки раздела heads[i] страницы pg (readPage): от заголовка до конца раздела, не дальше конца текста главы.
function sectionLines(pg, i) {
  const h = pg.heads[i];
  const stop = Math.min(h.end, bodyEnd(pg.lines, h.line + 1));
  const out = pg.lines.slice(h.line, stop);
  while (out.length && !out[out.length - 1].trim()) out.pop();
  return out;
}
// Сноски страницы: метка → строки определения (первая — без «[^метка]: »; продолжения — строки с отступом).
function footnoteDefs(lines) {
  const defs = new Map();
  let cur = null;
  for (const line of lines) {
    const m = line.match(/^\[\^([^\]]+)\]:\s?(.*)$/);
    if (m) { cur = [m[2]]; defs.set(m[1], cur); continue; }
    if (!cur) continue;
    if (!line.trim() || /^( {2,}|\t)\S/.test(line)) { cur.push(line); continue; }
    cur = null;
  }
  for (const v of defs.values()) while (v.length && !v[v.length - 1].trim()) v.pop();
  return defs;
}
// Разбор E/R/R в главе — раздел второго уровня «E/R/R-разбор …» («E/R/R Analysis …»).
const ERR_HEAD = /^e\/r\/r/;

// ── файлы формализации в главах ──────────────────────────────────────────────
const esc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
function occurrences(lines, name) {
  const re = new RegExp(`(?<![A-Za-z0-9_'])${esc(name)}(?![A-Za-z0-9_'])`);
  const out = [];
  lines.forEach((l, i) => { if (re.test(l)) out.push(i); });
  return out;
}

function gitShow(repo, ref, file) {
  try {
    return execFileSync('git', ['-C', repo, 'show', `${ref}:${file}`], { maxBuffer: 512 << 20, stdio: ['ignore', 'pipe', 'ignore'] }).toString('utf8');
  } catch (e) { return null; }
}

// Отметки «строка главы → файл»: ch.marks = [{ line, file, src }], line = -1 — файл главы без места в тексте.
// files — пути файлов сборки, на которые можно сослаться (у базы — файлы ветки main).
function attachCitations(repo, tome, files) {
  const known = new Set(files);
  const byBase = new Map();
  for (const f of files) {
    const b = path.posix.basename(f).toLowerCase();
    if (!byBase.has(b)) byBase.set(b, []);
    byBase.get(b).push(f);
  }
  const resolveName = (tok) => {
    const t = tok.toLowerCase();
    const cands = byBase.get(path.posix.basename(t)) || [];
    const hit = t.includes('/') ? cands.filter((f) => f.toLowerCase().endsWith(t)) : cands;
    return hit.length === 1 ? hit[0] : null;
  };
  const stats = { ledger: 0, located: 0, chapterOnly: 0, notInBuild: new Set(), noChapter: 0, scan: 0, ledgerMissing: false };
  for (const ch of tome.chapters.values()) ch.marks = [];
  const byRel = new Map([...tome.chapters.values()].map((ch) => [ch.rel.slice(TOM_REL.length + 1), ch]));

  const raw = gitShow(repo, 'HEAD', LEDGER);
  let ledger = [];
  if (raw === null) stats.ledgerMissing = true;
  else { try { ledger = JSON.parse(raw); } catch (e) { stats.ledgerMissing = true; } }
  const occCache = new Map();
  const occ = (ch, name) => {
    const k = `${ch.id}\u0001${name}`;
    if (!occCache.has(k)) occCache.set(k, occurrences(ch.lines, name));
    return occCache.get(k);
  };
  for (const r of ledger) {
    if (!r || !r.file) continue;
    if (!known.has(r.file)) { stats.notInBuild.add(r.file); continue; }
    const ch = byRel.get(r.chapter);
    if (!ch) { stats.noChapter++; continue; }
    stats.ledger++;
    const at = Number.isInteger(r.line) ? r.line - 1 : -1;
    const base = path.posix.basename(r.file);
    const names = [r.theorem, base, base.replace(/\.v$/, '')].filter((x) => x && String(x).length >= 3).map(String);
    let lines = null;
    for (const name of names) {
      const o = occ(ch, name);
      if (o.includes(at)) { lines = [at]; break; }
      if (o.length && !lines) lines = o;
    }
    if (lines) { stats.located++; for (const l of lines) ch.marks.push({ line: l, file: r.file, src: 'ledger' }); }
    else { stats.chapterOnly++; ch.marks.push({ line: -1, file: r.file, src: 'ledger' }); }
  }
  // упоминания в тексте: `X.v` или путь …/X.v, `Модуль` в обратных кавычках, From ToS Require Import a.b.C
  for (const ch of tome.chapters.values()) {
    ch.lines.forEach((line, i) => {
      const toks = [...line.matchAll(/[A-Za-z0-9_/]*[A-Za-z0-9_]\.v\b/g)].map((m) => m[0])
        .concat([...line.matchAll(/`([A-Z][A-Za-z0-9_]*)`/g)].map((m) => `${m[1]}.v`))
        .concat([...line.matchAll(/Require\s+(?:Import|Export)\s+([A-Za-z0-9_.\s]+)/g)]
          .flatMap((m) => m[1].trim().split(/\s+/)).filter((x) => x.includes('.')).map((x) => `${x.replace(/\./g, '/')}.v`));
      for (const t of toks) {
        const f = resolveName(t);
        if (f) { ch.marks.push({ line: i, file: f, src: 'scan' }); stats.scan++; }
      }
    });
  }
  // Сноски: том называет файлы и утверждения в сносках, а определения сносок стоят в конце главы. Файл, названный
  // в определении сноски, относится к строкам текста, где на эту сноску ссылаются ([^3]), — к их разделам.
  stats.viaFootnote = 0;
  for (const ch of tome.chapters.values()) {
    const fn = footnoteLines(ch.lines);
    if (!fn.size) continue;
    const owner = (line) => { for (const f of fn.values()) if (line >= f.start && line < f.end) return f; return null; };
    ch.marks = ch.marks.flatMap((m) => {
      const f = m.line >= 0 ? owner(m.line) : null;
      if (!f || !f.refs.length) return [m];
      stats.viaFootnote++;
      return f.refs.map((l) => ({ ...m, line: l, via: 'footnote' }));
    });
  }
  stats.notInBuild = stats.notInBuild.size;
  return stats;
}
// Сноски главы: метка → { start, end — строки определения; refs — строки текста со ссылкой на сноску }.
function footnoteLines(lines) {
  const out = new Map();
  const inDef = new Set();
  let cur = null;
  lines.forEach((line, i) => {
    const m = line.match(/^\[\^([^\]]+)\]:/);
    if (m) { cur = { start: i, end: i + 1, refs: [] }; out.set(m[1], cur); inDef.add(i); return; }
    if (cur && /^( {2,}|\t)\S/.test(line)) { cur.end = i + 1; inDef.add(i); return; }
    if (cur && !line.trim()) return;
    cur = null;
  });
  lines.forEach((line, i) => {
    if (inDef.has(i)) return;
    for (const m of line.matchAll(/\[\^([^\]\s]+)\]/g)) {
      const f = out.get(m[1]);
      if (f && !f.refs.includes(i)) f.refs.push(i);
    }
  });
  return out;
}

// Файлы места — точные: вся глава — все отметки главы; раздел — отметки внутри его строк (у раздела второго уровня —
// вместе с подразделами).
function placeFiles(place) {
  const ch = place.ch;
  if (!ch.marks) return [];
  if (place.whole) return [...new Set(ch.marks.map((m) => m.file))];
  const ranges = place.idx.map((i) => [ch.heads[i].line, ch.heads[i].end]);
  return [...new Set(ch.marks.filter((m) => m.line >= 0 && ranges.some(([a, b]) => m.line >= a && m.line < b)).map((m) => m.file))];
}
// Общие файлы главы: отметки вне разделов, взятых в дерево (итоговые разделы, «E/R/R-разбор», обрамление, вводные
// строки), и отметки ведомости без места в тексте. Глава называет такие файлы целиком, не отдельной подтеме.
function chapterCommonFiles(ch, cites) {
  if (!ch.marks) return [];
  if (ch.common) return ch.common;
  const ranges = [];
  for (const c of cites.get(ch.id) || []) {
    if (!c.leaf) continue;
    if (c.whole) { ch.common = []; return ch.common; }
    for (const i of c.idx) ranges.push([ch.heads[i].line, ch.heads[i].end]);
  }
  ch.common = [...new Set(ch.marks.filter((m) => m.line < 0 || !ranges.some(([a, b]) => m.line >= a && m.line < b)).map((m) => m.file))];
  return ch.common;
}
// Домашние темы главы — узлы, чьи подтемы занимают в главе больше всего строк (при равенстве — все равные). Общие
// файлы главы достаются только им: тема, взявшая из главы один раздел, общих файлов главы не получает.
function chapterHomes(ch, cites) {
  if (ch.homes) return ch.homes;
  const share = new Map();
  for (const c of cites.get(ch.id) || []) {
    if (!c.leaf) continue;
    const lines = new Set();
    if (c.whole) for (let i = 0; i < ch.lines.length; i++) lines.add(i);
    else for (const i of c.idx) for (let l = ch.heads[i].line; l < ch.heads[i].end; l++) lines.add(l);
    const n = c.leaf.node;
    if (!share.has(n)) share.set(n, new Set());
    for (const l of lines) share.get(n).add(l);
  }
  const max = Math.max(0, ...[...share.values()].map((s) => s.size));
  ch.homes = new Set([...share].filter(([, s]) => max && s.size === max).map(([n]) => n));
  return ch.homes;
}
const cmpPath = (a, b) => a.localeCompare(b, 'en', { sensitivity: 'base', numeric: true });
// точные файлы подтемы — из её разделов
function leafFiles(leaf) { return [...new Set(leaf.places.flatMap(placeFiles))].sort(cmpPath); }
// Файлы узла: точные файлы подтем поддерева; с cites — ещё общие файлы глав, где узел (или узел поддерева) — домашняя тема.
function nodeFiles(node, cites) {
  const out = new Set(leaves(node).flatMap(leafFiles));
  if (cites) {
    const sub = new Set(cards.subtree(node).map((x) => x.tag));
    const chs = new Set(leaves(node).flatMap((l) => l.places.map((p) => p.ch)));
    for (const ch of chs) if ([...chapterHomes(ch, cites)].some((h) => sub.has(h.tag))) for (const f of chapterCommonFiles(ch, cites)) out.add(f);
  }
  return [...out].sort(cmpPath);
}

// Метки направлений, которые том даёт файлам: файл → метки тем (узлов с подтемами), к которым его относит том —
// точной ссылкой из раздела подтемы или общим файлом главы, где тема домашняя.
function tomeTagsByFile(tree, cites) {
  const out = new Map();
  for (const n of tree.all) {
    if (!n.items.length) continue;
    const own = { ...n, sub: [] };
    for (const f of nodeFiles(own, cites)) {
      if (!out.has(f)) out.set(f, []);
      if (!out.get(f).includes(n.tag)) out.get(f).push(n.tag);
    }
  }
  return out;
}

// Всё сразу: том, английские пары, дерево, места, файлы. files — пути файлов сборки (null — из _CoqProject репозитория).
function loadAll(repo, { quartz = QUARTZ, files = null, reserved = [] } = {}) {
  const tome = loadTome(quartz);
  const en = attachEnglish(tome);
  const tree = loadTaxonomy(repo, reserved);
  const placed = resolvePlaces(tree, tome);
  let list = files;
  if (!list) {
    const proj = path.join(repo, '_CoqProject');
    list = fs.existsSync(proj) ? fs.readFileSync(proj, 'utf8').split(/\r?\n/).map((l) => l.trim()).filter((l) => l.endsWith('.v')) : [];
  }
  const cit = attachCitations(repo, tome, list);
  return { tome, en, tree, errors: [...tree.errors, ...placed.errors], cites: placed.cites, citations: cit };
}

module.exports = {
  QUARTZ, TOM_REL, TOM_EN_REL, TAXONOMY, LEDGER, ROMAN, FRAME, norm, pretty, frontField, slugSeg, pageSlug, pageUrl,
  ghSlug, makeSlugger, headingPlain, readPage, loadTome, attachEnglish, parseRef, loadTaxonomy, leaves, resolvePlaces,
  coverage, attachCitations, placeFiles, chapterCommonFiles, chapterHomes, leafFiles, nodeFiles, tomeTagsByFile, loadAll, cmpPath,
  bodyEnd, sectionLines, footnoteDefs, ERR_HEAD,
};
