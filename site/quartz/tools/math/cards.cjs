// cards.cjs — источники раздела /math/ в репозитории формализации (папка site/math/): карточки файлов
// (cards/<путь файла>.v.md), направления (taxonomy.yaml), главная (home.ru.md, home.en.md).
// Разбор и проверка по стандарту карточки (site/math/README.md); страниц не пишет.
'use strict';
const YAML = require('yaml');

// Разделы карточки: заголовок второго уровня -> язык и поле.
const SECTIONS = {
  ru: { about: 'О чём файл', highlights: 'Главное', zfc: 'Разница с ZFC', uq: 'Уникальность' },
  en: { about: 'About the file', highlights: 'Highlights', zfc: 'Difference from ZFC', uq: 'Uniqueness' },
};
// Оценка уникальности в карточке (поле uniqueness, решение автора 27-А): score 0–5 и вид новизны — ключи шкалы
// аналитической базы (docs/database/README.md); слова на сайте — uniqueness.cjs KINDS.
const UQ_KINDS = ['new-theorem', 'synthesis+observation', 'synthesis', 'new-framing', 'methods', 'exposition', 'infrastructure'];
const normHead = (s) => String(s).trim().toLowerCase().replace(/ё/g, 'е').replace(/\s+/g, ' ');
const SECTION_KEYS = new Map();
for (const lang of Object.keys(SECTIONS)) {
  for (const [key, title] of Object.entries(SECTIONS[lang])) SECTION_KEYS.set(normHead(title), { lang, key });
}

const STATUSES = ['draft', 'audited'];
const SHA_RE = /^[0-9a-f]{40}$/;
const DATE_RE = /^\d{4}-\d{2}-\d{2}$/;
const TAG_RE = /^[A-Za-z][A-Za-z0-9]*$/;
const SLUG_RE = /^[a-z0-9]+(?:-[a-z0-9]+)*$/;
const SUMMARY_MAX = 300;

const str = (v) => (v == null ? '' : v instanceof Date ? v.toISOString().slice(0, 10) : String(v).trim());
const stripComments = (s) => s.replace(/<!--[\s\S]*?-->/g, '').trim();

function splitFrontmatter(text) {
  text = String(text).replace(/^﻿/, '').replace(/\r\n?/g, '\n');
  const m = text.match(/^---\n([\s\S]*?)\n---[ \t]*(?:\n|$)/);
  if (!m) return { fmText: null, body: text };
  return { fmText: m[1], body: text.slice(m[0].length) };
}

// Тело по заголовкам «## …»; заголовки внутри блоков кода (``` или ~~~) не считаются.
function splitSections(body) {
  const parts = [{ head: null, lines: [] }];
  let fence = null;
  for (const line of body.split('\n')) {
    const f = line.match(/^ {0,3}(`{3,}|~{3,})/);
    if (fence) {
      if (f && f[1][0] === fence[0] && f[1].length >= fence.length && line.trim() === f[1]) fence = null;
      parts[parts.length - 1].lines.push(line);
      continue;
    }
    if (f) { fence = f[1]; parts[parts.length - 1].lines.push(line); continue; }
    const h = line.match(/^ {0,3}##[ \t]+(.+?)[ \t]*#*[ \t]*$/);
    if (h) { parts.push({ head: h[1].trim(), lines: [] }); continue; }
    parts[parts.length - 1].lines.push(line);
  }
  return parts;
}

function toList(v, name, errors) {
  if (v == null || v === '') return [];
  if (typeof v === 'string') return v.split(/[\s,]+/).filter(Boolean);
  if (Array.isArray(v)) return v.map(str).filter(Boolean);
  errors.push(`${name}: ожидается список`);
  return [];
}
// Имена с пробелами («Claude Opus 5.5»): строка делится только по запятой и точке с запятой.
function toNames(v, name, errors) {
  if (v == null || v === '') return [];
  if (typeof v === 'string') return v.split(/[,;]/).map((s) => s.trim()).filter(Boolean);
  if (Array.isArray(v)) return v.map(str).filter(Boolean);
  errors.push(`${name}: ожидается список имён`);
  return [];
}

// Карточка: text — содержимое файла, file — путь файла формализации (src/…/X.v).
function parseCard(text, file) {
  const errors = [];
  const warnings = [];
  const { fmText, body } = splitFrontmatter(text);
  let raw = {};
  if (fmText === null) errors.push('нет блока полей (--- … ---) в начале файла');
  else {
    try { raw = YAML.parse(fmText) || {}; } catch (e) { errors.push(`поля не разбираются: ${String(e.message).split('\n')[0]}`); }
  }
  if (typeof raw !== 'object' || Array.isArray(raw)) { errors.push('блок полей — не набор «имя: значение»'); raw = {}; }

  const fm = {
    file: str(raw.file),
    status: raw.status == null || raw.status === '' ? 'draft' : str(raw.status),
    title: str(raw.title), title_en: str(raw.title_en),
    summary: str(raw.summary), summary_en: str(raw.summary_en),
    tags: toList(raw.tags, 'tags', errors).map((t) => t.replace(/^#/, '')),
    key: toList(raw.key, 'key', errors),
    audit: null,
    uniqueness: null,
  };
  if (raw.uniqueness != null && raw.uniqueness !== '') {
    const u = raw.uniqueness;
    if (typeof u !== 'object' || Array.isArray(u)) errors.push('uniqueness: ожидаются поля score (0–5) и kind');
    else {
      const score = typeof u.score === 'string' && /^\d$/.test(u.score.trim()) ? Number(u.score) : u.score;
      const kind = str(u.kind);
      if (!Number.isInteger(score) || score < 0 || score > 5) errors.push(`uniqueness.score: «${str(u.score)}» — целое от 0 до 5`);
      if (!UQ_KINDS.includes(kind)) errors.push(`uniqueness.kind: «${kind}» — допустимо ${UQ_KINDS.join(', ')}`);
      if (Number.isInteger(score) && score >= 0 && score <= 5 && UQ_KINDS.includes(kind)) fm.uniqueness = { score, kind };
    }
  }
  if (!STATUSES.includes(fm.status)) errors.push(`status: «${fm.status}» — допустимо ${STATUSES.join(' или ')}`);
  if (raw.audit != null && raw.audit !== '') {
    const a = raw.audit;
    if (typeof a !== 'object' || Array.isArray(a)) errors.push('audit: ожидаются поля date, models, blob');
    else {
      if (typeof a.blob === 'number') errors.push('audit.blob: хэш прочитан как число — возьмите его в кавычки');
      // models — модель или группа моделей, проводивших аудит; прежнее поле by читается как одна модель
      const models = toNames(a.models != null ? a.models : a.by, 'audit.models', errors);
      fm.audit = { date: str(a.date), models, blob: str(a.blob).toLowerCase() };
    }
  }
  if (fm.status === 'audited') {
    if (!fm.audit || !SHA_RE.test(fm.audit.blob)) errors.push('audit.blob: нужен 40-значный хэш версии файла, по которой шёл аудит (ставит команда stamp)');
    if (!fm.audit || !DATE_RE.test(fm.audit.date)) errors.push('audit.date: нужна дата в виде ГГГГ-ММ-ДД');
    if (!fm.audit || !fm.audit.models.length) errors.push('audit.models: нужна модель или группа моделей, проводивших аудит (ставит команда stamp --model)');
  }

  const sections = { ru: {}, en: {} };
  const parts = splitSections(body);
  if (stripComments(parts[0].lines.join('\n'))) warnings.push('текст до первого раздела «## …» на сайт не выводится');
  for (const p of parts.slice(1)) {
    const k = SECTION_KEYS.get(normHead(p.head));
    if (!k) { errors.push(`раздел «## ${p.head}» не из стандарта карточки`); continue; }
    if (k.key in sections[k.lang]) { errors.push(`раздел «## ${p.head}» повторяется`); continue; }
    const content = stripComments(p.lines.join('\n'));
    sections[k.lang][k.key] = content;
    if (/^ {0,3}# /m.test(content.replace(/^(`{3,}|~{3,})[\s\S]*?^\1/gm, ''))) errors.push(`в разделе «## ${p.head}» заголовок первого уровня`);
  }
  for (const lang of Object.keys(sections)) {
    for (const k of Object.keys(sections[lang])) if (!sections[lang][k]) delete sections[lang][k];
  }
  return { file, fm, sections, errors, warnings };
}

// Проверка карточки против сборки: ctx = { entry (файл сборки или undefined), tax, ref }.
function validateCard(card, ctx) {
  const errors = [...card.errors];
  const warnings = [...card.warnings];
  const { fm, sections } = card;
  if (!ctx.entry) errors.push(`файла ${card.file} нет в сборке ветки ${ctx.ref} (_CoqProject)`);
  if (fm.file && fm.file !== card.file) errors.push(`file: «${fm.file}», а карточка лежит как ${card.file}`);
  for (const t of fm.tags) {
    if (!ctx.tax.byTag.has(t.toLowerCase())) errors.push(`tags: метки #${t} нет в taxonomy.yaml`);
  }
  if (ctx.entry && fm.key.length) {
    const names = new Set(ctx.entry.parsed.decls.map((d) => d.name));
    for (const k of fm.key) if (!names.has(k)) warnings.push(`key: «${k}» не найдено среди объявлений файла в ветке ${ctx.ref}`);
  }
  for (const [name, v] of [['summary', fm.summary], ['summary_en', fm.summary_en]]) {
    if (v.length > SUMMARY_MAX) warnings.push(`${name}: ${v.length} знаков — для таблиц и поиска лучше до ${SUMMARY_MAX}`);
  }
  if (fm.status === 'audited') {
    if (!sections.ru.about) errors.push(`status: audited, а раздел «## ${SECTIONS.ru.about}» пуст`);
    if (!fm.summary) errors.push('status: audited, а summary пусто');
    if (!sections.en.about) warnings.push(`раздела «## ${SECTIONS.en.about}» нет: английская карточка покажет «описание пока на русском»`);
    if (!fm.summary_en) warnings.push('summary_en пусто');
    if (!fm.uniqueness) warnings.push('uniqueness не задано: на сайте останется предварительная оценка аналитической базы');
    else if (!sections.ru.uq) warnings.push(`uniqueness задано, а раздел «## ${SECTIONS.ru.uq}» пуст: оценка без оснований`);
  }
  for (const lang of Object.keys(sections)) {
    for (const [k, text] of Object.entries(sections[lang])) {
      const plain = text.replace(/^(`{3,}|~{3,})[\s\S]*?^\1/gm, '').replace(/`[^`\n]*`/g, '');
      if (/(^|[\s(])#[A-Za-zА-Яа-яЁё]/.test(plain)) warnings.push(`раздел «${SECTIONS[lang][k]}»: «#слово» вне кода Quartz прочтёт как свою метку — метки ставятся в tags`);
      for (const e of cardLinkErrors(plain, ctx)) errors.push(`раздел «${SECTIONS[lang][k]}»: ${e}`);
    }
  }
  return { errors, warnings };
}

// Ссылки на другие карточки: [[db/<файл>.v.md|…]] (база формализации общая для разделов сайта — /db/, слово автора
// 36-А от 09.12.2026; до него — /math/db/). ctx.has(путь) — есть ли файл в сборке; ctx.roots — верхние папки кода
// (src, Architecture_of_Reasoning …).
function cardLinkErrors(text, ctx) {
  const out = [];
  for (const m of text.matchAll(/\[\[([^\]|#\n]+)/g)) {
    const t = m[1].trim().replace(/\\$/, '');
    if (/^db\//i.test(t)) {
      const p = t.slice('db/'.length).replace(/\.md$/i, '');
      if (/\.v$/i.test(p) && ctx.has && !ctx.has(p)) out.push(`[[${t}]] — файла ${p} нет в сборке ветки ${ctx.ref}`);
    } else if (/^math\/db\//i.test(t)) {
      out.push(`[[${t}]] — база формализации теперь на /db/: [[${t.slice('math/'.length)}]]`);
    } else if (/^math\//i.test(t) && ctx.roots && ctx.roots.has(t.slice('math/'.length).split('/')[0].toLowerCase())) {
      out.push(`[[${t}]] — карточки лежат в базе: [[db/${t.slice('math/'.length)}]]`);
    } else if (ctx.roots && ctx.roots.has(t.split('/')[0].toLowerCase())) {
      out.push(`[[${t}]] — карточки лежат в базе: [[db/${t}]]`);
    }
  }
  return out;
}

// Направления — дерево любой глубины: узел { tag, slug, title, about, parent, sub, depth }. Страница каждого узла —
// /db/math/<slug> на любой глубине: перенос узла под другого родителя адреса не меняет, поэтому slug уникален во всём
// дереве и не совпадает с папкой кода. all — все узлы в порядке обхода дерева (родитель раньше детей).
const MAX_DEPTH = 8;
function parseTaxonomy(text, reserved = []) {
  const errors = [];
  const byTag = new Map();
  const slugs = new Map();
  const all = [];
  let raw;
  try { raw = YAML.parse(String(text)) || []; } catch (e) { return { directions: [], byTag, all, errors: [`taxonomy.yaml не разбирается: ${String(e.message).split('\n')[0]}`] }; }
  const list = Array.isArray(raw) ? raw : raw.directions || [];
  const lang2 = (v) => (v && typeof v === 'object' ? { ru: str(v.ru), en: str(v.en) } : { ru: str(v), en: '' });
  const reservedSet = new Set(reserved.map((s) => s.toLowerCase()));
  function node(x, parent, depth) {
    if (!x || typeof x !== 'object') { errors.push('направление без полей'); return null; }
    const tag = str(x.tag).replace(/^#/, '');
    if (!TAG_RE.test(tag)) errors.push(`метка «${tag}»: латиница и цифры, слитно, с буквы (AI, DataCompression)`);
    const slug = str(x.slug) || tag.replace(/([a-z0-9])([A-Z])/g, '$1-$2').replace(/([A-Z])([A-Z][a-z])/g, '$1-$2').toLowerCase();
    if (!SLUG_RE.test(slug)) errors.push(`#${tag}: slug «${slug}» — строчная латиница, цифры, дефис`);
    if (reservedSet.has(slug)) errors.push(`#${tag}: slug «${slug}» занят (папка кода или служебная страница)`);
    if (byTag.has(tag.toLowerCase())) errors.push(`метка #${tag} повторяется`);
    if (slugs.has(slug)) errors.push(`slug «${slug}» повторяется (#${slugs.get(slug)} и #${tag})`);
    const n = { tag, slug, title: lang2(x.title), about: lang2(x.about), parent, sub: [], depth };
    if (!n.title.ru) errors.push(`#${tag}: нет title.ru`);
    if (!n.title.en) errors.push(`#${tag}: нет title.en`);
    byTag.set(tag.toLowerCase(), n);
    slugs.set(slug, tag);
    all.push(n);
    const sub = x.sub || [];
    if (!Array.isArray(sub)) errors.push(`#${tag}: sub — список под-направлений`);
    else if (sub.length && depth >= MAX_DEPTH) errors.push(`#${tag}: глубже ${MAX_DEPTH} уровней дерево не строится`);
    else for (const s of sub) { const c = node(s, n, depth + 1); if (c) n.sub.push(c); }
    return n;
  }
  if (!Array.isArray(list)) return { directions: [], byTag, all, errors: ['taxonomy.yaml: ожидается список направлений'] };
  const directions = list.map((x) => node(x, null, 1)).filter(Boolean);
  return { directions, byTag, all, errors };
}

// Цепочка узла от корня дерева до него самого и все узлы его поддерева (вместе с ним).
function ancestry(n) { const out = []; for (let x = n; x; x = x.parent) out.unshift(x); return out; }
function subtree(n) { return [n, ...n.sub.flatMap(subtree)]; }

// Главная раздела: поля title/description и текст с местами {{stats}} {{directions}} {{folders}} {{search}} {{legend}}.
function parseHome(text) {
  const { fmText, body } = splitFrontmatter(text);
  let fm = {};
  if (fmText !== null) { try { fm = YAML.parse(fmText) || {}; } catch (e) { fm = {}; } }
  return { fm: { title: str(fm.title), description: str(fm.description) }, body };
}

module.exports = { SECTIONS, UQ_KINDS, STATUSES, SHA_RE, DATE_RE, splitFrontmatter, splitSections, toNames, parseCard, validateCard, parseTaxonomy, ancestry, subtree, parseHome };
