// branches.cjs — ветки сайта с меню раздела и общая база формализации (слово автора 09.12.2026: 35–38 «Все А»).
//
// База формализации одна на все ветки: адрес /db/ (content/db, content-en/db; пишет math-cards.cjs build).
// Карточки файлов — /db/src/…, страницы папок кода — /db/<папка>/, направления базы — по веткам:
//   /db/math/<slug>  — дерево site/math/taxonomy.yaml (направления и темы тома «Математика»);
//   /db/logic/<slug> — срез «Логики» по таблице законов (site/logic/taxonomy.yaml, раздел db).
// У каждой ветки и у базы — своё меню раздела /<ветка>/menu.json (формат section-menu/1, site/math/MENU.md);
// их список — /menus.json (section-menus/1): по нему меню раздела рисует тема на проде (nav.js) и наш клиент в DEV.
// Кто пишет меню: /math/ — topics.cjs build, остальные ветки (их описания — site/<ветка>/taxonomy.yaml) и список
// /menus.json — branch.cjs build, /db/ — math-cards.cjs build. Ветки направлений вынесены 09.12.2026 (слово автора:
// «теперь шаг за шагом остальные направления»): /logic/, /metaphysics/, /theory-of-systems/, /epistemology/,
// /ethics/, /architecture-of-reasoning/, /social-systems/.
'use strict';
const fs = require('fs');
const path = require('path');
// tome.cjs берётся при вызове menuKit: этот модуль читают cards.cjs и render.cjs, а tome.cjs сам читает cards.cjs
const tomeLib = () => require('./tome.cjs');

const QUARTZ = path.resolve(__dirname, '..', '..');
const DB = 'db';
const BRANCHES = [
  { slug: 'math', title: { ru: 'Математика', en: 'Mathematics' }, menuBy: 'tools/math/topics.cjs build' },
  { slug: 'logic', title: { ru: 'Логика', en: 'Logic' }, menuBy: 'tools/math/branch.cjs build' },
  { slug: 'metaphysics', title: { ru: 'Метафизика', en: 'Metaphysics' }, menuBy: 'tools/math/branch.cjs build' },
  { slug: 'theory-of-systems', title: { ru: 'Теория Систем', en: 'Theory of Systems' }, menuBy: 'tools/math/branch.cjs build' },
  { slug: 'epistemology', title: { ru: 'Эпистемология', en: 'Epistemology' }, menuBy: 'tools/math/branch.cjs build' },
  { slug: 'ethics', title: { ru: 'Этика', en: 'Ethics' }, menuBy: 'tools/math/branch.cjs build' },
  { slug: 'architecture-of-reasoning', title: { ru: 'Архитектура Рассуждения', en: 'Architecture of Reasoning' }, menuBy: 'tools/math/branch.cjs build' },
  { slug: 'social-systems', title: { ru: 'Социальные Системы', en: 'Social Systems' }, menuBy: 'tools/math/branch.cjs build' },
];
const SECTIONS = [...BRANCHES,
  { slug: DB, title: { ru: 'База формализации', en: 'Formalization database' }, menuBy: 'tools/math/math-cards.cjs build' }];
const MENUS = 'content/menus.json';
// таблица адресов прода (regulus_app/scripts/slugs_en.tsv): русская сборка прода — транслит и эта таблица
const DEFAULT_SLUGS = path.resolve(QUARTZ, '..', 'OneDrive', 'Desktop', 'regulus_app', 'scripts', 'slugs_en.tsv');
const MENU_NOTE = 'url — адрес русской страницы на проде (транслит и slugs_en.tsv), url_en — английской; url_dev — адрес '
  + 'русской страницы в копии DEV, когда он отличается от url (тема его не читает); items — вложенные пункты.';

// ── адреса прода ─────────────────────────────────────────────────────────────
// Русская сборка — транслит и таблица slugs_en.tsv по сегментам пути, якорь — только транслит (как web_translit.py
// в regulus_app); английская — «/en» и слаг английской страницы.
const TRANSLIT = { а: 'a', б: 'b', в: 'v', г: 'g', д: 'd', е: 'e', ё: 'yo', ж: 'zh', з: 'z', и: 'i', й: 'y', к: 'k', л: 'l',
  м: 'm', н: 'n', о: 'o', п: 'p', р: 'r', с: 's', т: 't', у: 'u', ф: 'f', х: 'h', ц: 'ts', ч: 'ch', ш: 'sh', щ: 'sch', ъ: '',
  ы: 'y', ь: '', э: 'e', ю: 'yu', я: 'ya', і: 'i', ї: 'yi', є: 'ye', ґ: 'g' };
function translit(s) {
  return [...String(s)].map((c) => {
    const low = c.toLowerCase();
    if (!(low in TRANSLIT)) return c;
    const t = TRANSLIT[low];
    return c !== low && t ? t[0].toUpperCase() + t.slice(1) : t;
  }).join('');
}
function loadSlugMap(file) {
  const map = new Map();
  if (!file || !fs.existsSync(file)) return null;
  for (const line of fs.readFileSync(file, 'utf8').split(/\r?\n/)) {
    if (!line.trim() || line.startsWith('#')) continue;
    const [k, v] = line.split('\t');
    if (k && v && k.trim() && v.trim()) map.set(k.trim(), v.trim());
  }
  return map;
}
function makeProdUrl(slugMap, unmapped) {
  const seg = (s) => {
    const t = translit(s);
    if (t === s) return s;
    const en = slugMap && slugMap.get(t.toLowerCase());
    if (!en) { unmapped.add(t); return t; }
    return en;
  };
  return (url) => {
    const [p, frag] = url.split('#');
    return p.split('/').map(seg).join('/') + (frag !== undefined ? `#${translit(frag)}` : '');
  };
}

// Набор для меню раздела: адреса страниц (rel — путь от content/ или content-en/) и пункт меню.
// Русский адрес — пара: на проде (транслит и slugs_en.tsv) и в копии DEV (адрес страницы Quartz, кириллица как есть);
// url_dev пишется, только когда отличается от url: им рисует дерево наш клиентский код в DEV (решение 31-А), тема его
// не читает. finish() добавляет в warnings сегменты без записи в slugs_en.tsv.
function menuKit(slugsFile, warnings) {
  const T = tomeLib();
  const unmapped = new Set();
  const slugMap = loadSlugMap(slugsFile);
  if (!slugMap) warnings.push(`таблица адресов прода не найдена (${slugsFile}): русские адреса в меню — транслит без неё`);
  const prod = makeProdUrl(slugMap, unmapped);
  const ruUrl = (rel, anchor) => {
    const dev = T.pageUrl(rel) + (anchor ? `#${anchor}` : '');
    return { prod: prod(dev), dev };
  };
  const enUrl = (rel, anchor) => `/en${T.pageUrl(rel)}${anchor ? `#${anchor}` : ''}`;
  const entry = (ru, en, url, url_en, items) => {
    const e = { ru, en, url: url ? url.prod : null, url_en };
    if (url && url.dev !== url.prod) e.url_dev = url.dev;
    if (items && items.length) e.items = items;
    return e;
  };
  const finish = () => {
    if (unmapped.size) warnings.push(`сегменты без записи в slugs_en.tsv (в проде станут транслитом): ${[...unmapped].join(', ')}`);
  };
  return { ruUrl, enUrl, entry, finish };
}

// Меню раздела целиком (section-menu/1); hubRel — страница обзора ветки (её адрес — адрес меню).
function menuData(kit, { section, source, title, hubRel, groups }) {
  return {
    format: 'section-menu/1',
    section,
    source,
    note: MENU_NOTE,
    title,
    url: kit.ruUrl(hubRel).prod,
    url_en: kit.enUrl(hubRel),
    groups,
  };
}

// Список меню разделов /menus.json: страница, чей адрес начинается с prefix (русская) или prefix_en (английская),
// берёт меню menu. Адреса веток латиницей — на проде и в DEV одни и те же.
function menusJson() {
  return `${JSON.stringify({
    format: 'section-menus/1',
    source: 'tools/math/branches.cjs (пишет tools/math/branch.cjs build)',
    note: 'Страница, чей путь начинается с prefix (русская сборка) или prefix_en (английская), рисует меню раздела по файлу menu (формат section-menu/1, site/math/MENU.md).',
    sections: SECTIONS.map((s) => ({ section: s.slug, ru: s.title.ru, en: s.title.en, prefix: `/${s.slug}`, prefix_en: `/en/${s.slug}`, menu: `/${s.slug}/menu.json` })),
  }, null, 2)}\n`;
}

module.exports = { QUARTZ, DB, BRANCHES, SECTIONS, MENUS, DEFAULT_SLUGS, MENU_NOTE, translit, loadSlugMap, makeProdUrl, menuKit, menuData, menusJson };
