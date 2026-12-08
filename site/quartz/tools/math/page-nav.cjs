// page-nav.cjs — строка разделов страницы (toc.cjs) на тех страницах ветки /math/, которые пишут не генераторы
// раздела: хаб /math/ и главы тома. Слово автора 23-А (08.12.2026): строка — как на карточках и страницах тем.
// Файлы тома не меняются (их ведёт чат аудита): строка вставляется в уже собранную страницу, сразу после сборки
// Quartz — вызов стоит в deploy.ps1 (русская сборка, public) и build-en.ps1 (английская, public/en).
// Пункты — заголовки второго уровня текста страницы; якоря — те, что поставил сам Quartz (взяты из собранной
// страницы), подписи — из заголовков Markdown (формулы знаками, как в toc.cjs). От адресов страниц ничего не
// зависит: на проде адреса английские (русская сборка — транслит и slugs_en.tsv, английская — под /en/), а якоря и
// ссылки на них web_translit.py переписывает одним и тем же транслитом.
// Страницы генераторов раздела (база /math/db/, направления, темы) несут строку сами и не трогаются; страница, где
// строка уже стоит, пропускается — повторный прогон ничего не меняет.
//
//   node tools/math/page-nav.cjs [--lang ru|en] [--public <папка сборки>] [--content <папка контента>] [--dry]
'use strict';
const fs = require('fs');
const path = require('path');
const { fromHtml } = require('hast-util-from-html');
const T = require('./tome.cjs');
const TOC = require('./toc.cjs');

const MARK = 'data-mc-page-nav';
const OWN = /data-mc-toc|data-mc-css|data-mc-boot/; // страница генератора раздела или строка уже стоит
const posix = (p) => p.split(path.sep).join('/');

function options() {
  const a = process.argv.slice(2);
  const get = (k, d) => { const i = a.indexOf(k); return i >= 0 && a[i + 1] ? a[i + 1] : d; };
  const lang = get('--lang', 'ru');
  if (!['ru', 'en'].includes(lang)) { console.error('page-nav: --lang ru | en'); process.exit(1); }
  return {
    lang,
    public: path.resolve(T.QUARTZ, get('--public', lang === 'en' ? 'public/en' : 'public')),
    content: path.resolve(T.QUARTZ, get('--content', lang === 'en' ? 'content-en' : 'content')),
    dry: a.includes('--dry'),
  };
}

// Файлы ветки /math/ без базы /math/db/ (её страницы пишет math-cards.cjs)
function walk(dir, ext, out = []) {
  if (!fs.existsSync(dir)) return out;
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, e.name);
    if (e.isDirectory()) { if (!(e.name === 'db' && path.basename(dir) === 'math')) walk(p, ext, out); }
    else if (e.name.endsWith(ext)) out.push(p);
  }
  return out;
}

const classes = (n) => [].concat((n.properties && n.properties.className) || []);
function findNode(n, test) {
  if (test(n)) return n;
  for (const c of n.children || []) {
    const r = c.type === 'element' || c.type === 'root' ? findNode(c, test) : null;
    if (r) return r;
  }
  return null;
}
// Текст заголовка из собранной страницы (если Markdown-заголовка с тем же якорем не нашлось): без значка-якоря,
// формула — её TeX из MathML (дальше T.pretty делает из него знаки), видимая вёрстка KaTeX пропускается.
function headText(node) {
  let s = '';
  const walkText = (n) => {
    if (n.type === 'text') { s += n.value; return; }
    if (n.type !== 'element') return;
    if (n.properties.role === 'anchor' || classes(n).includes('katex-html')) return;
    if (n.tagName === 'math') {
      const ann = findNode(n, (x) => x.tagName === 'annotation');
      if (ann) s += `$${(ann.children || []).map((c) => c.value || '').join('')}$`;
      return;
    }
    (n.children || []).forEach(walkText);
  };
  walkText(node);
  return T.pretty(s);
}

function main() {
  const o = options();
  const v = TOC.clientVersions();
  // Markdown страницы по её адресу в сборке (слаг пути, как у Quartz)
  const mdBySlug = new Map();
  for (const abs of walk(path.join(o.content, 'math'), '.md')) mdBySlug.set(T.pageSlug(posix(path.relative(o.content, abs))), abs);
  const stat = { pages: 0, done: 0, own: 0, few: 0, odd: 0, items: 0, fallback: 0 };
  for (const abs of walk(path.join(o.public, 'math'), '.html')) {
    stat.pages++;
    const html = fs.readFileSync(abs, 'utf8');
    if (OWN.test(html) || html.includes(MARK)) { stat.own++; continue; }
    const tree = fromHtml(html);
    // текст страницы: <article class="popover-hint"> у обычной страницы, <div class="popover-hint"><article> — у
    // страницы-папки (хаб, части тома); внутри — <div class="markdown-preview-view">
    const isBox = (n) => n.type === 'element' && classes(n).includes('markdown-preview-view');
    const art = findNode(tree, (n) => n.tagName === 'article' && (n.children || []).some(isBox))
      || findNode(tree, (n) => n.tagName === 'article' && classes(n).includes('popover-hint'));
    if (!art || !art.position) { stat.odd++; continue; }
    const box = art.children.find(isBox) || art;
    const heads = box.children.filter((n) => n.type === 'element' && n.tagName === 'h2' && n.properties.id
      && !classes(n).includes('sr-only'));
    if (heads.length < 2) { stat.few++; continue; }
    const md = mdBySlug.get(posix(path.relative(o.public, abs)).replace(/\.html$/, ''));
    const byId = new Map((md ? T.readPage(fs.readFileSync(md, 'utf8')).all.filter((h) => h.level === 2) : []).map((h) => [h.id, h]));
    const items = heads.map((n) => {
      const id = String(n.properties.id);
      const h = byId.get(id);
      if (!h) stat.fallback++;
      const label = h ? TOC.plain(h.text) : headText(n);
      return { id, label, title: label.length > 28 ? label : '' };
    });
    // вставка: строка — в начало текста страницы, скрипт — в конец статьи (как у страниц генераторов)
    const at = html.indexOf('>', box.position.start.offset) + 1;
    const end = art.position.end.offset - '</article>'.length;
    if (at <= 0 || html.slice(end, end + 10) !== '</article>' || at > end) { stat.odd++; continue; }
    const nav = `<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=${v.cssVersion}" ${MARK}>${TOC.block(items, o.lang)}`;
    const boot = `<script src="/math/db/assets/math-cards.js?v=${v.jsVersion}" data-mc-boot ${MARK}></script>`;
    const out = html.slice(0, at) + nav + html.slice(at, end) + boot + html.slice(end);
    if (!o.dry) fs.writeFileSync(abs, out);
    stat.done++;
    stat.items += items.length;
  }
  console.log(`page-nav (${o.lang}): страниц ветки ${stat.pages}; строка поставлена на ${stat.done} (пунктов ${stat.items}`
    + `${stat.fallback ? `, подпись из страницы — ${stat.fallback}` : ''}); страниц генераторов или уже со строкой ${stat.own}; `
    + `меньше двух разделов ${stat.few}${stat.odd ? `; не распознано ${stat.odd}` : ''}${o.dry ? ' — пробный прогон, файлы не записаны' : ''}`);
}

main();
