// page-nav.cjs — строка разделов страницы (toc.cjs) на тех страницах разделов сайта с меню (branches.cjs: /math/,
// /logic/), которые пишут не генераторы: хабы разделов, главы тома, страницы законов. Слово автора 23-А (08.12.2026):
// строка — как на карточках и страницах тем; 35–37-А (09.12.2026) — то же устройство у раздела «Логика».
// Файлы тома не меняются (их ведёт чат аудита): строка вставляется в уже собранную страницу, сразу после сборки
// Quartz — вызов стоит в deploy.ps1 (русская сборка, public) и build-en.ps1 (английская, public/en).
// Пункты — заголовки второго уровня текста страницы; якоря — те, что поставил сам Quartz (взяты из собранной
// страницы), подписи — из заголовков Markdown (формулы знаками, как в toc.cjs). От адресов страниц ничего не
// зависит: на проде адреса английские (русская сборка — транслит и slugs_en.tsv, английская — под /en/), а якоря и
// ссылки на них web_translit.py переписывает одним и тем же транслитом.
// Страницы генераторов (база /db/, направления, темы, реестр) несут строку и стиль сами; уже
// обработанная страница пропускается — повторный прогон ничего не меняет. Стиль math-cards ставится на каждую
// страницу ветки, и на ту, где разделов меньше двух и строки нет: скрипт рисует ещё и дерево раздела в DEV (31-А).
// Скрипт math-cards — один на страницу, вторым элементом #quartz-root, за #quartz-body (у страниц генераторов —
// переносится туда из статьи, и у страниц базы /db/ тоже): только так переход SPA с любой страницы создаёт его заново
// и он выполняется (подробно — в main()).
//
//   node tools/math/page-nav.cjs [--lang ru|en] [--public <папка сборки>] [--content <папка контента>] [--dry]
'use strict';
const fs = require('fs');
const path = require('path');
const { fromHtml } = require('hast-util-from-html');
const T = require('./tome.cjs');
const TOC = require('./toc.cjs');
const B = require('./branches.cjs');

const MARK = 'data-mc-page-nav';
const OWN = /data-mc-toc|data-mc-css|data-mc-boot/; // страница генератора раздела: строка и стиль у неё свои
const BOOT = /<script src="\/db\/assets\/math-cards\.js\?v=[^"]*"[^>]*><\/script>/g; // скрипт math-cards в тексте страницы
// папки сборки: разделы с меню и база (у её страниц — только перенос скрипта: строка и стиль у них свои)
const SECTIONS = [...B.BRANCHES.map((b) => b.slug), B.DB];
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

// Файлы папки со всеми вложенными
function walk(dir, ext, out = []) {
  if (!fs.existsSync(dir)) return out;
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    const p = path.join(dir, e.name);
    if (e.isDirectory()) walk(p, ext, out);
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
  for (const b of B.BRANCHES) for (const abs of walk(path.join(o.content, b.slug), '.md')) mdBySlug.set(T.pageSlug(posix(path.relative(o.content, abs))), abs);
  const boot = `<script src="/${B.DB}/assets/math-cards.js?v=${v.jsVersion}" data-mc-boot ${MARK}></script>`;
  const stat = { pages: 0, done: 0, own: 0, few: 0, odd: 0, items: 0, fallback: 0, again: 0, moved: 0 };
  for (const abs of SECTIONS.flatMap((sec) => walk(path.join(o.public, sec), '.html'))) {
    stat.pages++;
    const html = fs.readFileSync(abs, 'utf8');
    if (html.includes(MARK)) { stat.again++; continue; } // страница уже обработана — повторный прогон её не меняет
    let out = html;
    if (OWN.test(html)) stat.own++; // страница генератора: строка и стиль у неё свои
    else {
      const tree = fromHtml(html);
      // текст страницы: <article class="popover-hint"> у обычной страницы, <div class="popover-hint"><article> — у
      // страницы-папки (хаб, части тома); внутри — <div class="markdown-preview-view">
      const isBox = (n) => n.type === 'element' && classes(n).includes('markdown-preview-view');
      const art = findNode(tree, (n) => n.tagName === 'article' && (n.children || []).some(isBox))
        || findNode(tree, (n) => n.tagName === 'article' && classes(n).includes('popover-hint'));
      if (!art || !art.position) { stat.odd++; continue; }
      const box = art.children.find(isBox) || art;
      // стиль и строка — в начало текста страницы
      const at = html.indexOf('>', box.position.start.offset) + 1;
      if (at <= 0 || at > art.position.end.offset) { stat.odd++; continue; }
      const heads = box.children.filter((n) => n.type === 'element' && n.tagName === 'h2' && n.properties.id
        && !classes(n).includes('sr-only'));
      let items = [];
      if (heads.length < 2) stat.few++; // строка не нужна, но стиль и скрипт — да: скрипт рисует дерево раздела в DEV (31-А)
      else {
        const md = mdBySlug.get(posix(path.relative(o.public, abs)).replace(/\.html$/, ''));
        const byId = new Map((md ? T.readPage(fs.readFileSync(md, 'utf8')).all.filter((h) => h.level === 2) : []).map((h) => [h.id, h]));
        items = heads.map((n) => {
          const id = String(n.properties.id);
          const h = byId.get(id);
          if (!h) stat.fallback++;
          const label = h ? TOC.plain(h.text) : headText(n);
          return { id, label, title: label.length > 28 ? label : '' };
        });
        stat.done++;
        stat.items += items.length;
      }
      out = html.slice(0, at) + `<link rel="stylesheet" href="/${B.DB}/assets/math-cards.css?v=${v.cssVersion}" ${MARK}>`
        + (items.length ? TOC.block(items, o.lang) : '') + html.slice(at);
    }
    // скрипт — один на страницу, вторым элементом #quartz-root, сразу за #quartz-body. Переход SPA (micromorph)
    // сравнивает узлы по местам и выполняет только тот <script>, который создаёт заново на пустом месте или на месте
    // узла другого вида. В #quartz-root у всех страниц Quartz один #quartz-body, второе место у страниц вне ветки
    // пусто: с любой из них элемент создаётся заново и выполняется, а при уходе из ветки снимается, ничего не сдвигая.
    // Другие места не годятся: внутри статьи скрипт при переходе между страницами разного строя (страница-папка и
    // обычная) копируется вместе со статьёй и не выполняется; в body после #quartz-root стоят скрипты сборки (в HTML
    // они после </body>, браузер переносит их внутрь) — там место занято чужим <script>, у него лишь меняется адрес.
    const n = out.length;
    out = out.replace(BOOT, '');
    if (out.length !== n) stat.moved++;
    const b = out.lastIndexOf('</body>'); // конец #quartz-root — последний </div> перед </body>
    if (b < 6 || out.slice(b - 6, b) !== '</div>') { stat.odd++; continue; }
    out = out.slice(0, b - 6) + boot + out.slice(b - 6);
    if (!o.dry) fs.writeFileSync(abs, out);
  }
  console.log(`page-nav (${o.lang}): страниц разделов и базы ${stat.pages}; строка поставлена на ${stat.done} (пунктов ${stat.items}`
    + `${stat.fallback ? `, подпись из страницы — ${stat.fallback}` : ''}); меньше двух разделов (без строки) ${stat.few}; `
    + `страниц генераторов ${stat.own}; скрипт — за #quartz-body на ${stat.pages - stat.again - stat.odd} (из статьи перенесён у ${stat.moved})`
    + `${stat.again ? `; уже обработано ${stat.again}` : ''}${stat.odd ? `; не распознано ${stat.odd}` : ''}`
    + `${o.dry ? ' — пробный прогон, файлы не записаны' : ''}`);
}

main();
