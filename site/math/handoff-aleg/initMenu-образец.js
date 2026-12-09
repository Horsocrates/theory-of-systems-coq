// initMenu-образец.js — отрывок из tools/math/client/math-cards.js (копия сайта DEV, 09.12.2026).
// Так меню разделов рисуются в DEV: раздел страницы — по списку /menus.json (prefix, prefix_en), меню — по его
// файлу menu (/math/menu.json, /logic/menu.json, /db/menu.json). Для nav.js — образец правил: выбор раздела, язык
// и адреса, текущий пункт (якорь хаба, ближайший пункт по началу адреса для карточек базы), раскрытие веток.
// В DEV меню стоит в .left.sidebar под «Проводником» (общее меню по сайту — вверху, меню раздела — под ним);
// на проде место — вверху .right.sidebar, как у «В этом корпусе»; общее меню там — верхняя полоса темы.
// Отрывок обёрнут так, чтобы работать отдельным файлом: initMenu() — при загрузке и на событие Quartz «nav».
// Проверку smTheme() в nav.js не переносить: она стоит затем, чтобы на проде, где есть тема, молчал наш скрипт.
(function () {
  'use strict';
  function esc(s) { return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;'); }

  // ── дерево раздела в DEV (решения автора 31-А, 37-А) ──────────────────────────────────────────────────────────────
  // Левое меню раздела по его файлу menu.json (формат — site/math/MENU.md) на страницах разделов из списка /menus.json
  // (section-menus/1, пишет branch.cjs build): /math/ (меню пишет topics.cjs), /logic/ (branch.cjs), база /db/
  // (math-cards.cjs) — и их английские /en/…; в левой колонке Quartz, под деревом файлов («Проводником»). На проде меню раздела рисует слой темы (nav.js Алега);
  // где он есть (#lib-hdr, #lib-corpus, window.HSMenu, /theme/nav.js), дерево не рисуется — меню на странице одно. Адреса: русские —
  // url_dev (страница копии DEV, кириллица), без него — url; английские — url_en (нет его — русская страница). Раскрыты
  // ветка текущей страницы и ветки, раскрытые читателем; переход SPA уносит дерево вместе со старой страницей —
  // на событие «nav» оно рисуется заново.
  var MENUS_URL = '/menus.json';
  // списка нет (сборка до 09.12.2026) — меню только у «Математики»
  var MENUS_DEFAULT = [{ section: 'math', ru: 'Математика', en: 'Mathematics', prefix: '/math', prefix_en: '/en/math', menu: '/math/menu.json' }];
  var MOBILE = '(max-width: 800px)'; // граница мобильной вёрстки Quartz
  // list — разделы с меню; data, req — меню по адресу файла; open — ветки, раскрытые читателем (ключ — раздел:пункт)
  var sm = { list: null, listReq: null, data: {}, req: {}, open: {} };
  // слой темы: его узлы и данные — или уже его скрипт в head (он стоит с defer и выполняется после этого файла)
  function smTheme() {
    return !!(window.HSMenu || document.getElementById('lib-hdr') || document.getElementById('lib-corpus')
      || document.querySelector('script[src*="/theme/nav.js"]'));
  }
  function smDec(s) { try { return decodeURIComponent(s); } catch (e) { return s; } }
  function smPath(p) { p = smDec(String(p)).replace(/\.html$/, '').replace(/\/index$/, '').replace(/\/+$/, ''); return p || '/'; }
  function smDrop() { var old = document.querySelectorAll('nav[data-mc-sm]'); for (var i = 0; i < old.length; i++) old[i].remove(); }
  function smJson(url) { return fetch(url, { cache: 'no-cache' }).then(function (r) { if (!r.ok) throw new Error(String(r.status)); return r.json(); }); }
  // раздел страницы: адрес начинается с его prefix (русская страница) или prefix_en (английская)
  function smSection(here) {
    var en = here.indexOf('/en/') === 0;
    for (var i = 0; i < sm.list.length; i++) {
      var p = en ? sm.list[i].prefix_en : sm.list[i].prefix;
      if (p && (here === p || here.indexOf(p + '/') === 0)) return sm.list[i];
    }
    return null;
  }
  function initMenu() {
    if (smTheme()) { smDrop(); return; }
    if (!sm.list) {
      if (!sm.listReq) {
        sm.listReq = smJson(MENUS_URL).then(function (d) { sm.list = d && d.sections && d.sections.length ? d.sections : MENUS_DEFAULT; },
          function () { sm.list = MENUS_DEFAULT; }).then(initMenu);
      }
      return;
    }
    var en = location.pathname.indexOf('/en/') === 0;
    var here = smPath(location.pathname), hash = smDec(location.hash.slice(1));
    var sec = smSection(here);
    if (!sec || !sec.menu) { smDrop(); return; }
    var side = document.querySelector('.left.sidebar');
    if (!side) return;
    var data = sm.data[sec.menu];
    if (!data) {
      if (!sm.req[sec.menu]) {
        sm.req[sec.menu] = smJson(sec.menu).then(function (d) { sm.data[sec.menu] = d; initMenu(); }, function () { sm.req[sec.menu] = null; });
      }
      return;
    }
    var pre = (sec.section || sec.prefix) + ':';
    var label = function (e) { return en ? (e.en || e.ru) : e.ru; };
    var href = function (e) { return en ? e.url_en : (e.url_dev || e.url); };
    var walkMenu = function (list, fn) { for (var i = 0; i < list.length; i++) { fn(list[i]); if (list[i].items) walkMenu(list[i].items, fn); } };
    // текущий пункт — по адресу страницы; у нескольких пунктов один адрес (хаб и его разделы) — пункт с якорем адреса,
    // без якоря в адресе — пункт без якоря; страницы нет в меню (карточка базы) — ближайший пункт по началу адреса
    var hits = [];
    walkMenu(data.groups, function (e) {
      var u = href(e);
      if (!u) return;
      var k = u.indexOf('#');
      if (smPath(k < 0 ? u : u.slice(0, k)) === here) hits.push({ e: e, h: k < 0 ? '' : smDec(u.slice(k + 1)) });
    });
    var exact = hits.filter(function (x) { return hash && x.h === hash; });
    var cur = (exact.length ? exact : hits.filter(function (x) { return !x.h; })).map(function (x) { return x.e; });
    var kind = 'page';
    if (!cur.length) {
      var best = null, len = 0;
      walkMenu(data.groups, function (e) {
        var u = href(e);
        if (!u || u.indexOf('#') >= 0) return;
        var p = smPath(u);
        if (here.indexOf(p + '/') === 0 && p.length > len) { best = e; len = p.length; }
      });
      if (best) { cur = [best]; kind = 'true'; }
    }
    var holds = function (e) { return cur.indexOf(e) >= 0 || (e.items || []).some(holds); };
    var item = function (e, key) {
      var u = href(e), ru = en && !u && (e.url_dev || e.url);
      var a = u || ru
        ? '<a href="' + esc(u || ru) + '"' + (ru ? ' hreflang="ru" data-router-ignore' : '')
          + (cur.indexOf(e) >= 0 ? ' aria-current="' + kind + '"' : '') + '>' + esc(label(e)) + '</a>'
        : '<span>' + esc(label(e)) + '</span>';
      if (!e.items) return '<li>' + a + '</li>';
      return '<li><details data-k="' + esc(pre + key) + '"' + (holds(e) || sm.open[pre + key] === true ? ' open' : '') + '><summary>' + a + '</summary><ul>'
        + e.items.map(function (x, i) { return item(x, key + '.' + i); }).join('') + '</ul></details></li>';
    };
    var box = sm.open[pre + 'box'] !== undefined ? sm.open[pre + 'box'] : !window.matchMedia(MOBILE).matches; // на телефоне — свёрнуто
    var title = data.title || {};
    var nav = side.querySelector(':scope > nav[data-mc-sm]');
    if (!nav) {
      smDrop();
      nav = document.createElement('nav');
      nav.className = 'mc-sm';
      nav.setAttribute('data-mc-sm', '');
      // общее меню по сайту — вверху, меню раздела — под ним (слово автора 08.12, подтверждено 09.12.2026):
      // в DEV общее меню — «Проводник», поэтому дерево раздела встаёт сразу за ним; нет «Проводника» — в конец колонки
      var ex = side.querySelector(':scope > .explorer');
      side.insertBefore(nav, ex ? ex.nextSibling : null);
    }
    nav.setAttribute('aria-label', en ? 'Section menu' : 'Меню раздела');
    nav.innerHTML = '<details data-k="' + esc(pre + 'box') + '"' + (box ? ' open' : '') + '><summary class="mc-sm-title">'
      + esc(en ? (title.en || sec.en || title.ru || '') : (title.ru || sec.ru || '')) + '</summary><ul>'
      + data.groups.map(function (g, i) { return item(g, String(i)); }).join('') + '</ul></details>';
    var on = nav.querySelector('[aria-current]'); // текущий пункт — в видимой части дерева (nav — position: relative)
    if (on && nav.scrollHeight > nav.clientHeight + 1) {
      var y = on.offsetTop;
      if (y < nav.scrollTop || y + on.offsetHeight > nav.scrollTop + nav.clientHeight) nav.scrollTop = Math.max(0, y - nav.clientHeight / 3);
    }
  }
  // ветки, раскрытые или свёрнутые читателем, помнятся до перезагрузки: клик по строке ветки, а не по ссылке в ней
  document.addEventListener('click', function (e) {
    var s = e.target.closest && e.target.closest('nav[data-mc-sm] summary');
    if (!s || e.target.closest('a')) return;
    var d = s.parentNode, k = d.getAttribute('data-k');
    if (k) sm.open[k] = !d.open;
  });
  window.addEventListener('hashchange', initMenu);

  document.addEventListener('nav', initMenu);
  initMenu();
})();
