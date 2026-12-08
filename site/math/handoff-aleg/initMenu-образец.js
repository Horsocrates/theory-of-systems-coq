// initMenu-образец.js — отрывок из tools/math/client/math-cards.js (копия сайта DEV, 08.12.2026).
// Так меню раздела /math/ по /math/menu.json рисуется в DEV. Для nav.js — образец правил: язык и адреса,
// текущий пункт (якорь хаба, ближайший пункт по началу адреса для карточек базы), раскрытие веток.
// В DEV меню стоит в .left.sidebar; на проде место — вверху .right.sidebar, как у «В этом корпусе».
// Отрывок обёрнут так, чтобы работать отдельным файлом: initMenu() — при загрузке и на событие Quartz «nav».
// Проверку smTheme() в nav.js не переносить: она стоит затем, чтобы на проде, где есть тема, молчал наш скрипт.
(function () {
  'use strict';
  function esc(s) { return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;'); }

  // ── дерево раздела в DEV (решение автора 31-А) ────────────────────────────────────────────────────────────────────
  // Левое меню раздела по /math/menu.json (его пишет topics.cjs build; формат — site/math/MENU.md) на страницах /math/
  // и /en/math/: в левой колонке Quartz, над деревом файлов. На проде меню раздела рисует слой темы (nav.js Алега);
  // где он есть (#lib-hdr, #lib-corpus, window.HSMenu, /theme/nav.js), дерево не рисуется — меню на странице одно. Адреса: русские —
  // url_dev (страница копии DEV, кириллица), без него — url; английские — url_en (нет его — русская страница). Раскрыты
  // ветка текущей страницы и ветки, раскрытые читателем; переход SPA уносит дерево вместе со старой страницей —
  // на событие «nav» оно рисуется заново.
  var MENU_URL = '/math/menu.json';
  var MOBILE = '(max-width: 800px)'; // граница мобильной вёрстки Quartz
  var sm = { req: null, data: null, open: {} };
  // слой темы: его узлы и данные — или уже его скрипт в head (он стоит с defer и выполняется после этого файла)
  function smTheme() {
    return !!(window.HSMenu || document.getElementById('lib-hdr') || document.getElementById('lib-corpus')
      || document.querySelector('script[src*="/theme/nav.js"]'));
  }
  function smDec(s) { try { return decodeURIComponent(s); } catch (e) { return s; } }
  function smPath(p) { p = smDec(String(p)).replace(/\.html$/, '').replace(/\/index$/, '').replace(/\/+$/, ''); return p || '/'; }
  function smDrop() { var old = document.querySelectorAll('nav[data-mc-sm]'); for (var i = 0; i < old.length; i++) old[i].remove(); }
  function initMenu() {
    if (!/^(\/en)?\/math(\/|$)/.test(location.pathname) || smTheme()) { smDrop(); return; }
    var side = document.querySelector('.left.sidebar');
    if (!side) return;
    if (!sm.data) {
      if (!sm.req) {
        sm.req = fetch(MENU_URL, { cache: 'no-cache' }).then(function (r) { if (!r.ok) throw new Error(String(r.status)); return r.json(); })
          .then(function (d) { sm.data = d; initMenu(); }, function () { sm.req = null; });
      }
      return;
    }
    var en = location.pathname.indexOf('/en/') === 0;
    var here = smPath(location.pathname), hash = smDec(location.hash.slice(1));
    var label = function (e) { return en ? (e.en || e.ru) : e.ru; };
    var href = function (e) { return en ? e.url_en : (e.url_dev || e.url); };
    var walkMenu = function (list, fn) { for (var i = 0; i < list.length; i++) { fn(list[i]); if (list[i].items) walkMenu(list[i].items, fn); } };
    // текущий пункт — по адресу страницы; у нескольких пунктов один адрес (хаб и его разделы) — пункт с якорем адреса,
    // без якоря в адресе — пункт без якоря; страницы нет в меню (карточка базы) — ближайший пункт по началу адреса
    var hits = [];
    walkMenu(sm.data.groups, function (e) {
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
      walkMenu(sm.data.groups, function (e) {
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
      return '<li><details data-k="' + key + '"' + (holds(e) || sm.open[key] === true ? ' open' : '') + '><summary>' + a + '</summary><ul>'
        + e.items.map(function (x, i) { return item(x, key + '.' + i); }).join('') + '</ul></details></li>';
    };
    var box = sm.open.box !== undefined ? sm.open.box : !window.matchMedia(MOBILE).matches; // на телефоне — свёрнуто
    var title = sm.data.title || {};
    var nav = side.querySelector(':scope > nav[data-mc-sm]');
    if (!nav) {
      smDrop();
      nav = document.createElement('nav');
      nav.className = 'mc-sm';
      nav.setAttribute('data-mc-sm', '');
      side.insertBefore(nav, side.querySelector(':scope > .explorer'));
    }
    nav.setAttribute('aria-label', en ? 'Section menu' : 'Меню раздела');
    nav.innerHTML = '<details data-k="box"' + (box ? ' open' : '') + '><summary class="mc-sm-title">'
      + esc(en ? (title.en || 'Mathematics') : (title.ru || 'Математика')) + '</summary><ul>'
      + sm.data.groups.map(function (g, i) { return item(g, String(i)); }).join('') + '</ul></details>';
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
