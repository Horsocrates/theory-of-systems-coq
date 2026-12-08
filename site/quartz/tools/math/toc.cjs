// toc.cjs — мини-навигация по разделам страницы ветки /math/: карточки базы (render.cjs), страницы направлений
// и тем (topics.cjs); хаб и главы тома получают её после сборки сайта (page-nav.cjs).
// Вверху страницы — строка ссылок на разделы второго уровня; при прокрутке скрипт базы
// (client/math-cards.js) прикрепляет её под шапкой сайта и подсвечивает раздел, который сейчас на экране.
// Пустой раздел — серая надпись без ссылки (у карточки: «Главное» и «Разница с ZFC» до аудита).
// Без скрипта строка остаётся обычным рядом ссылок и прилипает средствами CSS.
'use strict';
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const T = require('./tome.cjs');

// Метка места навигации: отдельная строка страницы; fill() ставит на её место блок.
const PLACE = '<!--mc-toc-->';
const STR = {
  ru: { label: 'Разделы страницы', empty: 'Пока пусто' },
  en: { label: 'Page sections', empty: 'Empty for now' },
};
const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

// items: [{ label, id, title }]; у пустого раздела id нет, title — подсказка. Блок — одной строкой:
// Markdown видит в нём HTML-блок и не трогает. Ссылки — мимо роутера и превью Quartz (их ведёт скрипт).
function block(items, lang) {
  const L = STR[lang] || STR.ru;
  const parts = items.map((it) => (it.id
    ? `<a href="#${esc(it.id)}" data-router-ignore data-no-popover="true"${it.title ? ` title="${esc(it.title)}"` : ''}>${esc(it.label)}</a>`
    : `<span class="mc-toc-off" aria-disabled="true" title="${esc(it.title || L.empty)}">${esc(it.label)}</span>`));
  return `<nav class="mc-toc" data-mc-toc aria-label="${esc(L.label)}"><div class="mc-toc-in">${parts.join('')}</div></nav>`;
}

// Заголовки второго уровня ниже метки места — с якорями, какими их сделает Quartz (github-slugger, повторы -1, -2 …)
function headsAfter(text) {
  const pg = T.readPage(text);
  const at = pg.lines.indexOf(PLACE);
  return pg.all.filter((h) => h.level === 2 && h.line > at);
}
// Текст заголовка для строки навигации: без разметки, формулы — знаками (S₃)
const plain = (s) => T.pretty(String(s).replace(/\[\[(?:[^\]|]*\|)?([^\]]*)\]\]/g, '$1').replace(/\[([^\]]*)\]\([^)]*\)/g, '$1'));

// Навигация по всем разделам второго уровня ниже метки; один раздел — навигации нет.
function fill(text, lang) {
  if (!text.includes(PLACE)) return text;
  const items = headsAfter(text).map((h) => ({ label: plain(h.text), id: h.id }));
  return text.replace(PLACE, items.length > 1 ? block(items, lang) : '');
}

// Навигация с заданными местами (карточка): slots — [{ label, head, title }]; head — точный текст заголовка
// раздела; раздела на странице нет — место серое.
function fillSlots(text, lang, slots) {
  if (!text.includes(PLACE)) return text;
  const heads = headsAfter(text);
  const items = slots.map((s) => {
    const h = heads.find((x) => x.text === s.head);
    return h ? { label: s.label, id: h.id, title: s.label === s.head ? '' : s.head } : { label: s.label, title: s.empty };
  });
  return text.replace(PLACE, block(items, lang));
}

// Версии файлов клиента — как у math-cards.cjs: страницы тем ссылаются на те же /math/db/assets/…?v=…
const CLIENT = path.join(__dirname, 'client');
const sha = (s) => crypto.createHash('sha1').update(s).digest('hex').slice(0, 10);
function clientVersions() {
  return {
    cssVersion: sha(fs.readFileSync(path.join(CLIENT, 'math-cards.css'), 'utf8')),
    jsVersion: sha(fs.readFileSync(path.join(CLIENT, 'math-cards.js'), 'utf8')),
  };
}

module.exports = { PLACE, block, fill, fillSlots, headsAfter, plain, clientVersions };
