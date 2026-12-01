// Часть VIII, глава VIII.5 (2026-12-01, слово автора): папка src/stdlib/trading убрана из формализации;
// два файла, на которые опирается раздел «Применения: динамика цены», перенесены в src/process/
// (PriceDynamicsODE.v, PriceDynamicsStability.v; теоремы и их имена прежние, в PriceDynamicsStability.v
// изменена одна строка подключения). На странице в сносках 1, 10, 13 «stdlib/trading/» заменено на «process/».
// Запускать ПОСЛЕ внесения правок страницы. Запуск: node patch-p08-move-price-dynamics.cjs
// (затем relocate + merge по part08-ch05). Повторяем: второй прогон ничего не меняет.
const fs = require('fs');
const path = require('path');
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/08 Обыкновенные дифференциальные уравнения/05 Экспонента, линейные уравнения, применения.md';
const PAGE = norm(fs.readFileSync(LIVE, 'utf8'));
const p = path.join(__dirname, 'part08-ch05.json');
const j = JSON.parse(fs.readFileSync(p, 'utf8'));
const OLD = 'stdlib/trading/', NEW = 'process/';
const MARK = ' Файл перенесён из src/stdlib/trading в src/process 01.12.2026 (слово автора; папка trading убрана).';
let files = 0, claims = 0, notes = 0;
for (const r of j.records) {
  const moved = (r.file || '').includes(OLD);
  if (moved) { r.file = r.file.split(OLD).join(NEW); files++; }
  if ((r.claim || '').includes(OLD)) { r.claim = r.claim.split(OLD).join(NEW); claims++; }
  if ((r.note || '').includes(OLD)) { r.note = r.note.split(OLD).join(NEW); notes++; }
  // пометка о переносе — один раз на запись, чей файл перенесён
  if (moved && !(r.note || '').includes(MARK.trim())) r.note = (r.note || '').replace(/\s+$/, '') + MARK;
}
const lost = j.records.filter((r) => !PAGE.includes(norm(r.claim)));
if (lost.length) throw new Error('цитат нет на странице: ' + lost.map((r) => norm(r.claim).slice(0, 70)).join(' | '));
fs.writeFileSync(p, JSON.stringify(j, null, 1) + '\n');
console.log('part08-ch05.json: путей файлов заменено ' + files + ', цитат ' + claims + ', примечаний ' + notes + '; всего ' + j.records.length + ', не «верно» ' + j.records.filter((r) => r.verdict !== 'ok').length + '; все цитаты найдены на странице');
