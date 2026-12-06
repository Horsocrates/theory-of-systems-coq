// fnd-doc.cjs -- по сводке fnd-report.cjs пишет списки находок механического слоя (машинный файл, руками не править).
//
//   node fnd-doc.cjs [префикс]     по умолчанию src/foundation/ ; пишет Книги/Аудит-foundation/01 Механический слой — списки.md
const fs = require('fs');
const L = require('../../Аудит-тома-Математика/tools/tom-lib.cjs');
const PREFIX = process.argv[2] || 'src/foundation/';
const tag = PREFIX.replace(/[^A-Za-z0-9]+/g, '_').replace(/^_|_$/g, '');
const R = JSON.parse(fs.readFileSync(L.BUILD + '/_fnd/report-' + tag + '.json', 'utf8'));
const T = JSON.parse(fs.readFileSync(L.BUILD + '/_fnd/text-' + tag + '.json', 'utf8'));
const b = (f) => f.replace(PREFIX, '');
const esc = (s) => String(s).replace(/\|/g, '\\|').replace(/\s+/g, ' ');
const code = (s) => '`' + String(s).replace(/`/g, "'") + '`';
const cut = (s, n) => (s.length > n ? s.slice(0, n) + ' …' : s);
const clusterOfFile = new Map(R.perFile.map((p) => [p.file, p.cluster]));
const out = [];
const P = (s) => out.push(s);
P('# Аудит `' + PREFIX + '`: механический слой — списки'); P('');
P('Файл собран инструментом `tools/fnd-doc.cjs` из ответов компилятора (`tools/fnd-probe.cjs`) и разбора текста');
P('(`tools/fnd-text.cjs`); руками не правится. Что значит каждый класс и что из этого следует — в отчёте `00`.'); P('');
P('Теорем и лемм в слое: ' + R.totalDecls + '. Строка таблицы — одно объявление; полная таблица — `механический-слой.tsv`.'); P('');
const sect = (cls, title, note, cols, rowf, filter) => {
  const rows = R.rows.filter((r) => r.cls.includes(cls) && (!filter || filter(r)));
  P('## ' + title + ' — ' + rows.length); P(''); if (note) { P(note); P(''); }
  if (!rows.length) { P('Нет.'); P(''); return; }
  P('| Файл | Строка | Имя | ' + cols.join(' | ') + ' |'); P('|---|---|---|' + cols.map(() => '---').join('|') + '|');
  for (const r of rows) P('| ' + code(b(r.file)) + ' | ' + r.line + ' | ' + code(r.name) + ' | ' + rowf(r).map(esc).join(' | ') + ' |');
  P('');
};
sect('TRUE', 'Утверждение раскрывается в `True`', 'Определение стоит заглушкой: утверждение по определению равно `True`.', ['Утверждение'], (r) => [code(cut(r.stmt, 160))]);
sect('COMP', 'Утверждение вычисляется в `True`', 'Отношение задано разбором случаев и на этих данных даёт `True`. Часть таких мест — честная проверка случая, часть — пустая ветвь; решает чтение.', ['Утверждение'], (r) => [code(cut(r.stmt, 160))]);
sect('EMPTY', 'Все листья пусты по форме', 'Каждый конъюнкт — `t = t` с одним и тем же термом, `exists x, t = x`, либо цель дословно стоит посылкой.', ['Листья', 'Утверждение'], (r) => [r.leaves, code(cut(r.stmt, 150))]);
sect('PART', 'Часть конъюнктов пуста по форме', 'В своде есть конъюнкты, которые ничего не утверждают (обычно `t = t`).', ['Листья', 'Утверждение'], (r) => [r.leaves, code(cut(r.stmt, 150))]);
sect('UNUSED', 'Посылка-утверждение не входит в доказательство', 'Посылка названа в формулировке, а доказательство её не использует: заключение верно и без неё.', ['Неиспользованная посылка', 'Утверждение'], (r) => [code(cut(r.unused, 170)), code(cut(r.stmt, 150))]);
sect('UNUSEDV', 'Доказательство не зависит от переменной', 'Утверждение начинается с «для всякого x», а доказательство x не читает: либо x в утверждение не входит, либо стоит аргументом функции, значение которой от x не зависит.', ['Переменная', 'Утверждение'], (r) => [code(cut(r.unused, 120)), code(cut(r.stmt, 150))], (r) => !r.cls.includes('UNUSED'));
sect('TAUT', 'Пропозициональная тавтология', 'Утверждение верно при любых значениях входящих в него высказываний (равенства при проверке закрыты). В файлах о законах логики это сам закон.', ['Утверждение'], (r) => [code(cut(r.stmt, 170))]);
sect('DUP', 'То же утверждение под другим именем (в одном файле)', '', ['Пары', 'Утверждение'], (r) => [r.pairs, code(cut(r.stmt, 130))]);
sect('EQV', 'Пропозиционально равносильно другому утверждению файла', 'Два утверждения переводятся одно в другое перестановкой посылок и связок, без обращения к определениям.', ['Пары', 'Утверждение'], (r) => [cut(r.pairs, 140), code(cut(r.stmt, 130))], (r) => !r.cls.includes('DUP'));
sect('ALIAS', 'Доказательство — другая константа целиком', 'Лемма повторяет уже доказанную под новым именем.', ['Чем доказана'], (r) => [code(r.direct)]);

// шапки
const bad = T.filter((x) => x.headerQed !== null && x.headerQed !== x.qed);
P('## Число `Qed` в шапке не совпадает с файлом — ' + bad.length); P('');
P('| Файл | В шапке | В файле |'); P('|---|---|---|');
for (const x of bad.sort((a, c) => Math.abs(c.headerQed - c.qed) - Math.abs(a.headerQed - a.qed))) P('| ' + code(b(x.file)) + ' | ' + x.headerQed + ' | ' + x.qed + ' |');
P('');
const noq = T.filter((x) => x.headerQed === null);
P('## Числа `Qed` в шапке нет — ' + noq.length); P(''); P(noq.map((x) => code(b(x.file))).join(', ')); P('');
const cnt = []; for (const x of T) for (const c of x.counters) if (/theorem_count|_count$/.test(c.name) && /theorem|synthesis|bridge|necessity|repetition|process/.test(c.name) && c.value !== x.qed) cnt.push([x.file, c.line, c.name, c.value, x.qed]);
P('## Счётчик теорем в теле файла расходится с числом `Qed` — ' + cnt.length); P('');
P('| Файл | Строка | Счётчик | Значение | `Qed` в файле |'); P('|---|---|---|---|---|');
for (const c of cnt) P('| ' + code(b(c[0])) + ' | ' + c[1] + ' | ' + code(c[2]) + ' | ' + c[3] + ' | ' + c[4] + ' |');
P('');
const ax = T.filter((x) => x.axioms.length);
P('## Файлы, где есть объявления на допущении — ' + ax.length); P('');
P('| Файл | Допущение × объявлений | Строка шапки об аксиомах |'); P('|---|---|---|');
for (const x of ax) P('| ' + code(b(x.file)) + ' | ' + x.axioms.map((a) => a.axiom.replace(/^.*\./, '') + ' × ' + a.n).join(', ') + ' | ' + esc(x.headerAxiomLines[0] || '(об аксиомах в шапке нет)') + ' |');
P('');
const tr = T.filter((x) => x.trueHits.some((h) => h.kind === 'определение := True'));
P('## Определения, записанные как `True`, — ' + tr.reduce((s, x) => s + x.trueHits.filter((h) => h.kind === 'определение := True').length, 0)); P('');
for (const x of tr) for (const h of x.trueHits.filter((y) => y.kind === 'определение := True')) P('- ' + code(b(x.file)) + ', строка ' + h.line + ': ' + code(h.text));
P('');
fs.writeFileSync(L.REPO + '/Книги/Аудит-foundation/01 Механический слой — списки.md', out.join('\n') + '\n');
console.log('записано: 01 Механический слой — списки.md, строк ' + out.length);
