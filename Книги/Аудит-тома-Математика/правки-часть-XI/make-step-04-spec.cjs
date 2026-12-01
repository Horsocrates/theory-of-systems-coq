// Собирает описание правок шага 4 Части XI («Кристаллографическое ограничение»; место 3.1): глава XI.3.
// Формализация — src/stdlib/CrystallographicOrders.v.
// «Было» берётся с живой страницы. Запуск: node make-step-04-spec.cjs
// Итог: шаг-04-глава-XI3.txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const REL3 = DIR + '03 Конструктивность как достижимость степенью 2; греческие невозможности.md';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта

function loader(rel) {
  const page = fs.readFileSync(LIVE + rel, 'utf8').replace(/\r/g, '').split('\n');
  const old = (first, last, max) => {
    const hits = page.filter((l) => l.startsWith(first)).length;
    const i = page.findIndex((l) => l.startsWith(first));
    if (i < 0 || hits !== 1) throw new Error(rel + ': начало не найдено однозначно (' + hits + '): ' + first);
    let j = i; while (j < page.length && !page[j].startsWith(last)) j++;
    if (j >= page.length || j - i > (max || 20)) throw new Error(rel + ': конец не найден: ' + last);
    return page.slice(i, j + 1);
  };
  return { old };
}

const X3_FN7 = L('[^7]: `stdlib/CrystallographicOrders.v`: порядок целочисленной матрицы $2¤times2$ — ровно один из $1,2,3,4,6$ (`integer_matrix_orders_exactly`); при определителе $1$ след задаёт порядок — $2¤mapsto1$, $-2¤mapsto2$, $-1¤mapsto3$, $0¤mapsto4$, $1¤mapsto6$ (`sl2z_order_trace`; таблица стоит на месте $2¤cos¤tfrac{2¤pi}{n}$, косинуса в формализации нет); след степени матрицы подчиняется рекурренте следов (`tau_is_trace_of_power`). `stdlib/CrystallographicRestriction.v`: `crystallographic_restriction` (рациональный след, возвращающийся к $2$, есть целое из $¤{-2,-1,0,1,2¤}$) и `realizable_orders` (значения $2,-2,-1,0,1$ возвращаются на шагах $1,2,3,4,6$). Что симметрия плоской решётки в её базисе есть целочисленная матрица — классическое чтение: решётки как объекта в формализации нет.');
const X3_FN8_ADD = L(' В $ℚ[¤sqrt5]$ эта величина имеет порядок следа ровно $5$ (`golden_trace_order_5`, `stdlib/CrystallographicOrders.v`); целочисленной матрицы порядка $5$ нет, как нет и порядков начиная с седьмого (`no_integer_matrix_of_order_5`, `no_integer_matrix_of_order_ge_7`).');

const e3 = [];
{
  const { old } = loader(REL3);
  // 1. «Честные границы»: что именно формализовано в кристаллографическом ограничении
  e3.push({ old: old('формализации. Формализовано также кристаллографическое', 'ограничение. Это конкретные тени общего критерия'),
    neu: ['формализации. Формализовано также кристаллографическое ограничение — как теорема о',
          L('целочисленных матрицах $2¤times2$: порядок такой матрицы есть ровно один из $1,2,3,4,6$; что'),
          'симметрия плоской решётки в её базисе есть целочисленная матрица, а след поворота порядка $n$',
          L('равен $2¤cos¤tfrac{2¤pi}n$, — классическое чтение вне формализации. Это конкретные тени общего'),
          'критерия, а не сам критерий.'] });
  // 2. сноска 7
  { const o = old('[^7]:', '[^7]:'); e3.push({ old: o, neu: [X3_FN7] }); }
  // 3. сноска 8
  { const o = old('[^8]:', '[^8]:'); e3.push({ old: o, neu: [o[0] + X3_FN8_ADD] }); }
}

const out = []; let n = 0;
out.push('@@FILE ' + REL3); for (const e of e3) { out.push('@@OLD', ...e.old, '@@NEW', ...e.neu, '@@END'); n++; }
fs.writeFileSync(path.join(__dirname, 'шаг-04-глава-XI3.txt'), out.join('\n') + '\n');
console.log('шаг-04-глава-XI3.txt: правок ' + n);
