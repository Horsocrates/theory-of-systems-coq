// Собирает описание правок шага 5 Части XII («Алгебра Ли и отображение Кэли»; места 4.1–4.3, 6.4):
// глава XII.4 (и одна формула главы XII.6 — при варианте 1 вопроса 1).
// Формализация — src/geometry/LieAlgebraCayleyBridge.v. «Было» берётся с живой страницы.
// Запуск: node make-step-05-spec.cjs [--q1]
//   --q1 — вопрос 1, вариант 1: формула страницы «(I−K)(I+K)⁻¹» заменяется на «(I+K)(I−K)⁻¹»
//          (четыре места главы XII.4 и одно место главы XII.6).
// Без ключа формула остаётся, а сноска 5 говорит, что ей отвечает транспонированная матрица.
// Итог: шаг-05-глава-XII4[-в1].txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const REL4 = DIR + '04 Алгебра Ли и инфинитезимальная структура.md';
const REL6 = DIR + '06 Синтез и карта границ.md';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const Q1 = process.argv.includes('--q1');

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
  const inline = (first, a, b) => {
    const o = old(first, first);
    if (o[0].split(a).length !== 2) throw new Error(rel + ': кусок не найден однозначно: ' + a);
    return { old: o, neu: [o[0].replace(a, () => b)] };
  };
  const footAdd = (mark, add) => { const o = old(mark, mark); return { old: o, neu: [o[0] + add] }; };
  return { old, inline, footAdd };
}

const LCB = '`geometry/LieAlgebraCayleyBridge.v`', RG = '`geometry/RotationGroupsOverQ.v`';
const OLDF = '(I-K)(I+K)^{-1}', NEWF = '(I+K)(I-K)^{-1}';

const FN2_ADD = L(' Полная таблица девяти скобок базиса с символом $¤varepsilon_{ijk}$ — `structure_constants_full`; скобка любых двух векторов восстанавливается из трёх скобок базиса — `bracket_from_structure_constants` (') + LCB + ').';
const FN3_ADD = L(' Согласованность скобки с равенством векторов и законы векторного пространства $ℚ^3$ — `bracket_compat`, `V3_vector_space` (') + LCB + ').';
const FN4 = L('[^4]: `LieAlgebraSO3.v`: базисные скобки `bracket_e1_e2` и т.д. суть структурные константы, общие для $¤so(3)$ и $¤su(2)$ (`structure_constant_123` — второе имя теоремы `bracket_e1_e2`). Изоморфизм — ') + LCB
  + L(': $¤su(2)$ взята как чистые кватернионы с коммутатором, и коммутатор кватернионов есть скобка Ли (`Hcomm_lie`); $T(v)=v/2$ — линейная биекция $ℚ^3$ на чистые кватернионы, переводящая векторное произведение в коммутатор (`so3_iso_su2`); $¤so(3)$ как кососимметрические матрицы с коммутатором — `hat_bracket`. Накрытие в первом порядке: сопряжение кватернионом $1+t T(v)$ действует как $w¤mapsto w+t [v,w]$ с точностью до $t^2$ (`cover_first_order`). Матриц Паули над $ℂ$ в формализации нет.');
const FN5_A = 'Двумерная карта — `cayley_on_circle` (`RationalRotationGroup.v`).';
const FN5_B = L('Двумерная карта при всяком рациональном $t$ — `cayley2_in_SO2Q` (') + LCB + ') и `cayley_on_circle_Q`, `cayley_complete` (' + RG
  + L('); `cayley_on_circle` (`RationalRotationGroup.v`) — тождество для целого $t$. Мост целиком — ') + LCB
  + L(' (0 аксиом): таблица `cay_num` есть числитель матрицы $(I+K)(I-K)^{-1}$ при $K=¤hat v$ (`cay_num_is_numerator`, `cay_is_cayley_transform`); нормированная матрица лежит в $¤SO(3,ℚ)$ при всяком $v$ (`cay_in_SO3`); в первом порядке по $t$ действие матрицы Кэли от $tv$ на вектор $w$ есть $w+2t [v,w]$ (`cay_first_order_is_bracket`); закон композиции — произведение матриц Кэли от $a$ и $b$ есть матрица Кэли от $(a+b+[a,b])/(1-a¤cdot b)$ (`cayley_composition_law`); образ — в точности повороты со следом, отличным от $-1$ (`cayley_bijection_onto_SO3_without_half_turns`), он не замкнут относительно умножения (`cayley_image_not_closed`), но всякая матрица из $¤SO(3,ℚ)$ есть произведение двух матриц Кэли (`SO3Q_generated_by_cayley`).')
  + (Q1 ? '' : L(' Формуле $(I-K)(I+K)^{-1}$ отвечает транспонированная матрица — значение при $-v$ (`cayley_minus_plus_is_transpose`).'));

const e4 = [], e6 = [];
{
  const { old, inline, footAdd } = loader(REL4);
  if (Q1) {
    // вопрос 1, вариант 1: знак формулы — четыре места главы XII.4 (место 4.1)
    e4.push(inline('R ' + BS + ';=' + BS + '; ' + OLDF, OLDF, NEWF));
    e4.push(inline('Кэли: в 2D карта окружности, в 3D $R=' + OLDF, OLDF, NEWF));
    e4.push(inline('| *Rules* (L5) | скобка $[a,b]=a' + BS + 'times b$', OLDF, NEWF));
    e4.push(inline('*рационально*, отображением Кэли: в 2D — картой окружности, в 3D — $R=' + OLDF, OLDF, NEWF));
  }
  // сноски 2–5 (места 4.2, 4.3, 6.4)
  e4.push(footAdd('[^2]:', FN2_ADD));
  e4.push(footAdd('[^3]:', FN3_ADD));
  e4.push({ old: old('[^4]:', '[^4]:'), neu: [FN4] });
  e4.push(inline('[^5]:', FN5_A, FN5_B));
}
if (Q1) {
  const { inline } = loader(REL6);
  // вопрос 1, вариант 1: та же формула в таблице главы XII.6
  e6.push(inline('| *Rules* (L5) | определяющие уравнения фигур и формула Пика;', OLDF, NEWF));
}

const out = []; let n = 0;
out.push('@@FILE ' + REL4); for (const x of e4) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
if (e6.length) { out.push('@@FILE ' + REL6); for (const x of e6) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; } }
const name = 'шаг-05-глава-XII4' + (Q1 ? '-в1' : '') + '.txt';
fs.writeFileSync(path.join(__dirname, name), out.join('\n') + '\n');
console.log(name + ': правок ' + n);
