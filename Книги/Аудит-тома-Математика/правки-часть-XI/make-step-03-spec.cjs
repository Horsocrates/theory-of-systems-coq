// Собирает описание правок шага 3 Части XI («Квадратичная башня»; места 2.2, 6.3): главы XI.2, XI.3, XI.6.
// Формализация — src/algebra/QuadraticTower.v.
// «Было» берётся с живой страницы. Запуск: node make-step-03-spec.cjs [--no-map]
//   --no-map : строка карты границ главы XI.6 не дополняется (второй вариант вопроса 1).
// Итог: шаг-03-главы-XI2-XI3-XI6.txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const REL2 = DIR + '02 Алгебраическое число как роль-предел; минимальный многочлен.md';
const REL3 = DIR + '03 Конструктивность как достижимость степенью 2; греческие невозможности.md';
const REL6 = DIR + '06 Синтез и карта границ.md';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const NO_MAP = process.argv.includes('--no-map');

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
  const inline = (prefix, a, b) => {
    const o = old(prefix, prefix);
    if (o[0].split(a).length !== 2) throw new Error(rel + ': фрагмент в строке не найден однозначно: ' + a.slice(0, 60));
    return { old: o, neu: o[0].replace(a, () => b).split('\n') };
  };
  return { old, inline };
}

// ---------------------------------------------------------------- глава XI.2
const X2_FN6 = L('[^6]: `no_cbrt2_in_quadratic_tower` (`algebra/QuadraticTower.v`): ни на одном этаже никакой башни квадратичных расширений над $ℚ$ нет числа с кубом $2$. Общая теорема — `cubic_no_root_in_tower`: кубическое уравнение с рациональными коэффициентами без рационального корня не имеет корня ни на одном этаже. Первый этаж — `cbrt2_not_in_Qsqrt2` (`stdlib/CubicRoleLimit.v`): ни один элемент $a+b¤sqrt2$ не даёт в кубе $2$.');

const e2 = [];
{
  const { old, inline } = loader(REL2);
  // 1. место 2.2 (стр. 105): доказан не один этаж, а всякая башня
  e2.push(inline(L('башней (ярусами вида $2^k$): доказано, что'),
    L('доказано, что $¤sqrt[3]2¤notinℚ[¤sqrt2]$.[^6]'),
    L('доказано, что числа с кубом $2$ нет ни на одном этаже никакой квадратичной башни над $ℚ$, в частности $¤sqrt[3]2¤notinℚ[¤sqrt2]$.[^6]')));
  // 2. сноска 6
  { const o = old('[^6]:', '[^6]:'); e2.push({ old: o, neu: [X2_FN6] }); }
}

// ---------------------------------------------------------------- глава XI.3
const X3_FN1 = L('[^1]: Полный критерий Гаусса–Ванцеля (конструктивно $¤Leftrightarrow$ степень есть $2^k$, через башню квадратичных расширений) в репозитории как общая теорема не формализован: не формализована его геометрическая половина — что построение циркулем и линейкой остаётся в такой башне. Алгебраическая половина формализована — `algebra/QuadraticTower.v`: башня квадратичных расширений над $ℚ$, каждый этаж которой есть поле (`QuadTower`), и теорема о том, что кубическое уравнение с рациональными коэффициентами без рационального корня не имеет корня ни на одном её этаже (`cubic_no_root_in_tower`). Это согласуется с дисциплиной тома: теория ведёт, репозиторий подтверждает конкретные случаи.');
const X3_FN2_ADD = L(' В терминах башни: уравнение $x^2+x=1$ не имеет рационального корня и имеет корень на первом этаже $ℚ[¤sqrt5]$ (`pentagon_root_on_first_floor`, `algebra/QuadraticTower.v`).');
const X3_FN3 = L('[^3]: `no_cbrt2_in_quadratic_tower` (`algebra/QuadraticTower.v`): ни на одном этаже никакой башни квадратичных расширений над $ℚ$ нет числа с кубом $2$; первый этаж — `cbrt2_not_in_Qsqrt2` (`stdlib/CubicRoleLimit.v`). Доказано спуском корня на этаж ниже, без закона умножения степеней. Ярус 3 числа $¤sqrt[3]2$ — `cbrt2_rung_three` (`algebra/FieldCbrt2.v`), неприводимость $x^3-2$ — `cbrt2_poly_irreducible` (`algebra/IrreducibilityQ.v`), см. 11.2.');
const X3_FN4 = L('[^4]: `trisection_no_rational` (`stdlib/AngleTrisection.v`): $¤lnot¤exists q¤inℚ,¤ q^3=3q+1$. Кубик без рационального корня неприводим (`cubic_irreducible_iff_no_root`, см. 11.2) и не имеет корня ни на одном этаже квадратичной башни над $ℚ$ (`no_trisection_root_in_quadratic_tower`, `algebra/QuadraticTower.v`). Что $2¤cos20^¤circ$ есть корень этого уравнения — классическое сведение, в формализации его нет.');
const X3_FN5 = L('[^5]: `heptagon_no_rational` (`stdlib/AngleTrisection.v`): $¤lnot¤exists q¤inℚ,¤ q^3=-q^2+2q+1$; корня нет и ни на одном этаже квадратичной башни над $ℚ$ (`no_heptagon_root_in_quadratic_tower`, `algebra/QuadraticTower.v`).');
const X3_FN6 = L('[^6]: `greek_impossibilities` (`stdlib/AngleTrisection.v`) — синтез: у трёх кубиков нет рационального корня; `greek_cubics_no_root_in_tower` (`algebra/QuadraticTower.v`) — у них нет корня ни на одном этаже никакой квадратичной башни над $ℚ$.');

const e3 = [];
{
  const { old } = loader(REL3);
  // 3. стр. 56–57: удвоение куба
  e3.push({ old: old(L('$¤sqrt[3]{2}$ — ярус 3. Уже первый квадратичный шаг его не достаёт: доказано, что'), L('$¤sqrt[3]2¤notinℚ[¤sqrt2]$.[^3] Любая построимая')),
    neu: [L('$¤sqrt[3]{2}$ — ярус 3. Его не достаёт ни один квадратичный шаг: доказано, что числа с кубом $2$ нет'),
          L('ни на одном этаже никакой квадратичной башни над $ℚ$.[^3] Любая построимая')] });
  // 4. стр. 124–128: честные границы
  e3.push({ old: old('**Честные границы.** Полный критерий Гаусса–Ванцеля', 'ограничение. Это конкретные тени общего критерия'),
    neu: [L('**Честные границы.** Полный критерий Гаусса–Ванцеля (конструктивно $¤Leftrightarrow$'),
          '$2^k$) и теория построений в общем виде здесь не формализованы. Формализована',
          'алгебраическая половина: три кубических уравнения не имеют корня ни на одном этаже никакой',
          L('квадратичной башни над $ℚ$, а пятиугольное уравнение имеет корень на первом этаже $ℚ[¤sqrt5]$.'),
          'Геометрическая половина — что построение циркулем и линейкой остаётся в такой башне и что',
          L('$2¤cos20^¤circ$, $2¤cos¤tfrac{2¤pi}7$ суть корни названных уравнений — классическое сведение вне'),
          'формализации. Формализовано также кристаллографическое',
          'ограничение. Это конкретные тени общего критерия, а не сам критерий.'] });
  // 5–10. сноски 1–6
  { const o = old('[^1]:', '[^1]:'); e3.push({ old: o, neu: [X3_FN1] }); }
  { const o = old('[^2]:', '[^2]:'); e3.push({ old: o, neu: [o[0] + X3_FN2_ADD] }); }
  { const o = old('[^3]:', '[^3]:'); e3.push({ old: o, neu: [X3_FN3] }); }
  { const o = old('[^4]:', '[^4]:'); e3.push({ old: o, neu: [X3_FN4] }); }
  { const o = old('[^5]:', '[^5]:'); e3.push({ old: o, neu: [X3_FN5] }); }
  { const o = old('[^6]:', '[^6]:'); e3.push({ old: o, neu: [X3_FN6] }); }
}

// ---------------------------------------------------------------- глава XI.6
const e6 = [];
if (!NO_MAP) {
  const { inline } = loader(REL6);
  // 11. карта границ: связь алгебры с геометрией построений (вопрос 1)
  e6.push(inline('| *Труд-бэклог (не запрет)* |',
    'Основная теорема теории Галуа в общем; общий закон башни |',
    'Основная теорема теории Галуа в общем; общий закон башни; связь алгебры с геометрией построений (что построимое циркулем и линейкой лежит в квадратичной башне) |'));
}

const out = []; let n = 0;
out.push('@@FILE ' + REL2); for (const e of e2) { out.push('@@OLD', ...e.old, '@@NEW', ...e.neu, '@@END'); n++; }
out.push('@@FILE ' + REL3); for (const e of e3) { out.push('@@OLD', ...e.old, '@@NEW', ...e.neu, '@@END'); n++; }
if (e6.length) { out.push('@@FILE ' + REL6); for (const e of e6) { out.push('@@OLD', ...e.old, '@@NEW', ...e.neu, '@@END'); n++; } }
fs.writeFileSync(path.join(__dirname, 'шаг-03-главы-XI2-XI3-XI6.txt'), out.join('\n') + '\n');
console.log('шаг-03-главы-XI2-XI3-XI6.txt: правок ' + n + (NO_MAP ? ' (карта XI.6 без дополнения)' : ''));
