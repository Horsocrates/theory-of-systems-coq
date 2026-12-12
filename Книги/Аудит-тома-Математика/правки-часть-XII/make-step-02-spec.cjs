// Собирает описание правок шага 2 Части XII («Кривизна как дефект»; места 2.1–2.4, 5.5, 6.1): главы XII.2 и XII.5.
// Формализация — src/geometry/DescartesGaussBonnet.v, FormanCurvatureFamilies.v, SimplicialBoundary.v,
// ReggeDeficit.v. «Было» берётся с живой страницы. Запуск: node make-step-02-spec.cjs [--q1 | --q1b]
//   --q1  — вопрос 1, вариант 1: формула страницы «∑δ = 2πχ»; сноска 5 — для исправленных файлов формализации;
//   --q1b — вопрос 1, вариант 2: формула страницы «∑δ = 2πχ»; сноска 5 называет коэффициент прежнего определения.
// Без ключа формула «∑δ = 4πχ» остаётся (вариант 3).
// Итог: шаг-02-главы-XII2-XII5[-в1|-в2].txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const REL2 = DIR + '02 Кривизна как угловой дефект; многообразие как процесс.md';
const REL5 = DIR + '05 Геодезические и гравитация дискретно.md';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const Q1 = process.argv.includes('--q1'), Q1B = process.argv.includes('--q1b');
if (Q1 && Q1B) throw new Error('нужен один ключ');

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

const DGB = '`geometry/DescartesGaussBonnet.v`', FCF = '`geometry/FormanCurvatureFamilies.v`';
const SB = '`geometry/SimplicialBoundary.v`', RD = '`geometry/ReggeDeficit.v`';
const FN2 = L('[^2]: `GraphCurvature.v`: `forman_curvature` $=4-¤deg u-¤deg v+3 |¤text{общие соседи}|$; `chain_flat` — внутреннее ребро цепи из четырёх узлов, `chain_boundary_curvature` — на крайнем ребре той же цепи кривизна равна $1$; вычислены также одно ребро треугольника и одно ребро $K_4$. Для всякой цепи и всякого полного графа — ') + FCF + L(': на всяком внутреннем ребре цепи кривизна равна $0$ (`path_interior_flat`), на крайнем — $1$ (`path_boundary_curved`); на всяком ребре полного графа $K_n$ она равна $n$ (`complete_graph_curvature`).');
const FN3_ADD = ' Общая теорема — ' + DGB + L(': для всякого списка граней с евклидовыми суммами углов, у которого все углы стоят при вершинах $0,¤dots,V-1$, а у граней всего $2E$ сторон, сумма дефектов равна $2(V-E+F)$ (`descartes_gauss_bonnet`); от самих углов она не зависит (`total_defect_independent_of_angles`). Пять платоновых тел заданы списками граней (`tetra_gauss_bonnet`, `cube_gauss_bonnet`, `octa_gauss_bonnet`, `icosa_gauss_bonnet`, `dodeca_gauss_bonnet`); рядом — пирамида с разными дефектами в вершинах, призма и тор с суммой $0$ (`pyramid_gauss_bonnet`, `prism_gauss_bonnet`, `torus_gauss_bonnet`).');
const FN4 = L('[^4]: `foundation/EulerCharProtectedInteger.v` (4 Qed, 0 аксиом): эйлерова характеристика — *защищённое целое*: значение $¤chi(S^2)=2$ получено тремя путями — суммой дефектов, счётом $V-E+F$ и по числам Бетти (`sphere_chi_four_ways`; четвёртый путь файла, «индекс», совпадает со счётом $V-E+F$ по определению); тор $¤chi=0$ — `torus_chi_zero`; суммы дефектов пяти тел Платона — `all_platonic_chi_2`; капстоун `euler_char_protected_integer`. Что для каждого из пяти тел сумма дефектов равна $2¤chi$ при $¤chi=2$ — `all_platonic_defect_is_2chi`; что $V-E+F$ не меняется при добавлении вершины и при разрезании грани диагональю — `euler_subdivision_invariant` (оба — ') + DGB + '). Наблюдение об устойчивости целочисленного инварианта, не новая теорема; машинно проверено, 0 аксиом.';
const FN5_TAIL = ' Что граница границы всякой 2-цепи равна нулю — `boundary_of_boundary_zero` (' + SB + L('). Гладкой кривизны и её интеграла в формализации нет: совпадение с гладкой записью — классическое чтение; Element-форма «$¤sum¤delta/¤pi=2¤chi$» для всякого списка граней — `descartes_gauss_bonnet` (') + DGB + ').';
const FN5_HEAD = L('[^5]: `SimplicialHomology.v`: `triangle_boundary_verified` ($¤partial^2=0$ для заполненного треугольника), числа Бетти сферы, тора и поверхности рода 2 заданы списками (`betti_S2/T2/g2`), $¤chi$ через Бетти (`euler_from_betti`, `euler_S2`${}=2$)');
const FN5_V0 = FN5_HEAD + L(' и Гаусс–Бонне $¤sum¤delta=4¤pi¤chi$ (`gauss_bonnet_predict`).') + FN5_TAIL;
const FN5_V1 = FN5_HEAD + L(' и формула Гаусса–Бонне $¤sum¤delta=2¤pi¤chi$ — определение с приближением $¤pi¤approx22/7$ (`gauss_bonnet_predict`); для всякого списка граней её значение есть сумма дефектов, умноженная на это приближение (`gb_predict_is_total_defect`, ') + DGB + ').' + FN5_TAIL;
const FN5_V2 = FN5_HEAD + L(' и формула `gauss_bonnet_predict`${}=4¤cdot¤tfrac{22}{7}¤cdot¤chi$ — определение с приближением $¤pi¤approx22/7$; его коэффициент вдвое больше, чем в $¤sum¤delta=2¤pi¤chi$.') + FN5_TAIL;
const X5_FN4_ADD = L(' Дефект в `ProcessRegge.v` записан с приближением $¤pi¤approx22/7$; в единицах $¤pi$ он равен $2-k/3$ и совпадает с дефектом главы 12.2 (`regge_deficit_is_gauss_bonnet_defect`, ') + RD + L('); площадь петли — с приближением $¤sqrt3/4¤approx433/1000$.');

const e2 = [], e5 = [];
{
  const { old, inline, footAdd } = loader(REL2);
  // 1. кривизна Формана: «на внутренних рёбрах цепи» (место 2.1)
  { const o = old(L('Кривизна Формана ребра $e=(u,v)$ собирается из степеней концов и общих соседей; на цепи она'), 'нулевая (плоско), на треугольнике и полном графе');
    if (o.length !== 2) throw new Error('фраза о Формане: ожидались две строки');
    e2.push({ old: o, neu: [o[0].replace('на цепи она', 'на внутренних рёбрах цепи она'), o[1]] }); }
  // 2–5. сноски 2–5
  e2.push({ old: old('[^2]:', '[^2]:'), neu: [FN2] });
  e2.push(footAdd('[^3]:', FN3_ADD));
  e2.push({ old: old('[^4]:', '[^4]:'), neu: [FN4] });
  e2.push({ old: old('[^5]:', '[^5]:'), neu: [Q1 ? FN5_V1 : Q1B ? FN5_V2 : FN5_V0] });
  // --- вопрос 1 (варианты 1 и 2): формула в основном тексте
  if (Q1 || Q1B) e2.push(inline('числа Бетти, эйлерова характеристика из них и форма Гаусса–Бонне',
    L('$¤sum¤delta=4¤pi¤chi$'), L('$¤sum¤delta=2¤pi¤chi$')));
}
{
  const { footAdd } = loader(REL5);
  // XII.5, сноска 4: дефект Редже в единицах π (место 5.5)
  e5.push(footAdd('[^4]:', X5_FN4_ADD));
}

const out = []; let n = 0;
out.push('@@FILE ' + REL2); for (const x of e2) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
out.push('@@FILE ' + REL5); for (const x of e5) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
const name = 'шаг-02-главы-XII2-XII5' + (Q1 ? '-в1' : Q1B ? '-в2' : '') + '.txt';
fs.writeFileSync(path.join(__dirname, name), out.join('\n') + '\n');
console.log(name + ': правок ' + n);
