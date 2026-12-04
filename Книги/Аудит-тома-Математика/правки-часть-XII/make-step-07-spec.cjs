// Собирает описание правок шага 7 Части XII («Синтез и закрытие Части»; место 6.10, перечень недостроенных
// мест карты границ, две фразы итоговой строки о приливах): главы XII.6 и XII.5.
// Формализация — src/geometry/CurvatureLinkAndRedshift.v. «Было» берётся с живой страницы.
// Запуск: node make-step-07-spec.cjs [--q1] [--q2]
//   --q1 — вопрос 1, вариант 1: в абзац о приливах (XII.5) возвращены слова об укорочении обхода и о
//          кривизне оболочек;
//   --q2 — вопрос 2, вариант 1: в перечень недостроенных мест (XII.6) вместо параметризации сферы вписаны
//          три открытых места (без ключа пункт о сфере просто снимается).
// Итог: шаг-07-главы-XII6-XII5[-в…].txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const REL5 = DIR + '05 Геодезические и гравитация дискретно.md';
const REL6 = DIR + '06 Синтез и карта границ.md';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const Q1 = process.argv.includes('--q1'), Q2 = process.argv.includes('--q2');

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
  return { old, inline };
}

// --- XII.6, сноска 1 (место 6.10)
const X6_FN1 = L('[^1]: Геометрический слой ToS — `src/geometry/`, двадцать один файл. Семь исходных: `LieAlgebraSO3.v` (`jacobi`), `QuaternionRotation.v` (`double_cover`), `CayleySO3.v` (`cay_orthogonal_scaled`), `RationalSO3.v`, `DiscreteGaussBonnet.v` (`total_defect_pi`), `ManifoldAsLimit.v` (`no_maximal_stage`, `manifold_is_a_process`), `DiscreteGeodesic.v` (`plen_ge`); они подключают только стандартную библиотеку. Четырнадцать файлов доводят главы 12.1–12.5: `RationalLoci.v`, `LatticePick.v`, `LatticeRegularPolygons.v` (12.1); `DescartesGaussBonnet.v`, `FormanCurvatureFamilies.v`, `SimplicialBoundary.v`, `CirclePolygonProcess.v`, `TriangulationRefinement.v` (12.2); `RotationGroupsOverQ.v`, `FiniteRotationSubgroups.v` (12.3); `LieAlgebraCayleyBridge.v` (12.4); `ReggeDeficit.v`, `DiscreteGeodesicsGravity.v`, `CurvatureLinkAndRedshift.v` (12.5). Все объявления двадцати одного файла — «Closed under the global context» (0 аксиом) по `Print Assumptions`. С прежним корпусом слой связан теоремами этих четырнадцати файлов: `RationalRotationGroup` — `SO2Q_Group`; `RationalQuaternions` и `SU2Group` — `SU2_Group`, `quaternion_records_agree`; `CrystallographicRestriction` — `SO2Q_finite_order_points`; `PickTheorem` — `pick_unimodular_triangle`, `pick_formula_rectangle`; `ProcessManifold` — `sphere_manifold_is_icosahedron_refinement`, `flat_manifold_is_torus_refinement`; `SimplicialHomology` — `gb_predict_is_total_defect`; `ProcessRegge` — `regge_gauss_bonnet`, `regge_deficit_is_gauss_bonnet_defect`; `ProcessGeodesic` — `file_potential_is_Vnewt`, `kepler_constant_uses_22_7`; `GeodesicDeviation` — `zero_deviation_any_number`, `freq_ratio_is_linear`. Объявления этих десяти модулей — также без аксиом; без аксиом и файлы проективного предела (`projective/ProjectiveLimit.v`, `projective/ProjectiveLimitConstructive.v`).');

// --- XII.6, перечень недостроенных мест (стр. 36–38)
const X6_B_A = 'классификация правильных решёточных многоугольников, общая параметризация рациональной сферы) суть';
const X6_B_B0 = 'классификация правильных решёточных многоугольников) суть';
const X6_B_B1 = 'классификация правильных решёточных многоугольников, полнота дерева Барнинга, классификация конечных подгрупп вращений, инвариантность эйлеровой характеристики при всякой перестройке триангуляции) суть';

// --- XII.5, сноска 3: дописать две теоремы
const X5_FN3_A = 'временное ребро решётки Шварцшильда растёт с номером оболочки (`time_edge_redshift`).';
const X5_FN3_B = X5_FN3_A + L(' Длина обхода вокруг вершины равносторонней триангуляции равна длине плоского обхода минус $3¤ell¤cdot¤delta/¤pi$, где $¤delta$ — дефект вершины: при положительном дефекте обход короче плоского, при отрицательном длиннее (`link_length_by_defect`, `curvature_shortens_link`, `negative_curvature_lengthens_link`, `geometry/CurvatureLinkAndRedshift.v`); из двух оболочек решётки Шварцшильда вне горизонта часы идут медленнее ровно на той, где кривизна оболочки (избыток радиального ребра над плоским) больше, и смещения нет ровно при равных кривизнах (`redshift_iff_curvature_differs`, `no_redshift_iff_equal_curvature`).');

// --- XII.5, абзац о приливах (вопрос 1)
const P_L63_A = 'и скорость расхождения нулевая ровно тогда, когда дефекта нет; однородное поле из относительного';
const P_L63_B = ['и скорость расхождения нулевая ровно тогда, когда дефекта нет; обход вокруг вершины равносторонней',
  'триангуляции короче плоского ровно на величину, пропорциональную её дефекту; однородное поле из относительного'];
const P_L65_A = 'ускорение — прилив; ход часов на решётке Шварцшильда растёт с удалением от центра — это';
const P_L65_B = ['ускорение — прилив; ход часов на решётке Шварцшильда растёт с удалением от центра, и из двух',
  'оболочек часы идут медленнее там, где кривизна оболочки больше, — это'];

const e5 = [], e6 = [];
{
  const { old, inline } = loader(REL5);
  if (Q1) {
    const o = old('ToS держит и это дискретно и рационально. На плоском участке параллельные пути', '*гравитационное красное смещение*; всё — конечными');
    if (o.length !== 6 || o[2] !== P_L63_A || o[4] !== P_L65_A) throw new Error('абзац о приливах: строки не совпали с ожидаемыми');
    e5.push({ old: o, neu: [o[0], o[1], ...P_L63_B, o[3], ...P_L65_B, o[5]] });
  }
  e5.push(inline('[^3]:', X5_FN3_A, X5_FN3_B));
}
{
  const { old, inline } = loader(REL6);
  e6.push(inline('классификация правильных решёточных многоугольников, общая параметризация', X6_B_A, Q2 ? X6_B_B1 : X6_B_B0));
  e6.push({ old: old('[^1]:', '[^1]:'), neu: [X6_FN1] });
}

const out = []; let n = 0;
out.push('@@FILE ' + REL6); for (const x of e6) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
out.push('@@FILE ' + REL5); for (const x of e5) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
const suffix = [Q1 ? 'о' : '', Q2 ? 'б' : ''].join('');
const name = 'шаг-07-главы-XII6-XII5' + (suffix ? '-в-' + suffix : '') + '.txt';
fs.writeFileSync(path.join(__dirname, name), out.join('\n') + '\n');
console.log(name + ': правок ' + n);
