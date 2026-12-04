// Часть XII, шаг 7, страницы (2026-12-04): синтез и закрытие Части — глава XII.6 (сноска 1, место 6.10;
// перечень недостроенных мест) и глава XII.5 (сноска 3; итоговая строка раздела о приливах — теперь на теоремах).
// Запускать ПОСЛЕ внесения правок. Формализация — новый src/geometry/CurvatureLinkAndRedshift.v;
// прежние файлы не менялись.
// Запуск: node patch-p12-step-07-pages.cjs [--q1] [--q2]  (затем relocate + merge по part12-ch06, -ch05).
//   --q1 — вопрос 1, вариант 1: в абзац о приливах (XII.5) возвращены слова об обходе и о кривизне оболочек;
//   --q2 — вопрос 2, вариант 1: в перечень недостроенных мест (XII.6) вписаны три открытых места.
// Повторяем. Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const Q1 = process.argv.includes('--q1'), Q2 = process.argv.includes('--q2');
const DONE = 'исправлено 04.12 (Часть XII, шаг 7, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const CLR = 'src/geometry/CurvatureLinkAndRedshift.v';
const DGG = 'src/geometry/DiscreteGeodesicsGravity.v';
const GD = 'src/gravity/GeodesicDeviation.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE5 = page('05 Геодезические и гравитация дискретно.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on5 = on(PAGE5, 'XII.5'), on6 = on(PAGE6, 'XII.6');

function open(name) {
  const p = path.join(__dirname, name + '.json');
  const j = JSON.parse(fs.readFileSync(p, 'utf8'));
  let n = 0, added = 0;
  const pick = (prefix, th, file) => {
    const hit = j.records.filter((r) => norm(r.claim).startsWith(prefix)
      && (th === undefined || (th === null ? !r.theorem : r.theorem === th))
      && (file === undefined || r.file === file));
    if (hit.length > 1) throw new Error(name + ': не одна запись: ' + prefix + ' / ' + th);
    return hit[0];
  };
  // правка считается, только если запись действительно изменилась
  const fix = (prefix, th, fields, file) => {
    const r = pick(prefix, th, file); if (!r) return;
    const before = JSON.stringify(r); Object.assign(r, { verdict: 'ok' }, fields);
    if (JSON.stringify(r) !== before) n++;
  };
  const add = (rec) => {
    if (j.records.some((r) => (r.theorem || null) === (rec.theorem || null) && (r.file || null) === (rec.file || null) && norm(r.claim) === norm(rec.claim))) return;
    j.records.push(Object.assign({ line: 0, page_price: '', verdict: 'ok', note: '' }, rec)); added++;
  };
  const save = () => {
    const seen = new Set(); const before = j.records.length;
    j.records = j.records.filter((r) => { const k = (r.theorem || '') + '|' + (r.file || '') + '|' + norm(r.claim); if (seen.has(k)) return false; seen.add(k); return true; });
    if (before !== j.records.length) console.log(name + '.json: снято дублей ' + (before - j.records.length));
    fs.writeFileSync(p, JSON.stringify(j, null, 1) + '\n');
    console.log(name + '.json: изменено ' + n + ', добавлено ' + added + ', всего ' + j.records.length + ', не «верно» ' + j.records.filter((r) => r.verdict !== 'ok').length);
  };
  return { j, fix, add, save };
}

// запись о той же теореме в ведомостях глав XII.1–XII.5 (её примечание — утверждение с номером строки)
const SHEETS = ['part12-ch01', 'part12-ch02', 'part12-ch03', 'part12-ch04', 'part12-ch05']
  .map((s) => JSON.parse(fs.readFileSync(path.join(__dirname, s + '.json'), 'utf8')).records);
const noteOf = (th, file) => {
  for (const recs of SHEETS) {
    const r = recs.find((x) => x.theorem === th && x.file === file && x.assumptions === CL && x.note);
    if (r) return r.note;
  }
  throw new Error('нет записи о теореме в ведомостях глав: ' + th + ' / ' + file);
};

// --- утверждения нового файла (номера строк — по src/geometry/CurvatureLinkAndRedshift.v)
const N_FAN = 'fan_hub_defect (CurvatureLinkAndRedshift.v:126): forall k, defect_at (concat (fan k)) 0 == vertex_defect_pi k tri_angle — дефект вершины веера из k равносторонних треугольников, сосчитанный по инцидентности граней, равен 2 − k/3 (в единицах π); fan (:103) — список граней, vertex_link (:144) — обход: список k рёбер, каждое — сторона грани, противолежащая вершине (link_is_opposite_edges, :147), путь замкнут (link_is_closed_path, :166) и вершины не содержит (link_avoids_hub, :176).';
const N_LEN = 'link_length_by_defect (CurvatureLinkAndRedshift.v:191): forall (k : nat) (ell : Q), link_length k ell == link_length 6 ell - 3 * ell * defect_at (concat (fan k)) 0 — длина обхода равна длине плоского обхода (шесть рёбер) минус 3·ℓ·дефект (дефект — в единицах π). ' + N_FAN + ' ' + CL + '.';
const N_SHORT = 'curvature_shortens_link (CurvatureLinkAndRedshift.v:200): forall (k : nat) (ell : Q), 0 < ell -> (0 < defect_at (concat (fan k)) 0 <-> link_length k ell < link_length 6 ell). Следствие теоремы link_length_by_defect (:191). Доказано для обхода вершины равносторонней триангуляции; длины геодезической окружности на гладкой поверхности в формализации нет. ' + CL + '.';
const N_LONG = 'negative_curvature_lengthens_link (CurvatureLinkAndRedshift.v:212): forall (k : nat) (ell : Q), 0 < ell -> (defect_at (concat (fan k)) 0 < 0 <-> link_length 6 ell < link_length k ell); при нулевом дефекте длины равны — no_curvature_same_link (:224). ' + CL + '.';
const N_RED = 'redshift_iff_curvature_differs (CurvatureLinkAndRedshift.v:319): forall M ell tau0 k1 k2, 0 < ell -> 0 < tau0 -> 0 < schwarzschild_factor M ell k1 -> 0 < schwarzschild_factor M ell k2 -> (schwarz_time_edge M ell tau0 k1 < schwarz_time_edge M ell tau0 k2 <-> radial_curvature M ell k2 < radial_curvature M ell k1). Стоит на тождестве time_edge_from_curvature (:278): (временное ребро)·(ℓ + кривизна оболочки) = τ₀·ℓ на всякой оболочке вне горизонта. radial_curvature (process/ProcessSchwarzschildRegge.v:141) — избыток радиального ребра над плоским, не тензор; временное ребро файла есть τ₀·f (метрический ход часов — τ₀·√f); сигнала и частоты в формализации нет. ' + CL + '.';
const N_NORED = 'no_redshift_iff_equal_curvature (CurvatureLinkAndRedshift.v:350): при тех же условиях schwarz_time_edge M ell tau0 k1 == schwarz_time_edge M ell tau0 k2 <-> radial_curvature M ell k1 == radial_curvature M ell k2. Оболочка ближе к центру искривлена сильнее, и временное ребро на ней короче — closer_shell_more_curved_and_slower (:373); пример M = 5 — redshift_example_M5 (:388). ' + CL + '.';

// ================================================================ глава XII.6
{
  const { fix, add, save } = open('part12-ch06');
  // --- сноска 1 после правки
  const A0 = on6('[^1]: Геометрический слой ToS — `src/geometry/`, двадцать один файл.');
  const A1 = on6('они подключают только стандартную библиотеку.');
  const A2 = on6('Четырнадцать файлов доводят главы 12.1–12.5: `RationalLoci.v`, `LatticePick.v`, `LatticeRegularPolygons.v` (12.1); `DescartesGaussBonnet.v`, `FormanCurvatureFamilies.v`, `SimplicialBoundary.v`, `CirclePolygonProcess.v`, `TriangulationRefinement.v` (12.2); `RotationGroupsOverQ.v`, `FiniteRotationSubgroups.v` (12.3); `LieAlgebraCayleyBridge.v` (12.4); `ReggeDeficit.v`, `DiscreteGeodesicsGravity.v`, `CurvatureLinkAndRedshift.v` (12.5).');
  const A3 = on6('Все объявления двадцати одного файла — «Closed under the global context» (0 аксиом) по `Print Assumptions`.');
  const A4 = on6('С прежним корпусом слой связан теоремами этих четырнадцати файлов:');
  const A5 = on6('Объявления этих десяти модулей — также без аксиом; без аксиом и файлы проективного предела (`projective/ProjectiveLimit.v`, `projective/ProjectiveLimitConstructive.v`).');
  const GEO = 'src/geometry/';
  const TEN = 'RationalRotationGroup 8, RationalQuaternions 6, SU2Group 44, CrystallographicRestriction 15, PickTheorem 8, ProcessManifold 13, SimplicialHomology 13, ProcessRegge 29, ProcessGeodesic 15, GeodesicDeviation 12';

  add({ claim: A0, page_price: '', assumptions: '896 объявлений 21 файла: ' + CL,
    note: DONE + ' (место 6.10): сноска называет все файлы слоя. В src/geometry двадцать один файл: семь исходных и четырнадцать, добавленных на шагах 1–7 (в них 553 Qed).' });
  add({ claim: A1,
    note: DONE + ' (место 6.10): проверено — во всех семи исходных файлах только From Stdlib Require Import (QArith, Qabs, Lqa, Lia, List, ZArith); модулей проекта они не подключают.' });
  add({ claim: A2,
    note: DONE + ' (место 6.10): счёт Qed — RationalLoci 21, LatticePick 18, LatticeRegularPolygons 8 (шаг 1); DescartesGaussBonnet 28, FormanCurvatureFamilies 10, SimplicialBoundary 2, ReggeDeficit 13 (шаг 2); CirclePolygonProcess 93, TriangulationRefinement 61 (шаг 3); RotationGroupsOverQ 114, FiniteRotationSubgroups 21 (шаг 4); LieAlgebraCayleyBridge 93 (шаг 5); DiscreteGeodesicsGravity 48 (шаг 6); CurvatureLinkAndRedshift 23 (шаг 7). Всего 553; пятнадцатый новый файл Части — projective/ProjectiveLimitConstructive.v (12 Qed, шаг 3).' });
  add({ claim: A3, page_price: '0 аксиом', assumptions: '896 объявлений 21 файла: ' + CL,
    note: DONE + ' (место 6.10): цена верна — Print Assumptions всех 896 объявлений двадцати одного файла src/geometry (полная проверка 04.12, tools/tom-pa-all.cjs): все ' + CL + '.' });
  // прежняя запись «Опираются на существующий корпус…» — расхождение 10
  fix('Опираются на существующий корпус:', null,
    { claim: A4,
      note: DONE + ' (место 6.10; расхождение 10): семь исходных файлов названных модулей не подключают; связи появились в файлах шагов 1–6 и теперь названы теоремами — каждая стоит в файле, который подключает названный модуль (RotationGroupsOverQ.v, LatticePick.v, TriangulationRefinement.v, DescartesGaussBonnet.v, ReggeDeficit.v, DiscreteGeodesicsGravity.v). Записи о теоремах-связках — ниже, по одной на теорему.' });
  const BR = [
    ['`RationalRotationGroup` — `SO2Q_Group`;', 'SO2Q_Group', 'RotationGroupsOverQ.v', 'RationalRotationGroup'],
    ['`RationalQuaternions` и `SU2Group` — `SU2_Group`, `quaternion_records_agree`;', 'SU2_Group', 'RotationGroupsOverQ.v', 'SU2Group'],
    ['`RationalQuaternions` и `SU2Group` — `SU2_Group`, `quaternion_records_agree`;', 'quaternion_records_agree', 'RotationGroupsOverQ.v', 'RationalQuaternions и SU2Group'],
    ['`CrystallographicRestriction` — `SO2Q_finite_order_points`;', 'SO2Q_finite_order_points', 'RotationGroupsOverQ.v', 'CrystallographicRestriction'],
    ['`PickTheorem` — `pick_unimodular_triangle`, `pick_formula_rectangle`;', 'pick_unimodular_triangle', 'LatticePick.v', 'PickTheorem'],
    ['`PickTheorem` — `pick_unimodular_triangle`, `pick_formula_rectangle`;', 'pick_formula_rectangle', 'LatticePick.v', 'PickTheorem'],
    ['`ProcessManifold` — `sphere_manifold_is_icosahedron_refinement`, `flat_manifold_is_torus_refinement`;', 'sphere_manifold_is_icosahedron_refinement', 'TriangulationRefinement.v', 'ProcessManifold'],
    ['`ProcessManifold` — `sphere_manifold_is_icosahedron_refinement`, `flat_manifold_is_torus_refinement`;', 'flat_manifold_is_torus_refinement', 'TriangulationRefinement.v', 'ProcessManifold'],
    ['`SimplicialHomology` — `gb_predict_is_total_defect`;', 'gb_predict_is_total_defect', 'DescartesGaussBonnet.v', 'SimplicialHomology'],
    ['`ProcessRegge` — `regge_gauss_bonnet`, `regge_deficit_is_gauss_bonnet_defect`;', 'regge_gauss_bonnet', 'ReggeDeficit.v', 'ProcessRegge'],
    ['`ProcessRegge` — `regge_gauss_bonnet`, `regge_deficit_is_gauss_bonnet_defect`;', 'regge_deficit_is_gauss_bonnet_defect', 'ReggeDeficit.v', 'ProcessRegge'],
    ['`ProcessGeodesic` — `file_potential_is_Vnewt`, `kepler_constant_uses_22_7`;', 'file_potential_is_Vnewt', 'DiscreteGeodesicsGravity.v', 'ProcessGeodesic'],
    ['`ProcessGeodesic` — `file_potential_is_Vnewt`, `kepler_constant_uses_22_7`;', 'kepler_constant_uses_22_7', 'DiscreteGeodesicsGravity.v', 'ProcessGeodesic'],
    ['`GeodesicDeviation` — `zero_deviation_any_number`, `freq_ratio_is_linear`.', 'zero_deviation_any_number', 'DiscreteGeodesicsGravity.v', 'GeodesicDeviation'],
    ['`GeodesicDeviation` — `zero_deviation_any_number`, `freq_ratio_is_linear`.', 'freq_ratio_is_linear', 'DiscreteGeodesicsGravity.v', 'GeodesicDeviation'],
  ];
  // теоремы-связки, у которых нет своей записи в ведомостях глав: утверждение — здесь
  const LOCAL = {
    file_potential_is_Vnewt: 'file_potential_is_Vnewt (DiscreteGeodesicsGravity.v:297): forall M ell L k, 0 < ell -> PG.effective_potential M ell L k == Vnewt M L (/ shell_radius ell k); Vnewt M L u := (1 # 2) * (L * L) * u * u - M * u + (1 # 2) (:295) — потенциал прежнего файла как функция u = 1/r, без члена −ML²u³. ' + CL + '.',
    kepler_constant_uses_22_7: 'kepler_constant_uses_22_7 (DiscreteGeodesicsGravity.v:422): forall M, PG.kepler_T_sq_over_r3 M == 4 * pi_approx * pi_approx / M — постоянная прежнего файла есть 4·(22/7)²/M; радиус и период в определение не входят. ' + CL + '.',
    zero_deviation_any_number: 'zero_deviation_any_number (DiscreteGeodesicsGravity.v:431): forall a : nat, GD.metric_deviation a a = 0%Z — «нулевая девиация» прежнего файла есть разность двух равных чисел, для всякого числа. ' + CL + '.',
    freq_ratio_is_linear: 'freq_ratio_is_linear (DiscreteGeodesicsGravity.v:453): forall a b, GD.freq_ratio a b == 1 + (a - b) * (1 # 10) — отношение частот прежнего файла есть линейная функция разности с постоянной 1/10, вписанной в определение. ' + CL + '.',
  };
  for (const [claim, th, f, mod] of BR) {
    let note;
    try { note = noteOf(th, GEO + f); } catch (e) { if (!LOCAL[th]) throw e; note = LOCAL[th]; }
    add({ claim: on6(claim), theorem: th, file: GEO + f, assumptions: CL,
      note: DONE + ' (место 6.10): связка слоя с модулем ' + mod + ' (файл ' + f + ' его подключает). ' + note });
  }
  // прежняя запись «(статус — по их шапкам/Print Assumptions отдельно)»
  fix('(статус — по их шапкам/`Print Assumptions` отдельно)', null,
    { claim: A5, page_price: 'без аксиом', assumptions: '163 объявления 10 файлов и 67 объявлений 2 файлов проективного предела: ' + CL,
      note: DONE + ' (место 6.10): слова «статус — по их шапкам отдельно» заменены проверенной ценой. Полная проверка 04.12 (все объявления, включая определения): десять названных файлов — 163 объявления (' + TEN + '), все ' + CL + '; файлы проективного предела — ProjectiveLimit.v — 48 объявлений и ProjectiveLimitConstructive.v — 19, все ' + CL + ' (две леммы ProjectiveLimit.v, стоявшие на classic, передоказаны на шаге 3 по слову автора). Шапки прежних файлов со счётом расходятся (ProcessRegge.v — «25 Qed» при 18; SU2Group.v — «~30» при 29) — в перечне «вне глав».' },
    'src/gauge/SU2Group.v');
  // «Верхний ярус … 0 аксиом» — исключений больше нет
  fix('Верхний ярус — то, что система *есть*: конечно-рациональная геометрия, 0 аксиом.', null,
    { assumptions: '896 объявлений 21 файла src/geometry, 163 объявления 10 модулей, 67 объявлений 2 файлов проективного предела: ' + CL,
      note: 'Цена верна для всех объявлений кластера (полная проверка 04.12): двадцать один файл src/geometry — 896, десять названных в сноске 1 модулей — 163, два файла проективного предела — 67; все ' + CL + '. При первой вычитке исключением были две леммы файла проективного предела (classic); на шаге 3 они передоказаны без classic по слову автора.' });
  // перечень недостроенных мест
  const B_NEW = Q2
    ? on6(L('отдельные недостроенные места верхнего слоя (полная теорема Пика для произвольных многоугольников, полная классификация правильных решёточных многоугольников, полнота дерева Барнинга, классификация конечных подгрупп вращений, инвариантность эйлеровой характеристики при всякой перестройке триангуляции) суть *труд-бэклог* над $ℚ$'))
    : on6(L('отдельные недостроенные места верхнего слоя (полная теорема Пика для произвольных многоугольников, полная классификация правильных решёточных многоугольников) суть *труд-бэклог* над $ℚ$'));
  fix('отдельные недостроенные места верхнего слоя (полная теорема Пика для произвольных многоугольников', null,
    { claim: B_NEW,
      note: DONE + ': пункт «общая параметризация рациональной сферы» снят — после шага 1 она доказана в обе стороны (sphere_rational_points_exactly, geometry/RationalLoci.v:216), и глава XII.1 об этом говорит. Два прежних пункта названы верно: общей теоремы Пика нет (доказаны унимодулярный треугольник и прямоугольник — geometry/LatticePick.v); из правильных решёточных многоугольников разобраны n = 3, 5, 6 и пример n = 4 (geometry/LatticeRegularPolygons.v), общее n — горизонт.'
        + (Q2 ? ' Вопрос 2 — вариант 1: вписаны три открытых места, названные в журнале шагов как горизонт Части, — полнота дерева Барнинга (шаг 1), классификация конечных подгрупп вращений (шаг 4), инвариантность эйлеровой характеристики при всякой перестройке триангуляции (шаг 3).'
              : ' Вопрос 2 — вариант 2: перечень оставлен из двух пунктов; прочие открытые места Части — в журнале шагов (горизонт).') });
  save();
}

// ================================================================ глава XII.5
{
  const { fix, add, save } = open('part12-ch05');
  // --- итоговая строка раздела о приливах (курсив автора; текст не менялся)
  const IT = on5('*Кривизна ощущается как девиация геодезических (приливы): на плоскости расхождения нет, кривизна укорачивает, падение локально неотличимо от инерции, разность кривизны даёт красное смещение.');
  fix('*Кривизна ощущается как девиация геодезических (приливы):', null,
    { theorem: 'curvature_shortens_link', file: CLR, assumptions: CL,
      note: KEPT + 'итоговая строка раздела (курсив, тезис автора) теперь целиком стоит на теоремах. «На плоскости расхождения нет» — flat_no_deviation (DiscreteGeodesicsGravity.v:473); «падение локально неотличимо от инерции» — uniform_field_cancels (:524); «кривизна укорачивает» — ' + N_SHORT + ' «Разность кривизны даёт красное смещение» — redshift_iff_curvature_differs (:319), отдельная запись.' },
    GD);
  add({ claim: IT, theorem: 'redshift_iff_curvature_differs', file: CLR, assumptions: CL,
    note: KEPT + '«разность кривизны даёт красное смещение»: ' + N_RED });
  // --- сноска 3: дописанные фразы
  const F3F = on5(L('Длина обхода вокруг вершины равносторонней триангуляции равна длине плоского обхода минус $3¤ell¤cdot¤delta/¤pi$, где $¤delta$ — дефект вершины: при положительном дефекте обход короче плоского, при отрицательном длиннее (`link_length_by_defect`, `curvature_shortens_link`, `negative_curvature_lengthens_link`, `geometry/CurvatureLinkAndRedshift.v`);'));
  const F3G = on5('из двух оболочек решётки Шварцшильда вне горизонта часы идут медленнее ровно на той, где кривизна оболочки (избыток радиального ребра над плоским) больше, и смещения нет ровно при равных кривизнах (`redshift_iff_curvature_differs`, `no_redshift_iff_equal_curvature`).');
  add({ claim: F3F, theorem: 'link_length_by_defect', file: CLR, assumptions: CL, note: DONE + ': сноска 3 дополнена. ' + N_LEN });
  add({ claim: F3F, theorem: 'curvature_shortens_link', file: CLR, assumptions: CL, note: DONE + ': сноска 3 дополнена. ' + N_SHORT });
  add({ claim: F3F, theorem: 'negative_curvature_lengthens_link', file: CLR, assumptions: CL, note: DONE + ': сноска 3 дополнена. ' + N_LONG });
  add({ claim: F3G, theorem: 'redshift_iff_curvature_differs', file: CLR, assumptions: CL, note: DONE + ': сноска 3 дополнена. ' + N_RED });
  add({ claim: F3G, theorem: 'no_redshift_iff_equal_curvature', file: CLR, assumptions: CL, note: DONE + ': сноска 3 дополнена. ' + N_NORED });
  // --- абзац о приливах (вопрос 1)
  if (Q1) {
    const C63 = on5('обход вокруг вершины равносторонней триангуляции короче плоского ровно на величину, пропорциональную её дефекту;');
    const C65 = on5('ход часов на решётке Шварцшильда растёт с удалением от центра, и из двух оболочек часы идут медленнее там, где кривизна оболочки больше, — это *гравитационное красное смещение*; всё — конечными рациональными величинами.[^3]');
    add({ claim: C63, theorem: 'link_length_by_defect', file: CLR, assumptions: CL,
      note: DONE + ' (вопрос 1 — вариант 1: в абзац возвращены слова об укорочении обхода): ' + N_LEN });
    fix('ход часов на решётке Шварцшильда растёт с удалением от центра', 'time_edge_redshift', { claim: C65 }, DGG);
    add({ claim: C65, theorem: 'redshift_iff_curvature_differs', file: CLR, assumptions: CL,
      note: DONE + ' (вопрос 1 — вариант 1: в абзац возвращены слова о кривизне оболочек): ' + N_RED });
  } else {
    on5('ход часов на решётке Шварцшильда растёт с удалением от центра — это *гравитационное красное смещение*; всё — конечными рациональными величинами.[^3]');
  }
  save();
}
