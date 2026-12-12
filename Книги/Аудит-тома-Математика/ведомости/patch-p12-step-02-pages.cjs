// Часть XII, шаг 2, страницы (2026-12-01): 7 правок — 6 в главе XII.2 и 1 в главе XII.5 — кривизна как дефект
// (места 2.1–2.4, 5.5; вопрос 1 — вариант 1); главы XII.6 касается место 6.1 (текст не менялся).
// Запускать ПОСЛЕ внесения правок. Формализация — новые src/geometry/DescartesGaussBonnet.v,
// FormanCurvatureFamilies.v, SimplicialBoundary.v, ReggeDeficit.v; по слову автора (вариант 1) исправлен
// коэффициент в четырёх прежних файлах: stdlib/SimplicialHomology.v, HomologySynthesis.v, TopologyUnification.v,
// ProcessManifold.v.
// Запуск: node patch-p12-step-02-pages.cjs  (затем relocate + merge по part12-ch02, -ch05, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 01.12 (Часть XII, шаг 2, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const DGB = 'src/geometry/DescartesGaussBonnet.v';
const FCF = 'src/geometry/FormanCurvatureFamilies.v';
const SB = 'src/geometry/SimplicialBoundary.v';
const RD = 'src/geometry/ReggeDeficit.v';
const GC = 'src/physics/GraphCurvature.v';
const PRG = 'src/process/ProcessRegge.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE2 = page('02 Кривизна как угловой дефект; многообразие как процесс.md');
const PAGE5 = page('05 Геодезические и гравитация дискретно.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on2 = on(PAGE2, 'XII.2'), on5 = on(PAGE5, 'XII.5'), on6 = on(PAGE6, 'XII.6');

function open(name) {
  const p = path.join(__dirname, name + '.json');
  const j = JSON.parse(fs.readFileSync(p, 'utf8'));
  let n = 0, added = 0, dropped = 0;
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
  // замена куска заметки без смены вердикта (запись остаётся за своим шагом)
  const sub = (prefix, th, from, to) => {
    const r = pick(prefix, th); if (!r || !(r.note || '').includes(from)) return;
    r.note = r.note.replace(from, () => to); n++;
  };
  const drop = (prefix, th) => { const r = pick(prefix, th); if (!r) return; j.records = j.records.filter((x) => x !== r); dropped++; };
  const add = (rec) => {
    if (j.records.some((r) => (r.theorem || null) === (rec.theorem || null) && (r.file || null) === (rec.file || null) && norm(r.claim) === norm(rec.claim))) return;
    j.records.push(Object.assign({ line: 0, page_price: '', verdict: 'ok', note: '' }, rec)); added++;
  };
  const save = () => {
    const seen = new Set(); const before = j.records.length;
    j.records = j.records.filter((r) => { const k = (r.theorem || '') + '|' + (r.file || '') + '|' + norm(r.claim); if (seen.has(k)) return false; seen.add(k); return true; });
    if (before !== j.records.length) console.log(name + '.json: снято дублей ' + (before - j.records.length));
    fs.writeFileSync(p, JSON.stringify(j, null, 1) + '\n');
    console.log(name + '.json: изменено ' + n + ', добавлено ' + added + ', снято ' + dropped + ', всего ' + j.records.length + ', не «верно» ' + j.records.filter((r) => r.verdict !== 'ok').length);
  };
  return { j, fix, sub, drop, add, save };
}

// --- утверждения (номера строк — по src)
const N_DGB = 'descartes_gauss_bonnet (DescartesGaussBonnet.v:217): forall (fs : list PFace) (V E : nat), Forall face_euclid fs -> Forall (fun c => (fst c < V)%nat) (concat fs) -> length (concat fs) = (2 * E)%nat -> total_defect (concat fs) V == 2 * inject_Z (euler (Z.of_nat V) (Z.of_nat E) (Z.of_nat (length fs))). Поверхность — список граней, грань — список углов (вершина, угол в единицах π); дефект вершины вычисляется из углов граней при ней (defect_at, :116); face_euclid (:122) — сумма углов k-угольника равна k − 2. Замкнутость списка граней взята счётной посылкой: у граней всего 2E сторон. ' + CL + '.';
const N_IND = 'total_defect_independent_of_angles (DescartesGaussBonnet.v:234): два набора углов на списках граней с теми же V, E и тем же числом граней дают одну и ту же сумму дефектов. ' + CL + '.';
const N_PLAT = 'tetra_gauss_bonnet, cube_gauss_bonnet, octa_gauss_bonnet, icosa_gauss_bonnet, dodeca_gauss_bonnet (DescartesGaussBonnet.v:297–305): total_defect (concat <тело>_faces) V == 4 — из общей теоремы; тела заданы списками граней (:266–280); дефекты вершин, вычисленные по граням, суть числа прежнего файла (platonic_vertex_defects_from_incidence, :309). ' + CL + '.';
const N_PYR = 'pyramid_gauss_bonnet (DescartesGaussBonnet.v:326): total_defect (concat pyramid_faces) 5 == 4; pyramid_defects_differ (:328): дефект в вершине пирамиды 2/3, в вершине основания 5/6. ' + CL + '.';
const N_PRISM = 'prism_gauss_bonnet (DescartesGaussBonnet.v:336): total_defect (concat prism_faces) 6 == 4 — треугольная призма. ' + CL + '.';
const N_TORUS = 'torus_gauss_bonnet (DescartesGaussBonnet.v:354): total_defect (concat torus_faces) 9 == 0 — тор 3 × 3 из девяти квадратов (9 вершин, 18 рёбер). ' + CL + '.';
const N_2CHI = 'all_platonic_defect_is_2chi (DescartesGaussBonnet.v:368): для каждого из пяти тел total_defect_pi V m a == 2 * inject_Z (euler V E F) и euler V E F = 2 — на числах прежнего файла. ' + CL + '.';
const N_SUBD = 'euler_subdivision_invariant (DescartesGaussBonnet.v:377): forall V E F : Z, euler (V + 1) (E + 3) (F + 2) = euler V E F /\\ euler V (E + 1) (F + 1) = euler V E F. Утверждение о числах V, E, F; неизменность при произвольной смене разбиения — горизонт. ' + CL + '.';
const N_GBP = 'gb_predict_is_total_defect (DescartesGaussBonnet.v:388): при посылках descartes_gauss_bonnet SH.gauss_bonnet_predict (euler (Z.of_nat V) (Z.of_nat E) (Z.of_nat (length fs))) == (22 # 7) * total_defect (concat fs) V. ' + CL + '.';
const N_DEF = 'gauss_bonnet_predict (SimplicialHomology.v:49): Definition gauss_bonnet_predict (chi : Z) : Q := 2 * (22 # 7) * inject_Z chi — коэффициент исправлен 01.12 (было 4); gb_S2 (:52): gauss_bonnet_predict 2 == 88 # 7; gb_genus2 (:58): == -(88 # 7). Те же числа исправлены в HomologySynthesis.v (gauss_bonnet_S2, homology_complete), TopologyUnification.v (gauss_bonnet_unified) и ProcessManifold.v (постоянная дефекта сферы 88 # 7; sphere_deficit_is_4pi, manifold_foundation). ' + CL + '.';
const N_BB = 'boundary_of_boundary_zero (SimplicialBoundary.v:74): forall (c : list (Q * Tri)) (v : nat), d1_at (d2 c) v == 0; 2-цепь — конечный список треугольников с рациональными коэффициентами (d2, :59; d1_at, :68). ' + CL + '.';
const N_PIF = 'path_interior_flat (FormanCurvatureFamilies.v:58): forall n u, (1 <= u)%nat -> (u + 2 < n)%nat -> forman_curvature (path_graph_adj n) u (S u) = 0%Z; path_graph_adj (:49) — цепь на n узлах; цепь прежнего файла — её член при n = 4 (chain_adj_is_path_4, :54). ' + CL + '.';
const N_PBC = 'path_boundary_curved (FormanCurvatureFamilies.v:75): forall n, (3 <= n)%nat -> forman_curvature (path_graph_adj n) 0 1 = 1%Z. ' + CL + '.';
const N_KN = 'complete_graph_curvature (FormanCurvatureFamilies.v:149): forall n u v, (u < n)%nat -> (v < n)%nat -> u <> v -> forman_curvature (complete_graph_adj n) u v = Z.of_nat n; треугольник и K4 прежнего файла — члены семейства (tri_is_complete_3, :91; k4_is_complete_4, :89); положительность — complete_graph_positive (:157). ' + CL + '.';
const N_RGB = 'regge_deficit_is_gauss_bonnet_defect (ReggeDeficit.v:179): forall k, deficit_angle k == pi_approx * GB.vertex_defect_pi k GB.tri_angle; deficit_in_units_of_pi_approx (:73): deficit_angle k == pi_approx * (2 - inject_Z (Z.of_nat k) / 3); pi_approx := 22 # 7 (ProcessRegge.v:40). ' + CL + '.';
const N_RG = 'regge_gauss_bonnet (ReggeDeficit.v:135): forall (K E F : nat) (val : nat -> nat), (2 * E = 3 * F)%nat -> valence_sum K val = (3 * F)%nat -> total_deficit_sum K val == two_pi_approx * (inject_Z (Z.of_nat K) - inject_Z (Z.of_nat E) + inject_Z (Z.of_nat F)). ' + CL + '.';

// ================================================================ глава XII.2
{
  const { fix, sub, add, save } = open('part12-ch02');
  const C57 = on2('на внутренних рёбрах цепи она нулевая (плоско), на треугольнике и полном графе — положительная.[^2]');
  const C78 = on2(L('Существенно вот что: *рациональная сумма дефектов равна целому топологическому инварианту* — и это равенство не зависит от (роль-предельного) значения самого $¤pi$.'));
  const C82 = on2(L('У того же инварианта есть и гладко-симплициальное лицо: цепной комплекс с границей $¤partial$, числа Бетти, эйлерова характеристика из них и форма Гаусса–Бонне $¤sum¤delta=2¤pi¤chi$.[^5]'));
  const F2A = on2('`chain_flat` — внутреннее ребро цепи из четырёх узлов,');
  const F2B = on2('`chain_boundary_curvature` — на крайнем ребре той же цепи кривизна равна $1$;');
  const F2C = on2('вычислены также одно ребро треугольника и одно ребро $K_4$.');
  const F2D = on2('Для всякой цепи и всякого полного графа — `geometry/FormanCurvatureFamilies.v`: на всяком внутреннем ребре цепи кривизна равна $0$ (`path_interior_flat`),');
  const F2E = on2('на крайнем — $1$ (`path_boundary_curved`);');
  const F2F = on2('на всяком ребре полного графа $K_n$ она равна $n$ (`complete_graph_curvature`).');
  const F3A = on2(L('Общая теорема — `geometry/DescartesGaussBonnet.v`: для всякого списка граней с евклидовыми суммами углов, у которого все углы стоят при вершинах $0,¤dots,V-1$, а у граней всего $2E$ сторон, сумма дефектов равна $2(V-E+F)$ (`descartes_gauss_bonnet`);'));
  const F3B = on2('от самих углов она не зависит (`total_defect_independent_of_angles`).');
  const F3C = on2('Пять платоновых тел заданы списками граней (`tetra_gauss_bonnet`, `cube_gauss_bonnet`, `octa_gauss_bonnet`, `icosa_gauss_bonnet`, `dodeca_gauss_bonnet`);');
  const F3D = on2('рядом — пирамида с разными дефектами в вершинах, призма и тор с суммой $0$ (`pyramid_gauss_bonnet`, `prism_gauss_bonnet`, `torus_gauss_bonnet`).');
  const F4A = on2(L('эйлерова характеристика — *защищённое целое*: значение $¤chi(S^2)=2$ получено тремя путями — суммой дефектов, счётом $V-E+F$ и по числам Бетти (`sphere_chi_four_ways`; четвёртый путь файла, «индекс», совпадает со счётом $V-E+F$ по определению);'));
  const F4B = on2('суммы дефектов пяти тел Платона — `all_platonic_chi_2`;');
  const F4C = on2('капстоун `euler_char_protected_integer`.');
  const F4D = on2(L('Что для каждого из пяти тел сумма дефектов равна $2¤chi$ при $¤chi=2$ — `all_platonic_defect_is_2chi`;'));
  const F4E = on2('что $V-E+F$ не меняется при добавлении вершины и при разрезании грани диагональю — `euler_subdivision_invariant` (оба — `geometry/DescartesGaussBonnet.v`).');
  const F5A = on2(L('`SimplicialHomology.v`: `triangle_boundary_verified` ($¤partial^2=0$ для заполненного треугольника),'));
  const F5B = on2('числа Бетти сферы, тора и поверхности рода 2 заданы списками (`betti_S2/T2/g2`),');
  const F5C = on2(L('и формула Гаусса–Бонне $¤sum¤delta=2¤pi¤chi$ — определение с приближением $¤pi¤approx22/7$ (`gauss_bonnet_predict`);'));
  const F5D = on2('для всякого списка граней её значение есть сумма дефектов, умноженная на это приближение (`gb_predict_is_total_defect`, `geometry/DescartesGaussBonnet.v`).');
  const F5E = on2('Что граница границы всякой 2-цепи равна нулю — `boundary_of_boundary_zero` (`geometry/SimplicialBoundary.v`).');
  const F5F = on2(L('Гладкой кривизны и её интеграла в формализации нет: совпадение с гладкой записью — классическое чтение; Element-форма «$¤sum¤delta/¤pi=2¤chi$» для всякого списка граней — `descartes_gauss_bonnet` (`geometry/DescartesGaussBonnet.v`).'));

  // --- место 2.1: кривизна Формана
  fix('на цепи она нулевая (плоско), на треугольнике и полном графе — положительная.[^2]', 'chain_flat',
    { claim: C57, theorem: 'path_interior_flat', file: FCF, assumptions: CL,
      note: DONE + ': «на цепи она нулевая» → «на внутренних рёбрах цепи она нулевая». ' + N_PIF + ' На крайнем ребре кривизна равна 1 (path_boundary_curved, :75).' });
  add({ theorem: 'complete_graph_curvature', file: FCF, assumptions: CL, claim: C57, note: '«На треугольнике и полном графе — положительная»: ' + N_KN });
  fix('`chain_flat` (цепь плоская),', 'chain_flat',
    { claim: F2A, assumptions: CL,
      note: DONE + ': «(цепь плоская)» → «внутреннее ребро цепи из четырёх узлов». chain_flat (GraphCurvature.v:88): forman_curvature chain_adj (S O) (S (S O)) = 0. ' + CL + '.' });
  add({ theorem: 'chain_boundary_curvature', file: GC, assumptions: CL, claim: F2B,
    note: DONE + ': сноска дополнена. chain_boundary_curvature (GraphCurvature.v:100): forman_curvature chain_adj O (S O) = 1. ' + CL + '.' });
  fix('положительная кривизна на треугольнике и полном графе.', null,
    { claim: F2C, theorem: 'tri_curvature', file: GC, assumptions: CL,
      note: DONE + ': «положительная кривизна на треугольнике и полном графе» → «вычислены также одно ребро треугольника и одно ребро K₄». tri_curvature (GraphCurvature.v:128): forman_curvature tri_adj O (S O) = 3. ' + CL + '.' });
  add({ theorem: 'k4_curvature', file: GC, assumptions: CL, claim: F2C, note: 'k4_curvature (GraphCurvature.v:116): forman_curvature k4_adj O (S O) = 4. ' + CL + '.' });
  add({ theorem: 'path_interior_flat', file: FCF, assumptions: CL, claim: F2D, note: DONE + ': сноска дополнена. ' + N_PIF });
  add({ theorem: 'path_boundary_curved', file: FCF, assumptions: CL, claim: F2E, note: N_PBC });
  add({ theorem: 'complete_graph_curvature', file: FCF, assumptions: CL, claim: F2F, note: N_KN });

  // --- место 2.2: теорема Декарта — Гаусса — Бонне
  fix('Существенно вот что: *рациональная сумма дефектов равна целому топологическому инварианту*', null,
    { theorem: 'descartes_gauss_bonnet', file: DGB, assumptions: CL,
      note: KEPT + 'было пять вычислений для платоновых тел на отдельно набранных числах; теперь — ' + N_DGB + ' Число π в утверждение не входит: всё записано в его единицах.' });
  add({ theorem: 'total_defect_independent_of_angles', file: DGB, assumptions: CL, claim: C78, note: N_IND });
  for (const pre of ['**Корректность.** Кривизна корректна как дефект', '**Что даёт.** Кривизна — рациональный дефект',
    'а её глобальная сумма оказалась равна целому топологическому инварианту'])
    fix(pre, null, { theorem: 'descartes_gauss_bonnet', file: DGB, assumptions: CL, note: KEPT + N_DGB });
  add({ theorem: 'descartes_gauss_bonnet', file: DGB, assumptions: CL, claim: F3A, note: DONE + ': сноска дополнена. ' + N_DGB });
  add({ theorem: 'total_defect_independent_of_angles', file: DGB, assumptions: CL, claim: F3B, note: N_IND });
  for (const th of ['tetra_gauss_bonnet', 'cube_gauss_bonnet', 'octa_gauss_bonnet', 'icosa_gauss_bonnet', 'dodeca_gauss_bonnet'])
    add({ theorem: th, file: DGB, assumptions: CL, claim: F3C, note: N_PLAT });
  add({ theorem: 'pyramid_gauss_bonnet', file: DGB, assumptions: CL, claim: F3D, note: N_PYR });
  add({ theorem: 'prism_gauss_bonnet', file: DGB, assumptions: CL, claim: F3D, note: N_PRISM });
  add({ theorem: 'torus_gauss_bonnet', file: DGB, assumptions: CL, claim: F3D, note: N_TORUS });

  // --- место 2.3: «защищённое целое»
  fix('эйлерова характеристика — *защищённое целое*, достигаемое четырьмя независимыми путями', 'sphere_chi_four_ways',
    { claim: F4A, assumptions: CL,
      note: DONE + ': «достигаемое четырьмя независимыми путями» → «получено тремя путями … четвёртый путь файла, «индекс», совпадает со счётом V − E + F по определению». sphere_chi_four_ways (EulerCharProtectedInteger.v:78) — четыре вычисленных равенства; index_from_chain V E F := euler V E F (:66). О неизменности при подразбиении — euler_subdivision_invariant (DescartesGaussBonnet.v:377). ' + CL + '.' });
  fix(L('все тела Платона $¤chi=2$ — `all_platonic_chi_2`;'), 'all_platonic_chi_2',
    { claim: F4B, assumptions: CL,
      note: DONE + ': «все тела Платона χ = 2» → «суммы дефектов пяти тел Платона». all_platonic_chi_2 (EulerCharProtectedInteger.v:111) — конъюнкция пяти равенств total_defect_pi … == 4. ' + CL + '.' });
  fix('капстоун `euler_char_protected_integer`).', 'euler_char_protected_integer',
    { claim: F4C, assumptions: CL,
      note: DONE + ': сноска переписана — число путей и содержание теорем названы точно. euler_char_protected_integer (EulerCharProtectedInteger.v:134) — конъюнкция шести вычисленных равенств: четыре о сфере (sphere_chi_four_ways) и два о торе. ' + CL + '.' });
  add({ theorem: 'all_platonic_defect_is_2chi', file: DGB, assumptions: CL, claim: F4D, note: DONE + ': сноска дополнена. ' + N_2CHI });
  add({ theorem: 'euler_subdivision_invariant', file: DGB, assumptions: CL, claim: F4E, note: N_SUBD });

  // --- место 2.4: формула Гаусса — Бонне и цепной комплекс (вопрос 1 — вариант 1)
  fix('У того же инварианта есть и гладко-симплициальное лицо', null,
    { claim: C82, theorem: 'gb_predict_is_total_defect', file: DGB, assumptions: CL,
      note: DONE + ' (вопрос 1 — вариант 1): «∑δ = 4πχ» → «∑δ = 2πχ»; коэффициент исправлен и в формализации. ' + N_DEF + ' Связь с суммой дефектов: ' + N_GBP + ' Числа Бетти сферы, тора и поверхности рода 2 заданы списками (сноска 5 это называет); вычисление их из комплекса — горизонт.' });
  add({ theorem: 'boundary_of_boundary_zero', file: SB, assumptions: CL, claim: C82, note: '«Цепной комплекс с границей ∂»: ' + N_BB });
  fix('Две записи встречаются на топологии', null,
    { theorem: 'gb_predict_is_total_defect', file: DGB, assumptions: CL,
      note: KEPT + 'числа двух файлов теперь совпадают: ' + N_GBP + ' Для сферы gauss_bonnet_predict 2 == 88 # 7, то есть (22/7) · 4. Гладкой кривизны и её интеграла в формализации нет; сноска 5 теперь называет совпадение с гладкой записью классическим чтением.' });
  fix('Глобальные инварианты дискретной и гладкой кривизны совпадают', null,
    { theorem: 'descartes_gauss_bonnet', file: DGB, assumptions: CL,
      note: KEPT + 'дискретная сторона — descartes_gauss_bonnet (DescartesGaussBonnet.v:217); формула прежнего файла связана с ней теоремой gb_predict_is_total_defect (:388); гладкая сторона — классическое чтение (сноска 5). ' + CL + '.' });
  fix(L('`SimplicialHomology.v`: `triangle_boundary_verified` ($¤partial^2=0$),'), 'triangle_boundary_verified', { claim: F5A });
  fix('числа Бетти (`betti_S2/T2/g2`),', 'betti_S2',
    { claim: F5B, assumptions: CL,
      note: DONE + ': «числа Бетти» → «числа Бетти сферы, тора и поверхности рода 2 заданы списками». betti_S2 := [1; 0; 1], betti_T2 := [1; 2; 1], betti_g2 := [1; 4; 1] (SimplicialHomology.v:19–21). Вычисление чисел Бетти из комплекса — горизонт. ' + CL + '.' });
  fix(L('и Гаусс–Бонне $¤sum¤delta=4¤pi¤chi$ (`gauss_bonnet_predict`).'), 'gauss_bonnet_predict',
    { claim: F5C, assumptions: CL, note: DONE + ' (вопрос 1 — вариант 1): формула и коэффициент исправлены. ' + N_DEF });
  add({ theorem: 'gb_predict_is_total_defect', file: DGB, assumptions: CL, claim: F5D, note: DONE + ': сноска дополнена. ' + N_GBP });
  add({ theorem: 'boundary_of_boundary_zero', file: SB, assumptions: CL, claim: F5E, note: N_BB });
  fix('Это гладко-топологическая запись того же инварианта; Element-форма', null,
    { claim: F5F, theorem: 'descartes_gauss_bonnet', file: DGB, assumptions: CL,
      note: DONE + ': фраза переписана — гладкая сторона названа классическим чтением, Element-форма отнесена к общей теореме. ' + N_DGB });

  // --- записи шага 3 (место 2.6): в заметках обновлено число, вердикт прежний
  sub('`ProcessManifold.v`: запись `ProcessManifold`', 'pm_curvature_stable', '(0 и 176 # 7)', '(0 и 88 # 7; число исправлено 01.12, было вдвое больше)');
  sub('`ProcessManifold.v`: запись `ProcessManifold`', 'pm_curvature_stable',
    'Дефект сферы 176/7 = 8 * 22/7, а лемма названа sphere_deficit_is_4pi (:50).',
    'Дефект сферы теперь 88/7 = 4 * 22/7, что отвечает имени леммы sphere_deficit_is_4pi (:50); он равен gauss_bonnet_predict 2 (sphere_manifold_deficit_is_gb_predict, DescartesGaussBonnet.v:401).');
  sub('плоское и сферическое многообразия как процессы.', null, 'дефект 0 и 176 # 7)', 'дефект 0 и 88 # 7 — число исправлено 01.12, было вдвое больше)');
  save();
}

// ================================================================ глава XII.5
{
  const { fix, add, save } = open('part12-ch05');
  const F4A = on5(L('Дефект в `ProcessRegge.v` записан с приближением $¤pi¤approx22/7$; в единицах $¤pi$ он равен $2-k/3$ и совпадает с дефектом главы 12.2 (`regge_deficit_is_gauss_bonnet_defect`, `geometry/ReggeDeficit.v`);'));
  const F4B = on5(L('площадь петли — с приближением $¤sqrt3/4¤approx433/1000$.'));
  // --- место 5.5: дефект Редже «в единицах π»
  fix(L('конечные данные над $ℚ$: списки точек пути и их $¤ell^1$-длины; рациональные ISCO/Кеплер/свободное падение; дефекты Редже (в единицах $¤pi$) и площади петель;'), null,
    { theorem: 'regge_deficit_is_gauss_bonnet_defect', file: RD, assumptions: CL,
      note: DONE + ' (текст фразы не менялся; сноска 4 дополнена): дефект в ProcessRegge.v записан с приближением π ≈ 22/7, и сноска теперь это называет; в единицах π он равен 2 − k/3. ' + N_RGB + ' Площадь петли — triangle_area (ProcessRegge.v:141), приближение √3/4 ≈ 433/1000, тоже названо в сноске. Постоянная Кеплера с 22/7 — записи к стр. 113 и 154 (место 5.2, шаг 6).' });
  add({ theorem: 'regge_deficit_is_gauss_bonnet_defect', file: RD, assumptions: CL, claim: F4A, note: DONE + ': сноска дополнена. ' + N_RGB });
  add({ theorem: 'deficit_in_units_of_pi_approx', file: RD, assumptions: CL, claim: F4A, note: N_RGB });
  add({ theorem: 'triangle_area', file: PRG, assumptions: CL, claim: F4B,
    note: DONE + ': сноска дополнена. Definition triangle_area (ell : Q) : Q := (433 # 1000) * ell * ell (ProcessRegge.v:141). ' + CL + '.' });
  save();
}

// ================================================================ глава XII.6 (текст не менялся; место 6.1)
{
  const { fix, sub, add, save } = open('part12-ch06');
  const C31 = on6('кривизна${}={}$угловой дефект (Декарт/Гаусс–Бонне, Форман, Редже)');
  fix(L('Кривизна — локальный дефект ($¤sum¤delta/¤pi=2¤chi$)'), 'gauss_bonnet_general',
    { theorem: 'descartes_gauss_bonnet', file: DGB, assumptions: CL,
      note: KEPT + 'было пять вычислений при подставленных числах; теперь — ' + N_DGB });
  fix('кривизна${}={}$угловой дефект (Декарт/Гаусс–Бонне, Форман, Редже)', 'gauss_bonnet_tetra',
    { theorem: 'descartes_gauss_bonnet', file: DGB, assumptions: CL,
      note: KEPT + '«Декарт/Гаусс–Бонне»: ' + N_DGB + ' Цена верна: Print Assumptions всех объявлений четырёх файлов шага — Closed under the global context (_p12step2/VerifyStep2.v).' });
  add({ theorem: 'complete_graph_curvature', file: FCF, assumptions: CL, claim: C31, page_price: '0 аксиом', note: '«Форман»: ' + N_PIF + ' ' + N_KN });
  add({ theorem: 'regge_gauss_bonnet', file: RD, assumptions: CL, claim: C31, page_price: '0 аксиом', note: '«Редже»: ' + N_RG + ' ' + N_RGB });
  fix('непрерывная кривизна — не стена, а *дискретный дефект* (12.2, 12.5), чья сумма равна целому топологическому инварианту.', 'tetra_defect',
    { theorem: 'descartes_gauss_bonnet', file: DGB, assumptions: CL, note: KEPT + N_DGB });
  fix('сумма дефектов есть топология (Гаусс–Бонне)', 'platonic_euler',
    { theorem: 'descartes_gauss_bonnet', file: DGB, assumptions: CL,
      note: KEPT + N_DGB + ' Сумма определяется числами V, E, F и от углов не зависит (total_defect_independent_of_angles, :234); V − E + F не меняется при двух элементарных подразбиениях (euler_subdivision_invariant, :377); неизменность при произвольной смене разбиения — горизонт. Первая половина фразы («кривизна … выражает гравитацию») дана страницей как чтение.' });
  // запись шага 3 (место 6.2): в заметке обновлено число, вердикт прежний
  sub('многообразие${}={}$процесс (рефайнинг / окружность-предел / проективный предел)', 'pm_refining',
    'задан постоянной 176/7 = 8·(22/7), вдвое больше суммы дефектов по DiscreteGaussBonnet.v (Check.v, sphere_manifold_deficit_is_8pi_approx).',
    'задан постоянной 88/7 = 4·(22/7) (число исправлено 01.12, было вдвое больше); она равна gauss_bonnet_predict 2 (sphere_manifold_deficit_is_gb_predict, DescartesGaussBonnet.v:401).');
  save();
}
