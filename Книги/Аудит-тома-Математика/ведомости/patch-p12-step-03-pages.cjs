// Часть XII, шаг 3, страницы (2026-12-01): 6 правок — 2 в главе XII.1 и 4 в главе XII.2 — окружность и
// многообразие как процесс, цена проективного предела (места 1.8, 2.5, 2.6, 6.2, 6.9; вопросы 1, 2, 3 —
// первые варианты); текст главы XII.6 не менялся.
// Запускать ПОСЛЕ внесения правок. Формализация — новые src/geometry/CirclePolygonProcess.v,
// TriangulationRefinement.v, src/projective/ProjectiveLimitConstructive.v; по слову автора (вопрос 3,
// вариант 1) заменено доказательство frechet_partials_cauchy в прежнем src/projective/ProjectiveLimit.v.
// Запуск: node patch-p12-step-03-pages.cjs  (затем relocate + merge по part12-ch01, -ch02, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 01.12 (Часть XII, шаг 3, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const CPP = 'src/geometry/CirclePolygonProcess.v';
const TR = 'src/geometry/TriangulationRefinement.v';
const PLC = 'src/projective/ProjectiveLimitConstructive.v';
const PL = 'src/projective/ProjectiveLimit.v';
const DGB = 'src/geometry/DescartesGaussBonnet.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE1 = page('01 Геометрия как рациональная и решёточная структура.md');
const PAGE2 = page('02 Кривизна как угловой дефект; многообразие как процесс.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on1 = on(PAGE1, 'XII.1'), on2 = on(PAGE2, 'XII.2'), on6 = on(PAGE6, 'XII.6');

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
  return { j, fix, drop, add, save };
}

// --- утверждения (номера строк — по src)
const N_INS = 'inscribed_refinement_grows (CirclePolygonProcess.v:265): forall l1 s m t l2, s < m -> m < t -> shoelace (l1 ++ cpt s :: cpt t :: l2) < shoelace (l1 ++ cpt s :: cpt m :: cpt t :: l2); cpt t (:204) — точка окружности ((1 − t²)/(1 + t²), 2t/(1 + t²)); вставка меняет площадь на площадь вставленного треугольника (shoelace_insert, :172). ' + CL + '.';
const N_CAP = 'circle_is_a_polygon_process (CirclePolygonProcess.v:766) — для многоугольников circle_polygon n (:514): все вершины на окружности; вершин 4 * 2^n; вершины стадии n входят в стадию n + 1; площадь стадии 0 равна 2; shoelace (circle_polygon n) < shoelace (circle_polygon (S n)); shoelace (circle_polygon n) < 4; при n <= m разность площадей не больше (8 # 3) * (half_pow n * half_pow n). ' + CL + '.';
const N_CAU = 'poly_area_is_cauchy (CirclePolygonProcess.v:710): CauchyReal.is_cauchy poly_area — из явного модуля poly_area_modulus (:696), без общей леммы о монотонной ограниченной последовательности. ' + CL + '.';
const N_NEV = 'poly_area_never_attains (CirclePolygonProcess.v:873): forall L : Q, (forall n, poly_area n <= L) -> forall n, poly_area n < L — ни одна стадия не достигает никакой верхней границы процесса; общая форма — strictly_increasing_never_attains (:444). ' + CL + '.';
const N_ARCH = 'poly_area_archimedes_bounds (CirclePolygonProcess.v:864): forall m, (6 <= m)%nat -> 223 # 71 < poly_area m /\\ poly_area m < 22 # 7; poly_area_below_22_7 (:853): forall m, poly_area m < 22 # 7. ' + CL + '.';
const N_SIDE = 'stage_sides_shrink (CirclePolygonProcess.v:835): forall n, sides_le (4 * (half_pow n * half_pow n)) (-1) (stage_params n) — квадрат всякой стороны правой половины многоугольника стадии n не больше 4 * 4^(-n); левая половина — антиподы (chord_sq_antipode). ' + CL + '.';
const N_PI = 'π на странице — имя предела процесса (вопрос 1 — вариант 1): о пределе доказаны фундаментальность (poly_area_is_cauchy, :710) и границы 223/71 и 22/7 (poly_area_archimedes_bounds, :864); с процессами pi_leibniz (stdlib/PiLeibniz.v:34), pi_machin (stdlib/PiMachin.v:35), archimedes_s (stdlib/PiArchimedes.v:49) он теоремой не связан — горизонт.';
const N_STO = 'stellar_defect_old (TriangulationRefinement.v:243): forall v f rest w, is_tri f -> w <> v -> defect_at (concat (stellar v (f :: rest))) w == defect_at (concat (f :: rest)) w; stellar (:121) заменяет первый треугольник списка тремя треугольниками с новой вершиной v. ' + CL + '.';
const N_STN = 'stellar_defect_new (TriangulationRefinement.v:258): forall v f rest, is_tri f -> face_euclid f -> Forall (fun c => (fst c < v)%nat) (concat (f :: rest)) -> defect_at (concat (stellar v (f :: rest))) v == 0. ' + CL + '.';
const N_STT = 'stellar_total_defect (TriangulationRefinement.v:276): при тех же посылках total_defect (concat (stellar V (f :: rest))) (S V) == total_defect (concat (f :: rest)) V. ' + CL + '.';
const N_REF = 'refine_total_defect (TriangulationRefinement.v:354): forall n V0 fs, tri_surface V0 fs -> total_defect (concat (refine_surface n V0 fs)) (V0 + n) == total_defect (concat fs) V0; стадии вложены — прежние грани, кроме разбитой, остаются (stellar_keeps_faces, :223), вершины остаются (refine_vertices_nested, :430); прежние вершины хранят дефект (refine_defect_old, :379), новые плоски (refine_defect_new, :390). ' + CL + '.';
const N_SPH = 'sphere_stage_total_defect (TriangulationRefinement.v:458): forall K, total_defect (concat (sphere_stage K)) (12 + 10 * K) == 4; sphere_stage K (:455) — икосаэдр после 10 K разбиений. ' + CL + '.';
const N_FLAT = 'flat_stage_flat_everywhere (TriangulationRefinement.v:545): forall K w, (w < 4 * S K * S K)%nat -> defect_at (concat (flat_stage K)) w == 0; flat_stage K (:542) — уточнения триангулированного тора 2 × 2 (torus2_faces, :519). ' + CL + '.';
const N_SMR = 'sphere_manifold_is_icosahedron_refinement (TriangulationRefinement.v:501): forall K, pm_vertices sphere_manifold K = 12 + 10 * K /\\ length (concat (sphere_stage K)) = 2 * pm_edges sphere_manifold K /\\ pm_total_deficit sphere_manifold K == (22 # 7) * total_defect (concat (sphere_stage K)) (pm_vertices sphere_manifold K). ' + CL + '.';
const N_FMR = 'flat_manifold_is_torus_refinement (TriangulationRefinement.v:577): forall K, pm_vertices flat_manifold K = 4 + flat_steps K /\\ length (concat (flat_stage K)) = 2 * pm_edges flat_manifold K /\\ pm_total_deficit flat_manifold K == (22 # 7) * total_defect (concat (flat_stage K)) (pm_vertices flat_manifold K). ' + CL + '.';
const N_FIN = 'flat_finer (TriangulationRefinement.v:697): pm_finer flat_manifold; sphere_finer (:700): pm_finer sphere_manifold — длина ребра 1/(K + 1) убывает; это числовое поле записи, с триангуляцией стадии не связанное. ' + CL + '.';
const N_STEP = 'Слова «с измельчающимся шагом» оставлены по слову автора (вопрос 2 — вариант 1): у уточняемых поверхностей есть углы и нет длин; длина ребра — числовое поле записи (flat_finer, :697; sphere_finer, :700), сноска 7 это называет; убывание шага у поверхностей — горизонт.';
const N_ARC = 'arc_tower (ProjectiveLimitConstructive.v:195) — проективная система: объект стадии n — номер дуги, проекция — Nat.div2; arc_thread (:210): всякая b : nat -> bool задаёт нить; thread_arcs_nested (:225): tpar b n <= tpar b (S n) /\\ tpar b (S n) + half_pow (S n) <= tpar b n + half_pow n; thread_is_cauchy_point (:265): при n <= m 0 <= tpar b m - tpar b n <= half_pow n. ' + CL + '.';
const N_FRE = 'frechet_partials_cauchy (ProjectiveLimit.v:295): forall M (x y : ProjElem (mps_sys M)), is_cauchy (proj_dist_partial M x y) — с 01.12 доказана явной оценкой хвоста (proj_dist_partial_tail, :279); прежде стояла на Classical_Prop.classic через q_inc_bounded_cauchy. frechet_tail_modulus (ProjectiveLimitConstructive.v:127): при N <= k хвост частичных сумм не больше Qpow (1 # 2) N. Print Assumptions всех 48 объявлений ProjectiveLimit.v — ' + CL + ' (_p12step3/VerifyStep3.v).';

// ================================================================ глава XII.1 (место 1.8)
{
  const { fix, add, save } = open('part12-ch01');
  const C108 = on1('Эта же шнуровка вернётся в 12.2, где площадь вписанных рациональных многоугольников задаст окружность как монотонный ограниченный *процесс*, чей предел — мера круга — не достигается ни одной конечной стадией.');
  const F1 = on1('отсутствие последней стадии у процесса вписанных многоугольников (`geometry/CirclePolygonProcess.v`)');
  const F4A = on1('Окружность как процесс — `geometry/CirclePolygonProcess.v`: стадии — вписанные многоугольники с рациональными вершинами, вершины стадии входят в следующую, площадь строго растёт и остаётся меньше $4$ (`circle_is_a_polygon_process`);');
  const F4B = on1('ни одна стадия не достигает верхней границы процесса (`poly_area_never_attains`).');

  fix('а многообразие оказывается *процессом* — окружность есть предел вписанных рациональных многоугольников', 'manifold_is_a_process',
    { theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL,
      note: KEPT + 'были два многоугольника и не связанная с ними схема approx; теперь — ' + N_CAP + ' Площади образуют процесс Коши (poly_area_is_cauchy, :710).' });
  fix('Эта же шнуровка вернётся в 12.2', 'approx_strict_incr',
    { theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, note: KEPT + N_CAP });
  add({ theorem: 'poly_area_never_attains', file: CPP, assumptions: CL, claim: C108, note: '«Не достигается ни одной конечной стадией»: ' + N_NEV });
  fix('окружность есть предел вписанных рациональных многоугольников, у которого', 'no_maximal_stage',
    { theorem: 'poly_area_never_attains', file: CPP, assumptions: CL,
      note: KEPT + 'прежняя no_maximal_stage (ManifoldAsLimit.v:163) — о всякой строго возрастающей последовательности; теперь — ' + N_NEV + ' Сам процесс — circle_is_a_polygon_process (:766).' });
  fix('отсутствие максимальной стадии у процесса-многообразия (`ManifoldAsLimit.v`)', 'no_maximal_stage',
    { claim: F1, theorem: 'poly_area_never_attains', file: CPP, assumptions: CL,
      note: DONE + ': «отсутствие максимальной стадии у процесса-многообразия (ManifoldAsLimit.v)» → «отсутствие последней стадии у процесса вписанных многоугольников (geometry/CirclePolygonProcess.v)». ' + N_NEV + ' Цена названа верно: Print Assumptions всех 108 объявлений файла — Closed under the global context (_p12step3/VerifyStep3.v).' });
  fix('`ManifoldAsLimit.v`: `no_maximal_stage` — у процесса нет последней стадии.', 'no_maximal_stage',
    { claim: F4A, theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, note: DONE + ': вторая фраза сноски переписана. ' + N_CAP });
  add({ theorem: 'poly_area_never_attains', file: CPP, assumptions: CL, claim: F4B, note: N_NEV });
  save();
}

// ================================================================ глава XII.2 (места 2.5, 2.6)
{
  const { fix, add, save } = open('part12-ch02');
  const C103 = on2(L('Площадь *строго растёт* при измельчении и остаётся ограниченной сверху площадью описанного квадрата $[-1,1]^2$, равной $4$.'));
  const C104 = on2(L('Это *монотонный ограниченный рациональный процесс* $ℕ¤toℚ$, и его предел — площадь единичного круга $¤pi$ — *не достигается ни одной конечной стадией*.[^6]'));
  const C115 = on2('*Процесс-многообразие* — это последовательность вложенных триангуляций с измельчающимся шагом, у которой *кривизна стабилизируется* по мере уточнения; плоское и сферическое многообразия описаны как такие процессы.[^7]');
  const C138 = on2('Процесс-многообразие корректно: измельчение монотонно, ограничено и стабилизирует кривизну.');
  const F3D = on2(L('рядом — пирамида с разными дефектами в вершинах и призма (у обеих сумма $4$), а также тор с суммой $0$ (`pyramid_gauss_bonnet`, `prism_gauss_bonnet`, `torus_gauss_bonnet`).'));
  const F6A = on2('`ManifoldAsLimit.v` (0 аксиом): `shoelace` (рациональная площадь по вершинам), `square_area`${}=2$, `dodeca_area`${}=74/25$.');
  const F6B = on2('Сам процесс — `geometry/CirclePolygonProcess.v` (0 аксиом): вставка вершины между соседними вершинами вписанного многоугольника строго увеличивает площадь (`inscribed_refinement_grows`);');
  const F6C = on2(L('стадия $n$ — многоугольник с $4¤cdot2^n$ рациональными вершинами на окружности, вершины стадии входят в следующую, квадрат стороны не больше $4¤cdot4^{-n}$ (`stage_sides_shrink`), площадь строго растёт, остаётся меньше $4$, а поздние стадии отличаются от стадии $n$ не больше чем на $¤tfrac83¤cdot4^{-n}$ (капстоун `circle_is_a_polygon_process`);'));
  const F6E = on2('площади образуют процесс Коши (`poly_area_is_cauchy`), и ни одна стадия не достигает верхней границы процесса (`poly_area_never_attains`);');
  const F6F = on2('все площади меньше $22/7$, а с шестой стадии больше $223/71$ (`poly_area_archimedes_bounds`).');
  const F6G = on2('Двенадцатиугольник страницы содержит вершины квадрата (`square_vertices_in_dodeca`), но стадией этого процесса не является (`dodeca_is_no_polygon_stage`): его площадь лежит между площадями стадий $1$ и $2$ — $14/5$ и $6486/2125$.');
  const F6H = on2(L('Последовательность `approx` прежнего файла — схема $4-2¤cdot2^{-n}$ с пределом $4$ (`approx_tends_to_4`).'));
  const F6I = on2(L('Число $¤pi$ входит сюда как имя предела этого процесса: о пределе доказаны фундаментальность и названные границы; с другими процессами формализации, носящими имя $¤pi$ (ряд Лейбница, формула Мэчина), он теоремой не связан.'));
  const F7A = on2('`ProcessManifold.v`: запись `ProcessManifold` (числа вершин и рёбер, длина ребра и суммарный дефект на стадии $K$), `pm_refining`, `pm_curvature_stable`;');
  const F7B = on2('плоский и сферический примеры — записи с заданными формулами полей.');
  const F7C = on2('Сами вложенные триангуляции — `geometry/TriangulationRefinement.v` (0 аксиом): шаг уточнения заменяет треугольник тремя треугольниками с новой вершиной;');
  const F7D = on2('прежние вершины остаются и сохраняют дефект (`stellar_defect_old`), новая вершина плоская (`stellar_defect_new`), суммарный дефект не меняется (`stellar_total_defect`).');
  const F7E = on2('Уточнения икосаэдра на всякой стадии имеют суммарный дефект $4$ (`sphere_stage_total_defect`), уточнения триангулированного тора плоски в каждой вершине (`flat_stage_flat_everywhere`);');
  const F7F = on2(L('записи `sphere_manifold` и `flat_manifold` несут числа вершин и рёбер и дефект этих стадий, с приближением $¤pi¤approx22/7$ (`sphere_manifold_is_icosahedron_refinement`, `flat_manifold_is_torus_refinement`).'));
  const F7G = on2('Длина ребра — числовое поле записи, убывающее у обоих примеров (`flat_finer`, `sphere_finer`); с триангуляцией стадии оно теоремой не связано.');
  const F8A = on2('Экземпляр для окружности — `projective/ProjectiveLimitConstructive.v`: дуги стадий образуют проективную систему (`arc_tower`), всякая последовательность двоичных выборов есть нить (`arc_thread`), дуги нити вложены (`thread_arcs_nested`), а их левые концы образуют процесс Коши с модулем $2^{-n}$ (`thread_is_cauchy_point`).');
  const F8B = on2('Частичные суммы расстояния Фреше фундаментальны, хвост за стадией $N$ не больше $2^{-N}$ (`frechet_partials_cauchy`, `frechet_tail_modulus`); 0 аксиом.');

  // --- сноска 3: уточнение фразы шага 2
  for (const th of ['pyramid_gauss_bonnet', 'prism_gauss_bonnet', 'torus_gauss_bonnet'])
    fix('рядом — пирамида с разными дефектами в вершинах, призма и тор с суммой', th, { claim: F3D }, DGB);

  // --- место 2.5: окружность как процесс
  fix('Площадь *строго растёт* при измельчении и остаётся ограниченной сверху', 'refinement_grows_area',
    { theorem: 'inscribed_refinement_grows', file: CPP, assumptions: CL,
      note: KEPT + 'было одно сравнение 2 < 74/25 (refinement_grows_area, ManifoldAsLimit.v:120); теперь — ' + N_INS + ' Для стадий процесса: poly_area_strictly_increasing (:360).' });
  add({ theorem: 'poly_area_below_4', file: CPP, assumptions: CL, claim: C103,
    note: '«Ограниченной сверху … равной 4»: poly_area_below_4 (CirclePolygonProcess.v:430): forall n, poly_area n < 4; poly_area n — площадь многоугольника стадии (circle_polygon_area, :535). ' + CL + '.' });
  fix('Это *монотонный ограниченный рациональный процесс*', 'approx',
    { theorem: 'poly_area_is_cauchy', file: CPP, assumptions: CL,
      note: KEPT + 'процесс прежнего файла (approx) был схемой 4 − 2·2^(−n) с пределом 4; теперь — ' + N_CAU + ' ' + N_PI });
  add({ theorem: 'poly_area_never_attains', file: CPP, assumptions: CL, claim: C104, note: '«Не достигается ни одной конечной стадией»: ' + N_NEV });
  add({ theorem: 'poly_area_archimedes_bounds', file: CPP, assumptions: CL, claim: C104, note: 'Границы предела: ' + N_ARCH });
  fix('Каждая стадия — конечные рациональные данные (список вершин, рациональная площадь)', null,
    { theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, note: KEPT + N_CAP + ' ' + N_PI });
  fix('Окружность — монотонный ограниченный процесс вписанных рациональных многоугольников без последней стадии;', null,
    { theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, note: KEPT + N_CAP + ' ' + N_PI });
  fix('окружность — монотонный ограниченный процесс вписанных рациональных многоугольников без последней стадии, чья площадь', null,
    { theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, note: KEPT + N_CAP + ' ' + N_PI });
  fix('Многообразие — конкретный монотонный процесс (окружность из многоугольников), 0 аксиом', 'manifold_is_a_process',
    { theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL,
      note: KEPT + N_CAP + ' Цена верна: Print Assumptions всех 108 объявлений CirclePolygonProcess.v — Closed under the global context (_p12step3/VerifyStep3.v).' });
  fix('`ManifoldAsLimit.v` (0 аксиом): `shoelace` (рациональная площадь по вершинам), `square_area`${}=2$, `dodeca_area`${}=74/25$,', 'shoelace', { claim: F6A });
  fix('`refinement_grows_area` (измельчение строго растит площадь),', 'refinement_grows_area',
    { claim: F6B, theorem: 'inscribed_refinement_grows', file: CPP, assumptions: CL, page_price: '0 аксиом', note: DONE + ': сноска переписана. ' + N_INS });
  fix('капстоун `manifold_is_a_process`.', 'manifold_is_a_process',
    { claim: F6C, theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, page_price: '0 аксиом', note: DONE + ': сноска переписана. ' + N_CAP });
  add({ theorem: 'stage_sides_shrink', file: CPP, assumptions: CL, claim: F6C, page_price: '0 аксиом', note: N_SIDE });
  fix('и `no_maximal_stage` (нет последней стадии),', 'no_maximal_stage',
    { claim: F6E, theorem: 'poly_area_never_attains', file: CPP, assumptions: CL, page_price: '0 аксиом', note: DONE + ': сноска переписана. ' + N_NEV });
  add({ theorem: 'poly_area_is_cauchy', file: CPP, assumptions: CL, claim: F6E, page_price: '0 аксиом', note: N_CAU });
  add({ theorem: 'poly_area_archimedes_bounds', file: CPP, assumptions: CL, claim: F6F, page_price: '0 аксиом', note: N_ARCH });
  add({ theorem: 'square_vertices_in_dodeca', file: CPP, assumptions: CL, claim: F6G, page_price: '0 аксиом',
    note: 'square_vertices_in_dodeca (CirclePolygonProcess.v:153): incl square_pts dodeca_pts. ' + CL + '.' });
  add({ theorem: 'dodeca_is_no_polygon_stage', file: CPP, assumptions: CL, claim: F6G, page_price: '0 аксиом',
    note: 'dodeca_is_no_polygon_stage (CirclePolygonProcess.v:894): forall n, ~ poly_area n == shoelace dodeca_pts; dodeca_between_stages (:887): poly_area 1 < shoelace dodeca_pts < poly_area 2; poly_area_values (:436): poly_area 1 == 14 # 5, poly_area 2 == 6486 # 2125. ' + CL + '.' });
  fix('`approx` (строго возрастающий ограниченный процесс)', 'approx',
    { claim: F6H, theorem: 'approx_tends_to_4', file: CPP, assumptions: CL, page_price: '0 аксиом',
      note: DONE + ': последовательность approx названа схемой. approx_tends_to_4 (CirclePolygonProcess.v:130): forall eps, 0 < eps -> exists N, forall n, (N <= n)%nat -> 0 < 4 - approx n /\\ 4 - approx n < eps; approx n := 4 - 2 * half_pow n (ManifoldAsLimit.v:141). ' + CL + '.' });
  add({ theorem: null, file: CPP, claim: F6I, note: DONE + ' (вопрос 1 — вариант 1): фраза дописана. ' + N_PI });

  // --- место 2.6: процесс-многообразие
  fix('*Процесс-многообразие* — это последовательность вложенных триангуляций с измельчающимся шагом', 'ProcessManifold',
    { theorem: 'refine_total_defect', file: TR, assumptions: CL,
      note: KEPT + 'стадия была четвёркой чисел, «стабилизация» — набранной постоянной; теперь стадия — сама триангуляция: ' + N_REF + ' ' + N_STEP });
  add({ theorem: 'sphere_manifold_is_icosahedron_refinement', file: TR, assumptions: CL, claim: C115, note: '«Сферическое многообразие описано как такой процесс»: ' + N_SMR + ' ' + N_SPH });
  add({ theorem: 'flat_manifold_is_torus_refinement', file: TR, assumptions: CL, claim: C115, note: '«Плоское многообразие описано как такой процесс»: ' + N_FMR + ' ' + N_FLAT });
  fix('Процесс-многообразие корректно: измельчение монотонно, ограничено и стабилизирует кривизну.', null,
    { theorem: 'refine_total_defect', file: TR, assumptions: CL,
      note: KEPT + '«стабилизирует кривизну»: ' + N_REF + ' «Монотонно, ограничено» — об окружности: poly_area_strictly_increasing (CirclePolygonProcess.v:360), poly_area_below_4 (:430).' });
  add({ theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, claim: C138, note: '«Измельчение монотонно, ограничено»: ' + N_CAP });
  for (const th of ['ProcessManifold', 'pm_refining'])
    fix('`ProcessManifold.v`: запись `ProcessManifold` (вершины, рёбра, длина ребра, дефект на стадии $K$)', th, { claim: F7A });
  fix('`ProcessManifold.v`: запись `ProcessManifold` (вершины, рёбра, длина ребра, дефект на стадии $K$)', 'pm_curvature_stable',
    { claim: F7A, assumptions: CL,
      note: DONE + ': сноска переписана — поля записи названы точно. pm_curvature_stable (ProcessManifold.v:21): forall K, pm_total_deficit M (S K) == pm_total_deficit M K — дефект одинаков на всех стадиях (curvature_stable_is_constant, TriangulationRefinement.v:704). У примеров значение поля теперь выведено из триангуляций: sphere_manifold_is_icosahedron_refinement (:501), flat_manifold_is_torus_refinement (:577). ' + CL + '.' });
  fix('плоское и сферическое многообразия как процессы.', null,
    { claim: F7B, theorem: 'process_manifolds_of_the_record', file: TR, assumptions: CL,
      note: DONE + ': «плоское и сферическое многообразия как процессы» → «плоский и сферический примеры — записи с заданными формулами полей». process_manifolds_of_the_record (TriangulationRefinement.v:722): для flat_manifold и sphere_manifold доказаны pm_refining, pm_finer и pm_curvature_stable (недостававшие sphere_refining :680, flat_finer :697, sphere_finer :700). Три свойства записи не связывают её поля между собой (pm_properties_do_not_tie_fields, :715). ' + CL + '.' });
  add({ theorem: 'stellar', file: TR, assumptions: CL, claim: F7C, page_price: '0 аксиом',
    note: DONE + ': сноска дополнена. stellar (TriangulationRefinement.v:121): первый треугольник списка заменяется тремя (stellar_pieces, :111), куски дописываются в конец списка; прежний угол делится пополам между двумя кусками. Цена верна: Print Assumptions всех 74 объявлений файла — Closed under the global context (_p12step3/VerifyStep3.v).' });
  add({ theorem: 'stellar_defect_old', file: TR, assumptions: CL, claim: F7D, note: N_STO });
  add({ theorem: 'stellar_defect_new', file: TR, assumptions: CL, claim: F7D, note: N_STN });
  add({ theorem: 'stellar_total_defect', file: TR, assumptions: CL, claim: F7D, note: N_STT });
  add({ theorem: 'sphere_stage_total_defect', file: TR, assumptions: CL, claim: F7E, note: N_SPH });
  add({ theorem: 'flat_stage_flat_everywhere', file: TR, assumptions: CL, claim: F7E, note: N_FLAT });
  add({ theorem: 'sphere_manifold_is_icosahedron_refinement', file: TR, assumptions: CL, claim: F7F, note: N_SMR });
  add({ theorem: 'flat_manifold_is_torus_refinement', file: TR, assumptions: CL, claim: F7F, note: N_FMR });
  add({ theorem: 'flat_finer', file: TR, assumptions: CL, claim: F7G, note: N_FIN });
  add({ theorem: 'sphere_finer', file: TR, assumptions: CL, claim: F7G, note: N_FIN });

  // --- сноска 8: проективный предел (место 6.9 и сомнительное место 5)
  fix('стадийная фундаментальность (метрический проективный предел).', null,
    { assumptions: 'все 48 объявлений файла: Closed under the global context',
      note: 'MetricProjSys (:41), is_cauchy_proj (:247), converges_proj (:254) — определения есть. Цена: с 01.12 все 48 объявлений файла без аксиом — доказательство frechet_partials_cauchy (:295) заменено явной оценкой хвоста (proj_dist_partial_tail, :279); прежде две леммы стояли на Classical_Prop.classic. Экземпляр MetricProjSys построен: Q_metric_tower (projective/ProjectiveLimitConstructive.v:168). Четыре леммы прежнего файла с утверждением (0 = 0)%nat (:762–:777) остаются — вне главы.' }, PL);
  for (const th of ['arc_tower', 'arc_thread', 'thread_arcs_nested', 'thread_is_cauchy_point'])
    add({ theorem: th, file: PLC, assumptions: CL, claim: F8A, note: (th === 'arc_tower' ? DONE + ': сноска дополнена. ' : '') + N_ARC });
  add({ theorem: 'frechet_partials_cauchy', file: PL, assumptions: CL, claim: F8B, page_price: '0 аксиом', note: DONE + ' (вопрос 3 — вариант 1): ' + N_FRE });
  add({ theorem: 'frechet_tail_modulus', file: PLC, assumptions: CL, claim: F8B, page_price: '0 аксиом', note: N_FRE });
  save();
}

// ================================================================ глава XII.6 (текст не менялся; места 6.2, 6.9)
{
  const { fix, add, save } = open('part12-ch06');
  const C31 = on6('многообразие${}={}$процесс (рефайнинг / окружность-предел / проективный предел)');
  const C54 = on6('гладкое многообразие — не стена, а *процесс* (рефайнинг-триангуляция, 12.2): континуум-объект становится незавершающейся башней приближений');
  fix('многообразие — рефайнинг-триангуляция', 'ProcessManifold',
    { theorem: 'refine_total_defect', file: TR, assumptions: CL, note: KEPT + N_REF + ' Примеры: sphere_stage (:455), flat_stage (:542).' });
  fix('окружность — монотонный процесс вписанных многоугольников без последней стадии', 'manifold_is_a_process',
    { theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, note: KEPT + N_CAP + ' Без последней стадии: poly_area_never_attains (:873).' });
  fix('Система ToS-геометрии *покрывает* (0 аксиом)', 'frechet_partials_cauchy',
    { assumptions: CL,
      note: DONE + ' (вопрос 3 — вариант 1; формализацией, текст не менялся): ' + N_FRE + ' Две леммы, стоявшие на classic (frechet_partials_cauchy и frechet_tail_vanishes, :493), теперь закрыты; остальные 579 объявлений 41 файла кластера были закрыты при первой вычитке.' });
  fix('многообразие${}={}$процесс (рефайнинг / окружность-предел / проективный предел)', 'pm_refining',
    { theorem: 'refine_total_defect', file: TR, assumptions: CL, note: KEPT + '«Рефайнинг»: ' + N_REF + ' ' + N_SMR + ' Цена верна.' });
  fix('многообразие${}={}$процесс (рефайнинг / окружность-предел / проективный предел)', 'no_maximal_stage',
    { theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, note: KEPT + '«Окружность-предел»: ' + N_CAP + ' ' + N_NEV + ' Цена верна.' });
  add({ theorem: 'arc_tower', file: PLC, assumptions: CL, claim: C31, page_price: '0 аксиом', note: '«Проективный предел», экземпляр для окружности: ' + N_ARC });
  fix('гладкое многообразие — не стена, а *процесс* (рефайнинг-триангуляция, 12.2)', 'approx',
    { theorem: 'refine_total_defect', file: TR, assumptions: CL,
      note: KEPT + 'башня приближений теперь составлена из самих триангуляций: ' + N_REF + ' Процесс продолжается с любой стадии (refine_surface_add, :338).' });
  add({ theorem: 'circle_is_a_polygon_process', file: CPP, assumptions: CL, claim: C54, note: 'Башня приближений окружности: ' + N_CAP });
  fix('многообразие — рефайнинг-триангуляцией (12.2)', 'pm_curvature_stable',
    { theorem: 'refine_total_defect', file: TR, assumptions: CL, note: KEPT + N_REF });
  save();
}
