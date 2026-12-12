// Часть XII, шаг 6, страницы (2026-12-04): 8 правок — 7 в главе XII.5 и 1 в главе XII.1 — геодезические и
// гравитация (места 1.9, 5.1–5.4, 5.6, 6.6; вопросы 1 и 2 — первые варианты).
// Запускать ПОСЛЕ внесения правок. Формализация — новый src/geometry/DiscreteGeodesicsGravity.v;
// прежние файлы не менялись.
// Запуск: node patch-p12-step-06-pages.cjs  (затем relocate + merge по part12-ch05, -ch01, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 04.12 (Часть XII, шаг 6, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const Q1 = DONE + ' (вопрос 1 — вариант 1: абзац переписан по доказанному): ';
const Q2 = DONE + ' (вопрос 2 — вариант 1: названо условие стационарности): ';
const CL = 'Closed under the global context';
const DGG = 'src/geometry/DiscreteGeodesicsGravity.v';
const RD = 'src/geometry/ReggeDeficit.v';
const DG = 'src/geometry/DiscreteGeodesic.v';
const PG = 'src/process/ProcessGeodesic.v';
const GD = 'src/gravity/GeodesicDeviation.v';
const PR = 'src/process/ProcessRegge.v';
const PRV = 'src/process/ProcessReggeVariation.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE1 = page('01 Геометрия как рациональная и решёточная структура.md');
const PAGE5 = page('05 Геодезические и гравитация дискретно.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on1 = on(PAGE1, 'XII.1'), on5 = on(PAGE5, 'XII.5'), on6 = on(PAGE6, 'XII.6');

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
  return { j, fix, add, save };
}

// --- утверждения нового файла (номера строк — по src/geometry/DiscreteGeodesicsGravity.v)
const N_GLEN = 'glen_ge (DiscreteGeodesicsGravity.v:124): forall (P : Type) (d : P -> P -> Q), (forall a, d a a == 0) -> (forall a b c, d a c <= d a b + d b c) -> forall (l : list P) (a : P), d a (gend a l) <= glen d a l. Длина прежнего файла — частный случай (plen_is_glen, :136); квадрат евклидова расстояния такой метрикой не является (d2sq_no_triangle, :149). ' + CL + '.';
const N_SEG = 'on_segment_between (DiscreteGeodesicsGravity.v:210): forall (a b : DG.Point) (t : Q), 0 <= t -> t <= 1 -> DG.d1 a (seg_point a b t) + DG.d1 (seg_point a b t) b == DG.d1 a b; seg_point a b t = a + t(b − a) (:207). ' + CL + '.';
const N_REF = 'refinement_by_segment_point (DiscreteGeodesicsGravity.v:228): forall (l1 l2 : list DG.Point) (a q : DG.Point) (t : Q), 0 <= t -> t <= 1 -> DG.plen a (l1 ++ seg_point (DG.pend a l1) q t :: q :: l2) == DG.plen a (l1 ++ q :: l2) — вставка точки отрезка в любое звено любого пути; общий вид — plen_insert_anywhere (:220). ' + CL + '.';
const N_STAIR = 'staircase_is_shortest (DiscreteGeodesicsGravity.v:253): forall l a, staircase_up a l -> DG.plen a l == DG.d1 a (DG.pend a l). ' + CL + '.';
const N_STAB = 'stable_iff_outside_6M (DiscreteGeodesicsGravity.v:337): forall M L u, ~ L == 0 -> (0 < Vs2 M L u <-> 6 * M * u < 1); Vs M L u := (1 - 2*M*u) * (1 + L*L*u*u) (:326); Vs1, Vs2, Vs3 — коэффициенты разложения Vs(u + h) − Vs(u) по степеням h (Vs_expand, :331), условие круговой орбиты — Vs1 M L u == 0. ' + CL + '.';
const N_ISCO = 'isco_is_6M (DiscreteGeodesicsGravity.v:353): forall M L u, 0 < M -> ~ L == 0 -> (Vs1 M L u == 0 /\\ Vs2 M L u == 0) <-> (u == 1 / (6 * M) /\\ L * L == 12 * M * M). isco_M5 (:379): при M = 5 это u = 1 / shell_radius 1 29, то есть радиус 30, и L² = 300. ' + CL + '.';
const N_KEP = 'kepler_third_law_circular (DiscreteGeodesicsGravity.v:396): forall M L u, Vs1 M L u == 0 -> (L*u*u) * (L*u*u) * ((1 - 2*M*u) * (1 - 2*M*u)) == (M*u*u*u) * Vs M L u — закон Ω²r³ = M для круговой орбиты, записанный без деления (Ω = L·u²·(1 − 2Mu)/E, E² = Vs). Отношение T²/r³ = 4π²/M содержит π²; рационально само тождество Ω²r³ = M. ' + CL + '.';
const N_NEWT = 'file_potential_is_Vnewt (DiscreteGeodesicsGravity.v:297): effective_potential прежнего файла как функция u = 1/r есть Vnewt M L u = L²u²/2 − Mu + 1/2 (:295), без члена −ML²u³; file_potential_every_circular_orbit_stable (:312): forall M L u h, ~ L == 0 -> ~ h == 0 -> L*L*u - M == 0 -> Vnewt M L u < Vnewt M L (u + h). ' + CL + '.';
const N_FLAT = 'flat_no_deviation (DiscreteGeodesicsGravity.v:473): forall (p q v : plane_vec) (t : Q), veq (vsub (line q v t) (line p v t)) (vsub q p). ' + CL + '.';
const N_CONE = 'cone_deviation_linear (DiscreteGeodesicsGravity.v:479): forall (c s : Q) (p q v : plane_vec) (t : Q), veq (vsub (line q (rotv c s v) t) (line p v t)) (line (vsub q p) (vsub (rotv c s v) v) t). cone_deviation_rate (:485): c*c + s*s == 1 -> nrm2 (vsub (rotv c s v) v) == 2 * (1 - c) * nrm2 v. ' + CL + '.';
const N_DEV0 = 'deviation_zero_iff_no_deficit (DiscreteGeodesicsGravity.v:501): forall (c s : Q) (v : plane_vec), c*c + s*s == 1 -> 0 < nrm2 v -> (nrm2 (vsub (rotv c s v) v) == 0 <-> (c == 1 /\\ s == 0)). ' + CL + '.';
const N_UNI = 'uniform_field_cancels (DiscreteGeodesicsGravity.v:524): forall (x y : nat -> Q) (g : Q), (forall n, second_difference x n == g) -> (forall n, second_difference y n == g) -> forall n, second_difference (fun j => y j - x j) n == 0; zero_second_diff_is_inertial (:533): нулевая вторая разность — равномерное движение. ' + CL + '.';
const N_TIDE = 'field_gradient_gives_tide (DiscreteGeodesicsGravity.v:560): forall (x y : nat -> Q) (g k : Q), (forall n, second_difference x n == g - k * x (S n)) -> (forall n, second_difference y n == g - k * y (S n)) -> forall n, second_difference (fun j => y j - x j) n == - (k * (y (S n) - x (S n))). ' + CL + '.';
const N_RED = 'time_edge_redshift (DiscreteGeodesicsGravity.v:600): forall M ell tau0 k1 k2, 0 < M -> 0 < ell -> 0 < tau0 -> (k1 < k2)%nat -> schwarz_time_edge M ell tau0 k1 < schwarz_time_edge M ell tau0 k2 (schwarz_time_edge — process/ProcessSchwarzschildRegge.v:40); из schwarzschild_factor_increasing (:581). ' + CL + '.';
const N_STAT = 'stationarity_iff_total_deficit_zero (DiscreteGeodesicsGravity.v:621): forall K val ell, 0 < ell -> (regge_true_derivative K val ell == 0 <-> total_deficit_sum K val == 0). ' + CL + '.';
const N_EUL = 'closed_surface_stationary_iff_euler_zero (DiscreteGeodesicsGravity.v:639): forall (K E F : nat) (val : nat -> nat) (ell : Q), 0 < ell -> (2 * E = 3 * F)%nat -> valence_sum K val = (3 * F)%nat -> (regge_true_derivative K val ell == 0 <-> inject_Z (Z.of_nat K) - inject_Z (Z.of_nat E) + inject_Z (Z.of_nat F) == 0). ' + CL + '.';
const N_NF = 'stationary_not_flat (DiscreteGeodesicsGravity.v:630): forall ell, 0 < ell -> regge_true_derivative 2 val57 ell == 0; решётка val57 не плоская — валентности 5 и 7 (zero_total_deficit_not_flat, ReggeDeficit.v:163). ' + CL + '.';
const N_CAP = 'Theorem regge_is_discrete_gr : forall K ell Hpos, regge_weight (mkRegge K (fun _ => 6%nat) ell Hpos) == 1 (ProcessRegge.v:219), доказательство — exact flat_weight_one; то же утверждение под именем capstone_is_flat_weight_one (DiscreteGeodesicsGravity.v:617). ' + CL + '.';
const N_VAR = 'regge_equation_uniform (ProcessReggeVariation.v:166): 0 < ell -> regge_true_derivative K valences ell == 0 -> total_deficit_sum K valences == 0 — вариация по одной общей длине ребра. ' + CL + '.';

// ================================================================ глава XII.5
{
  const { fix, add, save } = open('part12-ch05');
  // --- основной текст после правок
  const C61 = on5('ToS держит и это дискретно и рационально. На плоском участке параллельные пути сохраняют расстояние (нулевая девиация);');
  const C62 = on5('при обходе вершины с угловым дефектом с двух сторон пути расходятся линейно, и скорость расхождения нулевая ровно тогда, когда дефекта нет;');
  const C63 = on5('однородное поле из относительного движения двух падающих тел выпадает (принцип эквивалентности), а градиент поля даёт относительное ускорение — прилив;');
  const C65 = on5('ход часов на решётке Шварцшильда растёт с удалением от центра — это *гравитационное красное смещение*; всё — конечными рациональными величинами.[^3]');
  const C86 = on5(L('Так гравитация над $ℚ$ предъявляется *как геометрия*: рациональный дефект на петлях; варьирование действия по общей длине ребра даёт условие стационарности — нулевой суммарный дефект, а уравнение поля на каждой петле остаётся горизонтом.'));
  const C114 = on5('девиация — кривизна как приливы (расхождение у вершины с дефектом, прилив, красное смещение, эквивалентность);');
  // --- сноски после правок
  const F1A = on5('`geodesic_insert` (вставка точки между концами двухточечного пути).');
  const F1B = on5('Измельчение целиком — `geometry/DiscreteGeodesicsGravity.v`: точка отрезка лежит между его концами (`on_segment_between`), и вставка такой точки в любое звено любого пути длины не меняет (`refinement_by_segment_point`);');
  const F1C = on5('всякая монотонная «лесенка» — кратчайший путь (`staircase_is_shortest`);');
  const F1D = on5('«путь не короче расстояния между концами» верно во всякой рациональнозначной метрике с неравенством треугольника (`glen_ge`).');
  const F2A = on5(L('`ProcessGeodesic.v`: `effective_potential` (потенциал без члена $-ML^2/r^3$),'));
  const F2B = on5(L('`isco_radius` (радиус оболочки $30$ при $M{=}5$ — значение, а не вывод),'));
  const F2C = on5(L('`kepler_T_sq_over_r3` и `kepler_ratio` (постоянная $4¤pi^2/M$ с приближением $¤pi¤approx22/7$),'));
  const F2D = on5(L('Сам вывод — `geometry/DiscreteGeodesicsGravity.v`: для потенциала Шварцшильда $V(u)=(1-2Mu)(1+L^2u^2)$, $u=1/r$, круговая орбита устойчива ровно при $r>6M$ (`stable_iff_outside_6M`);'));
  const F2E = on5(L('последняя устойчивая орбита — $r=6M$, $L^2=12M^2$ (`isco_is_6M`), при $M=5$ это радиус $30$ (`isco_M5`);'));
  const F2F = on5(L('третий закон Кеплера для круговой орбиты, $¤Omega^2r^3=M$, записан без деления (`kepler_third_law_circular`).'));
  const F2G = on5('У потенциала прежнего файла последней устойчивой орбиты нет (`file_potential_every_circular_orbit_stable`).');
  const F3A = on5('`gravity/GeodesicDeviation.v`: `metric_deviation` и `curvature_shortens`, `zero_deviation_flat`, `equivalence_principle_local`, `gravitational_redshift` — значения модельных формул файла на выписанных числах.');
  const F3B = on5('Сами утверждения — `geometry/DiscreteGeodesicsGravity.v`: параллельные прямые пути на плоскости сохраняют разность (`flat_no_deviation`);');
  const F3C = on5(L('при обходе вершины с дефектом с двух сторон разность путей растёт линейно (`cone_deviation_linear`), квадрат скорости расхождения равен $2(1-c)¤lVert v¤rVert^2$, где $(c,s)$ — поворот на угол дефекта, и равен нулю ровно при отсутствии дефекта (`cone_deviation_rate`, `deviation_zero_iff_no_deficit`);'));
  const F3D = on5('однородное поле выпадает из относительного движения двух тел (`uniform_field_cancels`), а градиент поля даёт относительное ускорение, пропорциональное расстоянию между ними (`field_gradient_gives_tide`);');
  const F3E = on5('временное ребро решётки Шварцшильда растёт с номером оболочки (`time_edge_redshift`).');
  const F4A = on5(L('`flat_lattice_zero_action` и `regge_is_discrete_gr` — вес плоской решётки равен $1$; аналогия действия Редже с действием Эйнштейна–Гильберта — чтение (динамика — предмет физики).'));
  const F4B = on5('Вариация по общей длине ребра — `regge_equation_uniform` (`process/ProcessReggeVariation.v`; свод — `process/ProcessDiscreteEinstein.v`): действие стационарно ровно тогда, когда суммарный дефект равен нулю (`stationarity_iff_total_deficit_zero`, `geometry/DiscreteGeodesicsGravity.v`);');
  const F4C = on5(L('для замкнутой триангуляции это условие $V-E+F=0$ (`closed_surface_stationary_iff_euler_zero`), и оно не означает плоской решётки (`stationary_not_flat`);'));
  const F4D = on5('теорема Гаусса–Бонне для решётки — `regge_gauss_bonnet` (`geometry/ReggeDeficit.v`).');
  const F4E = on5('Уравнения поля на каждой петле в формализации нет.');

  // --- место 5.1: измельчение (текст главы не менялся; сноска 1 дополнена)
  fix('а вставка точки *на* отрезке длины не меняет.', 'geodesic_insert',
    { theorem: 'refinement_by_segment_point', file: DGG, assumptions: CL,
      note: KEPT + 'заключение geodesic_insert (DiscreteGeodesic.v:140) совпадало с посылкой; теперь — ' + N_SEG + ' ' + N_REF });
  fix('Доказанное finite-ядро — именно эта *минимальность* и *инвариантность при', null,
    { theorem: 'refinement_by_segment_point', file: DGG, assumptions: CL,
      note: KEPT + 'минимальность — plen_ge, straight_is_shortest (DiscreteGeodesic.v:116, :130); инвариантность при измельчении — ' + N_REF + ' Достижение минимума на всякой «лесенке»: ' + N_STAIR });
  fix(L('*Геодезическая — роль-экстремаль: кратчайший дискретный путь (любой путь $¤geq$ прямого,'), null,
    { theorem: 'refinement_by_segment_point', file: DGG, assumptions: CL,
      note: KEPT + 'сводка раздела. Измельчение: ' + N_REF + ' Орбита: ' + N_ISCO + ' ' + N_KEP });
  fix(L('Геодезическая корректна как экстремаль: любой путь $¤geq$ прямого'), null,
    { theorem: 'refinement_by_segment_point', file: DGG, assumptions: CL,
      note: KEPT + 'первые два утверждения — plen_ge (DiscreteGeodesic.v:116), straight_is_shortest (:130); «измельчение его не меняет» — ' + N_REF });
  fix('*Геодезическая* стала роль-экстремалью — кратчайшим дискретным путём', null,
    { theorem: 'refinement_by_segment_point', file: DGG, assumptions: CL,
      note: KEPT + 'итог главы. Измельчение: ' + N_REF + ' Орбита: ' + N_ISCO + ' ' + N_KEP });
  fix('`geodesic_insert` (инвариантность при измельчении)', 'geodesic_insert',
    { claim: F1A, assumptions: CL, page_price: '0 аксиом',
      note: DONE + ': «(инвариантность при измельчении)» → «(вставка точки между концами двухточечного пути)». Theorem geodesic_insert : forall a m b, d1 a m + d1 m b == d1 a b -> plen a [m; b] == plen a [b] (DiscreteGeodesic.v:140); заключение равносильно посылке (geodesic_insert_concl_is_premise, DiscreteGeodesicsGravity.v:160). Цена верна. ' + CL + '.' });
  add({ theorem: 'on_segment_between', file: DGG, assumptions: CL, claim: F1B, note: DONE + ': сноска дополнена. ' + N_SEG });
  add({ theorem: 'refinement_by_segment_point', file: DGG, assumptions: CL, claim: F1B, note: N_REF });
  add({ theorem: 'staircase_is_shortest', file: DGG, assumptions: CL, claim: F1C, note: N_STAIR });
  add({ theorem: 'glen_ge', file: DGG, assumptions: CL, claim: F1D, note: N_GLEN });

  // --- место 5.2: орбиты (текст главы не менялся; сноска 2 переписана)
  fix(L('ToS считает её над $ℚ$ на конкретных примерах: эффективный потенциал, радиус последней'), null,
    { theorem: 'isco_is_6M', file: DGG, assumptions: CL,
      note: KEPT + 'в прежнем файле стояли равенство (29 + 1)·1 = 30 и постоянная с π ≈ 22/7; теперь радиус последней устойчивой орбиты выведен: ' + N_ISCO + ' Устойчивость: ' + N_STAB + ' Закон Кеплера: ' + N_KEP });
  add({ theorem: 'kepler_third_law_circular', file: DGG, assumptions: CL,
    claim: on5(L('ToS считает её над $ℚ$ на конкретных примерах: эффективный потенциал, радиус последней устойчивой орбиты (ISCO), кеплеров закон $T^2/r^3$ — всё рациональными величинами.[^2]')),
    note: '«Кеплеров закон»: ' + N_KEP });
  fix('Оба лица — одна роль: геодезическая есть *экстремаль*, реализованная', null,
    { theorem: 'stable_iff_outside_6M', file: DGG, assumptions: CL,
      note: KEPT + 'условия экстремума для орбиты в прежнем файле не было; теперь круговая орбита — точка, где первый коэффициент разложения потенциала равен нулю (Vs1 M L u == 0; Vs_expand, DiscreteGeodesicsGravity.v:331), и о ней доказано: ' + N_STAB + ' ' + N_ISCO });
  fix('и рациональная орбита (ISCO, Кеплер);', null,
    { theorem: 'isco_is_6M', file: DGG, assumptions: CL, note: KEPT + N_ISCO + ' ' + N_KEP });
  fix('`ProcessGeodesic.v`: `effective_potential`,', 'effective_potential',
    { claim: F2A, assumptions: CL,
      note: DONE + ': в сноске названо, чем потенциал файла отличается от потенциала Шварцшильда. Definition effective_potential (ProcessGeodesic.v:11): L*L/(2*r*r) + f/2, f = 1 − 2M/r. ' + N_NEWT });
  fix('`isco_radius` (последняя устойчивая орбита — радиус', 'isco_radius',
    { claim: F2B, assumptions: CL,
      note: DONE + ': «(последняя устойчивая орбита — радиус 30 в шварцшильдовых единицах M=5)» → «(радиус оболочки 30 при M=5 — значение, а не вывод)». Lemma isco_radius : shell_radius 1 29 == 30 (ProcessGeodesic.v:18). ' + CL + '.' });
  fix('`kepler_T_sq_over_r3` и `kepler_ratio` (', 'kepler_T_sq_over_r3',
    { claim: F2C, assumptions: CL,
      note: DONE + L(': «($T^2/r^3$ как рациональное отношение)» → «(постоянная $4¤pi^2/M$ с приближением $¤pi¤approx22/7$)». ') + 'Definition kepler_T_sq_over_r3 (M : Q) : Q := 4 * (22#7) * (22#7) / M (ProcessGeodesic.v:52); kepler_constant_uses_22_7 (DiscreteGeodesicsGravity.v:422). ' + CL + '.' });
  fix('`kepler_T_sq_over_r3` и `kepler_ratio` (', 'kepler_ratio',
    { claim: F2C, assumptions: CL,
      note: DONE + ': сноска называет приближение. Lemma kepler_ratio : kepler_T_sq_over_r3 5 == 1936 # 245 (ProcessGeodesic.v:54) — значение постоянной 4·(22/7)²/5. ' + CL + '.' });
  add({ theorem: 'stable_iff_outside_6M', file: DGG, assumptions: CL, claim: F2D, note: DONE + ': сноска дополнена. ' + N_STAB });
  add({ theorem: 'isco_is_6M', file: DGG, assumptions: CL, claim: F2E, note: N_ISCO });
  add({ theorem: 'isco_M5', file: DGG, assumptions: CL, claim: F2E, note: N_ISCO });
  add({ theorem: 'kepler_third_law_circular', file: DGG, assumptions: CL, claim: F2F, note: N_KEP });
  add({ theorem: 'file_potential_every_circular_orbit_stable', file: DGG, assumptions: CL, claim: F2G, note: N_NEWT });

  // --- место 5.3: девиация, эквивалентность, красное смещение (вопрос 1 — вариант 1)
  fix('ToS держит и это дискретно и рационально. На плоском участке соседние пути не отклоняются', 'zero_deviation_flat',
    { claim: C61, theorem: 'flat_no_deviation', file: DGG, assumptions: CL,
      note: Q1 + '«соседние пути не отклоняются» → «параллельные пути сохраняют расстояние». Было 3 − 3 = 0 (zero_deviation_flat, GeodesicDeviation.v:57); теперь — ' + N_FLAT });
  fix('кривизна меняет их относительную длину — в рациональной модели файла', 'curvature_shortens',
    { claim: C62, theorem: 'deviation_zero_iff_no_deficit', file: DGG, assumptions: CL,
      note: Q1 + 'слова об укорочении заменены на расхождение у вершины с дефектом. Было 3 − 4 < 0 (curvature_shortens, GeodesicDeviation.v:67); теперь — ' + N_DEV0 + ' «Кривизна укорачивает» в общем виде — горизонт.' });
  add({ theorem: 'cone_deviation_linear', file: DGG, assumptions: CL, claim: C62, note: '«Пути расходятся линейно»: ' + N_CONE });
  fix('локально свободное падение неотличимо от инерции (принцип эквивалентности);', 'equivalence_principle_local',
    { claim: C63, theorem: 'uniform_field_cancels', file: DGG, assumptions: CL,
      note: Q1 + 'было «расстояние от вершины до неё самой равно нулю» (equivalence_principle_local, GeodesicDeviation.v:77); теперь — ' + N_UNI });
  add({ theorem: 'field_gradient_gives_tide', file: DGG, assumptions: CL, claim: C63, note: '«Градиент поля даёт относительное ускорение — прилив»: ' + N_TIDE });
  fix('а разность кривизны у источника и приёмника даёт *гравитационное красное смещение*', 'gravitational_redshift',
    { claim: C65, theorem: 'time_edge_redshift', file: DGG, assumptions: CL,
      note: Q1 + '«разность кривизны у источника и приёмника» → «ход часов на решётке Шварцшильда растёт с удалением от центра». Было значение формулы 1 + (cs − cr)/10 на одной паре чисел (gravitational_redshift, GeodesicDeviation.v:90); теперь — ' + N_RED });
  fix('девиация — кривизна как приливы (укорочение, красное смещение, эквивалентность);', null,
    { claim: C114, theorem: 'deviation_zero_iff_no_deficit', file: DGG, assumptions: CL,
      note: Q1 + '«(укорочение, красное смещение, эквивалентность)» → «(расхождение у вершины с дефектом, прилив, красное смещение, эквивалентность)». ' + N_DEV0 + ' Прилив: field_gradient_gives_tide (:560); красное смещение: time_edge_redshift (:600); эквивалентность: uniform_field_cancels (:524).' });
  // итоговая строка раздела — тезис автора курсивом; по слову автора (вопрос 1, вариант 1) не менялась
  fix('*Кривизна ощущается как девиация геодезических (приливы): на плоскости расхождения нет, кривизна', null,
    { verdict: 'mismatch-statement',
      note: 'Итоговая строка раздела (курсив, тезис автора); при правке абзаца 04.12 оставлена как есть. Два из четырёх её утверждений теперь стоят на теоремах: «на плоскости расхождения нет» — flat_no_deviation (DiscreteGeodesicsGravity.v:473); «падение локально неотличимо от инерции» — uniform_field_cancels (:524). Два — без теоремы: «кривизна укорачивает» (в общем виде — горизонт; доказано расхождение у вершины с дефектом, deviation_zero_iff_no_deficit, :501) и «разность кривизны даёт красное смещение» (доказано другое: ход временного ребра решётки Шварцшильда растёт с номером оболочки, time_edge_redshift, :600). Вопрос автору — в закрытии Части XII.' });
  // сноска 3
  for (const th of ['metric_deviation', 'curvature_shortens']) {
    fix('`gravity/GeodesicDeviation.v`: `metric_deviation` и `curvature_shortens`', th,
      { claim: F3A, assumptions: th === 'metric_deviation' ? undefined : CL,
        note: DONE + ': сноска 3 переписана — пять имён прежнего файла названы значениями модельных формул на выписанных числах. '
          + (th === 'metric_deviation'
            ? 'Definition metric_deviation (flat_dist curved_dist : nat) : Z := Z.of_nat curved_dist - Z.of_nat flat_dist (GeodesicDeviation.v:26).'
            : 'Theorem curvature_shortens : (metric_deviation 4%nat 3%nat < 0)%Z (GeodesicDeviation.v:67): 3 − 4 < 0; при обратном порядке чисел знак обратный (deviation_opposite_sign, DiscreteGeodesicsGravity.v:435). ' + CL + '.') });
  }
  fix('`zero_deviation_flat` (на плоскости девиации нет)', 'zero_deviation_flat',
    { claim: F3A, assumptions: CL,
      note: DONE + ': сноска 3 переписана. Theorem zero_deviation_flat : metric_deviation 3%nat 3%nat = 0%Z (GeodesicDeviation.v:57): 3 − 3 = 0; верно для всякого числа (zero_deviation_any_number, DiscreteGeodesicsGravity.v:431). ' + CL + '.' });
  fix('`equivalence_principle_local` (локальная неотличимость падения от инерции)', 'equivalence_principle_local',
    { claim: F3A, assumptions: CL,
      note: DONE + ': сноска 3 переписана. Theorem equivalence_principle_local : geodesic_length_path 0 0 = 0 /\\ geodesic_length_cycle 0 0 4 = 0 (GeodesicDeviation.v:77); верно для всякой вершины (self_distance_zero_any, DiscreteGeodesicsGravity.v:440). ' + CL + '.' });
  fix('`gravitational_redshift` (сдвиг частоты от разности кривизны)', 'gravitational_redshift',
    { claim: F3A, assumptions: CL,
      note: DONE + ': сноска 3 переписана. Theorem gravitational_redshift : freq_ratio 1 (-(1#4)) > 1 (GeodesicDeviation.v:90); freq_ratio cs cr := 1 + (cs - cr) / 10 (:30) — значение формулы из определения (freq_ratio_is_linear, DiscreteGeodesicsGravity.v:453). ' + CL + '.' });
  add({ theorem: 'flat_no_deviation', file: DGG, assumptions: CL, claim: F3B, note: DONE + ': сноска дополнена. ' + N_FLAT });
  add({ theorem: 'cone_deviation_linear', file: DGG, assumptions: CL, claim: F3C, note: N_CONE });
  add({ theorem: 'cone_deviation_rate', file: DGG, assumptions: CL, claim: F3C, note: N_CONE });
  add({ theorem: 'deviation_zero_iff_no_deficit', file: DGG, assumptions: CL, claim: F3C, note: N_DEV0 });
  add({ theorem: 'uniform_field_cancels', file: DGG, assumptions: CL, claim: F3D, note: N_UNI });
  add({ theorem: 'field_gradient_gives_tide', file: DGG, assumptions: CL, claim: F3D, note: N_TIDE });
  add({ theorem: 'time_edge_redshift', file: DGG, assumptions: CL, claim: F3E, note: N_RED });

  // --- места 5.4 и 5.6: «капстоун» и вариация (вопрос 2 — вариант 1)
  fix(L('Так гравитация над $ℚ$ предъявляется *как геометрия*: рациональный дефект на петлях, чьё'), 'regge_equation_uniform',
    { claim: C86, theorem: 'stationarity_iff_total_deficit_zero', file: DGG, assumptions: CL,
      note: Q2 + '«чьё варьирование даёт дискретное уравнение поля» → «варьирование действия по общей длине ребра даёт условие стационарности — нулевой суммарный дефект, а уравнение поля на каждой петле остаётся горизонтом». ' + N_STAT + ' ' + N_VAR });
  for (const th of ['flat_lattice_zero_action', 'regge_is_discrete_gr']) {
    fix('`flat_lattice_zero_action` и капстоун `regge_is_discrete_gr`', th,
      { claim: F4A, assumptions: CL,
        note: DONE + ': «капстоун `regge_is_discrete_gr` (Редже как дискретный геометрический аналог действия Эйнштейна–Гильберта…)» → «`regge_is_discrete_gr` — вес плоской решётки равен 1; аналогия … — чтение». '
          + (th === 'regge_is_discrete_gr' ? N_CAP
            : 'Lemma flat_lattice_zero_action : forall K ell Hpos, regge_action (mkRegge K (fun _ => 6%nat) ell Hpos) == 0 (ProcessRegge.v:178). ' + CL + '.') });
  }
  fix('Дискретное вариационное чтение уравнения поля — `process/ProcessDiscreteEinstein.v`.', null,
    { claim: F4B, theorem: 'regge_equation_uniform', file: PRV, assumptions: CL,
      note: DONE + ': сноска называет теорему о вариации и её файл. ' + N_VAR + ' В process/ProcessDiscreteEinstein.v — свод (15 Qed, все ' + CL + '): семь утверждений о плоской решётке, остальные — о других объектах.' });
  add({ theorem: 'stationarity_iff_total_deficit_zero', file: DGG, assumptions: CL, claim: F4B, note: N_STAT });
  add({ theorem: 'closed_surface_stationary_iff_euler_zero', file: DGG, assumptions: CL, claim: F4C, note: N_EUL });
  add({ theorem: 'stationary_not_flat', file: DGG, assumptions: CL, claim: F4C, note: N_NF });
  add({ theorem: 'regge_gauss_bonnet', file: RD, assumptions: CL, claim: F4D,
    note: 'regge_gauss_bonnet (ReggeDeficit.v:135): для замкнутой триангуляции (2E = 3F, сумма валентностей 3F) суммарный дефект равен 2π·(V − E + F) с π ≈ 22/7. ' + CL + '.' });
  add({ theorem: null, file: DGG, claim: F4E,
    note: 'Граница названа верно: вариация в формализации одна — по общей длине ребра (regge_equation_uniform, ProcessReggeVariation.v:166); для уравнения на каждой петле нужны углы как функции длин рёбер (корни и арккосинусы) — горизонт.' });
  save();
}

// ================================================================ глава XII.1 (место 1.9)
{
  const { fix, add, save } = open('part12-ch01');
  const X5 = on1(L('`DiscreteGeodesic.v`: `plen_ge` — любой путь не короче прямого расстояния (в метрике $¤ell^1$ — сумме модулей разностей координат); для всякой рациональнозначной метрики с неравенством треугольника — `glen_ge` (`geometry/DiscreteGeodesicsGravity.v`).'));
  fix('а геодезическая — *кратчайшим дискретным путём* (глава 12.4–12.5).[^5]', 'straight_is_shortest',
    { assumptions: CL,
      note: KEPT + 'метрика теперь названа в сноске 5 (сумма модулей разностей координат). straight_is_shortest (DiscreteGeodesic.v:130) и plen_ge (:116) — для расстояния d1 (:46); для всякой метрики: ' + N_GLEN });
  fix('`DiscreteGeodesic.v`: `plen_ge` — любой путь не короче прямого расстояния', 'plen_ge',
    { claim: X5, assumptions: CL,
      note: DONE + L(': сноска 5 дополнена — «(в метрике $¤ell^1$ — сумме модулей разностей координат); для всякой рациональнозначной метрики с неравенством треугольника — `glen_ge`». ') + 'plen_ge (DiscreteGeodesic.v:116) — для расстояния d1 (:46). ' + CL + '.' });
  add({ theorem: 'glen_ge', file: DGG, assumptions: CL, claim: X5, note: N_GLEN });
  save();
}

// ================================================================ глава XII.6 (место 6.6; текст не менялся)
{
  const { fix, save } = open('part12-ch06');
  on6('Геодезическая — роль-экстремаль (кратчайший дискретный путь / орбита)');
  on6('геодезические дискретно (кратчайший путь; орбиты ISCO/Кеплер)');
  fix('Геодезическая — роль-экстремаль (кратчайший дискретный путь / орбита)', 'isco_radius',
    { theorem: 'isco_is_6M', file: DGG, assumptions: CL,
      note: KEPT + '«орбита» в прежнем файле — значения определений на числах; теперь — ' + N_STAB + ' ' + N_ISCO });
  fix('геодезические дискретно (кратчайший путь; орбиты ISCO/Кеплер)', 'isco_factor',
    { theorem: 'isco_is_6M', file: DGG, assumptions: CL, note: KEPT + '«ISCO»: ' + N_ISCO + ' Цена верна.' });
  fix('геодезические дискретно (кратчайший путь; орбиты ISCO/Кеплер)', 'kepler_ratio',
    { theorem: 'kepler_third_law_circular', file: DGG, assumptions: CL, note: KEPT + '«Кеплер»: ' + N_KEP + ' Цена верна.' });
  save();
}
