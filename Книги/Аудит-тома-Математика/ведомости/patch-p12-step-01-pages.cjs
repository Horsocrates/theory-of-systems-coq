// Часть XII, шаг 1, страницы (2026-12-01): 9 правок главы XII.1 — рациональная и решёточная геометрия
// (места 1.1–1.5; вопрос 1 — вариант 1); главы XII.6 касаются места 6.7, 6.8 (текст не менялся).
// Запускать ПОСЛЕ внесения правок. Формализация — новые src/geometry/RationalLoci.v, LatticePick.v,
// LatticeRegularPolygons.v; прежние файлы не менялись.
// Запуск: node patch-p12-step-01-pages.cjs  (затем relocate + merge по part12-ch01, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 01.12 (Часть XII, шаг 1, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const RL = 'src/geometry/RationalLoci.v';
const LPK = 'src/geometry/LatticePick.v';
const LRP = 'src/geometry/LatticeRegularPolygons.v';
const PTR = 'src/stdlib/PythagoreanTree.v';
const RSP = 'src/stdlib/RationalSphere.v';
const CDU = 'src/stdlib/ConicDuality.v';
const PKT = 'src/stdlib/PickTheorem.v';
const LPG = 'src/stdlib/LatticePolygons.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE1 = page('01 Геометрия как рациональная и решёточная структура.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on1 = on(PAGE1, 'XII.1'), on6 = on(PAGE6, 'XII.6');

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
const N_BN = 'bnode_child_hyp_grows (RationalLoci.v:132): forall a b c, bnode (a, b, c) -> c < snd (barA a b c) /\\ c < snd (barB a b c) /\\ c < snd (barC a b c); bnode (:108) — узлы, получаемые из (3, 4, 5) тремя матрицами Барнинга. Для матриц A и C рост требует пифагоровости (barA_hyp_grows :93, barC_hyp_grows :98; без неё неверно — barA_hyp_grows_needs_pyth :103). ' + CL + '.';
const N_BP = 'bnode_positive_pyth (RationalLoci.v:115): forall t, bnode t -> let \'(a, b, c) := t in 0 < a /\\ 0 < b /\\ 5 <= c /\\ a*a + b*b = c*c. ' + CL + '.';
const N_BI = 'bnode_not_isosceles (RationalLoci.v:141): forall a b c, bnode (a, b, c) -> a <> b — из no_isosceles_pyth (PythagoreanTree.v:126). ' + CL + '.';
const N_SF = 'stereographic_Q_on_sphere (RationalLoci.v:171): forall p q : Q, ster_x p q * ster_x p q + ster_y p q * ster_y p q + ster_z p q * ster_z p q == 1; ster_x, ster_y, ster_z (:157–159) — 2p, 2q и p² + q² − 1, делённые на p² + q² + 1. ' + CL + '.';
const N_SC = 'stereographic_Q_complete (RationalLoci.v:180): forall x y z : Q, x*x + y*y + z*z == 1 -> ~ z == 1 -> ster_x (x / (1 - z)) (y / (1 - z)) == x /\\ ster_y … == y /\\ ster_z … == z. ' + CL + '.';
const N_SI = 'stereographic_Q_injective (RationalLoci.v:201): forall p q : Q, ~ ster_z p q == 1 /\\ ster_x p q / (1 - ster_z p q) == p /\\ ster_y p q / (1 - ster_z p q) == q. ' + CL + '.';
const N_SPH = 'sphere_rational_points_exactly (RationalLoci.v:216): forall x y z : Q, x*x + y*y + z*z == 1 <-> ((x == 0 /\\ y == 0 /\\ z == 1) \\/ exists p q : Q, x == ster_x p q /\\ y == ster_y p q /\\ z == ster_z p q). ' + CL + '.';
const N_SD = 'no_rational_diagonal_sphere (RationalLoci.v:238): forall x : Q, ~ x*x + x*x + x*x == 1 — из иррациональности √3. ' + CL + '.';
const N_CH = 'chord_second_intersection (RationalLoci.v:256): forall t x y : Q, y == t * (x + 1) -> x*x + y*y == 1 -> (x == -1 /\\ y == 0) \\/ (x == px t /\\ y == py t); px, py — из stdlib/PythagoreanTriples.v. Обратно — param_point_on_chord (:280). ' + CL + '.';
const N_CIRC = 'circle_rational_points_exactly (RationalLoci.v:305): forall x y : Q, x*x + y*y == 1 <-> ((x == -1 /\\ y == 0) \\/ exists t : Q, x == px t /\\ y == py t). ' + CL + '.';
const N_HYP = 'hyperbola_rational_points_exactly (RationalLoci.v:349): forall g s : Q, g*g - s*s == 1 <-> ((g == -1 /\\ s == 0) \\/ exists t : Q, ~ t * t == 1 /\\ g == hx t /\\ s == hy t); hx, hy — из ConicDuality.v. ' + CL + '.';
const N_ENUM = 'circle_points_enumerated (RationalLoci.v:370): forall x y : Q, x*x + y*y == 1 -> ~ x == -1 -> exists n : nat, x == px (enum_Q n) /\\ y == py (enum_Q n); enum_Q — перечисление ℚ из Countability_Q.v. Перечисление с повторениями. ' + CL + '.';
const N_PR = 'pick_rectangle_counted (LatticePick.v:286): forall w h : nat, I_rect (S w) (S h) = w * h /\\ B_rect (S w) (S h) = 2 * (S w + S h) /\\ 2 * I_rect (S w) (S h) + B_rect (S w) (S h) = 2 * (S w * S h) + 2; I_rect, B_rect (:225–226) — длины отфильтрованного списка узлов rect_grid (:168); список без повторений — rect_grid_nodup (:214). ' + CL + '.';
const N_PF = 'pick_formula_rectangle (LatticePick.v:323): удвоенная площадь прямоугольника по шнуровке (сумма tarea двух треугольников, rectangle_shoelace :317) равна 2 * I_rect + B_rect − 2. ' + CL + '.';
const N_PU = 'pick_unimodular_triangle (LatticePick.v:128): forall a b c d : Z, a*d - b*c = 1 -> узлы замкнутого треугольника (0,0), (a,b), (c,d) суть в точности три вершины (in_tri, :70); вершины попарно различны; внутренних узлов нет; tarea 0 0 a b c d = 2 * 0 + 3 - 2. ' + CL + '.';
const N_PUT = 'pick_formula_unit_triangle (LatticePick.v:148) — pick_unimodular_triangle при (a, b, c, d) = (1, 0, 0, 1). ' + CL + '.';
const N_EQV = 'no_lattice_equilateral_vertices (LatticeRegularPolygons.v:76): forall x1 y1 x2 y2 x3 y3 : Z, sqdist x1 y1 x2 y2 = sqdist x1 y1 x3 y3 -> sqdist x1 y1 x2 y2 = sqdist x2 y2 x3 y3 -> 0 < sqdist x1 y1 x2 y2 -> False. ' + CL + '.';
const N_PREL = 'pentagon_relation (LatticeRegularPolygons.v:99): из шести равенств квадратов расстояний между точками (0,0), (a,b), (c,d), (e,f) — три стороны S, три диагонали D — следует (D + S) * (D*D - 3*D*S + S*S) = 0; довод — определитель Грама трёх векторов плоскости равен нулю (gram3_planar, :90). ' + CL + '.';
const N_P5 = 'no_regular_lattice_pentagon (LatticeRegularPolygons.v:154): forall x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : Z, ~ regular_pentagon x0 y0 x1 y1 x2 y2 x3 y3 x4 y4; regular_pentagon (:144) — пять равных сторон (квадрат длины S > 0) и пять равных диагоналей. ' + CL + '.';
const N_P6 = 'no_regular_lattice_hexagon (LatticeRegularPolygons.v:182): forall x0 y0 … x5 y5 : Z, ~ regular_hexagon …; regular_hexagon (:171) — равные стороны и равные короткие диагонали; вершины через одну дали бы равносторонний решёточный треугольник (no_lattice_equilateral_vertices, :76). ' + CL + '.';
const N_EIS = 'eisenstein_lattice_equilateral (LatticeRegularPolygons.v:208): forall a b : Z, enorm (a - b) a = enorm a b /\\ enorm (a - (a - b)) (b - a) = enorm a b. ' + CL + '.';
const N_OLDPICK = 'pick_rectangle (PickTheorem.v:95): forall w h : Z, (w - 1) * (h - 1) + (w + h) - 1 = w * h; unimodular_triangle_doubled_one (:84): a * d - b * c = 1 -> tarea 0 0 a b c d = 1 — посылка, переписанная по tarea_det. Страница теперь называет их тождествами. ' + CL + '.';
const N_OLDPENT = 'no_lattice_pentagon (LatticePolygons.v:77): forall D S : Z, S <> 0 -> D * D - 3 * D * S + S * S <> 0. ' + CL + '.';

// ================================================================ глава XII.1
{
  const { fix, add, save } = open('part12-ch01');
  const C68 = on1('рост гипотенузы и невозможность равнобедренной примитивной тройки');
  const C71 = on1('параметризованное семейство: оно покрывает все рациональные точки сферы, кроме полюса.');
  const C73 = on1('Формально доказаны оба направления: всякая рациональная пара даёт точку сферы, и всякая рациональная точка сферы, кроме полюса, получается из единственной рациональной пары.[^7]');
  const C77 = on1('проведя через известную рациональную точку коники прямую с рациональным наклоном, второе пересечение снова рационально.');
  const C99 = on1('Формально проверены шнуровка-через-определитель и базовые/репрезентативные случаи: прямоугольник, единичный и унимодулярный треугольник.[^9]');
  const C104 = on1('(а на решётке — полуцелая: удвоенная площадь есть целое число)');
  const C120 = on1(L('*ни один равносторонний треугольник не имеет всех трёх вершин в $ℤ^2$*'));
  const C128 = on1(L('В подтверждённом слое: квадрат на $ℤ^2$ реализуется; равносторонний треугольник и шестиугольник блокируются $¤sqrt3$, а правильный пятиугольник — $¤sqrt5$ (он потребовал бы рациональности золотого сечения $¤varphi$).'));
  const C180 = on1('Рациональная геометрия коник/сфер — перечислимые локусы, 0 аксиом.');
  const F6A = on1(L('`PythagoreanTree.v`: три матрицы Барнинга, сохраняющие пифагоровость, корень $(3,4,5)$, первые потомки, `no_isosceles_pyth` ($a¤neq b$).'));
  const F6B = on1('Рост гипотенузы у всякого потомка всякого узла дерева, для всех трёх матриц, — `bnode_child_hyp_grows` (`geometry/RationalLoci.v`);');
  const F6C = on1('всякий узел дерева — положительная пифагорова тройка (`bnode_positive_pyth`).');
  const F7A = on1('`RationalSphere.v`: `stereographic_on_sphere` (пифагорова четвёрка для целых $p$, $q$)');
  const F7B = on1('конкретные точки и `no_integer_diagonal_sphere` (нет целой точки с $x=y=z$).');
  const F7C = on1('`stereographic_Q_on_sphere` (всякая рациональная пара даёт точку сферы)');
  const F7D = on1('`stereographic_Q_complete` (всякая рациональная точка сферы, кроме полюса, получается из рациональной пары)');
  const F7E = on1('`stereographic_Q_injective` (пара восстанавливается по точке);');
  const F7F = on1('свод — `sphere_rational_points_exactly`.');
  const F7G = on1('Рациональной точки с $x=y=z$ нет — `no_rational_diagonal_sphere`.');
  const F8A = on1('`ConicDuality.v`: `diophantus_circle`, `param_on_hyperbola` — формулы параметризации дают точки коник.');
  const F8B = on1('прямая с рациональным наклоном через точку $(-1,0)$ пересекает окружность ещё ровно в одной точке, и она рациональна (`chord_second_intersection`);');
  const F8C = on1('рациональные точки окружности — в точности $(-1,0)$ и образ параметризации (`circle_rational_points_exactly`);');
  const F8D = on1('то же для гиперболы $g^2-s^2=1$ (`hyperbola_rational_points_exactly`);');
  const F8E = on1('точки окружности занумерованы натуральными числами (`circle_points_enumerated`).');
  const F9T = on1('`PickTheorem.v`: `tarea_det` (площадь через определитель${}={}$шнуровку), инвариантность переноса.');
  const F9A = on1('узлы прямоугольника перечислены списком без повторений и сосчитаны — внутренних $(w-1)(h-1)$, граничных $2(w+h)$ (`pick_rectangle_counted`)');
  const F9B = on1('и счёт сведён с площадью по шнуровке (`pick_formula_rectangle`);');
  const F9C = on1('в унимодулярном треугольнике узлов, кроме трёх вершин, нет, то есть $I=0$, $B=3$ (`pick_unimodular_triangle`);');
  const F9D = on1('единичный треугольник — его частный случай (`pick_formula_unit_triangle`).');
  const F9Z = on1('В самом `PickTheorem.v` леммы `pick_rectangle` и `unimodular_triangle_doubled_one` — алгебраические тождества, в которые числа узлов подставлены формулами.');
  const F10 = on1('В вершинах: трёх узлов решётки с попарно равными ненулевыми расстояниями нет — `no_lattice_equilateral_vertices` (`geometry/LatticeRegularPolygons.v`).');
  const F11A = on1(L('`LatticePolygons.v`: `square_on_lattice`, `no_lattice_pentagon` (уравнение $D^2-3DS+S^2=0$ не имеет целых решений с $S¤neq0$), `phi_sq_no_rational` ($¤varphi^2=d^2/s^2$ иррационально).'));
  const F11B = on1('из расстояний между четырьмя последовательными вершинами правильного пятиугольника выведено это уравнение (`pentagon_relation`)');
  const F11C = on1('поэтому пяти узлов решётки, образующих правильный пятиугольник, нет (`no_regular_lattice_pentagon`);');
  const F11D = on1('у правильного шестиугольника вершины через одну образуют равносторонний треугольник, поэтому нет и его (`no_regular_lattice_hexagon`, через `no_lattice_equilateral`).');
  const F12 = on1(L('Равносторонний треугольник на этой решётке: точки $0$, $a+b¤omega$ и $(a+b¤omega)(1+¤omega)$ попарно на одном расстоянии — `eisenstein_lattice_equilateral` (`geometry/LatticeRegularPolygons.v`).'));

  // --- место 1.1: дерево Барнинга
  fix('рост гипотенузы и невозможность равнобедренной примитивной тройки', 'barB_hyp_grows',
    { theorem: 'bnode_child_hyp_grows', file: RL, assumptions: CL,
      note: KEPT + 'рост был доказан для одной матрицы из трёх (barB_hyp_grows, PythagoreanTree.v:115); теперь — ' + N_BN });
  add({ theorem: 'bnode_not_isosceles', file: RL, assumptions: CL, claim: C68, note: '«Невозможность равнобедренной … тройки» для узлов дерева: ' + N_BI });
  fix('`PythagoreanTree.v`: три матрицы Барнинга, сохраняющие пифагоровость, корень $(3,4,5)$, первые потомки, рост гипотенузы', 'barB_hyp_grows',
    { claim: F6A, theorem: 'barABC_345', file: PTR, assumptions: CL,
      note: DONE + ': слова «рост гипотенузы» вынесены в отдельную фразу сноски с новой теоремой. Три матрицы — barA_pyth, barB_pyth, barC_pyth; корень — pyth_seed; первые потомки — barABC_345. Closed under the global context.' });
  add({ theorem: 'bnode_child_hyp_grows', file: RL, assumptions: CL, claim: F6B, note: DONE + ': сноска дополнена. ' + N_BN });
  add({ theorem: 'bnode_positive_pyth', file: RL, assumptions: CL, claim: F6C, note: N_BP });

  // --- место 1.2: сфера
  add({ theorem: 'stereographic_Q_complete', file: RL, assumptions: CL, claim: C71,
    note: DONE + ': «(в классическом чтении оно покрывает …)» → «оно покрывает …». ' + N_SC });
  fix('Формально используется прямое направление: всякая рациональная пара даёт точку сферы.', 'stereographic_on_sphere',
    { claim: C73, theorem: 'sphere_rational_points_exactly', file: RL, assumptions: CL,
      note: DONE + ': «формально используется прямое направление» → «формально доказаны оба направления». Прежняя stereographic_on_sphere (RationalSphere.v:56) — тождество в целых числах для целых p, q. ' + N_SPH });
  add({ theorem: 'stereographic_Q_on_sphere', file: RL, assumptions: CL, claim: C73, note: N_SF });
  add({ theorem: 'stereographic_Q_injective', file: RL, assumptions: CL, claim: C73, note: '«Из единственной рациональной пары»: ' + N_SI });
  fix('`RationalSphere.v`: `stereographic_on_sphere` (образ лежит на сфере — пифагорова четвёрка)', 'stereographic_on_sphere',
    { claim: F7A, assumptions: CL,
      note: DONE + ': уточнено «для целых p, q». stereographic_on_sphere (RationalSphere.v:56): forall p q : Z, (2*p)*(2*p) + (2*q)*(2*q) + (p*p + q*q - 1)*(p*p + q*q - 1) = (p*p + q*q + 1)*(p*p + q*q + 1). Closed under the global context.' });
  fix('конкретные точки и `no_integer_diagonal_sphere` (нет точки с $x=y=z$).', 'no_integer_diagonal_sphere',
    { claim: F7B, assumptions: CL,
      note: DONE + ': уточнено «целой». no_integer_diagonal_sphere (RationalSphere.v:85): forall a d : Z, a <> 0 -> a*a + a*a + a*a <> d*d. Closed under the global context.' });
  add({ theorem: 'stereographic_Q_on_sphere', file: RL, assumptions: CL, claim: F7C, note: DONE + ': сноска дополнена. ' + N_SF });
  add({ theorem: 'stereographic_Q_complete', file: RL, assumptions: CL, claim: F7D, note: N_SC });
  add({ theorem: 'stereographic_Q_injective', file: RL, assumptions: CL, claim: F7E, note: N_SI });
  add({ theorem: 'sphere_rational_points_exactly', file: RL, assumptions: CL, claim: F7F, note: N_SPH });
  add({ theorem: 'no_rational_diagonal_sphere', file: RL, assumptions: CL, claim: F7G, note: N_SD });

  // --- место 1.3: хорда и полнота
  add({ theorem: 'chord_second_intersection', file: RL, assumptions: CL, claim: C77,
    note: KEPT + 'для окружности и прямой через точку (−1, 0): ' + N_CH });
  fix('Рациональный наклон — это *правило*, перечисляющее *элементы* локуса.', 'diophantus_circle',
    { theorem: 'circle_rational_points_exactly', file: RL, assumptions: CL,
      note: KEPT + 'было доказано одно направление — формулы дают точки (diophantus_circle, ConicDuality.v:59; param_on_hyperbola, :91); теперь — ' + N_CIRC + ' Для гиперболы — hyperbola_rational_points_exactly (:349).' });
  fix('Рациональная геометрия коник/сфер — перечислимые локусы, 0 аксиом.', null,
    { theorem: 'circle_points_enumerated', file: RL, assumptions: CL, page_price: '0 аксиом',
      note: KEPT + N_ENUM + ' Сфера — sphere_rational_points_exactly (:216), гипербола — hyperbola_rational_points_exactly (:349). Цена верна: Print Assumptions всех 26 объявлений RationalLoci.v — Closed under the global context (_p12step1/VerifyStep1.v).' });
  add({ theorem: 'sphere_rational_points_exactly', file: RL, assumptions: CL, claim: C180, page_price: '0 аксиом', note: N_SPH });
  fix('`ConicDuality.v`: `diophantus_circle`, `param_on_hyperbola` — рациональная параметризация коник.', 'param_on_hyperbola',
    { claim: F8A, assumptions: CL,
      note: DONE + ': «рациональная параметризация коник» → «формулы параметризации дают точки коник». param_on_hyperbola (ConicDuality.v:91): forall t : Q, ~ (t * t == 1) -> on_hyperbola (hx t) (hy t). Closed under the global context.' });
  add({ theorem: 'diophantus_circle', file: CDU, assumptions: CL, claim: F8A,
    note: 'diophantus_circle (ConicDuality.v:59): forall p q : Z, (q*q - p*p) * (q*q - p*p) + (2*p*q) * (2*p*q) = (q*q + p*p) * (q*q + p*p) — тождество в целых числах. Closed under the global context.' });
  add({ theorem: 'chord_second_intersection', file: RL, assumptions: CL, claim: F8B, note: DONE + ': сноска дополнена. ' + N_CH });
  add({ theorem: 'circle_rational_points_exactly', file: RL, assumptions: CL, claim: F8C, note: N_CIRC });
  add({ theorem: 'hyperbola_rational_points_exactly', file: RL, assumptions: CL, claim: F8D, note: N_HYP });
  add({ theorem: 'circle_points_enumerated', file: RL, assumptions: CL, claim: F8E, note: N_ENUM });

  // --- место 1.4: формула Пика
  fix('Формально проверены шнуровка-через-определитель и базовые/репрезентативные случаи', 'pick_rectangle',
    { theorem: 'pick_formula_rectangle', file: LPK, assumptions: CL,
      note: KEPT + 'в прежних леммах числа узлов были подставлены формулами; теперь узлы сосчитаны. Прямоугольник: ' + N_PR + ' ' + N_PF });
  add({ theorem: 'pick_unimodular_triangle', file: LPK, assumptions: CL, claim: C99, note: 'Унимодулярный треугольник: ' + N_PU });
  add({ theorem: 'pick_formula_unit_triangle', file: LPK, assumptions: CL, claim: C99, note: 'Единичный треугольник: ' + N_PUT });
  fix('формула Пика проверена в базовых случаях, шнуровка даёт рациональную площадь.', null,
    { theorem: 'pick_rectangle_counted', file: LPK, assumptions: CL,
      note: KEPT + N_PR + ' Треугольник — pick_unimodular_triangle (:128). Шнуровка: tarea (PickTheorem.v:60) — удвоенная площадь, целое число; для рациональных вершин — shoelace (geometry/ManifoldAsLimit.v:67).' });
  fix('Решёточная мера — площадь Пика, целочисленно.', null,
    { theorem: 'pick_formula_rectangle', file: LPK, assumptions: CL,
      note: KEPT + N_PF + ' Целыми числами даны I, B и удвоенная площадь.' });
  add({ theorem: 'tarea', file: PKT, assumptions: CL, claim: C104,
    note: DONE + ' (вопрос 1 — вариант 1): «(а на решётке — целочисленная)» → «(а на решётке — полуцелая: удвоенная площадь есть целое число)». tarea (PickTheorem.v:60) — удвоенная площадь решёточного треугольника, значение в Z; у унимодулярного треугольника она равна 1 (pick_unimodular_triangle, LatticePick.v:128), то есть площадь 1/2.' });
  add({ theorem: 'tarea_translation_invariant', file: PKT, assumptions: CL, claim: F9T,
    note: 'tarea_translation_invariant (PickTheorem.v:65): сдвиг всех трёх вершин на (e, f) не меняет tarea. Closed under the global context.' });
  add({ theorem: 'pick_rectangle_counted', file: LPK, assumptions: CL, claim: F9A, note: DONE + ': сноска переписана. ' + N_PR });
  add({ theorem: 'pick_formula_rectangle', file: LPK, assumptions: CL, claim: F9B, note: N_PF });
  add({ theorem: 'pick_unimodular_triangle', file: LPK, assumptions: CL, claim: F9C, note: N_PU });
  add({ theorem: 'pick_formula_unit_triangle', file: LPK, assumptions: CL, claim: F9D, note: N_PUT });
  fix('`pick_rectangle`, `unimodular_triangle_doubled_one`, инвариантность переноса.', 'unimodular_triangle_doubled_one',
    { claim: F9Z, assumptions: CL, note: DONE + ': прежние леммы названы тождествами. ' + N_OLDPICK });
  add({ theorem: 'pick_rectangle', file: PKT, assumptions: CL, claim: F9Z, note: N_OLDPICK });

  // --- место 1.5: пятиугольник и шестиугольник
  add({ theorem: 'no_lattice_equilateral_vertices', file: LRP, assumptions: CL, claim: C120,
    note: 'Форма «в вершинах» для прежней теоремы о рёберных векторах: ' + N_EQV });
  fix('В подтверждённом слое: квадрат на', 'no_lattice_pentagon',
    { theorem: 'no_regular_lattice_pentagon', file: LRP, assumptions: CL,
      note: KEPT + 'прежняя теорема говорила о двух целых числах; теперь — о пяти узлах: ' + N_P5 + ' ' + N_PREL });
  add({ theorem: 'no_regular_lattice_hexagon', file: LRP, assumptions: CL, claim: C128, note: '«Шестиугольник блокируется √3»: ' + N_P6 });
  fix('Края рациональной геометрии суть теоремы: нет равностороннего на', 'no_lattice_pentagon',
    { theorem: 'no_regular_lattice_pentagon', file: LRP, assumptions: CL, note: KEPT + N_P5 });
  fix('Края этой структуры — сами теоремы: на квадратной решётке нет ни равностороннего треугольника', 'no_lattice_pentagon',
    { theorem: 'no_regular_lattice_pentagon', file: LRP, assumptions: CL, note: KEPT + N_P5 });
  add({ theorem: 'no_lattice_equilateral_vertices', file: LRP, assumptions: CL, claim: F10, note: DONE + ': сноска дополнена. ' + N_EQV });
  for (const th of ['square_on_lattice', 'phi_sq_no_rational'])
    fix('`LatticePolygons.v`: `square_on_lattice`, `no_lattice_pentagon`, `phi_sq_no_rational` ($', th, { claim: F11A, assumptions: CL });
  add({ theorem: 'no_lattice_pentagon', file: LPG, assumptions: CL, claim: F11A,
    note: DONE + ': прежняя теорема названа утверждением об уравнении. ' + N_OLDPENT });
  add({ theorem: 'pentagon_relation', file: LRP, assumptions: CL, claim: F11B, note: DONE + ': сноска переписана. ' + N_PREL });
  add({ theorem: 'no_regular_lattice_pentagon', file: LRP, assumptions: CL, claim: F11C, note: N_P5 });
  fix('равносторонний и шестиугольник — через `no_lattice_equilateral`.', 'no_lattice_equilateral',
    { claim: F11D, assumptions: CL,
      note: DONE + ': для шестиугольника теоремы не было; теперь — no_regular_lattice_hexagon. no_lattice_equilateral (LatticeEquilateral.v) — о рёберных векторах; в вершинах — no_lattice_equilateral_vertices (LatticeRegularPolygons.v:76). Closed under the global context.' });
  add({ theorem: 'no_regular_lattice_hexagon', file: LRP, assumptions: CL, claim: F11D, note: N_P6 });
  add({ theorem: 'eisenstein_lattice_equilateral', file: LRP, assumptions: CL, claim: F12, note: DONE + ': сноска дополнена. ' + N_EIS });

  save();
}

// ================================================================ глава XII.6 (места 6.7, 6.8; текст не менялся)
{
  const { fix, add, save } = open('part12-ch06');
  const C31 = on6('рациональная/решёточная геометрия (вкл. шнуровку и базовые случаи Пика)');
  fix('мера — конечная величина (площадь Пика, шнуровка)', 'pick_rectangle',
    { theorem: 'pick_formula_rectangle', file: LPK, assumptions: CL, note: KEPT + N_PF + ' ' + N_PR });
  fix('рациональная/решёточная геометрия (вкл. шнуровку и базовые случаи Пика)', 'unimodular_triangle_doubled_one',
    { theorem: 'pick_unimodular_triangle', file: LPK, assumptions: CL, note: KEPT + N_PU });
  add({ theorem: 'pick_rectangle_counted', file: LPK, assumptions: CL, page_price: '0 аксиом', claim: C31, note: N_PR });
  fix(L('$¤sqrt5$ запрещает правильный пятиугольник (12.1)'), 'no_lattice_pentagon',
    { theorem: 'no_regular_lattice_pentagon', file: LRP, assumptions: CL, note: KEPT + N_P5 + ' ' + N_PREL });
  save();
}
