# Database - cluster `geometry`

_Generated from `geometry.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**23 files / 661 Qed.** Score distribution: s5=0 / s4=1 / s3=11 / s2=8 / s1=3 / s0=0

---

## #540 - `src/geometry/CayleySO3.v` - score 3 (new-framing)

**The Cayley transform to SO(3) over Q: rational rotation matrices**

- **Topic.** 3x3 matrices over Q, the Cayley numerator cay_num(x,y,z), proven orthogonal-when-scaled and det-1-when-scaled by ring; the 90-degree-x rotation as a scaled Cayley image; rot90x orthogonal with det 1.
- **Role.** Vein D-flavour: rational rotations of SO(3) via Cayley. Self-contained (QArith).
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ 3x3-матрицы M3 над Q; параметры x,y,z. _Roles:_ ортогональная матрица = поворот (роль SO(3)); Cayley-числитель как рациональный генератор. _Rules:_ cay_num через (x,y,z); ортогональность/детерминант через ring при масштабе. _P4:_ рациональные повороты SO(3) — Element (точная Q-арифметика, ring); иррациональные углы — role-limit (вне образа Cayley).
- **Classical counterpart.** The Cayley transform (skew-symmetric -> orthogonal) and rational parametrization of rotations are classical; NEW: only the explicit Q-arithmetic instance (scaled orthogonality/det proven by ring) tying rational data to SO(3) rotations.
- **Tags.** cayley, SO3, rational-rotation, geometry, new-framing

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `M3/Meq/Mtrans/Mmul/Mscale/Mid/Mdet/orthogonal` | Record/Definition | 3x3 матрицы над Q и операции |
| `cay_num` | Definition | числитель преобразования Кэли (x,y,z) |
| `cay_orthogonal_scaled` | Theorem | ★ Cayley-образ ортогонален (при масштабе) |
| `cay_det_scaled` | Theorem | детерминант Cayley-образа (при масштабе) |
| `cay_identity` | Theorem | cay_num 0 0 0 = Mid |
| `rot90x/cay_num_90x` | Definition/Theorem | поворот на 90° как масштабированный Cayley-образ |
| `rot90x_orthogonal/rot90x_det` | Theorem | rot90x ортогонален, det=1 |

**Key lemmas (deep):**

- **`cay_orthogonal_scaled`** - Преобразование Кэли из рациональных (x,y,z) даёт ортогональную матрицу (при явном масштабе) — доказано ring над Q. Element-сторона: рациональные повороты SO(3) точны и вычислимы, без вещественных углов. _(cayley, SO3, rational, orthogonal)_
- **`rot90x_det`** - Поворот на 90° имеет det=1 (собственная ортогональность) — конкретное свидетельство, что Cayley-параметризация попадает именно в SO(3), а не в O(3) с отражениями. _(determinant, rotation)_

**Uniqueness - score 3 (new-framing).** Рациональные повороты SO(3) через преобразование Кэли над Q (ортогональность/det через ring) — Element-сторона группы вращений без вещественных углов.
> _Caveat:_ Преобразование Кэли и рациональная параметризация вращений классичны; вклад — явный Q-инстанс, перекликается с RationalSO3/q-kinematics.

---

## #541 - `src/geometry/DiscreteGaussBonnet.v` - score 3 (new-framing)

**Discrete Gauss-Bonnet: total angular defect = 4 (= 2*chi) for all Platonic solids, exactly over Q**

- **Topic.** Vertex angular defects (in pi units) for the five Platonic solids all sum to exactly 4 = 2*chi, the Euler characteristic V-E+F=2, a conditional bridge (if the defect sum over pi is 4 and chi = 2, the sum is 2*chi; the general theorem is geometry/DescartesGaussBonnet.v), and the defect sum is exactly rational.
- **Role.** Vein D-flavour: chi as a protected integer; exact rational curvature. Self-contained (QArith/ZArith).
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith ZArith
- **E/R/R.** _Elements:_ углы граней (рациональные доли pi); вершины/рёбра/грани (V,E,F). _Roles:_ дефект вершины = дискретная кривизна; эйлерова характеристика chi как защищённое целое. _Rules:_ total_defect = V·(2 − m·a); сумма дефектов = 2·chi; euler = V−E+F. _P4:_ суммарный дефект ТОЧНО рационален (=4) для каждого платонова тела (Element); chi — защищённое целое, не приближение.
- **Classical counterpart.** Descartes' angular-defect theorem / discrete Gauss-Bonnet (total defect = 2*pi*chi) and the Platonic Euler characteristic chi=2 are classical; NEW is only the exact RATIONAL formalization (defects in units of pi sum to 4 = 2*chi for every Platonic solid) with chi a protected integer.
- **Tags.** gauss-bonnet, euler-characteristic, platonic-solids, rational-curvature, new-framing
- **Notes.** 21.12.2026 (аудит тома, вопрос 468): теорема `gauss_bonnet_general` переименована в `gauss_bonnet_from_defect_and_euler` — условный мост; формулировка и доказательство прежние; общая теорема — `geometry/DescartesGaussBonnet.v`.

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `tri_angle/sq_angle/pent_angle` | Definition | углы правильных граней в долях pi (1/3,1/2,3/5) |
| `vertex_defect_pi/total_defect_pi/euler` | Definition | дефект вершины, суммарный дефект, V−E+F |
| `tetra_defect/cube_defect/octa_defect/dodeca_defect/icosa_defect` | Theorem | ★ суммарный дефект = 4 для всех 5 тел |
| `platonic_euler` | Theorem | chi=2 для платоновых тел |
| `gauss_bonnet_from_defect_and_euler` | Theorem | мост: если Σδ/π = 4 и χ = 2, то Σδ/π = 2χ (условное утверждение; общая теорема — geometry/DescartesGaussBonnet.v) |
| `gauss_bonnet_tetra` | Theorem | Гаусс-Бонне для тетраэдра |
| `defect_sum_is_rational` | Theorem | суммарный дефект = 4/1 (точно рационален) |

**Key lemmas (deep):**

- **`gauss_bonnet_from_defect_and_euler`** - Условный мост: если суммарный угловой дефект, делённый на π, равен 4 и chi = 2, то он равен 2·chi, точно над Q; общая теорема — geometry/DescartesGaussBonnet.v. Кривизна сосредоточена в вершинах как РАЦИОНАЛЬНЫЙ дефект, а эйлерова характеристика — защищённое целое (топологический инвариант). Element-сторона кривизны без вещественной геометрии. _(gauss-bonnet, euler-characteristic, rational-curvature)_
- **`dodeca_defect`** - Додекаэдр: 20 вершин × дефект(3 пятиугольника) = 4 точно — даже для пятиугольных граней (угол 3/5·pi) сумма рациональна и равна 2·chi. Демонстрирует, что топологический инвариант не зависит от иррациональностей конкретных углов. _(dodecahedron, exact, defect)_

**Uniqueness - score 3 (new-framing).** Дискретная Гаусса-Бонне точно над Q: суммарный угловой дефект = 4 = 2·chi для всех платоновых тел, chi — защищённое целое; кривизна как рациональный вершинный дефект.
> _Caveat:_ Теорема Декарта/дискретная Гаусса-Бонне и chi=2 классичны; вклад — точная рациональная формализация (chi как защищённое целое), не новый результат.

---

## #542 - `src/geometry/DiscreteGeodesic.v` - score 2 (methods)

**Discrete geodesics: straight is shortest in the L1 metric over Q**

- **Topic.** L1 distance d1 on Q-points, polyline length plen, the triangle inequality, straight-is-geodesic and straight-is-shortest, geodesic insertion, and concrete examples (a midpoint refinement preserves length; a detour is strictly longer).
- **Role.** Discrete metric geometry over Q. Self-contained (QArith/Qabs).
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, List
- **E/R/R.** _Elements:_ точки Q×Q; ломаные (списки точек); L1-расстояние d1. _Roles:_ геодезическая = кратчайший путь (роль); длина ломаной plen как мера. _Rules:_ d1 неотрицательна/симметрична, треугольное неравенство; прямая = кратчайшая. _P4:_ конечные ломаные полностью вычислимы (Element); кратчайшесть = теорема о длине, не предельный объект.
- **Classical counterpart.** Geodesics as shortest paths and the triangle inequality are classical; NEW: only a discrete L1-metric formalization where 'straight is shortest' is a polyline-length theorem over Q, with concrete detour examples.
- **Tags.** geodesic, L1-metric, discrete-geometry, methods

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `Point/d1/plen/pend` | Definition/Fixpoint | точки, L1-метрика, длина ломаной, конец |
| `qabs_sub_triangle/qabs_sub_sym` | Lemma | свойства \|a−b\| |
| `d1_nonneg/d1_sym/d1_self_zero` | Lemma | метрические аксиомы d1 |
| `d1_triangle` | Theorem | треугольное неравенство для d1 |
| `plen_app/plen_ge` | Lemma/Theorem | длина ломаной аддитивна и ≥ прямого расстояния |
| `straight_is_geodesic/straight_is_shortest` | Theorem | ★ прямая — кратчайшая ломаная |
| `geodesic_insert` | Theorem | вставка точки на отрезке не меняет длину |
| `A` | Definition |  |
| `Mid` | Definition |  |
| `B` | Definition |  |
| `Up` | Definition |  |
| `straight_refinement_concrete/detour_strictly_longer` | Theorem | конкретные примеры (рефайнмент vs обход) |

**Key lemmas (deep):**

- **`straight_is_shortest`** - Прямая ломаная — кратчайшая (через многократное треугольное неравенство): геодезическая определяется как минимум длины, доказанный над Q. Element-сторона метрической геометрии — никаких вещественных кривых, только конечные ломаные. _(geodesic, shortest-path, L1)_
- **`detour_strictly_longer`** - Конкретный обход (через точку Up) СТРОГО длиннее прямого — свидетельство, что неравенство строгое для невырожденных путей. Делает «кратчайшесть» содержательной, а не тавтологией. _(detour, strict, concrete)_

**Uniqueness - score 2 (methods).** Дискретные геодезические над Q в L1-метрике: «прямая — кратчайшая» как теорема о длине ломаной + конкретные примеры обходов.
> _Caveat:_ Геодезические и треугольное неравенство классичны; вклад — дискретная Q-формализация, перекликается с процессным подходом к геометрии.

---

## #543 - `src/geometry/LieAlgebraSO3.v` - score 2 (methods)

**The Lie algebra so(3) over Q: bracket, structure constants, Jacobi**

- **Topic.** 3-vectors over Q, the cross-product bracket, the structure relations [e1,e2]=e3 (cyclic), bracket self-zero, antisymmetry, bilinearity, the Jacobi identity, and so(3) non-abelian.
- **Role.** Concrete Lie algebra over Q (the infinitesimal SO(3)). Self-contained (QArith).
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa
- **E/R/R.** _Elements:_ 3-векторы V3 над Q; базис e1,e2,e3. _Roles:_ скобка = роль-коммутатор (инфинитезимальная симметрия); структурные константы как роли. _Rules:_ bracket = векторное произведение; [e1,e2]=e3 циклически; антисимметрия; Якоби. _P4:_ конечная алгебра Ли над Q, всё через ring (Element); so(3) неабелева = источник неабелевости SO(3).
- **Classical counterpart.** The Lie algebra so(3) with its bracket, structure constants epsilon_ijk, antisymmetry and the Jacobi identity is classical; NEW: only the explicit Q-vector formalization (bracket bilinear, antisymmetric, Jacobi by ring) of so(3).
- **Tags.** lie-algebra, so3, jacobi, rational, methods

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `V3/Veq/Vadd/Vscale/Vneg/Vzero/bracket` | Record/Definition | 3-векторы над Q и скобка (cross) |
| `e1/e2/e3` | Definition | базисные векторы |
| `Veq_refl/sym/trans` | Lemma | Veq — эквивалентность |
| `bracket_e1_e2/e2_e3/e3_e1` | Theorem | ★ структурные соотношения [e_i,e_j]=e_k (циклически) |
| `bracket_self_zero/bracket_antisym` | Theorem | [a,a]=0, антисимметрия |
| `bracket_add_l/scale_l/add_r/scale_r` | Theorem | билинейность скобки |
| `jacobi` | Theorem | ★ тождество Якоби |
| `so3_nonabelian` | Theorem | ★ so(3) неабелева |
| `structure_constant_123` | Definition | структурная константа [e1,e2]=e3 |

**Key lemmas (deep):**

- **`jacobi`** - Тождество Якоби для скобки (векторного произведения) над Q, доказано ring — превращает (V3,bracket) в настоящую алгебру Ли so(3). Element-сторона: инфинитезимальная группа вращений полностью рациональна и вычислима. _(jacobi, lie-algebra, so3)_
- **`so3_nonabelian`** - so(3) неабелева ([e1,e2]≠[e2,e1]) — инфинитезимальный источник неабелевости SO(3)/SU(2). Перекликается с GaloisGroup.s3_non_commutative и нитью неабелевых симметрий. _(non-abelian, so3)_

**Uniqueness - score 2 (methods).** Алгебра Ли so(3) над Q явно: скобка-cross, структурные константы [e_i,e_j]=e_k, билинейность, Якоби (через ring), неабелевость.
> _Caveat:_ so(3) и её соотношения учебная классика; вклад — явная рациональная формализация, не новая алгебра.

---

## #544 - `src/geometry/ManifoldAsLimit.v` - score 4 (synthesis+observation)

**Manifold as a PROCESS: inscribed polygon refinement with no maximal stage (vein C)**

- **Topic.** Inscribed polygons on the unit circle (square, dodecagon via 3-4-5 points), shoelace areas, refinement strictly grows the area while staying below the circumscribed bound, a half-power approximation sequence, no maximal stage, and 'manifold is a process'.
- **Role.** Vein C flagship (X = process) for geometry. Book Part XII flagship 'manifold = process'. Self-contained (QArith).
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Lia, List
- **E/R/R.** _Elements:_ вписанные многоугольники (списки Q-точек на окружности); площади shoelace. _Roles:_ многообразие = role-limit процесса рефайнмента; стадия n = вписанный многоугольник. _Rules:_ shoelace-площадь; рефайнмент строго растит площадь; ограничен описанной. _P4:_ многообразие ЕСТЬ строго возрастающий ограниченный процесс рефайнмента (no_maximal_stage), не завершённый предел-объект — вена C; каждая стадия актуальна (Element).
- **Classical counterpart.** Approximating a curved region by inscribed polygons and the area-as-limit construction are classical (Archimedes / exhaustion); NEW is only the P4 reframing: the manifold IS the strictly-increasing bounded refinement PROCESS (no maximal stage), not a completed limit object — vein C.
- **Tags.** manifold, process-ontology, vein-C, exhaustion, P4, no-maximum

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `Pt/on_circle/cross/sl/shoelace` | Definition/Fixpoint | точки, окружность, формула площади (шнуровка) |
| `q35/q45/square_pts/dodeca_pts` | Definition | 3-4-5 точки; квадрат и 12-угольник на окружности |
| `square_on_circle/dodeca_on_circle` | Theorem | вершины лежат на окружности |
| `square_area/dodeca_area` | Theorem | площади = 2 и 74/25 (точно над Q) |
| `dodeca_more_vertices/refinement_grows_area/dodeca_below_circumscribed` | Theorem | ★ рефайнмент строго растит площадь, оставаясь ниже описанной |
| `half_pow/half_pow_pos/approx` | Fixpoint/Lemma/Definition | аппроксимационная последовательность 4−2·2^{−n} |
| `approx_0_is_square_area/approx_strict_incr/approx_bounded` | Theorem | приближения строго растут, ограничены 4 |
| `StrictlyIncreasing/BoundedBy` | Definition | строгий рост и ограниченность последовательности |
| `no_maximal_stage` | Theorem | ★ нет максимальной стадии рефайнмента |
| `area_process_is_a_process/manifold_is_a_process` | Theorem | ★ площадь/многообразие = процесс |

**Key lemmas (deep):**

- **`manifold_is_a_process`** - Флагман вены C для геометрии: многообразие (область, ограниченная кривой) ЕСТЬ строго возрастающий ограниченный процесс вписанных рефайнментов — no_maximal_stage гарантирует, что нет завершающей стадии. То, что классика называет «площадью как пределом», расщепляется на правило-рефайнмент (P4-актуальное) + платонистский предел-объект (отброшен). Книжный флагман Части XII «многообразие=процесс». _(manifold, process, vein-C, no-maximum)_
- **`refinement_grows_area`** - Рефайнмент квадрат→12-угольник СТРОГО растит площадь (2 < 74/25), оставаясь ниже описанной границы — конкретное свидетельство монотонно-ограниченного процесса. Площадь приближается, но стадия её не «достигает» (как 0.999…→1 точкой-равенством). _(refinement, monotone-bounded, exhaustion)_

**Uniqueness - score 4 (synthesis+observation).** Многообразие как строго возрастающий ограниченный процесс рефайнмента (вписанные многоугольники, no_maximal_stage) над Q — вена C: многообразие ЕСТЬ процесс, не завершённый предел-объект. Книжный флагман Части XII.
> _Caveat:_ Исчерпание Архимеда и площадь-как-предел классичны; уникальность — в P4-переобрамлении (правило вместо завершённого объекта) + аксиомо-свободном Q-исполнении, не в новой геометрии.

---

## #545 - `src/geometry/QuaternionRotation.v` - score 3 (new-framing)

**Quaternion rotations over Q: multiplicative norm, double cover SU(2)->SO(3)**

- **Topic.** Quaternions H over Q with multiplication, conjugate, norm; i^2=j^2=k^2=-1, ij=k, non-commutativity, norm multiplicative, the conjugation action preserves the pure part and the norm (rotation), the double cover q and -q act identically, and a concrete order-3 rational rotation (qhalf).
- **Role.** Vein D-flavour: rational quaternion rotation group (Spin(3)). Self-contained (QArith).
- **Counts.** Qed 24 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa
- **E/R/R.** _Elements:_ кватернионы H над Q; чистые кватернионы (векторы); единичные кватернионы. _Roles:_ единичный кватернион = поворот SO(3) (через сопряжение); норма как роль-инвариант. _Rules:_ Hmul ассоциативна; норма мультипликативна (Эйлер 4 квадрата); сопряжение сохраняет норму/чистоту; q и −q дают тот же поворот. _P4:_ рациональные кватернион-повороты = Element (точная Q-арифметика, норм-форма); иррациональные углы (напр. порядок 5) = role-limit (связь с RationalQuaternions/q-kinematics).
- **Classical counterpart.** Quaternions, the multiplicative norm (Euler four-square), the conjugation action on pure quaternions, and the double cover SU(2)->SO(3) are classical; NEW: only the explicit Q-arithmetic formalization (associativity, norm multiplicative, double cover, an order-3 rational rotation) over Q.
- **Tags.** quaternions, SO3, double-cover, norm-form, rational-rotation, new-framing

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `H/Heq/Hadd/Hneg/Hzero/Hone/Hmul/Hconj/Hnorm2/pureH` | Record/Definition | кватернионы над Q и операции |
| `qi/qj/qk` | Definition | мнимые единицы |
| `Heq_refl/sym/trans` | Lemma | Heq — эквивалентность |
| `Hnorm2_mult` | Theorem | ★ норма мультипликативна (Эйлер 4 квадрата) |
| `Hnorm2_conj/Hconj_mul/Hmul_conj_eq_norm` | Theorem | свойства сопряжения и нормы |
| `Hmul_assoc/Hmul_one_l/one_r` | Theorem | ассоциативность, единица |
| `qi_squared/qj_squared/qk_squared` | Theorem | i²=j²=k²=−1 |
| `qij/qjk/qki` | Theorem | ij=k, jk=i, ki=j |
| `quaternion_not_commutative` | Theorem | ★ некоммутативность (ij≠ji) |
| `conjugate_action/conjugate_action_pure` | Definition/Theorem | сопряжение действует на чистой части |
| `rotation_scales_norm/rotation_preserves_norm` | Theorem | поворот сохраняет норму |
| `double_cover` | Theorem | ★ q и −q дают один поворот (двойное накрытие) |
| `qhalf/qhalf_unit/qhalf_cube/rotation_order3` | Definition/Theorem | ★ конкретный поворот порядка 3 |

**Key lemmas (deep):**

- **`double_cover`** - Двойное накрытие SU(2)→SO(3): кватернионы q и −q задают ОДИН и тот же поворот через сопряжение — формализовано над Q. Element-сторона: рациональная Spin(3)-группа, точная арифметика, никаких вещественных углов. _(double-cover, SU2-SO3, spin)_
- **`Hnorm2_mult`** - Норма мультипликативна (тождество Эйлера о 4 квадратах) — превращает единичные кватернионы в ГРУППУ относительно умножения (норм-форма). Тот же норм-форменный Element-механизм, что в q-kinematics (RationalQuaternions/Hurwitz). _(norm-form, euler-four-square, group)_
- **`rotation_order3`** - Конкретный рациональный поворот порядка 3 (qhalf=(½,½,½,½)) — ④-разрешённый порядок (∈{1,2,3,4,6}). Иррациональные порядки (5/икосаэдр) — role-limit (√5), как в кристаллографическом ограничении. _(order-3, rational-rotation, crystallographic)_

**Uniqueness - score 3 (new-framing).** Рациональные кватернион-повороты SO(3) над Q: мультипликативная норма (Эйлер 4 квадрата) = групповая замкнутость, двойное накрытие SU(2)→SO(3), конкретный поворот порядка 3 — Element-сторона Spin(3).
> _Caveat:_ Кватернионы, норм-форма и двойное накрытие классичны; вклад — явная Q-формализация, тесно связан с норм-форменной нитью q-kinematics.

---

## #546 - `src/geometry/RationalSO3.v` - score 3 (new-framing)

**Rational SO(3): rotation matrices from circle points; a cyclic order-3 rotation**

- **Topic.** 3x3 matrices over Q; rot_z(c,s) from a rational circle point (c^2+s^2=1) is orthogonal with det 1; the coordinate-cycling matrix cyc is orthogonal, det 1, and order 3.
- **Role.** Vein B/D-flavour: rational rotations of SO(3). Self-contained (QArith).
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ 3x3-матрицы над Q; рациональные точки окружности (c,s). _Roles:_ поворот z как роль SO(3); cyc как конечный поворот порядка 3. _Rules:_ on_circle c s = c²+s²=1; rot_z ортогонален/det=1; cyc³=Mid. _P4:_ рациональные повороты (из пифагоровых троек) = Element; конечный порядок 3 вычислим; иррациональные углы — role-limit.
- **Classical counterpart.** Rational rotation matrices (from rational circle points = Pythagorean triples) and finite-order rotations are classical; NEW: only the explicit Q-instance (rot_z orthogonal/det-1 from a circle point, a cyclic order-3 rotation) tying rational data to SO(3).
- **Tags.** SO3, rational-rotation, pythagorean, finite-order, new-framing

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `M3/Meq/Mtrans/Mmul/Mid/Mdet/orthogonal` | Record/Definition | матрицы над Q и операции |
| `on_circle/rot_z` | Definition | точка окружности; поворот вокруг z |
| `rot_z_orthogonal` | Theorem | ★ rot_z ортогонален при c²+s²=1 |
| `rot_z_det` | Theorem | det(rot_z)=1 |
| `cyc` | Definition | циклическая перестановка координат |
| `cyc_orthogonal/cyc_det` | Theorem | cyc ортогонален, det=1 |
| `cyc_order3` | Theorem | ★ cyc³=Mid (порядок 3) |

**Key lemmas (deep):**

- **`rot_z_orthogonal`** - Поворот rot_z(c,s) из РАЦИОНАЛЬНОЙ точки окружности (c²+s²=1, т.е. пифагорова тройка) ортогонален с det=1 — Element-сторона SO(3): рациональные повороты точны без вещественных углов. Прямая связь с пифагоровыми тройками / RationalRotationGroup из q-kinematics. _(rational-rotation, SO3, pythagorean)_
- **`cyc_order3`** - Циклическая перестановка координат — поворот порядка 3 (cyc³=Mid), ④-разрешённый порядок. Конкретный конечный элемент SO(3,ℚ), вычислимый точно. _(order-3, finite-order)_

**Uniqueness - score 3 (new-framing).** Рациональные повороты SO(3) из точек окружности (пифагоровых троек): rot_z ортогонален/det=1, циклический поворот порядка 3 — Element-сторона группы вращений над Q.
> _Caveat:_ Рациональные матрицы вращений и конечные порядки классичны; вклад — явный Q-инстанс, связан с q-kinematics (RationalRotationGroup/④).

---

## #549 - `src/geometry/GeodesicDeviation.v` - score 1 (exposition)

**Geodesic deviation over Q: curvature shortens, gravitational redshift (analogy)**

- **Topic.** Geodesic length along a path vs a cycle, metric deviation, a frequency ratio, flat geodesic, the cycle shorter, zero deviation when flat, curvature shortens, the local equivalence principle, gravitational redshift, and no shift at equal curvature.
- **Role.** Leaf of the gravity branch (geodesics/redshift analogy). Self-contained.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, PeanoNat, Lqa
- **E/R/R.** _Elements:_ длины геодезических; метрическое отклонение; частотное отношение. _Roles:_ кривизна = роль-укорачиватель; красное смещение как роль. _Rules:_ curvature_shortens; gravitational_redshift; equivalence_principle_local. _P4:_ конечные длины путей над Q (Element); геодезическая аналогия, не вывод ОТО.
- **Classical counterpart.** Geodesic deviation, gravitational redshift and the local equivalence principle are GR; here only a small graph analogy (curvature shortens, redshift, no shift at equal curvature).
- **Tags.** gravity, geodesic, redshift, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 602-А): сюда перенесены из `src/geometry/DiscreteGeodesicsGravity.v` шесть лемм о определениях этого файла (`zero_deviation_any_number`, `deviation_opposite_sign`, `self_distance_zero_any`, `path_length_truncated`, `freq_ratio_is_linear`, `freq_ratio_reverse`), без изменений; доказательств 14. 24.12.2026 (ответы автора на вопросы 605-А и 608-А): файл перенесён из `src/gravity/` в `src/geometry/` — по формулировкам это математика; имена и формулировки прежние.

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `geodesic_length_path/_cycle/metric_deviation/freq_ratio` | Definition | длины, отклонение, частота |
| `flat_geodesic/cycle_shorter/zero_deviation_flat/curvature_shortens` | Theorem | ★ кривизна укорачивает геодезическую |
| `equivalence_principle_local/gravitational_redshift/no_shift_equal_curvature/geodesic_deviation_synthesis` | Theorem | красное смещение, эквивалентность |
| `zero_deviation_any_number` | Lemma | Аудит: metric_deviation a a равно нулю для любого числа по определению разности |
| `deviation_opposite_sign` | Lemma | Аудит: metric_deviation 3 4 строго положительно (противоположный знак утверждению о сокращении длины) |
| `self_distance_zero_any` | Lemma | Аудит: нулевое расстояние от вершины до самой себя в путевом и циклическом графах GeodesicDeviation |
| `path_length_truncated` | Lemma | Аудит: geodesic_length_path на nat является усечённым вычитанием и даёт 0 от 4 до 0 |
| `freq_ratio_is_linear` | Lemma | Аудит: отношение частот freq_ratio в GeodesicDeviation есть линейная функция 1 + (a - b)/10 |
| `freq_ratio_reverse` | Lemma | Аудит: перестановка аргументов в freq_ratio меняет красное смещение на синее (< 1) |

**Key lemmas (deep):**

- **`curvature_shortens`** - Кривизна укорачивает геодезическую, даёт красное смещение; нет смещения при равной кривизне — графовая аналогия ОТО над Q, не вывод. Иллюстративно. _(geodesic, redshift, curvature, analogy)_

**Uniqueness - score 1 (exposition).** Геодезическое отклонение над Q: кривизна укорачивает геодезическую, красное смещение, локальный принцип эквивалентности.
> _Caveat:_ Геодезическое отклонение и красное смещение — ОТО; графовая Q-аналогия иллюстративна, не вывод.

---

## #667 - `src/geometry/GraphCurvature.v` - score 1 (exposition)

**Graph curvature over Q: Forman curvature**

- **Topic.** Degree, common neighbors, Forman curvature; chain flat, K4 positive, triangle positive, star negative.
- **Role.** Physics/geometry (graph curvature). Self-contained.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Bool, PeanoNat, Lqa
- **E/R/R.** _Elements:_ граф; кривизна Формана. _Roles:_ кривизна как роль (положит./отриц.). _Rules:_ k4_positive; star_negative; chain_flat. _P4:_ кривизна Формана точна над Q (Element).
- **Classical counterpart.** Forman/Ollivier-style combinatorial curvature on a graph (positive for cliques, negative for stars, flat for chains) is standard discrete geometry; NEW: nothing — exact Q Forman curvature for K4/triangle/star/chain.
- **Tags.** physics, curvature, graph, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 592-А): файл перенесён из `src/physics/` в `src/geometry/` — по содержанию это теория графов; имена и формулировки прежние.

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `degree common_neighbors forman_curvature chain_flat k4_curvature/positive tri_positive star_curvature/negative` | Definition/Lemma | кривизна Формана: клика+, звезда−, цепь плоская |
| `chain_adj` | Definition |  |
| `k4_adj` | Definition |  |
| `tri_adj` | Definition |  |
| `star_adj` | Definition |  |
| `chain_degree_interior` | Lemma |  |
| `chain_degree_boundary` | Lemma |  |
| `chain_boundary_curvature` | Lemma |  |
| `k4_degree` | Lemma |  |
| `k4_common` | Lemma |  |
| `tri_curvature` | Lemma |  |
| `star_center_degree` | Lemma |  |
| `star_leaf_degree` | Lemma |  |
| `flat_means_no_triangles` | Lemma |  |

**Key lemmas (deep):**

- **`star_negative`** - Кривизна Формана: клика K4 положительна, звезда отрицательна, цепь плоская над Q — дискретная кривизна из distinction-графа. Element-сторона (как DiscreteGaussBonnet). _(curvature, forman, graph)_

**Uniqueness - score 1 (exposition).** Кривизна Формана над Q (клика+, звезда−, цепь плоская).
> _Caveat:_ Комбинаторная кривизна стандартна; ценность — связь с distinction-графом.

---

## #2109 - `src/geometry/CirclePolygonProcess.v` - score 3 (new-framing)

**Constructive Rational Inscribed-Polygon Process for the Unit Circle with Archimedes Bounds**

- **Topic.** Diagnoses why the schematic sequence approx n = 4 - 2*2^(-n) of ManifoldAsLimit converges to 4 rather than disc area, then constructs a genuine sequence circle_polygon n of 4*2^n rational points on the unit circle via Weierstrass parameterization and parameter-midpoint insertion. Proves vertex nesting, shrinking chord-squared lengths (<= 4*4^(-n)), strict shoelace area growth on arbitrary circle-arc refinement, upper bound 4, explicit Cauchy modulus (8/3)*4^(-n), constructive Cauchyness, and Archimedes' bounds 223/71 < poly_area m < 22/7 for all stages m >= 6.
- **Role.** Major constructive geometry advancement superseding the schematic polygon sequence of ManifoldAsLimit and linking shoelace geometry to CauchyReal, SeriesConvergence, and PythagoreanTriples.
- **Counts.** Qed 93 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, List, Lqa, PeanoNat, Qabs, Bool; ToS: geometry.ManifoldAsLimit, SeriesConvergence, CauchyReal, stdlib.PythagoreanTriples
- **E/R/R.** _Elements:_ Rational parameter lists stage_params n, rational unit-circle vertices cpt t in Q * Q, vertex lists circle_polygon n of size 4*2^n, and rational shoelace areas poly_area n. _Roles:_ Parameter t as point address, stage index n as 2^(-n) resolution, poly_area n as inscribed area approximation, and the unattained Cauchy limit in (223/71, 22/7) as role-limit. _Rules:_ refine_params inserts midpoints (s+t)/2 into every parameter gap; left half is antipodal to right half; inserting cpt m with s < m < t adds positive triangle area (1/2)*tri2. _P4:_ Genuine finite rational polygon stages whose areas strictly increase, never attain any upper bound, and form a constructive 0-axiom Cauchy process with modulus (8/3)*4^(-n).
- **Classical counterpart.** Archimedes' method of exhaustion for the unit disc; here built over rational circle points ((1-t^2)/(1+t^2), 2t/(1+t^2)) via midpoint parameter refinement, avoiding square roots while yielding explicit Cauchy moduli and Archimedes' bounds
- **Tags.** geometry, cauchy-process, rational-trigonometry, archimedes-bounds, shoelace, 0-axioms
- **Notes.** Фактический счёт: 93 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 108 объявлений Closed under the global context. Файл явно диагностирует и исправляет P4-разрыв предшествующего ManifoldAsLimit.v, доказывая в первом разделе, что схематическая последовательность approx сходится к 4 и превышает 22/7 уже на шаге n = 2. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (108):**

| name | kind | role |
|---|---|---|
| `approx_closed_form` | Lemma | Замкнутое тождество 4 - approx n == 2 * half_pow n для схематической последовательности из ManifoldAsLimit |
| `approx_1_is_3` | Lemma | Вычисление значения approx 1 == 3 на первой стадии старой схемы |
| `dodeca_is_not_stage_1` | Lemma | Несовпадение площади двенадцатиугольника 74/25 со значением approx 1 |
| `approx_mono` | Lemma | Нестрогая монотонность последовательности approx по номеру стадии |
| `dodeca_is_no_stage` | Theorem | Доказательство того, что площадь двенадцатиугольника не равна approx n ни на одной стадии n |
| `approx_2_is_7_2` | Lemma | Вычисление значения approx 2 == 7/2 на второй стадии старой схемы |
| `approx_2_above_22_7` | Lemma | Превышение числом approx 2 верхней архимедовой границы круга 22/7 |
| `half_pow_is_Qpow` | Lemma | Совпадение функции half_pow n со степенью SeriesConvergence.Qpow (1/2) n |
| `half_pow_decr` | Lemma | Монотонное убывание последовательности half_pow n с ростом индекса |
| `approx_tends_to_4` | Theorem | Сходимость схематической последовательности approx снизу к площади описанного квадрата 4 |
| `approx_exceeds_any_bound_below_4` | Corollary | Превышение последовательностью approx любого порога B < 4 на достаточно далёкой стадии |
| `capstone_conjunct_4_from_2` | Lemma | Отсутствие максимальной стадии как общее свойство любой строго возрастающей рациональной последовательности |
| `square_vertices_in_dodeca` | Theorem | Включение всех четырёх вершин вписанного квадрата в список вершин двенадцатиугольника |
| `tri2` | Definition | Удвоенная ориентированная площадь треугольника по трём точкам через векторные произведения cross |
| `sl_insert` | Lemma | Изменение вспомогательной суммы шнуровки sl при вставке вершины p между соседними a и b на tri2 a p b |
| `shoelace_insert` | Theorem | Приращение площади шнуровки shoelace на (1/2) * tri2 a p b при вставке вершины p между a и b |
| `cpp_last_cons` | Lemma | Вспомогательное тождество для последнего элемента непустого списка last (x :: l) d = last l x |
| `sl_snoc` | Lemma | Приращение суммы sl при добавлении вершины p в конец списка на замыкающем ребре к начальной вершине |
| `shoelace_snoc` | Theorem | Приращение площади shoelace при вставке вершины p на замыкающем ребре многоугольника |
| `cpt` | Definition | Рациональная параметризация Вейерштрасса точки единичной окружности ((1-t^2)/(1+t^2), 2t/(1+t^2)) |
| `cpp_sq_nonneg` | Lemma | Неотрицательность квадрата произвольного рационального числа t * t |
| `cpt_den_pos` | Lemma | Строгая положительность знаменателя 1 + t^2 рациональной параметризации окружности |
| `cpt_den_nz` | Lemma | Отличие от нуля знаменателя 1 + t^2 для любого рационального параметра t |
| `cpt_on_circle` | Theorem | Принадлежность точки cpt t единичной окружности x^2 + y^2 == 1 при любом рациональном t |
| `cross_cpt` | Lemma | Точная рациональная формула векторного произведения cross (cpt s) (cpt t) через параметры s и t |
| `tri2_cpt` | Lemma | Факторизованная формула удвоенной площади треугольника по трём точкам окружности cpt s, cpt m, cpt t |
| `cpp_Qdiv_pos` | Lemma | Положительность частного двух строго положительных рациональных чисел |
| `tri2_cpt_pos` | Theorem | Строгая положительность удвоенной площади треугольника на дуге окружности при s < m < t |
| `tri2_cpt_pos_closing` | Theorem | Строгая положительность ориентированного треугольника при вставке точки за последней вершиной на замыкающей дуге |
| `inscribed_refinement_grows` | Theorem | Строгий рост площади шнуровки при любой вставке точки cpt m (s < m < t) между соседними вершинами окружности |
| `inscribed_refinement_grows_closing` | Theorem | Строгий рост площади шнуровки при вставке точки окружности с большим параметром на замыкающем ребре |
| `cpt_values` | Lemma | Таблица конкретных рациональных координат cpt в точках 0, 1, 1/3 и 1/2 (пифагоровы тройки) |
| `cfan` | Fixpoint | Сумма векторных произведений соседних точек cpt вдоль списка параметров |
| `refine_params` | Fixpoint | Рекурсивная вставка серединного параметра (s + t)/2 в каждый промежуток списка параметров |
| `incr_params` | Fixpoint | Предикат строгого возрастания списка рациональных параметров начиная от стартового значения s |
| `stage_params` | Fixpoint | Список параметров правой полуокружности на стадии n, получаемый n-кратным измельчением из [0; 1] |
| `poly_area` | Definition | Рациональная площадь вписанного многоугольника стадии n, выраженная через веер cfan (-1) (stage_params n) |
| `refine_gains` | Fixpoint | Суммарный прирост удвоенных площадей вставленных серединных треугольников вдоль списка параметров |
| `cfan_refine` | Lemma | Разложение суммы cfan после измельчения параметров на прежнюю сумму и добавку refine_gains |
| `cpp_mid_between` | Lemma | Строгое расположение среднего арифметического (s + t)/2 строго между s и t при s < t |
| `refine_gains_pos` | Lemma | Строгая положительность суммарного прироста площади refine_gains на непустом возрастающем списке параметров |
| `incr_params_refine` | Lemma | Сохранение строгого возрастания списка параметров под действием оператора измельчения refine_params |
| `stage_params_incr` | Lemma | Строгое возрастание списка параметров stage_params n начиная от -1 на каждой стадии n |
| `refine_params_nonempty` | Lemma | Непустота результата измельчения refine_params для любого непустого списка параметров |
| `stage_params_nonempty` | Lemma | Непустота списка параметров stage_params n на каждой стадии n |
| `poly_area_strictly_increasing` | Theorem | Строгое возрастание площадей poly_area при переходе от стадии n к стадии S n |
| `refine_params_incl` | Lemma | Сохранение всех исходных параметров списка внутри измельчённого списка refine_params |
| `stage_params_nested` | Theorem | Вложенность параметров стадии n в список параметров следующей стадии S n |
| `last_refine_params` | Lemma | Инвариантность последнего элемента списка параметров относительно измельчения refine_params |
| `stage_params_last` | Lemma | Равенство единице последнего параметра списка stage_params n на каждой стадии n |
| `cross_cpt_le` | Lemma | Оценка сверху векторного произведения cross (cpt s) (cpt t) величиной 2 * (t - s) при s <= t |
| `cfan_le` | Lemma | Телескопическая оценка сверху суммы cfan величиной 2 * (last l s - s) для возрастающих параметров |
| `poly_area_bounded` | Theorem | Ограниченность сверху площадей poly_area всех стадий числом 4 (площадью описанного квадрата) |
| `poly_area_below_4` | Theorem | Строгое неравенство poly_area n < 4 для каждой стадии процесса вписанных многоугольников |
| `poly_area_values` | Theorem | Точные значения площадей первых трёх стадий процесса: 2, 14/5 и 6486/2125 |
| `poly_area_0_is_the_square` | Theorem | Совпадение нулевой стадии poly_area 0 с площадью шнуровки вписанного квадрата square_pts |
| `strictly_increasing_never_attains` | Theorem | Недостижимость любой верхней грани L ни на каком шаге строго возрастающей последовательности |
| `antipode` | Definition | Центрально-симметричное отражение точки плоскости p в антипод (-fst p, -snd p) |
| `cpath` | Fixpoint | Сумма векторных произведений вдоль незамкнутого пути вершин начиная с текущей точки |
| `sl_cpath` | Lemma | Связь замкнутой суммы шнуровки sl с путевой суммой cpath и замыкающим ребром |
| `cpath_app` | Lemma | Аддитивность путевой суммы cpath при конкатенации двух списков вершин |
| `cross_antipode` | Lemma | Инвариантность векторного произведения cross при одновременном переходе к антиподам обеих точек |
| `cross_antipode_swap` | Lemma | Переброс операции антипода с первого аргумента cross на второй |
| `cpath_antipode` | Lemma | Совпадение путевой суммы cpath при отражении начальной точки и всего списка вершин в антиподы |
| `cpp_last_map` | Lemma | Коммутирование функции last с отображением списка map f |
| `cpp_last_app_cons` | Lemma | Вычисление последнего элемента конкатенации l1 ++ x :: l2 через хвост второго списка |
| `cfan_cpath` | Lemma | Представление параметрической суммы cfan как путевой суммы cpath по образам map cpt |
| `half_pts` | Definition | Список рациональных вершин открытой правой полуокружности на стадии n (без концевой единицы) |
| `circle_polygon` | Definition | Полный список 4*2^n вершин вписанного многоугольника стадии n из правой полуокружности и её антиподов |
| `cross_to_top` | Lemma | Совпадение векторного произведения с антиподом нижней точки cpt (-1) и верхней точкой cpt 1 |
| `cfan_split_last` | Lemma | Отщепление последнего шага суммы cfan через removelast и последний параметр списка |
| `circle_polygon_area` | Theorem | Точное равенство площади шнуровки shoelace (circle_polygon n) и аналитической величины poly_area n |
| `antipode_on_circle` | Lemma | Сохранение принадлежности единичной окружности при переходе к антиподальной точке |
| `circle_polygon_on_circle` | Theorem | Принадлежность единичной окружности всех вершин многоугольника circle_polygon n на любой стадии |
| `stage_params_length` | Lemma | Формула длины списка параметров stage_params n, равной 2^(n+1) |
| `cpp_removelast_len` | Lemma | Связь длины непустого списка с длиной списка без последнего элемента removelast |
| `circle_polygon_length` | Theorem | Точное число вершин многоугольника circle_polygon n, равное 4 * 2^n |
| `circle_polygon_1_area` | Example | Вычислительная проверка площади восьмиугольника первой стадии shoelace (circle_polygon 1) == 14/5 |
| `gaps_le` | Fixpoint | Предикат ограниченности всех шагов между соседними параметрами списка величиной h |
| `gaps_refine_params` | Lemma | Уменьшение максимального шага между параметрами вдвое при измельчении refine_params |
| `stage_params_gaps` | Lemma | Оценка шага между соседними параметрами стадии n величиной 2^(-n) (half_pow n) |
| `cpp_one_le_mult` | Lemma | Сохранение неравенства >= 1 при умножении двух рациональных чисел не меньше единицы |
| `tri2_mid_le` | Lemma | Кубическая по шагу оценка сверху удвоенной площади серединного треугольника величиной h^2 * (t - s) |
| `refine_gains_le` | Lemma | Оценка суммарного прироста площади за одно измельчение через h^2 * (last l s - s) |
| `poly_area_step_le` | Theorem | Оценка сверху прироста площади poly_area (S n) - poly_area n величиной 2 * 4^(-n) |
| `poly_area_diff_le` | Lemma | Геометрическая оценка приращения площади за k шагов через (8/3) * (4^(-n) - 4^(-(n+k))) |
| `poly_area_mono` | Lemma | Нестрогая монотонность площадей poly_area n <= poly_area m при n <= m |
| `poly_area_modulus` | Theorem | Явный модуль сходимости площадей: оценка разности poly_area m - poly_area n сверху через (8/3) * 4^(-n) |
| `half_pow_le_1` | Lemma | Оценка сверху степени половины half_pow n единицей при любом n |
| `poly_area_is_cauchy` | Theorem | Конструктивная фундаментальность последовательности площадей poly_area по Коши (CauchyReal.is_cauchy) |
| `removelast_refine_params_incl` | Lemma | Сохранение элементов removelast l внутри removelast (refine_params s l) |
| `circle_polygon_nested` | Theorem | Вложенность множества вершин многоугольника стадии n в вершины стадии S n |
| `circle_is_a_polygon_process` | Theorem | Итоговая семичленная теорема о процессе вписанных рациональных многоугольников и модуле их площадей |
| `chord_sq` | Definition | Квадрат евклидовой длины хорды между двумя рациональными точками плоскости |
| `chord_sq_cpt` | Lemma | Точная формула квадрата хорды между точками cpt s и cpt t через параметры |
| `chord_sq_cpt_le` | Lemma | Оценка сверху квадрата длины хорды между cpt s и cpt t величиной 4 * (t - s)^2 |
| `chord_sq_antipode` | Lemma | Инвариантность квадрата длины хорды при переходе обеих вершин к антиподам |
| `sides_le` | Fixpoint | Предикат ограниченности сверху квадратов длин всех звеньев параметрической ломаной константой B |
| `gaps_sides` | Lemma | Вывод оценки квадратов сторон 4 * h^2 из оценки параметрических зазоров h |
| `stage_sides_shrink` | Theorem | Убывание квадратов длин сторон правой половины многоугольника стадии n не медленнее 4 * 4^(-n) |
| `poly_area_6_above` | Lemma | Строгое превышение площадью шестой стадии (256-угольника) нижней архимедовой границы 223/71 |
| `poly_area_6_tail_below` | Lemma | Оценка суммы площади шестой стадии и остатка модуля (8/3)*4^(-6) строго ниже 22/7 |
| `poly_area_below_22_7` | Theorem | Строгая ограниченность площади любой стадии m верхней архимедовой границей 22/7 |
| `poly_area_archimedes_bounds` | Theorem | Попадание площадей всех стадий начиная с шестой в классический интервал Архимеда (223/71, 22/7) |
| `poly_area_never_attains` | Corollary | Строгое неравенство poly_area n < L для любой общей верхней грани L процесса площадей |
| `cpt_is_px_py` | Lemma | Тождественное совпадение параметризации cpt с функциями (px, py) из stdlib.PythagoreanTriples |
| `dodeca_between_stages` | Theorem | Строгое расположение площади двенадцатиугольника 74/25 между площадями стадий 1 (14/5) и 2 (6486/2125) |
| `dodeca_is_no_polygon_stage` | Theorem | Доказательство того, что двенадцатиугольник из ManifoldAsLimit не совпадает по площади ни с одной стадией poly_area |

**Key lemmas (deep):**

- **`inscribed_refinement_grows`** - При посылках s < m и m < t для произвольных списков вершин l1, l2 доказывает строгое неравенство shoelace (l1 ++ cpt s :: cpt t :: l2) < shoelace (l1 ++ cpt s :: cpt m :: cpt t :: l2), опираясь на разложение шнуровки shoelace_insert и положительность ориентированного треугольника tri2_cpt_pos. _(geometry, shoelace, polygon-refinement, 0-axioms)_
- **`circle_polygon_area`** - Для всякого номера стадии n : nat без внешних посылок доказывает рациональное равенство shoelace (circle_polygon n) == poly_area n, связывая геометрическую площадь замкнутого 4*2^n-угольника из вершин правой полуокружности и их антиподов с аналитической суммой веера cfan. _(geometry, shoelace, rational-circle, 0-axioms)_
- **`poly_area_modulus`** - Для любых стадий n, m : nat с посылкой (n <= m)%nat доказывает 0 <= poly_area m - poly_area n и явную оценку хвоста poly_area m - poly_area n <= (8 # 3) * (half_pow n * half_pow n) суммированием кубических оценок серединных треугольников. _(geometry, cauchy-modulus, convergence-rate, 0-axioms)_
- **`poly_area_is_cauchy`** - Без дополнительных посылок и без классических аксиом доказывает CauchyReal.is_cauchy poly_area, комбинируя явный модуль poly_area_modulus с конструктивным убыванием Qpow_vanish (1 # 2). _(geometry, cauchy-process, constructive-analysis, 0-axioms)_
- **`poly_area_archimedes_bounds`** - Для любой стадии m : nat при посылке (6 <= m)%nat доказывает двойное неравенство Архимеда 223 # 71 < poly_area m < 22 # 7, объединяя точное вычисление на 256-угольнике (m = 6) с оценкой остатка геометрического ряда. _(geometry, archimedes-bounds, pi-bounds, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Полностью конструктивная бес-корневая реализация процесса исчерпывания круга вписанными рациональными 4·2^n-угольниками Вейерштрасса с доказанным ростом площади шнуровки при любом измельчении дуги, явным модулем Коши (8/3)·4^(−n) и выводом границ Архимеда (223/71, 22/7).
> _Caveat:_ Из-за неравномерного по углу шага параметризации cpt многоугольники при n >= 1 не являются правильными; равенство предела площадей процессам для pi из других файлов корпуса (Лейбница, Мэчина, Ньютона) и сходимость периметров (требующая квадратных корней) в файле не доказываются, о чём явно сказано в шапке.

---

## #2110 - `src/geometry/CurvatureLinkAndRedshift.v` - score 3 (new-framing)

**Simplicial Vertex-Link Shortening by Angular Defect and Schwarzschild Shell Redshift**

- **Topic.** Constructs the explicit incidence fan of k equilateral triangles around a hub vertex and its closed opposite-edge vertex link, proving that link length equals flat 6-edge length minus 3*ell*defect. On the Schwarzschild Regge lattice outside the horizon, proves the exact product law time_edge * (ell + radial_curvature) == tau0 * ell, showing clock slowdown holds iff shell radial curvature is strictly larger.
- **Role.** Connects DiscreteGaussBonnet and DescartesGaussBonnet incidence defects with ProcessRegge, ReggeDeficit, ProcessSchwarzschildRegge, and DiscreteGeodesicsGravity.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, List, PeanoNat; ToS: geometry.DiscreteGaussBonnet, geometry.DescartesGaussBonnet, process.ProcessCore, process.ProcessSchwarzschildRegge, process.ProcessRegge, geometry.ReggeDeficit, geometry.DiscreteGeodesicsGravity
- **E/R/R.** _Elements:_ Equilateral triangle fans fan k around hub 0 with rim vertices 1..k, closed edge lists vertex_link k, and rational Schwarzschild shell parameters (M, ell, tau0, k). _Roles:_ Hub angular defect as discrete vertex curvature, link_length as closed loop perimeter, shell radial_curvature as radial excess, and schwarz_time_edge as local clock rate. _Rules:_ link_length k ell == link_length 6 ell - 3 * ell * defect_at (concat (fan k)) 0; outside the horizon (0 < f), time_edge * (ell + radial_curvature) == tau0 * ell. _P4:_ Exact finite rational identities over combinatorial incidence fans and discrete radial shells, replacing schematic numerical examples with general theorems.
- **Classical counterpart.** Bertrand-Diguet-Puiseux geodesic circle circumference law and general-relativistic gravitational redshift; here proved exactly on equilateral simplicial vertex fans and rational Schwarzschild Regge shells
- **Tags.** geometry, regge-calculus, angular-defect, schwarzschild, redshift, 0-axioms
- **Notes.** Фактический счёт: 23 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 29 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `rim` | Definition | Нумерация вершин обода веера от 1 до k по модулю k вокруг центральной вершины 0 |
| `fan_face` | Definition | Правильная треугольная грань веера с центром 0 и двумя соседними вершинами обода |
| `fan` | Definition | Список из k равносторонних треугольных граней, образующих веер вокруг вершины 0 |
| `cl_angle_at_app` | Lemma | Аддитивность суммы углов при вершине angle_at при конкатенации списков углов |
| `fan_face_hub` | Lemma | Равенство угла одной грани веера при центральной вершине 0 величине tri_angle (1/3 в единицах pi) |
| `fan_hub_angle_list` | Lemma | Вычисление суммарного угла при центре 0 для произвольного списка граней веера как length l * tri_angle |
| `fan_hub_defect` | Theorem | Совпадение дефекта в центре веера по инцидентности defect_at с формулой vertex_defect_pi k tri_angle (2 - k/3) |
| `opposite_edge` | Definition | Извлечение ребра треугольной грани, противолежащего её первой вершине |
| `vertex_link` | Definition | Замкнутый список из k направленных рёбер обода вокруг центральной вершины |
| `link_is_opposite_edges` | Theorem | Совпадение обхода вершины vertex_link k со списком противолежащих центру сторон граней веера |
| `link_count` | Lemma | Равенство числа рёбер в обходе vertex_link k валентности вершины k |
| `link_nth` | Lemma | Явная формула i-го ребра обхода вершины при i < k через соседние вершины обода rim |
| `link_is_closed_path` | Theorem | Замкнутость пути vertex_link: совпадение конца i-го ребра с началом ((i+1) mod k)-го ребра |
| `link_avoids_hub` | Lemma | Непринадлежность центральной вершины 0 ни началу, ни концу любого ребра обхода обода |
| `link_length` | Definition | Периметр замкнутого обхода вокруг вершины валентности k при длине ребра ell |
| `link_length_by_defect` | Theorem | Точная линейная формула укорочения длины обхода вершины относительно плоского шестиугольника на 3 * ell * дефект |
| `curvature_shortens_link` | Corollary | Эквивалентность положительного углового дефекта при вершине и строгого укорочения обхода относительно 6 * ell |
| `negative_curvature_lengthens_link` | Corollary | Эквивалентность отрицательного углового дефекта и строгого удлинения обхода относительно плоского случая |
| `no_curvature_same_link` | Corollary | Эквивалентность нулевого углового дефекта и совпадения длины обхода с плоским периметром 6 * ell |
| `link_examples` | Lemma | Численная проверка дефектов и длин обхода для валентностей 5 (икосаэдр), 6 (плоскость) и 7 (седло) |
| `link_length_by_regge_deficit` | Corollary | Перенос формулы укорочения обхода на рациональный дефицит угла Редже с приближением pi = 22/7 |
| `radial_edge_outside` | Lemma | Раскрытие кусочного определения радиального ребра Шварцшильда вне горизонта как ell / f |
| `time_edge_from_curvature` | Theorem | Точное инвариантное произведение хода часов оболочки и (ell + радиальная кривизна), равное tau0 * ell вне горизонта |
| `redshift_ratio_is_curvature_ratio` | Theorem | Равенство произведений «ход часов × (ell + кривизна)» на любых двух оболочках Шварцшильда вне горизонта |
| `inv_lt_iff` | Lemma | Обращение строгого неравенства при переходе к обратным величинам положительных рациональных чисел |
| `redshift_iff_curvature_differs` | Theorem | Эквивалентность замедления хода часов на оболочке k1 по сравнению с k2 и строго большей радиальной кривизны на k1 |
| `no_redshift_iff_equal_curvature` | Theorem | Эквивалентность равенства хода часов на двух оболочках вне горизонта и равенства их радиальных кривизн |
| `closer_shell_more_curved_and_slower` | Corollary | Одновременное усиление радиальной кривизны и замедление часов при переходе к более близкой к центру оболочке k1 < k2 |
| `redshift_example_M5` | Lemma | Численный пример радиальных кривизн и временных рёбер при M = 5, ell = 1 на оболочках 19 и 29 |

**Key lemmas (deep):**

- **`link_length_by_defect`** - Для любых валентности k : nat и длины ребра ell : Q без дополнительных посылок доказывает тождество link_length k ell == link_length 6 ell - 3 * ell * defect_at (concat (fan k)) 0%nat, выводя укорочение обхода непосредственно из инцидентностного подсчёта углов fan_hub_defect. _(geometry, gauss-bonnet, angular-defect, 0-axioms)_
- **`time_edge_from_curvature`** - Для любых M, ell, tau0 : Q и номера оболочки k : nat при условии нахождения вне горизонта 0 < SR.schwarzschild_factor M ell k доказывает точное тождество SR.schwarz_time_edge M ell tau0 k * (ell + SR.radial_curvature M ell k) == tau0 * ell. _(geometry, regge-calculus, schwarzschild, 0-axioms)_
- **`redshift_iff_curvature_differs`** - При посылках 0 < ell, 0 < tau0 и положительности фактора Шварцшильда на обеих оболочках k1, k2 вне горизонта доказывает двустороннюю эквивалентность замедления часов schwarz_time_edge k1 < schwarz_time_edge k2 и неравенства кривизн radial_curvature k2 < radial_curvature k1. _(geometry, redshift, schwarzschild, 0-axioms)_
- **`closer_shell_more_curved_and_slower`** - При посылках 0 < M, 0 < ell, 0 < tau0, (k1 < k2)%nat и 0 < schwarzschild_factor M ell k1 доказывает одновременно большую радиальную кривизну и более медленный ход часов на внутренней оболочке k1 по сравнению с внешней оболочкой k2. _(geometry, redshift, monotonicity, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Единый дискретно-геометрический мост между комбинаторным укорочением симплициального обхода вершины за счёт углового дефекта и точным алгебраическим законом гравитационного красного смещения через радиальную кривизну оболочек Шварцшильда.
> _Caveat:_ Первая часть относится только к равносторонним триангуляциям (при k < 3 веер остаётся формальным списком и не образует триангулированный диск), а вторая наследует из ProcessSchwarzschildRegge рациональную замену метрического множителя sqrt(f) на первую степень f = 1 - 2M/r без моделирования распространения сигнала.

---

## #2111 - `src/geometry/DescartesGaussBonnet.v` - score 2 (methods)

**Discrete Descartes-Gauss-Bonnet Theorem over Q for Arbitrary Polyhedral Face Lists**

- **Topic.** Defines polyhedral surfaces as finite lists of faces made of (vertex, rational angle in units of pi) corners and proves by vertex-vs-face double counting that total vertex defect equals 2*(V - E + F). Instantiates the five Platonic solids, non-regular polyhedra (pyramid, prism, skew tetrahedron), and a 3x3 torus, linking the result to DiscreteGaussBonnet, SimplicialHomology, and ProcessManifold.
- **Role.** Upgrades DiscreteGaussBonnet from regular-solid arithmetic to arbitrary face-corner incidence lists and bridges polyhedral defect sums to SimplicialHomology and ProcessManifold.
- **Counts.** Qed 28 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, List, Lqa, PeanoNat; ToS: geometry.DiscreteGaussBonnet, stdlib.SimplicialHomology, stdlib.ProcessManifold
- **E/R/R.** _Elements:_ Vertex indices 0..V-1, corners (vertex, Q-angle in units of pi), and face lists. _Roles:_ Corner angle as turn share, vertex defect 2 - angle_at as curvature, V - E + F as Euler count. _Rules:_ Euclidean k-gon angles sum to k - 2 in pi-units, vertices < V, and total corners equal 2E. _P4:_ Curvature-topology equality proved on finite face-corner data in pi-units with no irrational pi.
- **Classical counterpart.** Descartes' theorem on total angular defect and discrete polyhedral Gauss-Bonnet (sum of vertex defects = 2*pi*chi), expressed here in rational units of pi over finite face-corner incidence lists without real-valued angles or pi.
- **Tags.** geometry, gauss-bonnet, descartes-defect, polyhedra, platonic-solids, rational-geometry, 0-axioms
- **Notes.** Фактический счёт: 28 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 48 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (48):**

| name | kind | role |
|---|---|---|
| `platonic_vertex_defects` | Theorem | Значения углового дефекта вершины (в единицах pi) для пяти платоновых конфигураций |
| `reg_angle` | Definition | Внутренний угол правильного n-угольника в единицах pi по формуле (n - 2) / n |
| `reg_angle_values` | Lemma | Совпадение reg_angle при n = 3, 4, 5 с константами tri_angle, sq_angle и pent_angle |
| `Corner` | Definition | Тип угла грани: пара из номера вершины nat и рационального угла Q в единицах pi |
| `PFace` | Definition | Тип многоугольной грани как конечного списка углов Corner |
| `dgb_qsum` | Fixpoint | Сумма списка рациональных чисел для подсчёта углов |
| `nsum` | Fixpoint | Конечная сумма рациональнозначной функции f по вершинам 0 .. V-1 |
| `angle_sum` | Definition | Сумма внутренних углов списка углов Corner (в единицах pi) |
| `angle_at` | Definition | Сумма углов всех граней списка, сходящихся в заданной вершине v |
| `defect_at` | Definition | Угловой дефект в вершине v в единицах pi: 2 минус сумма углов при v |
| `total_defect` | Definition | Суммарный угловой дефект по всем вершинам 0 .. V-1 |
| `face_euclid` | Definition | Условие евклидовости k-угольной грани: сумма её углов равна k - 2 (в единицах pi) |
| `dgb_qsum_app` | Lemma | Аддитивность рациональной суммы списка при конкатенации |
| `angle_sum_app` | Lemma | Аддитивность суммы углов при конкатенации списков углов |
| `nsum_ext` | Lemma | Экстенсиональность конечной суммы nsum относительно поточечного равенства Qeq |
| `nsum_plus` | Lemma | Линейность конечной суммы nsum относительно поточечного сложения функций |
| `nsum_const_minus` | Lemma | Формула суммы разностей (c - f v) по 0 .. V-1 как V*c минус сумма f |
| `nsum_delta` | Lemma | Сумма функции Кронекера на диапазоне 0 .. V-1 при i < V равна весу x |
| `angles_regroup` | Lemma | Перегруппировка двойной суммы: сумма углов по вершинам 0 .. V-1 равна сумме по всем углам |
| `faces_angle_sum` | Lemma | Сумма углов всех евклидовых граней равна числу всех сторон минус удвоенное число граней |
| `descartes_gauss_bonnet` | Theorem | Дискретная теорема Декарта — Гаусса — Бонне: суммарный дефект равен 2*(V - E + F) |
| `total_defect_independent_of_angles` | Corollary | Независимость суммарного дефекта от выбора евклидовых углов при фиксированных V, E, F |
| `sphere_total_defect_4` | Corollary | Равенство суммарного дефекта числу 4 (в единицах pi) при эйлеровой характеристике 2 |
| `reg_face` | Definition | Построение правильной грани с одинаковым углом a в каждом из перечисленных номеров вершин |
| `tetra_faces` | Definition | Явные данные инцидентности четырёх треугольных граней правильного тетраэдра |
| `cube_faces` | Definition | Явные данные инцидентности шести квадратных граней куба на 8 вершинах |
| `octa_faces` | Definition | Явные данные инцидентности восьми треугольных граней октаэдра на 6 вершинах |
| `icosa_faces` | Definition | Явные данные инцидентности двадцати треугольных граней икосаэдра на 12 вершинах |
| `dodeca_faces` | Definition | Явные данные инцидентности двенадцати пятиугольных граней додекаэдра на 20 вершинах |
| `tetra_gauss_bonnet` | Theorem | Равенство суммарного дефекта тетраэдра числу 4 по его списку граней |
| `cube_gauss_bonnet` | Theorem | Равенство суммарного дефекта куба числу 4 по его списку граней |
| `octa_gauss_bonnet` | Theorem | Равенство суммарного дефекта октаэдра числу 4 по его списку граней |
| `icosa_gauss_bonnet` | Theorem | Равенство суммарного дефекта икосаэдра числу 4 по его списку граней |
| `dodeca_gauss_bonnet` | Theorem | Равенство суммарного дефекта додекаэдра числу 4 по его списку граней |
| `platonic_vertex_defects_from_incidence` | Theorem | Совпадение вычисленных из инцидентности дефектов вершин пяти тел с формулой vertex_defect_pi |
| `pyramid_faces` | Definition | Список граней четырёхугольной пирамиды из квадратного основания и четырёх треугольников |
| `pyramid_gauss_bonnet` | Theorem | Равенство суммарного дефекта четырёхугольной пирамиды числу 4 |
| `pyramid_defects_differ` | Theorem | Различие дефектов пирамиды в апексе (2/3) и при вершине основания (5/6) |
| `prism_faces` | Definition | Список граней треугольной призмы из двух треугольников и трёх квадратов |
| `prism_gauss_bonnet` | Theorem | Равенство суммарного дефекта треугольной призмы числу 4 |
| `skew_tetra_faces` | Definition | Список граней косого тетраэдра с неравными рациональными углами в гранях |
| `skew_tetra_gauss_bonnet` | Theorem | Равенство суммарного дефекта косого тетраэдра числу 4 независимо от неравенства углов |
| `torus_faces` | Definition | Список из 9 квадратных граней плоского тора 3x3 на 9 вершинах и 18 рёбрах |
| `torus_gauss_bonnet` | Theorem | Обращение в нуль суммарного углового дефекта на развёртке тора 3x3 (chi = 0) |
| `all_platonic_defect_is_2chi` | Theorem | Проверка равенства total_defect_pi = 2*chi и chi = 2 для всех пяти платоновых тел |
| `euler_subdivision_invariant` | Theorem | Сохранение выражения V - E + F при арифметических сдвигах элементарных подразделений |
| `gb_predict_is_total_defect` | Theorem | Связь формулы SimplicialHomology.gauss_bonnet_predict с (22/7)-кратным дефектом поверхности |
| `sphere_manifold_deficit_is_gb_predict` | Theorem | Совпадение постоянного дефекта сферы из ProcessManifold с gauss_bonnet_predict 2 на всех шагах |

**Key lemmas (deep):**

- **`descartes_gauss_bonnet`** - Для любого списка граней fs и чисел V, E при посылках Forall face_euclid fs (сумма углов каждой k-грани равна k - 2), принадлежности всех вершин диапазону 0..V-1 и счётном условии length (concat fs) = 2*E суммарный дефект total_defect (concat fs) V равен 2*(V - E + \|fs\|). _(gauss-bonnet, descartes-defect, double-counting, 0-axioms)_
- **`angles_regroup`** - При условии, что все номера вершин в списке углов cs строго меньше V, сумма по вершинам 0..V-1 локальных угловых сумм angle_at cs совпадает с полной суммой углов angle_sum cs по всему списку. _(combinatorics, double-counting, 0-axioms)_
- **`platonic_vertex_defects_from_incidence`** - Для всех вершин v < V каждого из пяти явно заданных списков граней платоновых тел (tetra_faces, cube_faces, octa_faces, icosa_faces, dodeca_faces) вычисленный по инцидентности дефект defect_at совпадает с аналитической величиной vertex_defect_pi. _(platonic-solids, polyhedra, 0-axioms)_
- **`gb_predict_is_total_defect`** - При тех же посылках face_euclid, fst c < V и length (concat fs) = 2*E предсказание SimplicialHomology.gauss_bonnet_predict от эйлеровой характеристики равно приближению (22#7), умноженному на точный рациональный суммарный дефект поверхности. _(bridge-theorem, euler-characteristic, 0-axioms)_

**Uniqueness - score 2 (methods).** Дискретная теорема Декарта — Гаусса — Бонне доказана над Q в единицах pi методом двойного счёта углов по вершинам и граням для произвольного списка граней, проверена на явных списках инцидентности платоновых и неправильных многогранников и тора 3x3 и связана с SimplicialHomology и ProcessManifold.
> _Caveat:_ Топологическая замкнутость поверхности не кодируется рёберным комплексом: условие «каждое ребро входит в две грани» входит лишь как счётная посылка length (concat fs) = 2*E, а углы в skew_tetra_faces заданы формально по сумме в грани без проверки метрической реализуемости в R^3.

---

## #2112 - `src/geometry/DiscreteGeodesicsGravity.v` - score 3 (new-framing)

**Discrete Geodesics, Exact Polynomial Schwarzschild Orbits, Deviation, and Regge Stationarity**

- **Topic.** Proves metric path lower bounds and L1 segment-refinement/staircase optimality, exact cubic Taylor analysis of the Schwarzschild effective potential (ISCO at r = 6M and circular Kepler's law), linear ray deviation past a rational conical deficit, discrete-time equivalence principle and tidal difference equations, Schwarzschild lattice redshift monotonicity, and uniform-edge Regge stationarity iff total deficit vanishes. Simultaneously audits narrow definitions in earlier geodesic and Regge modules.
- **Role.** Serves as a multi-chapter audit and algebraic upgrade replacing hardcoded numerical examples from DiscreteGeodesic, ProcessGeodesic, GeodesicDeviation, and ProcessReggeVariation with quantified theorems over Q.
- **Counts.** Qed 42 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, List, PeanoNat; ToS: geometry.DiscreteGeodesic; ToS: process.ProcessCore; ToS: process.ProcessSchwarzschildRegge; ToS: process.ProcessGeodesic; ToS: process.ProcessRegge; ToS: process.ProcessReggeVariation; ToS: process.ProcessDiscreteEinstein; ToS: geometry.ReggeDeficit; ToS: process.ProcessEffectivePotential
- **E/R/R.** _Elements:_ Finite rational point paths, orbit parameters (M, L, u = 1/r), plane rays, discrete trajectories nat -> Q, and Regge lattices. _Roles:_ Path length as motion cost, Vs2 as orbital stability coefficient, SO(2,Q) rotation as vertex deficit, and second difference as acceleration. _Rules:_ Triangle inequality, cubic Schwarzschild potential Vs(u) = (1 - 2Mu)(1 + L^2 u^2), conical ray rotation, and Regge action variation. _P4:_ Derivatives, orbital stability, tides, and redshift are expressed as exact polynomial identities and finite-difference rules over Q without limits.
- **Classical counterpart.** Metric shortest paths, Schwarzschild circular-orbit stability (ISCO r = 6M) and Kepler's third law, geodesic deviation, equivalence principle/tidal acceleration, gravitational redshift, and 2D Regge variation, formulated via exact polynomial expansions and finite differences over Q without limits.
- **Tags.** geometry, gravity, schwarzschild, isco, kepler-law, geodesic-deviation, equivalence-principle, regge-calculus, audit, 0-axioms
- **Notes.** Фактический счёт: 48 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 71 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно. 24.12.2026 (ответ автора на вопрос 602-А): шесть лемм раздела 3.1 о определениях файла `src/geometry/GeodesicDeviation.v` перенесены в тот файл без изменений; этот файл его больше не подключает; доказательств 42.

**Lemmas (65):**

| name | kind | role |
|---|---|---|
| `glen` | Fixpoint | Длина конечного пути с началом a по списку вершин в произвольной рациональнозначной метрике d |
| `gend` | Fixpoint | Конечная точка пути с началом a по списку последовательных звеньев |
| `glen_ge` | Theorem | Нижняя оценка длины любого конечного пути расстоянием между концами при d(a,a)=0 и неравенстве треугольника |
| `plen_is_glen` | Lemma | Совпадение конкретных функций plen и pend из DiscreteGeodesic с общими glen и gend при d = d1 |
| `d2sq` | Definition | Квадрат евклидова расстояния между рациональными точками плоскости Q * Q |
| `d2sq_no_triangle` | Lemma | Опровержение неравенства треугольника для квадрата евклидова расстояния на коллинеарных точках (0,0), (1,0), (2,0) |
| `geodesic_insert_concl_is_premise` | Lemma | Эквивалентность заключения geodesic_insert и её же метрической посылки после раскрытия plen |
| `pa` | Definition | Базовая точка (0, 0) контрпримера для метрики Манхэттена |
| `pm` | Definition | Промежуточная точка (1, 0), лежащая метрически между (0,0) и (1,1) в l1, но вне отрезка |
| `pb` | Definition | Конечная точка (1, 1) для иллюстрации неединственности кратчайших в l1 |
| `between_but_off_segment` | Lemma | Точка pm удовлетворяет равенству треугольника в d1 между pa и pb, но не коллинеарна им |
| `qabs_between` | Lemma | Аддитивность модуля разности \|x - m\| + \|m - y\| = \|x - y\| для монотонной тройки рациональных чисел |
| `affine_between` | Lemma | Расположение аффинной комбинации x + t*(y - x) при 0 <= t <= 1 между концами x и y |
| `seg_point` | Definition | Точка прямолинейного отрезка между a и b при рациональном параметре t |
| `on_segment_between` | Theorem | Выполнение равенства треугольника в метрике d1 для любой точки отрезка seg_point a b t при 0 <= t <= 1 |
| `plen_insert_anywhere` | Theorem | Сохранение длины произвольного пути в d1 при вставке метрически промежуточной точки в любое звено |
| `refinement_by_segment_point` | Corollary | Инвариантность длины любого пути в d1 при измельчении произвольного звена точкой его отрезка |
| `staircase_up` | Fixpoint | Предикат монотонной лесенки на плоскости Q^2, неубывающей по обеим координатам |
| `up_pend` | Lemma | Покоординатное неравенство между началом и концом любой монотонной лесенки |
| `staircase_is_shortest` | Theorem | Кратчайшесть всякой монотонной лесенки в метрике d1: длина пути равна расстоянию между концами |
| `pm'` | Definition | Вторая угловая точка (0, 1) альтернативной кратчайшей лесенки из (0,0) в (1,1) |
| `two_different_geodesics` | Lemma | Существование двух различных кратчайших путей в метрике d1 между точками (0,0) и (1,1) |
| `sq_pos_Q` | Lemma | Строгая положительность квадрата любого ненулевого рационального числа |
| `Vnewt` | Definition | Ньютоновский квадратичный эффективный потенциал (1/2)*L^2*u^2 - M*u + 1/2 от u = 1/r |
| `file_potential_is_Vnewt` | Lemma | Тождественность эффективного потенциала из ProcessGeodesic ньютоновскому трёхчлену Vnewt без кубического члена |
| `Vnewt_expand` | Lemma | Точное квадратичное разложение приращения ньютоновского потенциала Vnewt(u + h) - Vnewt(u) |
| `file_potential_every_circular_orbit_stable` | Theorem | Строгая устойчивость любой круговой орбиты потенциала Vnewt (отсутствие границы ISCO в ньютоновской модели) |
| `Vs` | Definition | Релятивистский эффективный потенциал Шварцшильда (1 - 2*M*u)*(1 + L^2*u^2) от u = 1/r |
| `Vs1` | Definition | Линейный коэффициент (первая производная по u) приращения потенциала Шварцшильда Vs |
| `Vs2` | Definition | Квадратичный коэффициент L^2 - 6*M*L^2*u (половина второй производной) потенциала Шварцшильда Vs |
| `Vs3` | Definition | Кубический коэффициент -2*M*L^2 приращения потенциала Шварцшильда Vs |
| `Vs_expand` | Lemma | Точное полиномиальное разложение Vs(u + h) - Vs(u) по степеням приращения h до третьей степени |
| `stable_iff_outside_6M` | Theorem | Критерий положительности квадратичного члена Vs2 > 0 при L <> 0: условие 6*M*u < 1 (то есть r > 6M) |
| `isco_is_6M` | Theorem | Характеризация последней устойчивой круговой орбиты (Vs1 = 0 и Vs2 = 0) условиями u = 1/(6M) и L^2 = 12*M^2 |
| `isco_M5` | Corollary | Специализация теоремы об ISCO при M = 5 к радиусу оболочки shell_radius 1 29 = 30 и L^2 = 300 |
| `kepler_third_law_circular` | Theorem | Бескорневая рациональная форма третьего закона Кеплера Omega^2*E^2 = M*u^3*Vs на круговой орбите Vs1 = 0 |
| `V_eff_is_Vs` | Lemma | Связь потенциала V_eff из ProcessEffectivePotential (при M=1, L=5) с потенциалом Шварцшильда (Vs - 1)/2 |
| `kepler_constant_uses_22_7` | Lemma | Явный вид константы kepler_T_sq_over_r3 из ProcessGeodesic через приближение pi_approx = 22/7 |
| `plane_vec` | Definition | Тип двумерного рационального вектора плоскости Q * Q |
| `line` | Definition | Параметрическая прямая p + t*v на рациональной плоскости |
| `vsub` | Definition | Покоординатная разность двух плоских рациональных векторов |
| `veq` | Definition | Покоординатное рациональное равенство Qeq двух векторов плоскости |
| `rotv` | Definition | Поворот плоского вектора матрицей с параметрами (c, s) |
| `nrm2` | Definition | Квадрат евклидовой нормы плоского рационального вектора |
| `vec_cross` | Definition | Двумерное косое (псевдоскалярное) произведение плоских векторов |
| `vec_dot` | Definition | Евклидово скалярное произведение двух плоских рациональных векторов |
| `flat_no_deviation` | Theorem | Постоянство вектора расхождения двух параллельных прямолинейных траекторий на плоском участке |
| `cone_deviation_linear` | Theorem | Линейный по t рост расхождения двух лучей после поворота одного из них на угол конического дефекта |
| `cone_deviation_rate` | Theorem | Тождество для квадрата скорости расхождения \|R v - v\|^2 = 2*(1 - c)*\|v\|^2 при c^2 + s^2 = 1 |
| `cone_outgoing_angle` | Theorem | Выражение косого и скалярного произведений v и повёрнутого луча через s*\|v\|^2 и c*\|v\|^2 |
| `deviation_zero_iff_no_deficit` | Theorem | Обращение скорости расхождения ненулевого луча в нуль равносильно тривиальному повороту (c = 1, s = 0) |
| `cone_345` | Lemma | Числовой пример скорости расхождения (4/5)*\|v\|^2 для пифагорова поворота (3/5, 4/5) |
| `second_difference` | Definition | Дискретная вторая разность последовательности x(n+2) - 2*x(n+1) + x(n) как ускорение |
| `uniform_field_cancels` | Theorem | Дискретный принцип эквивалентности: однородное ускорение g сокращается в относительном движении двух тел |
| `zero_second_diff_is_inertial` | Theorem | Интегрирование нулевой второй разности: траектория линейна по дискретному времени n |
| `field_gradient_gives_tide` | Theorem | Приливное ускорение в неоднородном поле g - k*x: вторая разность расхождения равна -k*(y - x) |
| `shell_radius_lt` | Lemma | Строгое возрастание радиуса сферической оболочки shell_radius ell k по номеру k при ell > 0 |
| `schwarzschild_factor_increasing` | Theorem | Строгое возрастание множителя Шварцшильда 1 - 2M/r с ростом номера оболочки при M > 0 и ell > 0 |
| `time_edge_redshift` | Corollary | Гравитационное красное смещение на решётке Шварцшильда: длина временного ребра растёт с высотой оболочки |
| `capstone_is_flat_weight_one` | Lemma | Аудит: теорема regge_is_discrete_gr из ProcessDiscreteEinstein совпадает с flat_weight_one |
| `stationarity_iff_total_deficit_zero` | Theorem | Стационарность однородного действия Редже по общей длине ребра ell > 0 равносильна нулевому суммарному дефекту |
| `stationary_not_flat` | Lemma | Пример неплоской решётки с валентностями 5 и 7, на которой производная действия Редже равна нулю |
| `closed_surface_stationary_iff_euler_zero` | Corollary | Для замкнутой триангуляции (2E = 3F, сумма валентностей 3F) стационарность по ell равносильна K - E + F = 0 |
| `regge_action_is_uniform_action` | Lemma | Определяющее совпадение regge_action и uniform_regge_action на записи ReggeLattice |
| `matter_derivative_ignores_argument` | Lemma | Аудит: производная действия материи matter_action_derivative не зависит от своего аргумента (константа 0) |

**Key lemmas (deep):**

- **`isco_is_6M`** - Для кубического потенциала Шварцшильда Vs(M,L,u) = (1 - 2Mu)(1 + L^2 u^2) при M > 0 и L <> 0 обращение в нуль первой и второй полиномиальных производных (Vs1 == 0 и Vs2 == 0) равносильно условиям u == 1/(6M) и L^2 == 12*M^2. _(schwarzschild, isco, polynomial-calculus, 0-axioms)_
- **`kepler_third_law_circular`** - Для любой круговой орбиты потенциала Шварцшильда (посылка Vs1 M L u == 0) выполняется точное рациональное соотношение (L*u^2)^2*(1 - 2Mu)^2 == (M*u^3)*Vs(M,L,u), выражающее равенство Omega^2 = M/r^3 без корней и числа pi. _(kepler-law, schwarzschild, circular-orbit, 0-axioms)_
- **`deviation_zero_iff_no_deficit`** - При рациональном повороте (c, s) на единичной окружности (c^2 + s^2 == 1) и ненулевой скорости луча (0 < nrm2 v) квадрат скорости линейного расхождения лучей nrm2 (rotv c s v - v) равен нулю тогда и только тогда, когда c == 1 и s == 0. _(geodesic-deviation, conical-deficit, 0-axioms)_
- **`field_gradient_gives_tide`** - Если две дискретные траектории x, y : nat -> Q подчиняются линейно неоднородному закону second_difference x n == g - k * x (S n) (и аналогично для y), то однородная часть g сокращается и относительное ускорение равно -k*(y(n+1) - x(n+1)). _(equivalence-principle, tidal-force, finite-differences, 0-axioms)_
- **`closed_surface_stationary_iff_euler_zero`** - При положительной длине ребра ell > 0 и счётных условиях замкнутой триангуляции 2*E = 3*F и valence_sum K val = 3*F равенство нулю производной однородного действия Редже regge_true_derivative равносильно равенству K - E + F == 0. _(regge-calculus, gauss-bonnet, variational-principle, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Систематическая замена вырожденных числовых проверок из семи ранних файлов геометрии и гравитации содержательными бескорневыми теоремами над Q: полиномиальным выводом ISCO r = 6M и закона Кеплера для потенциала Шварцшильда, линейной девиацией на конусе, разностным принципом эквивалентности и вариацией однородного действия Редже.
> _Caveat:_ Геодезические на плоскости рассмотрены в манхэттенской метрике l1 (евклидова длина требует корней), коническая девиация моделируется ручным поворотом одного луча на развёртке, а вариация действия Редже берётся по единой общей длине ребра 2D-решётки, а не по независимым длинам рёбер.

---

## #2113 - `src/geometry/FiniteRotationSubgroups.v` - score 3 (new-framing)

**Finite Subgroups of Rational Quaternions and SO(3,Q) and the Cube Covering Obstruction**

- **Topic.** Defines finite subgroups of rational unit quaternions and of SO(3,Q) as closed lists with boolean reflection checkers, constructs Q8, the 24 Hurwitz units, C3, Klein V4, the 12 tetrahedral rotations (covered 2-to-1 by Hurwitz24), and the 24 chiral cube rotations. Proves that the quaternion-to-rotation map sends any finite unit-quaternion subgroup to a finite SO(3,Q) subgroup, that cube24 is NOT covered by rational unit quaternions, and that no finite SO(3,Q) subgroup has an order-5 element.
- **Role.** Establishes the exact finite-group arithmetic boundary of the double cover H^1(Q) -> SO(3,Q) on top of QuaternionRotation, RationalSO3, and RotationGroupsOverQ.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, Lqa, List, Bool; ToS: geometry.QuaternionRotation, geometry.RationalSO3, algebra.NormTowerUnits, geometry.RotationGroupsOverQ
- **E/R/R.** _Elements:_ Finite lists of rational unit quaternions H and 3x3 rational rotation matrices M3. _Roles:_ Closed list as finite subgroup, Rq as double-cover homomorphism, and {q, -q} as two-element fibre. _Rules:_ Closure under identity, multiplication, and conjugate/transpose inverse, verified via boolean reflection. _P4:_ Subgroups are concrete finite lists over Q whose arithmetic obstructions (sqrt 2 for S4 lift, order 5) appear without real numbers.
- **Classical counterpart.** Finite subgroups of SU(2) and SO(3) (cyclic, Klein V4, tetrahedral A4, octahedral/chiral cube S4, icosahedral A5) and the double cover Spin(3) -> SO(3); over Q, A5 disappears (no order 5) and S4 lies in SO(3,Q) without lifting to rational unit quaternions.
- **Tags.** geometry, group-theory, quaternions, hurwitz-units, so3, finite-subgroups, rational-geometry, 0-axioms
- **Notes.** Фактический счёт: 21 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 47 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (47):**

| name | kind | role |
|---|---|---|
| `Heqb` | Definition | Булева проверка покоординатного равенства двух рациональных кватернионов |
| `Heqb_sound` | Lemma | Корректность булевой проверки Heqb относительно пропозиционального равенства кватернионов Heq |
| `finite_unit_subgroup` | Definition | Предикат конечной подгруппы единичных кватернионов (единица, норма 1, замкнутость по умножению и сопряжению) |
| `h_closedb` | Definition | Булева проверка замкнутости списка кватернионов относительно умножения на всех парах |
| `h_conjb` | Definition | Булева проверка замкнутости списка кватернионов относительно сопряжения |
| `h_unitsb` | Definition | Булева проверка единичности квадрата нормы для всех кватернионов списка |
| `finite_unit_subgroup_check` | Lemma | Булева рефлексия: сведение предиката finite_unit_subgroup к булевым проверкам списка |
| `h_distinctb` | Fixpoint | Булева проверка попарной различности кватернионов в списке с точностью до Heqb |
| `Q8` | Definition | Список из 8 элементов группы кватернионов {+-1, +-i, +-j, +-k} |
| `Q8_is_a_finite_subgroup` | Theorem | Доказательство того, что Q8 — конечная подгруппа единичных кватернионов из 8 попарно различных элементов |
| `hurwitz_signs` | Definition | Двухэлементный список знаковых полуцелых координат [1/2; -1/2] |
| `hurwitz_halves` | Definition | Список из 16 полуцелых единиц Гурвица (±1/2, ±1/2, ±1/2, ±1/2) |
| `Hurwitz24` | Definition | Список всех 24 единиц Гурвица (объединение Q8 и 16 полуцелых кватернионов) |
| `Hurwitz24_is_a_finite_subgroup` | Theorem | Доказательство того, что Hurwitz24 — конечная подгруппа единичных кватернионов порядка 24, содержащая qhalf |
| `Hurwitz24_distinct` | Theorem | Попарная различность всех 24 кватернионов в списке Hurwitz24 |
| `Meqb` | Definition | Булева поэлементная проверка равенства двух матриц 3x3 над Q |
| `Meqb_sound` | Lemma | Корректность булевой проверки Meqb относительно матричного равенства Meq |
| `so3qb` | Definition | Булева проверка принадлежности матрицы 3x3 группе SO(3,Q) (ортогональность и det = 1) |
| `so3qb_sound` | Lemma | Корректность булева предиката so3qb относительно условия SO3Q |
| `finite_rotation_subgroup` | Definition | Предикат конечной подгруппы вращений в SO(3,Q) (единица, принадлежность SO3Q, замкнутость по умножению и транспонированию) |
| `m_idb` | Definition | Булева проверка наличия единичной матрицы Mid в списке матриц |
| `m_so3b` | Definition | Булева проверка принадлежности всех матриц списка группе SO(3,Q) |
| `m_closedb` | Definition | Булева проверка замкнутости списка матриц относительно умножения Mmul |
| `m_invb` | Definition | Булева проверка замкнутости списка матриц относительно транспонирования Mtrans |
| `finite_rotation_subgroup_check` | Lemma | Булева рефлексия: вывод предиката finite_rotation_subgroup из четырёх булевых проверок |
| `image_of_unit_subgroup` | Theorem | Образ любой конечной подгруппы единичных кватернионов при отображении Rq есть конечная подгруппа SO(3,Q) |
| `m_dedup` | Fixpoint | Удаление повторяющихся матриц из списка с точностью до булева равенства Meqb |
| `m_distinctb` | Fixpoint | Булева проверка попарной различности всех матриц в списке |
| `cyc3` | Definition | Циклическая группа порядка 3 из единичной матрицы и двух циклических перестановок осей |
| `cyc3_is_a_rotation_subgroup` | Theorem | Доказательство того, что cyc3 образует конечную подгруппу SO(3,Q) из 3 различных матриц |
| `klein4` | Definition | Четверная группа Клейна как очищенный от повторов образ группы кватернионов Q8 |
| `klein4_is_a_rotation_subgroup` | Theorem | Доказательство того, что klein4 — конечная подгруппа SO(3,Q) из 4 различных матриц |
| `tetra12` | Definition | Группа из 12 вращений правильного тетраэдра как образ 24 единиц Гурвица |
| `tetra12_is_a_rotation_subgroup` | Theorem | Доказательство того, что tetra12 — конечная подгруппа SO(3,Q) из 12 различных матриц |
| `Hurwitz24_image_is_a_rotation_subgroup` | Corollary | Замкнутость списка образов map Rq Hurwitz24 (до удаления повторов) как подгруппы вращений |
| `Hurwitz24_covers_tetra12_twice` | Theorem | Двулистность накрытия на группе: у каждой из 12 матриц tetra12 ровно 2 прообраза в Hurwitz24 |
| `perm_mats` | Definition | Шесть матриц перестановок координатных осей с заданными знаками строк s1, s2, s3 |
| `cube_signs` | Definition | Список знаков [1; -1] для построения знаковых матриц перестановок |
| `signed_perms` | Definition | Список всех 48 знаковых матриц перестановок осей (полная октаэдральная группа O_h) |
| `cube24` | Definition | Список из 24 знаковых матриц перестановок с определителем 1 (группа вращений куба) |
| `cube24_is_a_rotation_subgroup` | Theorem | Доказательство того, что cube24 — конечная подгруппа SO(3,Q) из 24 попарно различных матриц |
| `existsb_Meq` | Lemma | Переход от истинности existsb (Meqb A) L к существованию равного по Meq элемента в списке L |
| `cube24_contains_quarter_turn` | Theorem | Наличие в группе вращений куба cube24 поворота на четверть оборота rot_z 0 1 вокруг оси z |
| `tetra12_inside_cube24` | Theorem | Вложение всех 12 матриц группы вращений тетраэдра tetra12 в группу вращений куба cube24 |
| `cube24_not_covered` | Theorem | Невозможность накрыть все 24 вращения куба рациональными единичными кватернионами через Rq |
| `no_order_5_in_rotation_subgroup` | Theorem | Отсутствие элементов порядка 5 в любой конечной подгруппе группы рациональных вращений SO(3,Q) |
| `finite_rotation_subgroups_over_Q` | Theorem | Сводная теорема о конечных подгруппах SO(3,Q) порядков 3 (cyc3), 4 (klein4), 12 (tetra12) и 24 (cube24) |

**Key lemmas (deep):**

- **`image_of_unit_subgroup`** - Для любого конечного списка кватернионов l, удовлетворяющего предикату finite_unit_subgroup l, список его матричных образов map Rq l удовлетворяет предикату конечной подгруппы вращений finite_rotation_subgroup. _(quaternions, double-cover, so3, 0-axioms)_
- **`Hurwitz24_covers_tetra12_twice`** - Прямой вычислительной проверкой над Q установлено, что для каждой из 12 матриц списка tetra12 фильтр прообразов в списке 24 единиц Гурвица Hurwitz24 относительно Rq имеет длину ровно 2. _(hurwitz-quaternions, tetrahedral-group, double-cover, 0-axioms)_
- **`cube24_not_covered`** - Опровергнуто утверждение, что всякая матрица B из конечной подгруппы вращений куба cube24 <= SO(3,Q) обладает рациональным единичным кватернионным прообразом q (Hunit q /\ Meq (Rq q) B), так как cube24 содержит четверть оборота rot_z 0 1. _(arithmetic-obstruction, octahedral-group, quaternions, 0-axioms)_
- **`no_order_5_in_rotation_subgroup`** - Для любого списка матриц L, образующего конечную подгруппу finite_rotation_subgroup L в SO(3,Q), ни один элемент A из L не может иметь мультипликативный порядок 5 (~ Morder A 5), что исключает икосаэдральную подгруппу над Q. _(crystallographic-obstruction, so3, order-5, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Арифметическое расщепление накрытия Spin(3) -> SO(3) над полем Q продемонстрировано непосредственно на конечных подгруппах: 24 единицы Гурвица двулистно накрывают лишь 12 вращений тетраэдра, тогда как все 24 вращения куба лежат в SO(3,Q), но не поднимаются в единичные рациональные кватернионы из-за иррациональности sqrt(2).
> _Caveat:_ Не доказывается полнота классификации всех конечных подгрупп SO(3,Q), а геометрическое действие списков матриц tetra12 и cube24 на вершинах многогранников не формализовано — группы заданы чисто матрично.

---

## #2114 - `src/geometry/FormanCurvatureFamilies.v` - score 2 (methods)

**Forman-Ricci Curvature on Parametric Path and Complete Graph Families**

- **Topic.** Defines adjacency lists for arbitrary path graphs P_n and complete graphs K_n, identifying the hardcoded 4-chain, triangle, and K_4 of GraphCurvature as instances. Proves that every interior edge of P_n has Forman curvature 0 while boundary edges (n >= 3) have curvature 1, and that every edge of K_n has Forman curvature n > 0.
- **Role.** Generalizes isolated small-graph computations from geometry.GraphCurvature to universally quantified infinite graph families.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith, Lia, List, Bool, PeanoNat; ToS: geometry.GraphCurvature
- **E/R/R.** _Elements:_ Natural-number vertices 0..n-1 and neighbour-list adjacency functions for P_n and K_n. _Roles:_ Vertex degrees and common-neighbour counts as local edge invariants, Forman curvature as edge curvature. _Rules:_ Path and complete adjacency rules combined with 4 - deg u - deg v + 3*\|common_neighbors\|. _P4:_ Universal statements over all finite sizes n reveal the exact boundary effect (+1 vs 0) on path graphs.
- **Classical counterpart.** Forman-Ricci combinatorial curvature on graph families (path graphs P_n and complete graphs K_n with 2-clique triangle weights 4 - deg u - deg v + 3*common_neighbors).
- **Tags.** geometry, combinatorics, graph-curvature, forman-ricci, path-graph, complete-graph, 0-axioms
- **Notes.** Фактический счёт: 10 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 12 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `path_graph_adj` | Definition | Функция списков смежности простого графа-цепи P_n на вершинах 0 .. n-1 |
| `chain_adj_is_path_4` | Lemma | Совпадение параметрической цепи path_graph_adj 4 с графом chain_adj из GraphCurvature |
| `path_interior_flat` | Theorem | Нулевая кривизна Формана на каждом внутреннем ребре (u, u+1) цепи P_n при 1 <= u и u+2 < n |
| `path_boundary_curved` | Theorem | Единичная (ненулевая) кривизна Формана на крайнем ребре (0, 1) любой цепи P_n длины n >= 3 |
| `complete_graph_adj` | Definition | Функция списков смежности полного графа K_n на вершинах 0 .. n-1 |
| `k4_is_complete_4` | Lemma | Совпадение полного графа complete_graph_adj 4 с графом k4_adj из GraphCurvature |
| `tri_is_complete_3` | Lemma | Совпадение полного графа complete_graph_adj 3 с треугольником tri_adj из GraphCurvature |
| `filter_neq_length` | Lemma | Уменьшение длины списка без повторений NoDup ровно на 1 при удалении принадлежащего ему элемента v |
| `complete_degree` | Lemma | Степень любой вершины v < n в полном графе K_n удовлетворяет S (degree v) = n |
| `complete_common` | Lemma | Число общих соседей любых двух различных вершин u, v < n в полном графе K_n равно n - 2 |
| `complete_graph_curvature` | Theorem | Кривизна Формана любого ребра (u, v) полного графа K_n при u < n, v < n, u <> v равна n |
| `complete_graph_positive` | Corollary | Строгая положительность кривизны Формана на каждом ребре любого полного графа K_n |

**Key lemmas (deep):**

- **`path_interior_flat`** - Для любого размера цепи n и вершины u при посылках 1 <= u и u + 2 < n кривизна Формана forman_curvature (path_graph_adj n) u (S u) строго равна 0%Z за счёт степеней 2 и отсутствия треугольников. _(graph-curvature, forman-ricci, path-graph, 0-axioms)_
- **`path_boundary_curved`** - Для любого графа-цепи P_n с числом вершин 3 <= n крайнее ребро (0, 1) имеет кривизну Формана forman_curvature (path_graph_adj n) 0 1 = 1%Z (степени 1 и 2 без общих соседей), уточняя тезис о «плоской цепи». _(boundary-effect, forman-ricci, path-graph, 0-axioms)_
- **`complete_graph_curvature`** - Для любых вершин u < n и v < n при u <> v в полном графе K_n кривизна Формана с треугольным вкладом (4 - (n-1) - (n-1) + 3*(n-2)) равна Z.of_nat n. _(complete-graph, forman-ricci, combinatorics, 0-axioms)_

**Uniqueness - score 2 (methods).** Переход от точечных вычислений на графах из 3–4 вершин к замкнутым доказательствам для бесконечных семейств P_n и K_n выявил краевой эффект на концевом ребре цепи (кривизна 1 вместо 0) и линейный закон F(e) = n на полном графе.
> _Caveat:_ Используется определение forman_curvature из GraphCurvature с весом +3 за каждый общий треугольник (2-кликовый комплекс графа), поэтому на K_n получается +n, а не одномерная древесная величина 6 - 2n.

---

## #2115 - `src/geometry/LatticePick.v` - score 2 (methods)

**Counted Pick's Formula for Unimodular Triangles and Axis-Aligned Lattice Rectangles**

- **Topic.** Proves over Z that a positively oriented unimodular triangle (ad - bc = 1) contains no strict interior lattice points and no lattice points other than its three vertices, establishing 2A = 2I + B - 2 with I = 0, B = 3. Constructs the duplicate-free grid list of [0, w+1] x [0, h+1], counts interior and boundary nodes via boolean filters, and equates 2I + B - 2 with the two-triangle shoelace area.
- **Role.** Grounds stdlib.PickTheorem's shoelace determinant in actual lattice-point counting on fundamental triangles and rectangles.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith, Lia, List, Bool, Arith; ToS: stdlib.PickTheorem
- **E/R/R.** _Elements:_ Integer lattice points (x, y) in Z^2, unimodular vertex triples, and finite grid lists rect_grid. _Roles:_ I as interior lattice-point count, B as boundary lattice-point count, and 2A as doubled shoelace area. _Rules:_ Half-plane inequalities for triangle membership, boolean interior filtering, and Pick's rule 2A = 2I + B - 2. _P4:_ Area is equated to explicit finite node counts rather than continuous integration or uncounted closed-form inputs.
- **Classical counterpart.** Pick's theorem A = I + B/2 - 1 for lattice polygons in Z^2, proved here in doubled integer form 2A = 2I + B - 2 by explicit lattice-point enumeration for unimodular triangles and axis-aligned rectangles.
- **Tags.** geometry, lattice-geometry, picks-theorem, unimodular-triangle, shoelace-formula, combinatorics, 0-axioms
- **Notes.** Фактический счёт: 18 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 24 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `in_tri` | Definition | Принадлежность точки (x,y) замкнутому положительно ориентированному треугольнику (0,0)-(a,b)-(c,d) через три полуплоскости |
| `in_tri_strict` | Definition | Строгая внутренность треугольника (0,0)-(a,b)-(c,d), заданная тремя строгими линейными неравенствами |
| `unimodular_triangle_only_vertices` | Theorem | Отсутствие в унимодулярном треугольнике (a*d - b*c = 1) целых точек кроме трёх его вершин |
| `unimodular_triangle_vertices_in` | Lemma | Принадлежность всех трёх вершин (0,0), (a,b) и (c,d) замкнутому унимодулярному треугольнику |
| `unimodular_triangle_no_interior` | Corollary | Пустота строгой внутренности in_tri_strict для любого унимодулярного треугольника (I = 0) |
| `pick_unimodular_triangle` | Theorem | Полная формула Пика для унимодулярного треугольника: ровно три различные вершины, пустая внутренность и 2A = 1 |
| `pick_formula_unit_triangle` | Corollary | Частный случай теоремы Пика для единичного прямоугольного треугольника (0,0), (1,0), (0,1) |
| `rect_grid` | Definition | Декартово произведение отрезков натурального ряда как список всех узлов прямоугольника [0,w] x [0,h] |
| `rect_grid_spec` | Lemma | Критерий принадлежности пары (x, y) списку rect_grid w h через неравенства x <= w и y <= h |
| `nodup_app_disjoint` | Lemma | Сохранение отсутствия повторений NoDup при конкатенации двух непересекающихся списков |
| `nodup_map_pair` | Lemma | Сохранение свойства NoDup при спаривании фиксированного первого элемента со списком вторых координат |
| `nodup_list_prod` | Lemma | Отсутствие повторений NoDup в декартовом произведении list_prod двух списков без повторений |
| `rect_grid_nodup` | Lemma | Однократность вхождения каждого целого узла в список rect_grid w h (свойство NoDup) |
| `is_interior` | Definition | Булев тест строгой внутренности узла (0 < x < w и 0 < y < h) в прямоугольнике [0,w] x [0,h] |
| `I_rect` | Definition | Число внутренних узлов прямоугольника [0,w] x [0,h], вычисленное длиной отфильтрованного списка rect_grid |
| `B_rect` | Definition | Число граничных узлов прямоугольника [0,w] x [0,h] как длина дополнительного фильтра на rect_grid |
| `filter_all_true` | Lemma | Тождественность filter f l исходному списку l, если предикат f истинен на всех его элементах |
| `filter_complement_length` | Lemma | Сумма длин фильтра по булеву предикату f и его отрицанию равна длине исходного списка |
| `count_strict_between` | Lemma | Подсчёт числа натуральных x с условием 0 < x < w+1 в списке 0..w+1: результат равен w |
| `prod_count_row` | Lemma | Длина фильтра разделяющегося предиката f(fst) && g(snd) на одной строке пар (a, y) |
| `prod_count` | Lemma | Мультипликативность длины фильтра разделяющегося предиката f(fst) && g(snd) на декартовом произведении списков |
| `pick_rectangle_counted` | Theorem | Явный счёт узлов прямоугольника [0,w+1]x[0,h+1]: I = w*h, B = 2*(w+h+2) и тождество 2I + B = 2*(w+1)*(h+1) + 2 |
| `rectangle_shoelace` | Lemma | Сумма удвоенных площадей двух треугольников разбиения прямоугольника [0,W]x[0,H] по шнуровке равна 2*W*H |
| `pick_formula_rectangle` | Theorem | Удвоенная формула Пика для прямоугольника [0,w+1]x[0,h+1], связывающая площадь по шнуровке с сосчитанными I_rect и B_rect |

**Key lemmas (deep):**

- **`unimodular_triangle_only_vertices`** - Для любых целых a, b, c, d, x, y при определителе a*d - b*c = 1 и принадлежности in_tri a b c d x y барицентрические целочисленные координаты s = x*d - y*c и t = a*y - b*x удовлетворяют s >= 0, t >= 0, s + t <= 1, откуда (x,y) совпадает с (0,0), (a,b) или (c,d). _(picks-theorem, unimodular-triangle, integer-geometry, 0-axioms)_
- **`pick_unimodular_triangle`** - При условии a*d - b*c = 1 доказана конъюнкция четырёх фактов: целые точки треугольника исчерпываются тремя вершинами, вершины попарно различны, строгая внутренность пуста и удвоенная площадь PK.tarea равна 2*0 + 3 - 2. _(picks-theorem, shoelace-formula, 0-axioms)_
- **`pick_formula_rectangle`** - Для любых натуральных w, h сумма удвоенных площадей по шнуровке двух треугольников, составляющих прямоугольник [0, w+1] x [0, h+1], равна 2 * I_rect (S w) (S h) + B_rect (S w) (S h) - 2, где I_rect и B_rect получены фильтрацией списка узлов без повторений. _(picks-theorem, lattice-counting, rectangle, 0-axioms)_

**Uniqueness - score 2 (methods).** Формула Пика 2A = 2I + B - 2 выведена из реального перечисления и счёта узлов решётки (через целочисленную крамерову замену для любого унимодулярного треугольника и фильтрацию декартова произведения без повторений для прямоугольника), устраняя подстановку готовых ответов из PickTheorem.
> _Caveat:_ Доказаны два базовых класса фигур — унимодулярный треугольник (a*d - b*c = 1) и осепараллельный прямоугольник [0, w+1] x [0, h+1]; общая теорема Пика для произвольного решётчатого многоугольника (требующая триангуляции и аддитивности функционала Пика) не заявляется.

---

## #2116 - `src/geometry/LatticeRegularPolygons.v` - score 2 (methods)

**Non-Existence of Lattice Equilateral Triangles, Pentagons, and Hexagons as Point Sets**

- **Topic.** Proves that Z^2 contains no three vertices at equal positive squared distances, no five vertices forming a regular (convex or star) pentagon—deriving (D + S)(D^2 - 3DS + S^2) = 0 from four consecutive vertices via the vanishing 3-vector planar Gram determinant—and no six vertices forming a regular hexagon. Contrasts this with the unit square in Z^2 and equilateral triangles on every vector of the Eisenstein lattice.
- **Role.** Upgrades scalar Diophantine obstructions from LatticeEquilateral and LatticePolygons to theorems about actual polygon vertex tuples in Z^2 and Z[omega].
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith, Lia; ToS: stdlib.LatticeEquilateral, stdlib.LatticePolygons, stdlib.EisensteinTriples
- **E/R/R.** _Elements:_ Integer lattice points (x, y) in Z^2, Eisenstein coordinates in Z^2, and integer squared distances. _Roles:_ S as squared side length, D as squared short-diagonal length, and alternate hexagon vertices as inscribed equilateral triangle. _Rules:_ Vanishing 3-vector planar Gram determinant forcing (D+S)(D^2 - 3DS + S^2) = 0 and Diophantine non-solvability. _P4:_ Irrationality obstructions (sqrt 3, sqrt 5) are proved directly as impossibility theorems on finite tuples of integer coordinates.
- **Classical counterpart.** Scherrer's theorem / crystallographic restriction on regular polygons in Z^2 (only the square exists; equilateral triangles exist on the Eisenstein lattice Z[omega]), proved here on explicit vertex tuples for n = 3, 4, 5, 6.
- **Tags.** geometry, lattice-geometry, regular-polygons, gram-determinant, eisenstein-lattice, diophantine-obstruction, 0-axioms
- **Notes.** Фактический счёт: 8 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 10 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `no_lattice_equilateral_vertices` | Theorem | Несуществование трёх узлов квадратной решётки Z^2 с попарно равными положительными квадратами расстояний |
| `gram3_planar` | Lemma | Тождественное обращение в нуль определителя Грама любых трёх плоских целочисленных векторов |
| `pentagon_relation` | Lemma | Вывод уравнения (D + S)*(D^2 - 3*D*S + S^2) = 0 из расстояний между четырьмя последовательными вершинами пятиугольника |
| `no_lattice_pentagon_points` | Theorem | Несуществование четырёх узлов Z^2 с тремя равными звеньями S > 0 и тремя диагоналями длины D |
| `regular_pentagon` | Definition | Предикат правильного (выпуклого или звёздчатого) пятиугольника на пяти точках Z^2 через равенство квадратов сторон S > 0 и диагоналей D |
| `no_regular_lattice_pentagon` | Theorem | Невозможность построения правильного пятиугольника с вершинами в узлах целочисленной решётки Z^2 |
| `regular_hexagon` | Definition | Предикат правильного шестиугольника на шести точках Z^2 с равными квадратами сторон S > 0 и коротких диагоналей D > 0 |
| `no_regular_lattice_hexagon` | Theorem | Невозможность построения правильного шестиугольника с вершинами в узлах Z^2 через треугольник чётных вершин |
| `unit_square_is_square` | Lemma | Существование правильного четырёхугольника на Z^2 на примере единичного квадрата со сторонами 1 и диагоналями 2 |
| `eisenstein_lattice_equilateral` | Theorem | Построение равностороннего треугольника в норме Эйзенштейна enorm на любом векторе (a, b) решётки Эйзенштейна |

**Key lemmas (deep):**

- **`pentagon_relation`** - Для векторов (a,b), (c,d), (e,f) из начала координат при посылках \|P0P1\|^2 = \|P1P2\|^2 = \|P2P3\|^2 = S и \|P0P2\|^2 = \|P1P3\|^2 = \|P0P3\|^2 = D из равенства нулю определителя Грама gram3_planar выводится (D + S)*(D^2 - 3*D*S + S^2) = 0. _(gram-determinant, regular-pentagon, lattice-geometry, 0-axioms)_
- **`no_regular_lattice_pentagon`** - Для любых пяти пар целых координат (x0,y0)..(x4,y4) опровергается предикат regular_pentagon (существование S > 0 и D с равными квадратами пяти сторон S и пяти диагоналей D), охватывая как выпуклый, так и звёздчатый пятиугольник. _(impossibility, regular-pentagon, sqrt5-obstruction, 0-axioms)_
- **`no_regular_lattice_hexagon`** - Для любых шести узлов Z^2 опровергается предикат regular_hexagon, так как вершины через одну (x0,y0), (x2,y2), (x4,y4) имели бы попарно равные квадраты расстояний D > 0 вопреки no_lattice_equilateral_vertices. _(impossibility, regular-hexagon, sqrt3-obstruction, 0-axioms)_

**Uniqueness - score 2 (methods).** Запрет правильного пятиугольника на решётке Z^2 замкнут от координат пяти точек до диофантова противоречия путём явного алгебраического вывода соотношения (D + S)(D^2 - 3DS + S^2) = 0 из плоского определителя Грама трёх векторов.
> _Caveat:_ Рассмотрены только порядки симметрии n = 3, 4, 5, 6: отсутствие правильных n-угольников на Z^2 при n = 7 и всех n >= 8 (полная теорема Шеррера) в файле не формализовано и честно вынесено в NOT claimed.

---

## #2117 - `src/geometry/LieAlgebraCayleyBridge.v` - score 3 (new-framing)

**Rational Bridge from so(3) and su(2) to SO(3,Q) via the Cayley Transform**

- **Topic.** Establishes the Q-vector space and Levi-Civita structure of (Q^3, x), its Lie isomorphism hat onto 3x3 skew matrices, the Lie isomorphism T onto pure-quaternion su(2) with first-order covering and double-cover kernel {+-1}, and the normalized rational Cayley map cay(v) = (I + hat v)(I - hat v)^(-1) into SO(3,Q). Proves the exact rational composition law cay(a)*cay(b) = cay((a + b + [a,b])/(1 - a.b)) for a.b <> 1, shows cay bijects Q^3 onto {R in SO(3,Q) | tr R <> -1}, and proves every matrix in SO(3,Q) is a product of two Cayley matrices.
- **Role.** Unifies LieAlgebraSO3, CayleySO3, QuaternionRotation, RationalSO3, and NormTowerUnits into a complete exponential-free Lie-algebra-to-group theory over Q.
- **Counts.** Qed 93 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Lia, ZArith, NsatzTactic; ToS: geometry.LieAlgebraSO3, geometry.CayleySO3, geometry.QuaternionRotation, geometry.RationalSO3; ToS: stdlib.PythagoreanTriples, stdlib.RationalRotationGroup, algebra.NormTowerUnits
- **E/R/R.** _Elements:_ Vectors in Q^3, 3x3 skew and orthogonal matrices over Q, pure quaternions, and rational Cayley parameters. _Roles:_ Cross product/commutator as infinitesimal composition, hat(v) and T(v) as Lie generators, cay(v) as algebra-to-group chart. _Rules:_ Jacobi identity, cay(v) = (I + K)(I - K)^(-1), composition vector (a + b + [a,b])/(1 - a.b), and trace != -1 image boundary. _P4:_ Replaces transcendental matrix exponentials and BCH series with exact rational maps, polynomial expansions, and two-factor generation over Q.
- **Classical counterpart.** The Lie algebra isomorphism so(3) ~= su(2), the exponential map exp : so(3) -> SO(3), and the Baker-Campbell-Hausdorff group law, replaced over Q by the rational Cayley transform (I + K)(I - K)^(-1) and its exact bracket composition formula.
- **Tags.** geometry, lie-algebra, so3, su2, cayley-transform, quaternions, rational-geometry, nsatz, 0-axioms
- **Notes.** Фактический счёт: 93 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 122 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (122):**

| name | kind | role |
|---|---|---|
| `vdot` | Definition | Евклидово скалярное произведение двух трёхмерных рациональных векторов V3 |
| `den` | Definition | Знаменатель отображения Кэли 1 + \|v\|^2, всегда строго больший нуля над Q |
| `Madd` | Definition | Поэлементное сложение двух матриц 3x3 над Q |
| `Msub` | Definition | Поэлементное вычитание двух матриц 3x3 над Q |
| `Mcomm` | Definition | Матричный коммутатор A*B - B*A на пространстве матриц 3x3 над Q |
| `CMtr` | Definition | След матрицы 3x3 над Q (сумма диагональных элементов a11 + a22 + a33) |
| `Mapply` | Definition | Умножение матрицы 3x3 на вектор-столбец из V3 |
| `hat` | Definition | Отображение «крышка» из Q^3 в кососимметрические матрицы 3x3, задающее векторное умножение слева |
| `skew` | Definition | Предикат кососимметричности матрицы 3x3: транспонированная матрица равна взятой со знаком минус |
| `outer` | Definition | Внешнее (тензорное) произведение вектора v на себя: симметрическая матрица v * v^T |
| `IpK` | Definition | Матрица I + hat v в числителе преобразования Кэли |
| `ImK` | Definition | Матрица I - hat v, обращаемая в преобразовании Кэли |
| `ImK_inv` | Definition | Явная рациональная обратная матрица к I - hat v вида (I + hat v + v*v^T) / (1 + \|v\|^2) |
| `cayN` | Definition | Полиномиальная матрица-числитель преобразования Кэли от вектора v (обёртка над cay_num) |
| `cay` | Definition | Нормированное рациональное отображение Кэли cayN(v) / (1 + \|v\|^2) из Q^3 в матрицы 3x3 |
| `Nh` | Definition | Однородный квадратичный числитель матрицы вращения для произвольной пары (скаляр w, вектор v) |
| `half_turn_x` | Definition | Матрица полуоборота diag(1, -1, -1) вокруг оси x со следом -1 |
| `toRS3` | Definition | Перевод записи матрицы M3 из CayleySO3 в изоморфный тип RS3.M3 модуля RationalSO3 |
| `Hsub` | Definition | Покоординатная разность двух рациональных кватернионов |
| `Hscale` | Definition | Умножение рационального кватерниона на скаляр из Q |
| `Hcomm` | Definition | Коммутатор двух кватернионов p*q - q*p |
| `pure` | Definition | Предикат чисто мнимого кватерниона с нулевой вещественной частью hw p == 0 |
| `pv` | Definition | Вложение трёхмерного вектора v в пространство чистых кватернионов (0, v) |
| `T` | Definition | Линейное вложение образующих su(2): перевод вектора v в чистый кватернион (0, v/2) |
| `basis` | Definition | Нумерация стандартного базиса e1, e2, e3 пространства Q^3 индексами 0, 1, 2 |
| `eps` | Definition | Трёхмерный антисимметричный тензор Леви-Чивиты со значениями 1, -1 и 0 над Q |
| `lcb_sq_nonneg` | Lemma | Неотрицательность квадрата любого рационального числа |
| `lcb_sq_zero` | Lemma | Равенство нулю рационального числа, квадрат которого равен нулю |
| `sum_sq_zero` | Lemma | Обращение в нуль обоих слагаемых при равенстве нулю суммы двух квадратов в Q |
| `den_pos` | Lemma | Строгая положительность знаменателя Кэли 1 + \|v\|^2 для любого вектора v |
| `den_nz` | Lemma | Ненулевое значение знаменателя Кэли den v для любого вектора v |
| `den_inv` | Lemma | Тождество сокращения обратного знаменателя (/ den v) * den v == 1 |
| `cancel_inv` | Lemma | Сокращение обратимого множителя i (при i*d == 1) в рациональном равенстве i*a == i*b |
| `CMeq_refl` | Lemma | Рефлексивность поэлементного равенства матриц Meq |
| `CMeq_sym` | Lemma | Симметричность поэлементного равенства матриц Meq |
| `CMeq_trans` | Lemma | Транзитивность поэлементного равенства матриц Meq |
| `Mscale_compat` | Lemma | Согласованность масштабирования матрицы Mscale с равенствами скаляров Qeq и матриц Meq |
| `CMtr_compat` | Lemma | Инвариантность следа матрицы CMtr относительно поэлементного равенства Meq |
| `Mscale_scale` | Lemma | Ассоциативность последовательного умножения матрицы на два скаляра |
| `Mmul_scale` | Lemma | Вынесение скалярных множителей из произведения двух матриц Mmul |
| `Vadd_compat` | Lemma | Согласованность сложения векторов Vadd с покоординатным равенством Veq |
| `Vscale_compat` | Lemma | Согласованность умножения вектора на скаляр Vscale с равенствами Qeq и Veq |
| `Vneg_compat` | Lemma | Согласованность обращения знака вектора Vneg с равенством Veq |
| `bracket_compat` | Theorem | Морфизмность векторного произведения (скобки Ли bracket) относительно равенства Veq |
| `V3_vector_space` | Theorem | Восемь аксиом векторного пространства над Q для типа трёхмерных векторов V3 |
| `structure_constants_full` | Theorem | Выражение всех девяти попарных скобок базисных векторов через символ Леви-Чивиты eps |
| `bracket_from_structure_constants` | Theorem | Разложение скобки произвольных векторов по трём циклическим базисным скобкам |
| `hat_skew` | Lemma | Кососимметричность матрицы hat v для любого трёхмерного вектора v |
| `skew_is_hat` | Lemma | Представимость всякой кососимметрической матрицы 3x3 в виде hat от вектора её внедиагональных компонент |
| `hat_inj` | Lemma | Инъективность отображения hat относительно равенств матриц Meq и векторов Veq |
| `hat_linear` | Lemma | Линейность отображения hat по сложению векторов и умножению на рациональный скаляр |
| `hat_apply` | Lemma | Совпадение действия матрицы hat a на вектор b со скобкой Ли bracket a b |
| `hat_bracket` | Theorem | Гомоморфизм алгебр Ли: hat [a, b] совпадает с матричным коммутатором [hat a, hat b] |
| `first_order_orthogonal` | Lemma | Точное полиномиальное тождество (I + tK)^T*(I + tK) = I + t*(K^T + K) + t^2*K^T*K без предельного перехода |
| `Hcomm_lie` | Theorem | Аксиомы алгебры Ли (антисимметрия, билинейность и тождество Якоби) для коммутатора кватернионов Hcomm |
| `Hcomm_pure` | Lemma | Чистая мнимость коммутатора любых двух рациональных кватернионов |
| `first_order_unit` | Lemma | Точное разложение квадрата нормы \|1 + t*p\|^2 = 1 + 2*t*Re(p) + t^2*\|p\|^2 в первом порядке по t |
| `T_pure` | Lemma | Принадлежность образа T v подпространству чисто мнимых кватернионов |
| `T_linear` | Lemma | Линейность отображения T : V3 -> H по сложению и умножению на скаляр |
| `T_inj` | Lemma | Инъективность отображения T относительно равенств кватернионов Heq и векторов Veq |
| `T_surj` | Lemma | Сюръективность отображения T на все чистые кватернионы с явным прообразом 2*(hx, hy, hz) |
| `T_bracket` | Theorem | Перевод векторного произведения bracket в коммутатор кватернионов Hcomm отображением T |
| `so3_iso_su2` | Theorem | Полный изоморфизм алгебр Ли над Q между (Q^3, bracket) и чистыми кватернионами su(2) с коммутатором |
| `su2_structure_constants` | Corollary | Таблица коммутаторов стандартных полуцелых образующих T(e1), T(e2), T(e3) алгебры su(2) |
| `cover_first_order` | Theorem | Точное разложение сопряжения кватернионом 1 + t*T(v) на чистом кватернионе w с линейным членом t*[v, w] |
| `conjugate_action_mul` | Lemma | Гомоморфность присоединённого сопряжения conjugate_action относительно умножения кватернионов |
| `cover_kernel` | Theorem | Описание ядра двулистного накрытия: единичный кватернион, фиксирующий i и j при сопряжении, равен 1 или -1 |
| `cayley2_in_SO2Q` | Theorem | Принадлежность рациональной параметризации окружности rot(px t, py t) группе SO(2,Q) при любом t |
| `cayley2_matrix_form` | Theorem | Матричное тождество двумерного преобразования Кэли rot(px t, py t)*(I - K) = I + K |
| `cayley2_misses_half_turn` | Theorem | Недостижимость матрицы полуоборота -I двумерной рациональной картой Кэли ни при каком t из Q |
| `cay_num_is_numerator` | Theorem | Двустороннее матричное тождество cayN(v)*(I - K) = (1 + \|v\|^2)*(I + K), фиксирующее знак формулы Кэли |
| `cayley_minus_plus_is_transpose` | Theorem | Соответствие альтернативной формулы (I - K)*(I + K)^(-1) транспонированной матрице cayN(v)^T |
| `cayN_neg` | Lemma | Переход числителя Кэли cayN при обращении знака вектора в транспонированную матрицу |
| `cayley_minus_plus_is_not_cay_num` | Lemma | Опровержение равенства cayN(e3)*(I + K) = d*(I - K), подтверждающее несовпадение двух знаковых конвенций |
| `ImK_det` | Lemma | Равенство определителя матрицы I - hat v положительному знаменателю Кэли 1 + \|v\|^2 |
| `IpK_det` | Lemma | Равенство определителя матрицы I + hat v знаменателю Кэли 1 + \|v\|^2 |
| `ImK_inv_r` | Lemma | Правая обратимость матрицы I - hat v явной рациональной матрицей ImK_inv v |
| `ImK_inv_l` | Lemma | Левая обратимость матрицы I - hat v явной рациональной матрицей ImK_inv v |
| `cay_is_cayley_transform` | Theorem | Буквальное равенство нормированной матрицы cay v произведению (I + hat v)*(I - hat v)^(-1) |
| `cay_in_SO3` | Theorem | Принадлежность матрицы Кэли cay v группе SO(3,Q) (ортогональность и единичный определитель) для любого v |
| `cay_zero` | Lemma | Перевод нулевого вектора Vzero отображением Кэли в единичную матрицу Mid |
| `cay_e1` | Lemma | Совпадение образа Кэли базисного вектора e1 с поворотом на 90 градусов вокруг оси x (rot90x) |
| `cay_111_is_cyc` | Lemma | Совпадение образа Кэли вектора (1,1,1) с циклической перестановкой осей RS3.cyc порядка 3 |
| `cay_z_is_rot_z` | Theorem | Совпадение образа Кэли вектора (0,0,t) с плоским вращением вокруг оси z в точке (px t, py t) |
| `cayN_expansion` | Theorem | Точное квадратичное разложение числителя cayN(t*v) = I + 2*t*hat(v) + t^2*(2*v*v^T - \|v\|^2*I) |
| `cay_first_order_is_bracket` | Corollary | Инфинитезимальный член действия cayN(t*v) на вектор w равен удвоенной скобке Ли 2*t*[v, w] |
| `cay_num_is_quaternion_action` | Theorem | Совпадение действия числителя Кэли cayN(v) с кватернионным сопряжением ненормированным кватернионом (1, v) |
| `Nh_one` | Lemma | Совпадение однородной квадратичной матрицы Nh 1 v с числителем Кэли cayN v |
| `Nh_homog` | Lemma | Квадратичная однородность матрицы Nh(k*w, k*v) = k^2 * Nh(w, v) |
| `cayley_composition_numerators` | Theorem | Формула произведения числителей Кэли cayN(a)*cayN(b) = Nh(1 - a.b, a + b + [a, b]) со скобкой Ли |
| `den_mult` | Lemma | Факторизация произведения знаменателей den(a)*den(b) в сумму квадратов (1 - a.b)^2 + \|a + b + [a,b]\|^2 |
| `cayN_scaled` | Lemma | Связь масштабированного числителя cayN(k*s) с k^2*Nh(w, s) для взаимно обратных скаляров k*w == 1 |
| `den_scaled` | Lemma | Выражение знаменателя den(k*s) через k^2*(w^2 + \|s\|^2) при условии k*w == 1 |
| `inv_chain` | Lemma | Алгебраическая лемма о пересчёте произведения обратных знаменателей при квадратичном масштабировании |
| `cayley_composition_law` | Theorem | Рациональный закон композиции Кэли: cay(a)*cay(b) = cay((a + b + [a,b])/(1 - a.b)) при a.b <> 1 |
| `cay_trace` | Lemma | Формула следа матрицы Кэли tr(cay v) = 4 / (1 + \|v\|^2) - 1 |
| `cay_trace_gt_minus1` | Theorem | Строгое неравенство tr(cay v) > -1 для любого рационального вектора v |
| `cay_misses_trace_minus1` | Theorem | Недостижимость любой матрицы со следом -1 (полуоборотов) в образе отображения Кэли |
| `half_turn_x_SO3` | Lemma | Принадлежность полуоборота half_turn_x группе SO(3,Q) и равенство его следа числу -1 |
| `cayley_image_not_closed` | Theorem | Незамкнутость образа Кэли по умножению: квадрат cay(e1) равен half_turn_x, не лежащему в образе cay |
| `cay_injective` | Theorem | Инъективность нормированного отображения Кэли cay : Q^3 -> M3 |
| `cayley_vec` | Definition | Вектор кососимметрической части матрицы R - R^T с компонентами (r32 - r23, r13 - r31, r21 - r12) |
| `rot90y` | Definition | Матрица поворота на 90 градусов вокруг оси y над Q |
| `rot90z` | Definition | Матрица поворота на 90 градусов вокруг оси z над Q |
| `CMmul_id_l` | Lemma | Левая единичность матрицы Mid относительно умножения Mmul |
| `CMmul_id_r` | Lemma | Правая единичность матрицы Mid относительно умножения Mmul |
| `CMmul_assoc` | Lemma | Ассоциативность умножения матриц 3x3 Mmul над Q |
| `CMmul_compat` | Lemma | Согласованность матричного умножения Mmul с поэлементным равенством Meq |
| `inverse_cayley_poly` | Lemma | Полиномиальное матричное тождество R*((1 + tr R)*I - hat(cayley_vec R)) = (1 + tr R)*I + hat(cayley_vec R) на SO(3,Q), доказанное через nsatz |
| `scal` | Lemma | Скалярная вспомогательная лемма сокращения при обращении множителя 1 + tr R |
| `solve_ImK` | Lemma | Переход от однородного полиномиального тождества к матричному уравнению R*(I - hat(i*V)) = I + hat(i*V) при i*t == 1 |
| `cayley_surjective` | Theorem | Сюръективность отображения Кэли на все матрицы R из SO(3,Q) с условием 1 + tr R <> 0 по явной формуле прообраза |
| `cayley_bijection_onto_SO3_without_half_turns` | Theorem | Биективность отображения Кэли между Q^3 и множеством всех матриц из SO(3,Q) со следом, отличным от -1 |
| `cay_e2` | Lemma | Совпадение образа Кэли базисного вектора e2 с четвертью оборота rot90y вокруг оси y |
| `cay_e3` | Lemma | Совпадение образа Кэли базисного вектора e3 с четвертью оборота rot90z вокруг оси z |
| `sum3_sq_zero` | Lemma | Равенство нулю трёх рациональных чисел при равенстве нулю суммы их квадратов |
| `half_turn_symmetric` | Lemma | Симметричность всякой матрицы R из SO(3,Q) со следом -1 (доказано суммой квадратов через nsatz) |
| `peel_x` | Lemma | Сохранение ортогональности и определителя и сдвиг следа при отщеплении четверти оборота rot90x |
| `peel_y` | Lemma | Сохранение ортогональности и определителя и сдвиг следа при отщеплении четверти оборота rot90y |
| `peel_z` | Lemma | Сохранение ортогональности и определителя и сдвиг следа при отщеплении четверти оборота rot90z |
| `peel` | Lemma | Разложение матрицы R в произведение двух образов Кэли, если после отщепления C = cay(c) след отличен от -1 |
| `SO3Q_generated_by_cayley` | Theorem | Порождение всей группы SO(3,Q) образом Кэли за два шага: всякая R из SO(3,Q) есть cay(a)*cay(b) |

**Key lemmas (deep):**

- **`so3_iso_su2`** - Отображение T(v) = (0, v/2) задаёт линейную биекцию с точностью до Veq и Heq между (Q^3, bracket) и подпространством чистых кватернионов pure p (hw p == 0), переводящую векторное произведение в коммутатор кватернионов Hcomm. _(lie-algebra, so3, su2, quaternions, 0-axioms)_
- **`cayley_composition_law`** - Для любых векторов a, b из Q^3 при посылке ~ (vdot a b == 1) произведение нормированных матриц Кэли Mmul (cay a) (cay b) покоординатно равно матрице Кэли от рационального вектора (a + b + [a, b]) / (1 - a.b), заменяя ряд Бейкера — Кэмпбелла — Хаусдорфа точной формулой. _(cayley-transform, bch-counterpart, composition-law, 0-axioms)_
- **`cayley_bijection_onto_SO3_without_half_turns`** - Нормированное отображение cay переводит каждый вектор v из Q^3 в матрицу из SO(3,Q) со следом CMtr(cay v) <> -1, инъективно с точностью до Veq и сюръективно на все R с посылками orthogonal R, Mdet R == 1 и ~ (1 + CMtr R == 0) через явный прообраз cayley_vec(R)/(1 + tr R). _(cayley-transform, so3, bijection, nsatz, 0-axioms)_
- **`SO3Q_generated_by_cayley`** - Для любой матрицы R над Q при посылках orthogonal R и Mdet R == 1 существуют векторы a, b : V3, для которых Mmul (cay a) (cay b) равно R (для полуоборотов со следом -1 используется симметричность матрицы и отщепление четверти оборота вокруг одной из осей). _(so3, cayley-generation, half-turns, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Полный алгебраический мост от алгебр Ли so(3) и su(2) к группе вращений SO(3,Q) построен чисто над полем Q без экспоненты и анализа: доказаны изоморфизм so(3) ~= su(2), рациональный закон композиции Кэли со скобкой Ли, точная биекция на дополнение к полуоборотам (tr R <> -1, с применением базисов Грёбнера nsatz) и факторизация любого рационального вращения в произведение не более двух матриц Кэли.
> _Caveat:_ Аналитическая экспонента, логарифм и комплексные матрицы Паули не используются: алгебра su(2) реализована над Q как чисто мнимые кватернионы с коммутатором, а карта Кэли покрывает полуобороты (tr R = -1) только произведениями двух элементов.

---

## #2118 - `src/geometry/RationalLoci.v` - score 2 (methods)

**Completeness of Rational Stereographic and Chord Parametrizations and Barning Tree Growth**

- **Topic.** Defines the inductive Barning tree from (3,4,5) and proves every node is a non-isosceles positive Pythagorean triple whose hypotenuse strictly increases under all three matrices A, B, C. Proves bidirectional completeness and injectivity of rational stereographic projection on S^2(Q) \ {(0,0,1)} (plus absence of diagonal rational points x=y=z) and of Diophantus's chord parametrization on S^1(Q) \ {(-1,0)} and g^2 - s^2 = 1, concluding with a nat-enumeration of S^1(Q) \ {(-1,0)}.
- **Role.** Completes forward-only parametrizations from PythagoreanTree, PythagoreanTriples, and ConicDuality into exact bijective characterizations of rational loci.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith, QArith, Lia, Lqa; ToS: analysis.Sqrt3Irrational, stdlib.PythagoreanTree, stdlib.PythagoreanTriples, stdlib.ConicDuality, Countability_Q
- **E/R/R.** _Elements:_ Positive integer Pythagorean triples, rational points of S^1, S^2, and hyperbola, and rational parameters t or (p, q). _Roles:_ Barning matrices as tree generators, hypotenuse as strictly growing measure, and chord slope / planar pair as rational locus address. _Rules:_ Quadratic locus equations x^2+y^2=1, x^2+y^2+z^2=1, g^2-s^2=1 and invertible rational chord/projection maps. _P4:_ Geometric loci are characterized as rules generating rational coordinates from enumerable rational addresses rather than uncountable point sets.
- **Classical counterpart.** Barning-Berggren tree of Pythagorean triples, stereographic parametrization of S^2(Q), and Diophantus's chord method for rational points on the unit circle S^1(Q) and unit hyperbola.
- **Tags.** geometry, number-theory, rational-points, stereographic-projection, pythagorean-triples, barning-tree, conics, 0-axioms
- **Notes.** Фактический счёт: 21 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 26 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (26):**

| name | kind | role |
|---|---|---|
| `pyth_hyp_gt_legs` | Lemma | Строгое превышение гипотенузой c обоих положительных катетов a и b в пифагоровой тройке |
| `barA_hyp_grows` | Theorem | Строгий рост гипотенузы c < 2a - 2b + 3c под действием первой матрицы Барнинга A на пифагоровой тройке |
| `barC_hyp_grows` | Theorem | Строгий рост гипотенузы c < -2a + 2b + 3c под действием третьей матрицы Барнинга C на пифагоровой тройке |
| `barA_hyp_grows_needs_pyth` | Lemma | Контрпример положительной непифагоровой тройки (1, 3, 1), для которой матрица A уменьшает третью компоненту |
| `bnode` | Inductive | Множество узлов дерева Барнинга, индуктивно порождённое из корня (3,4,5) тремя матрицами barA, barB, barC |
| `bnode_positive_pyth` | Theorem | Положительность катетов, оценка c >= 5 и пифагорово тождество a^2 + b^2 = c^2 во всех узлах дерева bnode |
| `bnode_child_hyp_grows` | Theorem | Строгое возрастание гипотенузы при переходе от любого узла дерева bnode ко всем трём его потомкам |
| `bnode_not_isosceles` | Corollary | Неравенство катетов a <> b в каждом узле дерева пифагоровых троек Барнинга |
| `ster_den` | Definition | Знаменатель стереографической проекции p^2 + q^2 + 1 над Q |
| `ster_x` | Definition | Первая координата 2p / (p^2 + q^2 + 1) стереографической проекции на двумерную сферу |
| `ster_y` | Definition | Вторая координата 2q / (p^2 + q^2 + 1) стереографической проекции на двумерную сферу |
| `ster_z` | Definition | Третья координата (p^2 + q^2 - 1) / (p^2 + q^2 + 1) стереографической проекции на двумерную сферу |
| `sq_nonneg_Q` | Lemma | Неотрицательность квадрата любого рационального числа |
| `ster_den_nz` | Lemma | Ненулевое значение знаменателя стереографической проекции p^2 + q^2 + 1 для любых рациональных p, q |
| `stereographic_Q_on_sphere` | Theorem | Принадлежность образа стереографической проекции единичной сфере x^2 + y^2 + z^2 == 1 при любых p, q из Q |
| `stereographic_Q_complete` | Theorem | Полнота стереографической проекции: всякая рациональная точка сферы с z <> 1 получается из пары (x/(1-z), y/(1-z)) |
| `stereographic_Q_injective` | Theorem | Инъективность стереографической проекции: восстановление параметров p, q по образу точки сферы |
| `sphere_rational_points_exactly` | Theorem | Описание всех рациональных точек единичной сферы как объединения северного полюса (0,0,1) и образа проекции |
| `no_rational_diagonal_sphere` | Theorem | Отсутствие на единичной сфере рациональных точек с равными координатами x = y = z (следствие иррациональности sqrt 3) |
| `chord_second_intersection` | Theorem | Метод хорд Диофанта: прямая y = t*(x + 1) пересекает единичную окружность только в (-1, 0) и в (px t, py t) |
| `param_point_on_chord` | Lemma | Принадлежность параметризованной точки окружности (px t, py t) секущей хорде y = t*(x + 1) |
| `circle_param_complete` | Theorem | Полнота рациональной параметризации окружности: всякая точка с x <> -1 получается при наклоне t = y / (1 + x) |
| `circle_rational_points_exactly` | Theorem | Точное совпадение множества рациональных точек окружности с объединением базовой точки (-1, 0) и образа (px t, py t) |
| `hyperbola_param_complete` | Theorem | Полнота рациональной параметризации гиперболы g^2 - s^2 = 1 вне точки (-1, 0) при параметре t = s / (1 + g) с t^2 <> 1 |
| `hyperbola_rational_points_exactly` | Theorem | Описание всех рациональных точек гиперболы g^2 - s^2 = 1 как объединения (-1, 0) и образа параметризации при t^2 <> 1 |
| `circle_points_enumerated` | Theorem | Нумерация всех рациональных точек окружности (кроме (-1, 0)) натуральными числами через перечисление enum_Q |

**Key lemmas (deep):**

- **`bnode_child_hyp_grows`** - Для любого узла (a, b, c), выводимого индуктивным предикатом bnode из (3, 4, 5), гипотенуза строго возрастает одновременно на всех трёх ветвях дерева Барнинга: c < snd(barA), c < snd(barB) и c < snd(barC). _(pythagorean-triples, barning-tree, number-theory, 0-axioms)_
- **`sphere_rational_points_exactly`** - Для любых рациональных x, y, z равенство x^2 + y^2 + z^2 == 1 равносильно дизъюнкции особого случая северного полюса (x == 0 /\ y == 0 /\ z == 1) и существования параметров p, q : Q, дающих точку через (ster_x, ster_y, ster_z). _(stereographic-projection, rational-points, sphere, 0-axioms)_
- **`circle_rational_points_exactly`** - Для любых рациональных x, y уравнение окружности x^2 + y^2 == 1 равносильно тому, что либо (x, y) совпадает с базовой точкой (-1, 0), либо существует наклон хорды t : Q с x == px t и y == py t. _(diophantus-chord, unit-circle, rational-points, 0-axioms)_
- **`hyperbola_rational_points_exactly`** - Для любых рациональных g, s уравнение единичной гиперболы g^2 - s^2 == 1 равносильно тому, что либо (g, s) == (-1, 0), либо существует параметр t : Q с условием ~ (t*t == 1), для которого g == hx t и s == hy t. _(unit-hyperbola, conics, rational-points, 0-axioms)_

**Uniqueness - score 2 (methods).** Прямые рациональные параметризации сферы, окружности и гиперболы из стандартной библиотеки корпуса обращены в полные двусторонние характеризации рациональных локусов (включая теорему Диофанта о втором пересечении хорды и нумерацию точек окружности через Countability_Q), а для дерева Барнинга доказан строгий рост гипотенузы вдоль всех трёх ветвей.
> _Caveat:_ Для дерева Барнинга доказаны корректность узлов и строгий рост гипотенузы, но не полнота (вхождение каждой примитивной пифагоровой тройки) и не взаимная простота катетов; нумерация circle_points_enumerated наследует возможные повторы из enum_Q.

---

## #2119 - `src/geometry/ReggeDeficit.v` - score 2 (methods)

**Exact Valence Characterizations and Lattice Gauss-Bonnet for 2D Regge Deficit**

- **Topic.** Factors ProcessRegge.deficit_angle into pi_approx * (2 - k/3), proves bilateral equivalences for zero (k = 6) and positive (k < 6) vertex deficit, and derives a closed form for total_deficit_sum over K vertices. Proves the lattice Gauss-Bonnet identity under counting premises 2E = 3F and valence_sum = 3F, exhibits a non-flat {5, 7}-valence lattice with zero total deficit and zero Regge action, and bridges ProcessRegge to DiscreteGaussBonnet.
- **Role.** Connects the 22/7-based Regge gravity definitions of ProcessRegge with the exact pi-unit polyhedral geometry of DiscreteGaussBonnet and supplies key lemmas to DiscreteGeodesicsGravity.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, List, PeanoNat; ToS: process.ProcessCore, process.ProcessRegge, process.ProcessReggeVariation, geometry.DiscreteGaussBonnet
- **E/R/R.** _Elements:_ Vertex count K, valence function val : nat -> nat, and triangulation counts E and F. _Roles:_ Deficit angle as vertex curvature, 2 - k/3 as exact pi-unit factor, and valence_sum as total triangle corners. _Rules:_ Deficit rule 2*pi_approx - k*(pi_approx/3) and closed-triangulation counting rules valence_sum = 3F and 2E = 3F. _P4:_ Separates the convention pi_approx = 22/7 from exact rational valence combinatorics 2 - k/3 over finite vertex sets.
- **Classical counterpart.** 2D Regge vertex deficit angle 2*pi - k*(pi/3) on equilateral-triangle lattices and the discrete Gauss-Bonnet relation sum_v delta_v = 2*pi*(V - E + F), factored here into pi_approx = 22/7 times exact rational pi-units.
- **Tags.** geometry, gravity, regge-calculus, gauss-bonnet, angular-deficit, triangulation, 0-axioms
- **Notes.** Фактический счёт: 13 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 15 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `deficit_in_units_of_pi_approx` | Lemma | Вынесение множителя pi_approx = 22/7 из определения deficit_angle k: равенство pi_approx * (2 - k/3) |
| `deficit_5_is_not_one_third` | Lemma | Неравенство deficit_angle 5 числу 1/3 (так как в определение из ProcessRegge входит множитель 22/7) |
| `deficit_zero_iff_valence_6` | Theorem | Двусторонний критерий: угловой дефект вершины равен нулю тогда и только тогда, когда её валентность k = 6 |
| `deficit_pos_iff_valence_lt_6` | Theorem | Двусторонний критерий: угловой дефект вершины строго положителен тогда и только тогда, когда k < 6 |
| `valence_sum` | Definition | Сумма валентностей первых K вершин решётки через свёртку fold_left по списку 0 .. K-1 |
| `valence_sum_S` | Lemma | Рекуррентное шаг-тождество для суммы валентностей при добавлении вершины K |
| `total_deficit_sum_S` | Lemma | Рекуррентное шаг-тождество для суммарного дефекта total_deficit_sum при переходе от K к S K |
| `total_deficit_closed_form` | Theorem | Замкнутая формула суммарного дефекта K вершин через K*two_pi_approx минус valence_sum*equilateral_angle |
| `regge_gauss_bonnet` | Theorem | Формула Гаусса — Бонне для решётки Редже: при 2E = 3F и сумме валентностей 3F суммарный дефект равен two_pi_approx*(K - E + F) |
| `icosahedron_total_deficit` | Lemma | Вычисление суммарного дефекта икосаэдра (12 вершин валентности 5) равным 2 * two_pi_approx |
| `val57` | Definition | Функция валентностей двухвершинной неплоской решётки со значениями 5 в вершине 0 и 7 в остальных |
| `zero_total_deficit_not_flat` | Lemma | Контрпример к обращению «нулевой суммарный дефект => плоская решётка» на паре валентностей 5 и 7 |
| `zero_action_not_flat` | Lemma | Равенство нулю полного действия Редже regge_action на неплоской двухвершинной решётке val57 |
| `regge_deficit_is_gauss_bonnet_defect` | Lemma | Тождественная связь дефекта ProcessRegge.deficit_angle k с pi_approx * DiscreteGaussBonnet.vertex_defect_pi k tri_angle |
| `icosahedron_regge_vs_gauss_bonnet` | Lemma | Согласованность суммарного дефекта икосаэдра между модулями ProcessRegge и DiscreteGaussBonnet с множителем pi_approx |

**Key lemmas (deep):**

- **`regge_gauss_bonnet`** - Для любых натуральных K, E, F и функции валентностей val при счётных посылках замкнутой треугольной сетки 2*E = 3*F и valence_sum K val = 3*F суммарный дефект total_deficit_sum K val равен two_pi_approx * (K - E + F). _(regge-calculus, gauss-bonnet, triangulation, 0-axioms)_
- **`zero_action_not_flat`** - Для любой положительной длины ребра ell (посылка Hpos : 0 < ell) двухвершинная решётка mkRegge 2 val57 ell Hpos с нешестикратными валентностями 5 и 7 имеет строго нулевое действие regge_action == 0 за счёт взаимного сокращения дефектов +pi/3 и -pi/3. _(regge-action, counterexample, non-flat-vacuum, 0-axioms)_
- **`regge_deficit_is_gauss_bonnet_defect`** - Для любой валентности k : nat дефект вершины deficit_angle k из модуля ProcessRegge в точности равен произведению константы pi_approx (22/7) на рациональный дефект GB.vertex_defect_pi k GB.tri_angle из DiscreteGaussBonnet. _(bridge-theorem, regge-calculus, descartes-defect, 0-axioms)_

**Uniqueness - score 2 (methods).** Явное выделение рационального ядра 2 - k/3 из приближённых определений ProcessRegge (где вшито pi ~ 22/7) позволило связать гравитационный дефект Редже с геометрическим дефектом DiscreteGaussBonnet, доказать решёточную теорему Гаусса — Бонне и построить неплоскую конфигурацию {5, 7} с нулевым действием.
> _Caveat:_ Как и в ProcessRegge, в самих величинах deficit_angle и two_pi_approx сохраняется рациональная подстановка pi_approx = 22/7, а связь с триангуляцией в regge_gauss_bonnet задаётся двумя арифметическими посылками (2E = 3F и valence_sum = 3F) без комбинаторного симплициального комплекса.

---

## #2120 - `src/geometry/RotationGroupsOverQ.v` - score 3 (new-framing)

**Rational rotation groups SO(2,Q), unit quaternions, SO(3,Q): cover and exact finite orders**

- **Topic.** Constructs explicit Group instances for SO(2,Q), rational unit quaternions, and SO(3,Q), proves completeness of the rational Cayley map away from (-1,0), and establishes the quaternion-to-matrix homomorphism q -> Rq q with kernel {1,-1}, fiber {q,-q}, and strict non-surjectivity onto SO(3,Q). Classifies finite rotation orders via Chebyshev trace polynomials as exactly {1,2,4} in SO(2,Q) and {1,2,3,4,6} in SO(3,Q).
- **Role.** Capstone synthesis of the rational rotation and crystallographic vein, unifying GroupTheory, NormTowerUnits, SU2Group, QuaternionRotation, RationalSO3, CayleySO3, NivenRationalCosine, and CrystallographicOrders.
- **Counts.** Qed 114 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, Lqa, Setoid, Compare_dec; ToS: stdlib.GroupTheory, stdlib.RationalRotationGroup, stdlib.NivenRationalCosine, stdlib.RationalQuaternions, stdlib.CrystallographicRestriction, stdlib.CrystallographicOrders; ToS: geometry.QuaternionRotation, geometry.RationalSO3, geometry.CayleySO3, algebra.NormTowerUnits, analysis.Sqrt2Irrational, analysis.Sqrt3Irrational, algebra.SU2Group
- **E/R/R.** _Elements:_ Rational circle pairs (c, s), rational quaternions in H and SU2Group.Quaternion, and 3x3 rational matrices M3. _Roles:_ Unit circle points as planar rotations, unit quaternions as spatial spinors via Rq, traces as finite-order witnesses, and {q, -q} as double-cover fibers. _Rules:_ Complex/quaternion/matrix multiplication, orthogonality with unit determinant, Euler-Rodrigues conjugation Rq, and Chebyshev trace recurrence. _P4:_ Finite rational tuples form exact Group instances (Element), whereas full surjectivity of Spin(3) -> SO(3) and irrational angles require root extensions beyond Q.
- **Classical counterpart.** Classical Lie groups SO(2,R), SU(2)/Spin(3), SO(3,R), the surjective 2-to-1 covering Spin(3) -> SO(3), and crystallographic torsion bounds {1,2,3,4,6}; here specialized to rational groups over Q where Group instances are explicit, the unit-quaternion map has kernel {1,-1} but is non-surjective onto SO(3,Q) (missing the 90-degree z-rotation due to sqrt(2) irrationality), and finite orders in SO(2,Q) vs SO(3,Q) are classified via Chebyshev trace recurrences.
- **Tags.** geometry, SO2, SO3, quaternions, double-cover, crystallographic-orders, group-theory, 0-axioms
- **Notes.** Фактический счёт: 114 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 145 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (145):**

| name | kind | role |
|---|---|---|
| `sq_zero` | Lemma | равенство нулю рационального числа при нулевом квадрате |
| `sq_sum2_zero` | Lemma | обнуление обоих слагаемых при нулевой сумме двух квадратов в Q |
| `peq` | Definition | покоординатное рациональное равенство точек плоскости Q * Q |
| `peq_refl` | Lemma | рефлексивность покоординатного равенства точек peq |
| `peq_sym` | Lemma | симметричность покоординатного равенства точек peq |
| `peq_trans` | Lemma | транзитивность покоординатного равенства точек peq |
| `rcompose_fst` | Lemma | формула первой координаты произведения поворотов rcompose |
| `rcompose_snd` | Lemma | формула второй координаты произведения поворотов rcompose |
| `rcompose_compat` | Lemma | согласованность умножения rcompose с равенством точек peq |
| `rcompose_unit` | Lemma | замкнутость единичной окружности unit2 относительно rcompose |
| `rinv` | Definition | сопряжение точки (x, -y) как обратный поворот плоскости |
| `rinv_unit` | Lemma | сохранение принадлежности единичной окружности unit2 при взятии rinv |
| `unit2_one` | Lemma | принадлежность единичной точки (1, 0) окружности unit2 |
| `rinv_compat` | Lemma | согласованность операции rinv с равенством точек peq |
| `rcompose_assoc` | Lemma | ассоциативность умножения точек rcompose с точностью до peq |
| `rcompose_one_l` | Lemma | левая нейтральность точки (1, 0) для умножения rcompose |
| `rcompose_one_r` | Lemma | правая нейтральность точки (1, 0) для умножения rcompose |
| `rcompose_inv_l` | Lemma | левая обратимость единичной точки z через сопряжённую rinv z |
| `rcompose_comm` | Lemma | коммутативность умножения точек плоскости rcompose |
| `SO2pt` | Definition | сигма-тип рациональных точек единичной окружности {z \| unit2 z} |
| `so2_eq` | Definition | равенство элементов SO2pt через равенство их проекций peq |
| `so2_op` | Definition | групповая операция умножения на носителе SO2pt |
| `so2_id` | Definition | единичный элемент (1, 0) в типе рациональных поворотов SO2pt |
| `so2_inv` | Definition | операция обращения элемента в типе SO2pt через rinv |
| `SO2Q_Group` | Definition | экземпляр записи Group для рациональной группы вращений плоскости SO(2,Q) |
| `SO2Q_Group_commutative` | Theorem | коммутативность групповой операции в экземпляре SO2Q_Group |
| `SO2Q_Group_is_matrix_group` | Theorem | согласованность SO2Q_Group с матричной группой 2x2 из NormTowerUnits |
| `rgq_one_plus_sq_nz` | Lemma | отличие знаменателя Кэли 1 + t^2 от нуля для любого рационального t |
| `cayley2` | Definition | рациональная параметризация Кэли ((1-t^2)/(1+t^2), 2t/(1+t^2)) окружности |
| `cayley_on_circle_Q` | Theorem | принадлежность образа cayley2 t единичной окружности unit2 для всякого t |
| `cayley_complete` | Theorem | полнота карты Кэли на всех рациональных точках окружности, кроме (-1, 0) |
| `cayley_misses_minus_one` | Theorem | недостижимость точки (-1, 0) рациональной параметризацией cayley2 |
| `no_rational_point_at_45` | Theorem | отсутствие рациональной точки единичной окружности под углом 45 градусов |
| `no_rational_point_at_120` | Theorem | отсутствие рациональной точки окружности с абсциссой -1/2 (120 градусов) |
| `circ_pow` | Fixpoint | итерированная степень точки плоскости относительно умножения rcompose |
| `circ_pow_unit` | Lemma | сохранение условия unit2 для всех натуральных степеней circ_pow |
| `circ_pow_compat` | Lemma | согласованность возведения в степень circ_pow с равенством peq |
| `circ_pow_345_numerators` | Lemma | связь координат степеней точки (3/5, 4/5) с целыми последовательностями Xc, Yc из NivenRationalCosine |
| `rot_345_infinite_order` | Theorem | бесконечный порядок пифагорова поворота (3/5, 4/5) в группе SO(2,Q) |
| `rcompose_twice_fst` | Lemma | рекуррентное тождество Чебышёва для первой координаты двойного умножения на единичную точку |
| `circ_pow_tau` | Lemma | выражение удвоенной первой координаты степени circ_pow через последовательность следов tau |
| `SO2Q_finite_order_points` | Theorem | исчерпание элементов конечного порядка в SO(2,Q) четырьмя осевыми точками (±1,0) и (0,±1) |
| `rorder` | Definition | предикат точного конечного порядка точки относительно возврата circ_pow к (1, 0) |
| `rorder_compat` | Lemma | инвариантность предиката порядка rorder относительно равенства peq |
| `rorder_one` | Lemma | порядок 1 у единичной точки (1, 0) |
| `rorder_minus_one` | Lemma | порядок 2 у точки полуоборота (-1, 0) |
| `rorder_i` | Lemma | порядок 4 у точки четверти оборота (0, 1) |
| `rorder_minus_i` | Lemma | порядок 4 у точки минус четверти оборота (0, -1) |
| `rorder_unique` | Lemma | единственность натурального порядка rorder для заданной точки |
| `SO2Q_orders_exactly` | Theorem | критерий реализуемости конечного порядка n в SO(2,Q) ровно при n из {1, 2, 4} |
| `SO2Q_no_order_3_6` | Corollary | отсутствие элементов порядков 3 и 6 в плоской группе SO(2,Q) |
| `rational_angle_returns` | Lemma | арифметическое тождество q * (p # q) == p для угловой модели долей оборота |
| `turn_fractions_in_SO2Q` | Theorem | сопоставление реализуемости четверти оборота (порядок 4) и отсутствия трети оборота в SO(2,Q) |
| `su2_qmul_compat` | Lemma | согласованность умножения SU2Group.qmul с равенством кватернионов qeq |
| `su2_qconj_compat` | Lemma | согласованность сопряжения SU2Group.qconj с равенством кватернионов qeq |
| `su2_inv_l` | Lemma | левая обратимость единичного кватерниона SU2Group через его сопряжённый |
| `SU2pt` | Definition | сигма-тип единичных рациональных кватернионов {q \| SU2Group.is_unit q} |
| `su2_eq` | Definition | равенство элементов SU2pt через покоординатное отношение SU2Group.qeq |
| `su2_op` | Definition | умножение единичных кватернионов на носителе SU2pt |
| `su2_id` | Definition | единичный кватернион в сигма-типе SU2pt |
| `su2_inv` | Definition | обращение единичного кватерниона в SU2pt взятием сопряжённого |
| `SU2_Group` | Definition | экземпляр записи Group для рациональных единичных кватернионов |
| `su2_qi_unit` | Lemma | единичность мнимой кватернионной единицы qi |
| `su2_qj_unit` | Lemma | единичность мнимой кватернионной единицы qj |
| `SU2_Group_not_commutative` | Theorem | некоммутативность группы единичных кватернионов SU2_Group на примере qi и qj |
| `toH` | Definition | перевод кватерниона из записи SU2Group.Quaternion в запись QuaternionRotation.H |
| `quaternion_records_agree` | Theorem | согласованность умножения, сопряжения и нормы между тремя записями кватернионов библиотеки |
| `Meq_refl` | Lemma | рефлексивность поэлементного равенства Meq матриц 3x3 |
| `Meq_sym` | Lemma | симметричность поэлементного равенства Meq матриц 3x3 |
| `Meq_trans` | Lemma | транзитивность поэлементного равенства Meq матриц 3x3 |
| `Meq_Equiv` | Instance | локальный инстанс отношения эквивалентности Equivalence для Meq |
| `Mmul_compat` | Lemma | согласованность умножения матриц Mmul с поэлементным равенством Meq |
| `Mmul_Proper` | Instance | локальный морфизм Proper для переписывания под умножением матриц Mmul |
| `Mtrans_compat` | Lemma | согласованность транспонирования Mtrans с равенством матриц Meq |
| `Mtrans_Proper` | Instance | локальный морфизм Proper для транспонирования матриц Mtrans |
| `Mdet_compat` | Lemma | инвариантность определителя Mdet относительно равенства матриц Meq |
| `Mtr` | Definition | след рациональной матрицы 3x3 как сумма диагональных элементов |
| `Mtr_compat` | Lemma | инвариантность следа матрицы Mtr относительно равенства Meq |
| `Mmul_assoc` | Lemma | ассоциативность умножения рациональных матриц 3x3 |
| `Mmul_id_l` | Lemma | левая единичность матрицы Mid при умножении Mmul |
| `Mmul_id_r` | Lemma | правая единичность матрицы Mid при умножении Mmul |
| `Mtrans_mul` | Lemma | транспонирование произведения матриц 3x3 в обратном порядке сомножителей |
| `Mtrans_invol` | Lemma | инволютивность двукратного транспонирования матрицы 3x3 |
| `Mdet_mul` | Lemma | мультипликативность определителя Mdet для матриц 3x3 |
| `Mdet_trans` | Lemma | сохранение определителя матрицы 3x3 при транспонировании |
| `M3scale` | Definition | поэлементное умножение рациональной матрицы 3x3 на скаляр |
| `M3scale_one` | Lemma | тождественность масштабирования матрицы M3scale при множителе c == 1 |
| `Madj` | Definition | союзная (присоединённая) матрица алгебраических дополнений для матрицы 3x3 |
| `Mmul_adj_r` | Lemma | тождество A * Madj A = (Mdet A) * Mid для любой матрицы 3x3 |
| `SO3Q` | Definition | предикат принадлежности матрицы группе SO(3,Q): ортогональность и определитель 1 |
| `SO3Q_id` | Lemma | принадлежность единичной матрицы Mid группе SO(3,Q) |
| `SO3Q_mul_closed` | Lemma | замкнутость предиката SO3Q относительно умножения матриц |
| `SO3Q_adj` | Lemma | совпадение транспонированной матрицы с присоединённой и правая обратимость в SO(3,Q) |
| `SO3Q_transpose` | Lemma | замкнутость группы SO(3,Q) относительно транспонирования |
| `SO3pt` | Definition | сигма-тип рациональных матриц вращения пространства {A \| SO3Q A} |
| `SO3Q_Group` | Definition | экземпляр записи Group для рациональной группы пространственных вращений SO(3,Q) |
| `Rq` | Definition | матрица Эйлера–Родрига 3x3, отвечающая действию кватерниона q сопряжением |
| `Mvec` | Definition | применение матрицы 3x3 к трёхмерному вектору, записанному как чистый кватернион pureH |
| `conjugation_is_matrix` | Theorem | совпадение кватернионного сопряжения q v q̄ чистого вектора с умножением на матрицу Rq q |
| `Rq_gram` | Theorem | соотношение Грама (Rq q)^T * Rq q = \|q\|^4 * Mid для любого кватерниона q |
| `Rq_det` | Theorem | равенство определителя матрицы Rq q кубу квадрата нормы \|q\|^6 |
| `Rq_SO3Q` | Theorem | принадлежность матрицы Rq q группе SO(3,Q) для всякого единичного кватерниона q |
| `Rq_mul` | Theorem | гомоморфность отображения Rq относительно умножения кватернионов и матриц |
| `Rq_one` | Theorem | перевод единичного кватерниона Hone отображением Rq в единичную матрицу Mid |
| `Rq_neg` | Theorem | совпадение матриц вращения Rq(-q) и Rq(q) для противоположных кватернионов |
| `Rq_conj` | Theorem | переход сопряжения кватерниона в транспонирование матрицы Rq |
| `Rq_compat` | Lemma | согласованность матричного отображения Rq с равенством кватернионов Heq |
| `Hmul_compat` | Lemma | согласованность умножения кватернионов Hmul с равенством Heq |
| `Rq_kernel` | Theorem | исчерпание ядра гомоморфизма Rq на единичных кватернионах элементами 1 и -1 |
| `Rq_fibre` | Theorem | описание слоя отображения Rq на единичных кватернионах как пары {q, -q} |
| `Rq_qhalf_is_cyc` | Theorem | совпадение матрицы Rq для кватерниона qhalf с циклической перестановкой координат cyc |
| `qhalf_fixes_axis` | Theorem | неподвижность осевого вектора (1, 1, 1) под действием сопряжения кватернионом qhalf |
| `qhalf_action_is_cyc` | Theorem | совпадение действия сопряжения qhalf на произвольном векторе с умножением на cyc |
| `on_circle_0_1` | Lemma | принадлежность точки (0, 1) единичной окружности on_circle |
| `quarter_turn_in_SO3Q` | Theorem | принадлежность поворота на 90 градусов вокруг оси z матричной группе SO(3,Q) |
| `quarter_turn_not_covered` | Theorem | недостижимость поворота rot_z 0 1 в образе Rq ни от какого единичного рационального кватерниона |
| `quarter_turn_from_nonunit` | Theorem | получение удвоенной матрицы 2 * rot_z 0 1 из неединичного кватерниона (1,0,0,1) нормы 2 |
| `Rq_axis_z_is_square` | Theorem | удвоение угла поворота вокруг оси z при отображении кватерниона (w, 0, 0, z) в rot_z |
| `rot_z_SO3Q` | Theorem | вложение рациональной точки единичной окружности в SO(3,Q) посредством rot_z |
| `rot_z_mul` | Theorem | гомоморфность вложения rot_z относительно умножения точек окружности и матриц 3x3 |
| `rot_z_injective` | Theorem | инъективность матричного вложения rot_z из плоскости в пространство |
| `cayley_numerator_is_Rq` | Theorem | поэлементное совпадение числителя Кэли CayleySO3.cay_num с матрицей Rq(1, x, y, z) |
| `Mpow` | Fixpoint | натуральная степень матрицы 3x3 относительно умножения Mmul |
| `SO3Q_pow` | Lemma | сохранение принадлежности группе SO(3,Q) при возведении матрицы в натуральную степень |
| `Mc2` | Definition | второй инвариант матрицы 3x3 как сумма трёх главных миноров второго порядка |
| `tr_cayley_hamilton` | Lemma | следственное тождество Кэли–Гамильтона tr(A^3 P) = tr A * tr(A^2 P) - c2 * tr(A P) + det A * tr P |
| `tr_square` | Lemma | выражение следа квадрата матрицы через квадрат следа и удвоенный инвариант Mc2 |
| `Mc2_is_tr_adj` | Lemma | равенство суммы главных миноров Mc2 следу присоединённой матрицы Madj |
| `SO3Q_c2` | Lemma | совпадение второго коэффициента Mc2 A со следом Mtr A для любой матрицы из SO(3,Q) |
| `SO3Q_trace_rec` | Lemma | линейная рекуррентность третьего порядка для следов последовательных степеней матрицы из SO(3,Q) |
| `SO3Q_trace_tau` | Theorem | формула следа степени вращения tr(A^k) - 1 = tau(tr A - 1, k) через полиномы Чебышёва tau |
| `SO3Q_trace3_id` | Lemma | критерий единичности ортогональной матрицы из SO(3,Q) по равенству её следа трём |
| `Morder` | Definition | предикат точного конечного порядка матрицы 3x3 как первого возврата Mpow к Mid |
| `SO3Q_pow_id_iff` | Lemma | равносильность равенства A^k = Mid в SO(3,Q) условию на след tau(tr A - 1, k) == 2 |
| `SO3Q_order_is_trace_order` | Theorem | эквивалентность матричного порядка Morder A n порядку следа trace_order (Mtr A - 1) n |
| `half_turn_z` | Definition | матрица полуоборота вокруг оси z с диагональю (-1, -1, 1) |
| `sixth_turn_111` | Definition | рациональная матрица поворота порядка 6 вокруг пространственной диагонали (1, 1, 1) |
| `half_turn_z_SO3Q` | Lemma | принадлежность матрицы полуоборота half_turn_z группе SO(3,Q) |
| `sixth_turn_111_SO3Q` | Lemma | принадлежность матрицы одной шестой оборота sixth_turn_111 группе SO(3,Q) |
| `cyc_SO3Q` | Lemma | принадлежность матрицы циклической перестановки cyc группе SO(3,Q) |
| `SO3Q_orders_realized` | Theorem | явная реализация конечных порядков 1, 2, 3, 4 и 6 конкретными матрицами из SO(3,Q) |
| `SO3Q_orders_exactly` | Theorem | полная классификация конечных порядков элементов SO(3,Q) множеством {1, 2, 3, 4, 6} |
| `SO3Q_no_order_5` | Corollary | невозможность рационального пространственного вращения порядка 5 в SO(3,Q) |
| `Rq_qhalf_order_3` | Corollary | сводка свойств Rq qhalf: принадлежность SO(3,Q), совпадение с cyc и порядок 3 |
| `sixth_turn_111_facts` | Theorem | свойства матрицы sixth_turn_111: неподвижная ось (1,1,1), квадрат cyc и представление через Rq(3,1,1,1) |

**Key lemmas (deep):**

- **`SO2Q_orders_exactly`** - Для любого натурального n существование рациональной точки единичной окружности z с unit2 z и точным порядком возврата rorder z n равносильно n in {1, 2, 4}; доказательство сводит 2 * fst (circ_pow z n) к последовательности tau и отсекает следы ±1 иррациональностью sqrt(3). _(SO2Q, finite-order, torsion, 0-axioms)_
- **`Rq_fibre`** - При посылках Hunit p, Hunit q и матричном равенстве Meq (Rq p) (Rq q) единичные рациональные кватернионы связаны альтернативой Heq p q \/ Heq p (Hneg q); выводится через гомоморфность Rq_mul и описание ядра Rq_kernel = {Hone, Hneg Hone}. _(quaternions, double-cover, SO3Q, 0-axioms)_
- **`quarter_turn_not_covered`** - Без дополнительных посылок опровергается существование рационального кватерниона q с Hunit q и Meq (Rq q) (rot_z 0 1): четверть оборота вокруг оси z лежит в SO(3,Q), но не поднимается до единичного кватерниона над Q из-за неразрешимости 4*w^2 == 2 (sqrt2_not_in_Q). _(non-surjectivity, spin-cover, sqrt2, 0-axioms)_
- **`SO3Q_order_is_trace_order`** - При условии SO3Q A (ортогональность A^T A = I и Mdet A == 1) матричный порядок Morder A n равносилен порядку следа CrystallographicOrders.trace_order (Mtr A - 1) n благодаря следственному тождеству Кэли–Гамильтона SO3Q_trace_tau и лемме SO3Q_trace3_id (след 3 вынуждает A = Mid). _(cayley-hamilton, trace, SO3Q, 0-axioms)_
- **`SO3Q_orders_exactly`** - Для всякого натурального n существование рациональной матрицы A с SO3Q A и точным порядком Morder A n эквивалентно принадлежности n множеству {1, 2, 3, 4, 6}, с явными матричными свидетелями Mid, half_turn_z, cyc, rot_z 0 1 и sixth_turn_111. _(crystallographic-restriction, SO3Q, finite-order, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Единая сборка рациональных групп вращений SO(2,Q), единичных кватернионов и SO(3,Q) как экземпляров записи Group с полным доказательством двулистности ядра {1, -1}, несюръективности спинорного накрытия над Q на повороте в 90° и классификацией конечных порядков {1,2,4} против {1,2,3,4,6} через рекуррентность следа.
> _Caveat:_ Классическая алгебра кватернионного накрытия (в том числе коядро спинорной нормы над неалгебраически замкнутыми полями, по памяти) и кристаллографическое ограничение хорошо известны; описание точного образа Rq в SO(3,Q) и классификация конечных подгрупп не заявляются.

---

## #2121 - `src/geometry/SimplicialBoundary.v` - score 1 (exposition)

**Simplicial boundary squared is zero for arbitrary finite rational 2-chains**

- **Topic.** Proves all matrix entries of d_1 * d_2 vanish for the concrete triangle complex of ChainComplex.v, and defines general boundary operators d2 and d1_at on finite Q-weighted 2-chains of vertex triples to prove d1_at (d2 c) v == 0 for every 2-chain c and vertex v.
- **Role.** Small algebraic-topology extension of stdlib.ChainComplex generalizing d^2 = 0 from a single 3-vertex matrix example to arbitrary finite 2-chains.
- **Counts.** Qed 2 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, List, Lqa, PeanoNat; ToS: stdlib.ChainComplex
- **E/R/R.** _Elements:_ Natural-number vertices, ordered pairs Edge, ordered triples Tri, and finite Q-weighted simplex lists. _Roles:_ Rational weights act as simplex multiplicities in a chain, and d1_at evaluates the 0-chain boundary coefficient at a chosen vertex. _Rules:_ Alternating triangle boundary d2 [a,b,c] = [b,c] - [a,c] + [a,b], edge boundary [b] - [a], and linear cancellation d1_at o d2 = 0. _P4:_ Chains are strictly finite lists over Q whose double boundary vanishes identically by induction without infinite chain spaces.
- **Classical counterpart.** Standard algebraic topology identity d_1 o d_2 = 0 on simplicial 2-chains; here formalized directly on finite Q-weighted lists of ordered vertex triples and pairs without quotienting by simplex orientation permutations.
- **Tags.** geometry, simplicial-boundary, chain-complex, exposition, 0-axioms
- **Notes.** Фактический счёт: 2 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 7 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `triangle_boundary_sq_zero` | Theorem | обнуление всех элементов произведения граничных матриц эталонного треугольника из ChainComplex |
| `Tri` | Definition | тип ориентированного двумерного симплекса как упорядоченной тройки натуральных вершин |
| `Edge` | Definition | тип ориентированного ребра как упорядоченной пары натуральных вершин |
| `d2` | Fixpoint | линейный граничный оператор из конечных рациональных 2-цепей в 1-цепи со знакочередованием |
| `vtx_ind` | Definition | рациональный индикатор совпадения двух натуральных номеров вершин |
| `d1_at` | Fixpoint | вычисление коэффициента при вершине v в границе конечной рациональной 1-цепи |
| `boundary_of_boundary_zero` | Theorem | тождественное зануление двойной границы d1_at (d2 c) v == 0 для любой конечной 2-цепи и вершины |

**Key lemmas (deep):**

- **`boundary_of_boundary_zero`** - Для произвольного конечного списка взвешенных треугольников c : list (Q * Tri) и любой вершины v : nat без дополнительных посылок выполняется d1_at (d2 c) v == 0; доказывается структурной индукцией по списку c и кольцевым сокращением вкладов vtx_ind. _(simplicial-complex, chain-complex, boundary-operator, 0-axioms)_
- **`triangle_boundary_sq_zero`** - Без дополнительных гипотез устанавливает предикат boundary_sq_zero triangle_chain (зануление элемента (i, j) произведения матриц d1 и d2 для всех натуральных i, j, а не только трёх проверочных позиций) разбором малых индексов и вычислением в Q. _(chain-complex, matrix-product, triangle, 0-axioms)_

**Uniqueness - score 1 (exposition).** Короткое конструктивное доказательство тождества ∂₁∂₂ = 0 для произвольной конечной рациональной 2-цепи наряду с полной проверкой матричного примера треугольника из ChainComplex.
> _Caveat:_ Элементарное трёхстрочное доказательство по индукции и ring в размерности 2; группы гомологий, числа Бетти, ранги матриц и цепи старших размерностей не формализуются.

---

## #2122 - `src/geometry/TriangulationRefinement.v` - score 3 (new-framing)

**Manifolds as nested stellar triangulation processes preserving Gauss-Bonnet defect**

- **Topic.** Defines 1-to-3 stellar triangle subdivision with halved corner angles over Q and iterated surface refinement refine_surface, proving old vertex defects are preserved, every new vertex has zero defect, and total defect is invariant across all stages. Realizes ProcessManifold's sphere_manifold and flat_manifold as explicit refinements of the icosahedron and a 2x2 torus, proves total defect 4 for all n-gonal bipyramids, and exhibits an unconstrained counterexample empty_curved for the earlier numeric record.
- **Role.** Structural bridge from DiscreteGaussBonnet and DescartesGaussBonnet to stdlib.ProcessManifold, replacing abstract vertex/edge/deficit sequences with concrete combinatorial triangulations.
- **Counts.** Qed 61 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, List, Lqa, PeanoNat, Bool; ToS: geometry.DiscreteGaussBonnet, geometry.DescartesGaussBonnet, stdlib.ProcessManifold
- **E/R/R.** _Elements:_ Finite lists of triangular faces PFace storing pairs (vertex_id, rational_angle_in_pi_units) and natural stage indices. _Roles:_ Subdivided head face as refinement locus, added vertex as flat resolution increase, vertex defect as local curvature, and total defect as global invariant. _Rules:_ Stellar 1-to-3 face split halving old angles and completing Euclidean triangles at the new vertex, advancing counts by (+1 V, +3 E, +2 F). _P4:_ A manifold is a nested sequence of explicit finite triangulations with invariant total curvature rather than a completed smooth continuum or ungrounded number tuple.
- **Classical counterpart.** PL-manifold stellar subdivision and invariance of discrete Gauss-Bonnet / Descartes total angular defect 2*pi*chi; here formulated as a P4 process of explicit rational-angle face lists (in units of pi) that grounds the numeric ProcessManifold record.
- **Tags.** geometry, triangulation, stellar-subdivision, gauss-bonnet, process-manifold, new-framing, 0-axioms
- **Notes.** Фактический счёт: 61 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 74 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 08, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (74):**

| name | kind | role |
|---|---|---|
| `angle_at_app` | Lemma | аддитивность суммарного угла при вершине v относительно конкатенации списков углов |
| `angle_at_cons` | Lemma | рекуррентное выделение вклада первого угла списка в суммарный угол при вершине v |
| `angle_at_nil` | Lemma | нулевой суммарный угол при любой вершине для пустого списка углов |
| `angle_at_none` | Lemma | равенство нулю суммарного угла при вершине v, не встречающейся в списке углов |
| `stellar_pieces` | Definition | три дочерних треугольника звёздного разбиения грани вокруг новой вершины v с делением старых углов пополам |
| `stellar` | Definition | один шаг звёздного подразбиения первой грани списка с переносом трёх частей в конец |
| `is_tri` | Definition | предикат треугольности грани как равенства длины списка её углов трём |
| `is_tri_inv` | Lemma | явная декомпозиция грани с предикатом is_tri на три пары вершина-угол |
| `pieces_angle_old` | Lemma | сохранение суммарного угла при любой старой вершине w <> v после звёздного разбиения треугольника |
| `pieces_angle_new` | Lemma | равенство суммы углов при новой внутренней вершине v полному обороту 2 (в единицах pi) |
| `pieces_euclid` | Lemma | сохранение евклидовости суммы углов треугольника на всех трёх частях звёздного разбиения |
| `pieces_tri` | Lemma | сохранение предиката треугольности is_tri для всех частей stellar_pieces |
| `pieces_counts` | Lemma | подсчёт числа новых граней (3) и суммарного числа углов (9) в stellar_pieces |
| `pieces_bound` | Lemma | оценка номеров вершин частей stellar_pieces сверху границей S v при оценке исходной грани через v |
| `pieces_inside` | Lemma | включение вершин каждой части разбиения в объединение новой вершины v и вершин исходной грани |
| `pieces_keep_vertices` | Lemma | сохранение всех вершин разбиваемого треугольника среди вершин его частей |
| `stellar_keeps_faces` | Theorem | сохранение всех остальных граней списка rest при звёздном разбиении первой грани |
| `stellar_vertices_nested` | Theorem | вложенность множества вершин триангуляции при одном шаге звёздного разбиения |
| `angle_at_stellar_old` | Lemma | неизменность полного угла вокруг старой вершины w <> v при шаге stellar |
| `stellar_defect_old` | Theorem | сохранение углового дефекта каждой старой вершины w <> v при шаге звёздного разбиения |
| `lt_neq_Forall` | Lemma | переход от строгой оценки номеров вершин (< v) к их отличию от v в списке углов |
| `stellar_defect_new` | Theorem | равенство нулю углового дефекта (плоскостность) новой вершины v при звёздном разбиении евклидовой грани |
| `nsum_ext_lt` | Lemma | экстенсиональность конечной суммы nsum по префиксу индексов, меньших V |
| `stellar_total_defect` | Theorem | инвариантность суммарного углового дефекта триангуляции при одном шаге звёздного разбиения |
| `stellar_counts` | Theorem | увеличение числа граней на 2 и суммарного числа сторон (углов) на 6 за один шаг stellar |
| `tri_surface` | Definition | предикат корректной триангулированной поверхности с евклидовыми треугольными гранями и вершинами < V |
| `stellar_tri_surface` | Lemma | сохранение инварианта tri_surface с переходом от V к S V при шаге stellar |
| `refine_surface` | Fixpoint | итерированный процесс из n шагов звёздного уточнения поверхности с добавлением вершин V0 + k |
| `refine_tri_surface` | Lemma | выполнение инварианта tri_surface (V0 + n) после n шагов уточнения refine_surface |
| `refine_surface_add` | Theorem | полугрупповое свойство сложения числа шагов процесса уточнения refine_surface |
| `stellar_total_defect_surface` | Lemma | сохранение суммарного дефекта за один шаг stellar на любой поверхности с инвариантом tri_surface |
| `refine_total_defect` | Theorem | неизменность суммарного углового дефекта на любой стадии n процесса refine_surface |
| `stellar_defect_old_surface` | Lemma | сохранение дефекта вершины w <> V за шаг stellar для поверхности tri_surface |
| `stellar_defect_new_surface` | Lemma | нулевой дефект новой вершины V за шаг stellar для поверхности tri_surface |
| `refine_defect_old` | Theorem | сохранение исходного углового дефекта всех начальных вершин w < V0 на всех стадиях refine_surface |
| `refine_defect_new` | Theorem | равенство нулю дефекта каждой добавленной процессом вершины V0 <= w < V0 + n на всех последующих стадиях |
| `stellar_counts_surface` | Lemma | формула прироста граней (+2) и полурёбер (+6) на шаге stellar для tri_surface |
| `refine_counts` | Theorem | линейный рост числа граней (+2n) и полурёбер (+6n) после n шагов refine_surface |
| `stellar_vertices_nested_surface` | Lemma | вложенность списков вершин за один шаг stellar для поверхности tri_surface |
| `refine_vertices_nested` | Theorem | монотонная вложенность множества вершин начальной поверхности в любую стадию её уточнения |
| `icosa_tri_surface` | Lemma | проверка инварианта tri_surface 12 для списка граней икосаэдра icosa_faces |
| `sphere_stage` | Definition | стадия K сферического процесса как 10*K шагов звёздного уточнения икосаэдра |
| `sphere_stage_total_defect` | Theorem | равенство суммарного дефекта четвёрке (2*chi) на каждой стадии сферического уточнения sphere_stage |
| `sphere_stage_defects` | Theorem | распределение дефектов в sphere_stage: 1/3 на 12 вершинах икосаэдра и 0 на всех добавленных вершинах |
| `sphere_stage_counts` | Theorem | число граней 20 + 20K и удвоенное число рёбер 2*(30 + 30K) на стадии sphere_stage K |
| `sphere_stage_nested` | Theorem | получение стадии sphere_stage (S K) десятью доразбиениями стадии K и вложенность их вершин |
| `sphere_manifold_is_icosahedron_refinement` | Theorem | реализация числовых полей записи sphere_manifold из ProcessManifold стадиями уточнения икосаэдра |
| `torus2_faces` | Definition | триангуляция плоского тора 2x2 из 8 равнобедренных прямоугольных треугольников на 4 вершинах |
| `torus2_tri_surface` | Lemma | выполнение инварианта tri_surface 4 для начальной триангуляции тора torus2_faces |
| `torus2_flat` | Lemma | нулевой угловой дефект в каждой из четырёх вершин начальной триангуляции тора torus2_faces |
| `flat_steps` | Definition | число шагов подразбиения 4*(K^2 + 2K) до стадии K плоского торического процесса |
| `flat_steps_vertices` | Lemma | тождество 4 + flat_steps K = 4*(K+1)^2 для числа вершин стадии K плоского тора |
| `flat_stage` | Definition | стадия K плоского процесса как уточнение триангуляции тора torus2_faces на flat_steps K шагов |
| `flat_stage_flat_everywhere` | Theorem | равенство нулю углового дефекта в каждой вершине на каждой стадии плоского процесса flat_stage |
| `flat_stage_total_defect` | Theorem | нулевой суммарный угловой дефект на каждой стадии плоского торического уточнения flat_stage |
| `flat_stage_nested` | Theorem | вложенность множеств вершин последовательных стадий плоского процесса flat_stage |
| `flat_manifold_is_torus_refinement` | Theorem | соответствие записи flat_manifold из ProcessManifold комбинаторным счётчикам и нулевому дефекту flat_stage |
| `total_defect_stable` | Theorem | постоянство суммарного дефекта 2*chi для любой последовательности замкнутых поверхностей фиксированной эйлеровой характеристики |
| `pm_of_surfaces` | Definition | построение записи ProcessManifold по последовательности поверхностей с вычисляемым из граней суммарным дефектом |
| `pm_of_surfaces_stable` | Theorem | стабильность кривизны pm_curvature_stable для процессного многообразия с общей характеристикой Эйлера |
| `bipyr_pair` | Definition | пара равносторонних треугольников при экваториальном ребре i для построения n-угольной бипирамиды |
| `bipyr` | Definition | семейство триангулированных бипирамид из 2n равносторонних треугольников с двумя полюсами и n вершинами экватора |
| `bipyr_lengths` | Lemma | подсчёт числа граней (2\|l\|) и углов (6\|l\|) для фрагмента бипирамиды над списком индексов |
| `bipyr_euclid` | Lemma | евклидовость всех равносторонних треугольных граней бипирамиды bipyr n |
| `bipyr_vertices` | Lemma | ограниченность номеров вершин бипирамиды bipyr n числом n + 2 при n >= 1 |
| `bipyr_total_defect` | Theorem | равенство суммарного дефекта бипирамиды bipyr n четвёрке при любом n >= 1 несмотря на перераспределение кривизны |
| `sphere_refining` | Lemma | доказательство роста числа вершин pm_refining для записи sphere_manifold |
| `inv_succ_le` | Lemma | убывание обратных величин 1/(K+2) <= 1/(K+1) в рациональной арифметике |
| `flat_finer` | Lemma | монотонное убывание масштаба ребра pm_finer для записи flat_manifold |
| `sphere_finer` | Lemma | монотонное убывание масштаба ребра pm_finer для записи sphere_manifold |
| `curvature_stable_is_constant` | Lemma | постоянство поля pm_total_deficit относительно стадии 0 при условии pm_curvature_stable |
| `empty_curved` | Definition | вырожденный контрпример ProcessManifold с нулём вершин и рёбер и постоянным дефицитом 5 |
| `pm_properties_do_not_tie_fields` | Lemma | выполнение всех трёх предикатов ProcessManifold на вырожденной записи empty_curved без связи полей |
| `process_manifolds_of_the_record` | Theorem | сводное доказательство предикатов pm_refining, pm_finer и pm_curvature_stable для flat_manifold и sphere_manifold |

**Key lemmas (deep):**

- **`refine_total_defect`** - Для любого числа шагов n, начального числа вершин V0 и списка граней fs с инвариантом tri_surface V0 fs суммарный дефект total_defect после n звёздных подразбиений refine_surface n V0 fs по V0 + n вершинам точно равен исходному total_defect (concat fs) V0. _(gauss-bonnet, stellar-subdivision, invariant, 0-axioms)_
- **`refine_defect_new`** - При посылках tri_surface V0 fs, V0 <= w и w < V0 + n каждая добавленная в процессе уточнения вершина w имеет нулевой угловой дефект defect_at (concat (refine_surface n V0 fs)) w == 0, тогда как старые вершины сохраняют исходную кривизну (refine_defect_old). _(flat-vertex, refinement-process, curvature, 0-axioms)_
- **`sphere_manifold_is_icosahedron_refinement`** - Для всякой стадии K : nat без дополнительных посылок доказывается, что число вершин, удвоенное число рёбер и суммарный дефицит (с множителем 22/7) записи sphere_manifold из ProcessManifold в точности совпадают с параметрами триангуляции sphere_stage K (10*K подразбиений икосаэдра). _(icosahedron, process-manifold, bridge, 0-axioms)_
- **`flat_stage_flat_everywhere`** - Для любой стадии K и любой вершины w < 4*(K+1)^2 триангулированного тора flat_stage K (полученного flat_steps K подразбиениями torus2_faces) угловой дефект в вершине w равен нулю, что обосновывает плоский экземпляр flat_manifold. _(flat-torus, zero-curvature, refinement, 0-axioms)_
- **`pm_properties_do_not_tie_fields`** - Без внешних посылок доказывает, что вырожденная запись empty_curved (0 вершин, 0 рёбер, длина 0, дефицит 5) удовлетворяет pm_refining, pm_finer и pm_curvature_stable, тем самым формально фиксируя неполноту чисто числовой спецификации в ProcessManifold.v. _(specification-audit, process-manifold, counterexample, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Процессная реализация кусочно-плоских поверхностей через явное звёздное разбиение списков треугольников с рациональными углами: сохранение поточечных и суммарного угловых дефектов, конструктивное заземление sphere_manifold и flat_manifold из ProcessManifold и аудит несвязанности полей старой записи.
> _Caveat:_ Поверхности здесь чисто комбинаторно-угловые: длины рёбер, метрическое измельчение диаметра треугольников и топологические условия склейки замкнутого многообразия в tri_surface не моделируются.

