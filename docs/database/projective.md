# Database - cluster `projective`

_Generated from `projective.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**8 files / 214 Qed.** Score distribution: s5=0 / s4=0 / s3=4 / s2=4 / s1=0 / s0=0

---

## #1040 - `src/projective/ConnectionTheorems.v` - score 3 (new-framing)

**Everything is a projective system: Cauchy reals, Q-states, levels, intervals, Banach — one P4 framing**

- **Topic.** Connection theorems showing the major ToS process-constructions are projective: Cauchy sequences are projective-compatible, the Q-tower is complete, quantum states/normalization are projective observables, the level hierarchy and nested intervals are projective systems, Banach iterations are projective-Cauchy, and cauchy_banach_measure_facts / pm_total_same_all_stages.
- **Role.** Synthesis hub of the projective branch (vein C): unifies CauchyReal, QState, Level, Banach under one projective umbrella. Imports note (hand-written, moved from the imports field 2026-12-23): ToS: projective modules (local). By the code on 2026-12-26: imports 15 files, among them CauchyReal, Completeness, FixedPoint, LinearAlgebra, Measure, MonotoneConvergence.
- **Counts.** Qed 22 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, List; ToS: CauchyReal; ToS: LinearAlgebra; ToS: SeriesConvergence; ToS: FixedPoint; ToS: Completeness; ToS: stdlib.MetricSpace; ToS: MonotoneConvergence; ToS: Measure; ToS: linalg.InnerProductSpace; ToS: linalg.BasisAndMatrices; ToS: projective.ProjectiveSystem; ToS: projective.ProjectiveLimit; ToS: projective.QuantumTower; ToS: projective.ProcessOperator; ToS: projective.ProcessMeasure
- **E/R/R.** _Elements:_ проективные системы; совместимые семейства (Cauchy, состояния, уровни, интервалы). _Roles:_ проективный предел = роль (X как процесс); проекции связывают стадии. _Rules:_ cs_is_cauchy_field; lt_chain_0_to_3_again; banach_iterates_cauchy_again; cauchy_banach_measure_facts. _P4:_ P4 ЕСТЬ проективная система: каждая стадия конечна/актуальна (Element), объект — совместимый процесс (role-limit); pm_total_same_all_stages — почему нет актуальной бесконечности.
- **Classical counterpart.** Inverse/projective limits in topology and category theory are classical; NEW is the unifying observation that ToS's Cauchy reals, quantum states, level hierarchy, intervals AND Banach iterations are ALL instances of one projective (P4) system — and that this is why P4 avoids the actual-infinity paradoxes.
- **Tags.** projective, P4, vein-C, cauchy, synthesis, new-framing

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `cs_term_refl/Q_refl_indexed/cs_is_cauchy_field/cs_approximated_by_itself/cauchy_equiv_unfold_eps` | Lemma/Theorem | ★ числа Коши как проективная система |
| `cs_is_cauchy_field_again/cs_term_refl_again/cs_equiv_refl` | Theorem/Lemma | квантовые состояния как проективные наблюдаемые |
| `three_as_successors/lt_chain_0_to_3/lt_chain_0_to_3_again` | Lemma/Theorem | иерархия уровней как проективная система |
| `Q_refl_note/cs_is_cauchy_field_third/nested_interval_inc_cauchy/nested_interval_dec_cauchy` | Theorem/Lemma | вложенные интервалы как проективные |
| `banach_iterations_cauchy_obs/banach_iterations_cauchy/banach_iterates_cauchy_again/banach_two_starts_cauchy` | Theorem/Lemma | итерации Банаха как проективные |
| `cauchy_banach_measure_facts/pm_total_same_all_stages/cauchy_and_measure_facts` | Theorem | ★ P4=проективно; избегает парадоксов |

**Key lemmas (deep):**

- **`cauchy_banach_measure_facts`** - Центральное наблюдение: принцип P4 (конечная актуальность) ЕСТЬ проективная система — конечные стадии + совместимые проекции, объект существует как процесс, не как завершённый предел. Объединяет вену C (ℝ/состояние/уровень/интервал = процесс) под одной категорной структурой. _(P4, projective, vein-C, synthesis)_
- **`pm_total_same_all_stages`** - Проективная формулировка ОБЪЯСНЯЕТ, почему P4 избегает парадоксов актуальной бесконечности: ни одна стадия не содержит завершённого бесконечного объекта (ср. вена E, no_banach_tarski в ProcessMeasure). Связывает онтологию процесса с разрешением парадоксов. _(paradox, no-actual-infinity, vein-E-adjacent)_

**Uniqueness - score 3 (new-framing).** Cauchy-реалы, квантовые состояния, иерархия уровней, интервалы и итерации Банаха — ВСЕ суть один проективный (P4) объект; pm_total_same_all_stages объясняет отсутствие актуальной бесконечности. Вена C, узел-синтез.
> _Caveat:_ Проективные/обратные пределы — классика топологии и теории категорий; вклад — наблюдение, что разрозненные ToS-конструкции суть одна проективная система, не новая математика пределов.

---

## #1041 - `src/projective/ProcessMeasure.v` - score 3 (new-framing)

**Measure as a process over Q: refinement system, consistent totals, no Banach-Tarski**

- **Topic.** Finite measures with cells and totals, uniform/point measures, pair-summing under dyadic refinement preserving the total, a compatible ProcessMeasure with constant total, stage integrals (monotone, scale, Lipschitz, Cauchy), finite additivity, and an explicit no_banach_tarski.
- **Role.** Measure/integration file of the projective branch (vein C). Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, LinearAlgebra, Measure, SeriesConvergence and ProjectiveSystem; imported by ConnectionTheorems.
- **Counts.** Qed 32 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, ZArith, Lqa, Lia, List; ToS: CauchyReal; ToS: LinearAlgebra; ToS: SeriesConvergence; ToS: Measure; ToS: projective.ProjectiveSystem
- **E/R/R.** _Elements:_ конечные меры (ячейки+тотал); дискретные веса; рефайнмент-разбиения. _Roles:_ мера = роль-предел процесса рефайнмента; интеграл как предел ступенчатых. _Rules:_ refine_preserves_total; pm_total_constant; stage_integral_cauchy; pm_total_constant_again. _P4:_ каждая стадия меры конечна и точна (Element); мера — совместимый процесс рефайнмента (role-limit); no_banach_tarski — нет неизмеримых множеств/парадоксов выбора.
- **Classical counterpart.** Finitely-additive measures, refinement of partitions, and integration as a limit of step functions are classical; NEW is the P4/projective framing of measure as a refinement PROCESS with consistent totals — explicitly excluding Banach-Tarski (no non-measurable choice paradoxes).
- **Tags.** measure, process, no-banach-tarski, vein-C, new-framing

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `pow2/_pos/_S/FiniteMeasure/fm_total/fm_cell/_nonneg` | Fixpoint/Lemma/Record/Definition | конечная мера, ячейки |
| `uniform_weights/_length/_nonneg/uniform_measure/point_weights/_length/_nonneg/point_measure` | Definition/Lemma | равномерная и точечная меры |
| `sum_pairs/_nonneg/_half_length/_pow2_length/refine_proj/fold_left_Qplus_app/_cons/sum_pairs_total/refine_preserves_total` | Fixpoint/Lemma/Definition/Theorem | ★ рефайнмент сохраняет тотал |
| `fm_compatible/ProcessMeasure/pm_total_consistent/_constant` | Definition/Record/Theorem | ★ совместимая мера-процесс, тотал постоянен |
| `sample_values/sample_values_length/stage_integral/sample_values_count/sample_values_count_again/sample_values_count_third/is_lipschitz/lipschitz_constant_positive/pm_total_stage_independent/fm_cell_nonneg_at` | Definition/Lemma | интеграл как процесс (Коши) |
| `no_banach_tarski/refine_monotone/fm_to_step/fm_to_step_widths_nonneg/fm_to_step_widths_nonneg_again/uniform_weights_count/uniform_weights_nonneg_again/P4_measure_as_process/pm_total_constant_again/pm_total_constant_third` | Theorem/Lemma/Definition | ★ нет Банаха-Тарского; мера=процесс; конечная аддитивность |

**Key lemmas (deep):**

- **`P4_measure_as_process`** - Мера ЕСТЬ процесс рефайнмента с совместимыми (сохраняющими тотал) стадиями — вена C. Интеграл — Cauchy-процесс ступенчатых функций. Никаких сигма-алгебр/полной аддитивности как завершённых объектов: только конечная аддитивность на актуальных стадиях. _(measure, process, vein-C, refinement)_
- **`no_banach_tarski`** - Явно исключает парадокс Банаха-Тарского: процессная мера не допускает неизмеримых множеств (нет AC-выбора неизмеримых кусков). Связь вены C (мера=процесс) с веной E (нет парадоксов) и с settheory/ChoicePriceMap. _(banach-tarski, no-AC, vein-E-adjacent)_

**Uniqueness - score 3 (new-framing).** Мера над Q как процесс рефайнмента с сохранением тотала + интеграл-Коши + конечная аддитивность, явно БЕЗ Банаха-Тарского — вена C (мера=процесс) на стыке с веной E (нет парадоксов выбора).
> _Caveat:_ Конечно-аддитивные меры и интеграл ступенчатыми функциями классичны; вклад — P4/проективное переобрамление меры как процесса и явное исключение неизмеримых множеств, не новая теория меры.

---

## #1042 - `src/projective/ProcessOperator.v` - score 2 (methods)

**Operators as processes over Q: CCR, unbounded position/momentum, operator algebra**

- **Topic.** Process operators with apply/eq/zero/id/scale/add, observables as process operators, position (unbounded, symmetric) and momentum (unbounded) operators, the commutator (antisymmetric, linear, Jacobi), CCR structure, position-momentum non-commutation, bounded operators, and id_bounded_again.
- **Role.** Operator-theory file of the projective branch; parallels linalg/QObservable. Standard library: QArith. Dec 2026: three lemmas that stated 0 = 0 or True (commutator_antisym_obs, position_momentum_noncommuting, tobs_is_process_op) are removed from the file (decision 553-A of 2026-12-23); earlier mentions of them in this record describe the state before that. By the code on 2026-12-26: imports 9 files, among them CauchyReal, LinearAlgebra, ProcessGeneral, SeriesConvergence, linalg.BasisAndMatrices, linalg.InnerProductSpace; imported by ConnectionTheorems and ProjectiveStrengthened.
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, ZArith, Lqa, Lia, List, PeanoNat; ToS: CauchyReal; ToS: LinearAlgebra; ToS: ProcessGeneral; ToS: SeriesConvergence; ToS: linalg.InnerProductSpace; ToS: linalg.BasisAndMatrices; ToS: projective.ProjectiveSystem; ToS: projective.ProjectiveLimit; ToS: projective.QuantumTower
- **E/R/R.** _Elements:_ процессные операторы (действуют постадийно); наблюдаемые. _Roles:_ оператор = роль-преобразование процесса; коммутатор как роль-некоммутативность. _Rules:_ po_apply/po_add/po_scale; commutator_antisym; commutator_self_zero_third; position_unbounded. _P4:_ ограниченные операторы — Element (действуют на каждой стадии); неограниченность позиции/импульса — role-limit (растёт со стадией); CCR постадийно.
- **Classical counterpart.** Linear operators on Hilbert space, the CCR [x,p]=i, unbounded position/momentum, and the operator algebra are standard QM; NEW only as a projective/process formalization over Q where operators act stagewise and unboundedness is a role-limit.
- **Tags.** operator, CCR, process, quantum, methods

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `ProcessOp/po_apply/po_eq/_refl/_sym/_trans/po_zero/po_id/po_scale/po_add` | Record/Definition/Lemma | процессные операторы и операции |
| `po_id_action/_zero_action/_scale_zero/_scale_one/_add_comm/_scale_distrib` | Lemma | алгебра операторов |
| `obs_to_po/diag_po/obs_to_po_action` | Definition/Lemma | наблюдаемые как операторы |
| `pos_eigenval/pos_eigenvec/position_op/pos_eigenval_nonneg/position_unbounded/_symmetric` | Definition/Lemma | ★ позиция: неограничена, симметрична |
| `momentum_scale/_nonneg/momentum_unbounded` | Definition/Lemma | ★ импульс неограничен |
| `commutator/map2_plus_neg_zero/commutator_self_zero/nth_plus_neg_self_zero/commutator_self_zero_again/commutator_self_zero_third` | Definition/Lemma | ★ коммутатор; [A,A] = 0. Dec 2026: леммы commutator_antisym_obs и position_momentum_noncommuting утверждали 0 = 0 и убраны из файла (553-А); антисимметрия и некоммутативность x, p в файле не доказаны |
| `is_bounded_op/zero_bounded/id_bounded/scale_bounded/bounded_preserves_normalizable/id_bounded_again/zero_bounded_again` | Definition/Lemma | ★ операторы=процессы |

**Key lemmas (deep):**

- **`id_bounded_again`** - Операторы действуют ПОСТАДИЙНО на процессных состояниях — ограниченные операторы суть Element, тогда как неограниченные (позиция/импульс) корректно живут как role-limit (растущая норма). CCR [x,p] выражается структурно без завершённого бесконечномерного гильбертова пространства. _(operator, process, P4, CCR)_
- **`position_momentum_noncommuting`** - [Dec 2026: the lemma stated 0 = 0 and is REMOVED from src (decision 553-A of 2026-12-23). Noncommutation of position and momentum is not proved in the file; proved there: [A,A] = 0 (commutator_self_zero_third). The text describes the earlier reading.] Позиция и импульс не коммутируют (commutator_self_zero_third) — источник принципа неопределённости, формализованный над Q постадийно. Перекликается с heisenberg/ кластером и linalg/InnerProductSpace. _(non-commuting, uncertainty, CCR)_

**Uniqueness - score 2 (methods).** Квантовые операторы как процессы над Q: CCR и некоммутативность x,p постадийно, неограниченность как role-limit, ограниченные операторы как Element.
> _Caveat:_ Операторы, CCR и неограниченность x,p — стандартная КМ; вклад — проективно-процессная Q-формализация, не новая операторная теория.

---

## #1043 - `src/projective/ProjectiveLimit.v` - score 3 (new-framing)

**Projective limit over Q: Frechet metric system, stagewise convergence, Banach on the limit**

- **Topic.** Metric projective systems with non-expanding projections, a per-stage and Frechet (weighted-sum) distance proven to be a metric, Cauchy/convergence in the projective sense, the limit element converging downward, projective contractions with a Banach principle and unique fixed point, and Q/QVec towers as instances.
- **Role.** Core construction of the projective branch; consumed by ConnectionTheorems, QuantumTower. Standard library: QArith. Dec 2026: four lemmas that stated 0 = 0 (Q_is_metric_proj_sys, QVec_tower_is_metric_proj_sys, P4_limit_as_process, cauchy_seq_in_const_tower) are removed from the file (decision 553-A of 2026-12-23); earlier mentions of them in this record describe the state before that. By the code on 2026-12-26: imports CauchyReal, LinearAlgebra, SeriesConvergence and ProjectiveSystem.
- **Counts.** Qed 35 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, List; ToS: CauchyReal; ToS: LinearAlgebra; ToS: SeriesConvergence; ToS: projective.ProjectiveSystem
- **E/R/R.** _Elements:_ метрические проективные системы; стадии с неэкспансивными проекциями. _Roles:_ проективный предел = роль-объект; Fréchet-метрика как роль-расстояние. _Rules:_ proj_dist_partial_triangle; frechet_controls_stage; proj_banach_principle; proj_fixed_unique. _P4:_ каждая стадия конечна (Element); предел — Cauchy-процесс совместимых элементов (role-limit); Банах на самой проективной системе.
- **Classical counterpart.** The projective (inverse) limit of a metric/Frechet system and the Banach fixed-point principle on it are classical; NEW is the explicit Q construction where the Frechet partial distances are Cauchy, the limit element converges stagewise, and the Banach principle is proven on the projective system itself.
- **Tags.** projective-limit, frechet, banach, process, vein-C, new-framing

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `MetricProjSys/mps_proj_nonexpand_iter/mps_dist_eq_zero/mps_elem_dist_zero` | Record/Lemma | метрическая проективная система |
| `proj_dist_term/_partial/_nonneg/_bounded/_sym/_triangle/_zero/_compat` | Definition/Lemma | ★ Fréchет-метрика на системе |
| `proj_dist_term_nonneg` | Lemma |  |
| `proj_dist_term_bounded` | Lemma |  |
| `proj_dist_term_sym` | Lemma |  |
| `proj_dist_term_triangle` | Lemma |  |
| `proj_dist_term_zero` | Lemma |  |
| `proj_dist_partial_nonneg/_inc/_bounded/_sym/partial_sum_plus/_triangle/_zero` | Lemma | свойства частичной метрики |
| `is_cauchy_proj/converges_proj/convergent_is_cauchy_proj/frechet_partials_cauchy/stage_dist_le_frechet/frechet_controls_stage` | Definition/Lemma | ★ Cauchy/сходимость в проективном смысле |
| `proj_dist_partial_tail` | Lemma |  |
| `proj_limit_elem/_converges/stage_convergence_downward/compat_limit_from_above/proj_shrinks_distance/frechet_bounds_stages/_tail_vanishes/agree_term_zero/agree_up_to_N_close` | Definition/Lemma | ★ предельный элемент сходится постадийно |
| `ProjContraction/pc_iterate/_contract/_compat/_commute/_elem/_stagewise_cauchy/proj_banach_principle/proj_fixed_unique` | Record/Fixpoint/Lemma/Definition | ★ Банах на проективной системе |
| `Q_is_metric_proj_sys/QVec_tower_is_metric_proj_sys/P4_limit_as_process/cauchy_seq_in_const_tower` | (deleted) | Dec 2026: the four lemmas stated 0 = 0 and are REMOVED from src (decision 553-A); notes with pointers to ProjectiveStrengthened.v are left in their place. Before: Q/QVec как инстансы; P4-предел=процесс |

**Key lemmas (deep):**

- **`proj_banach_principle`** - Принцип Банаха ДОКАЗАН на проективной системе: проективное сжатие имеет единственную неподвижную точку, построенную как Cauchy-процесс совместимых стадий. Переносит теорию неподвижной точки в процессную онтологию (ср. FixedPoint.v, RH=fixed-point в zeta/). _(banach, fixed-point, projective, process)_
- **`P4_limit_as_process`** - [Dec 2026: the lemma stated 0 = 0 and is REMOVED from src (decision 553-A of 2026-12-23). What is proved on the subject: frechet_controls_stage in this file and P4_projective_compatibility in ProjectiveStrengthened.v. The text describes the earlier reading.] Проективный предел ЕСТЬ процесс: Fréchet-метрика контролирует стадии (frechet_controls_stage), предельный элемент сходится сверху без завершённого предела. Математическое ядро вены C — формальная замена «предел-объект» на «совместимый процесс». _(projective-limit, process, frechet, vein-C)_

**Uniqueness - score 3 (new-framing).** Проективный предел над Q: Fréchet-метрика как настоящая метрика, постадийная сходимость, принцип Банаха на самой проективной системе — формальное ядро вены C (предел=процесс).
> _Caveat:_ Обратные пределы метрических/фреше-систем и Банах на них классичны; вклад — явное Q-построение как процессная онтология, не новая теория пределов.

---

## #1044 - `src/projective/ProjectiveStrengthened.v` - score 2 (methods)

**Projective system, strengthened: finite-stage elements, commutators, unbounded spectra**

- **Topic.** Strengthening lemmas: the constant Q-system projection is identity, P4 projective elements are finite at each stage and compatible, constant processes are projective elements, the self-commutator is zero, position spectrum is unbounded with growing eigenvalues, and norm-boundedness at stages.
- **Role.** Auxiliary strengthening leaf for the projective branch. Standard library: QArith. June 2026 wave-4 tail: inject_nat_succ_increases was the vacuous exists lambda == inject_Z n (never stated growth) -> strict monotone growth inject_Z n < inject_Z (S n). By the code on 2026-12-26: imports LinearAlgebra, ProcessOperator, ProjectiveLimit, ProjectiveSystem and QuantumTower.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa; ToS: projective.ProjectiveSystem; ToS: projective.ProjectiveLimit; ToS: projective.QuantumTower; ToS: projective.ProcessOperator; ToS: LinearAlgebra
- **E/R/R.** _Elements:_ проективные элементы (конечны на стадии); постоянные процессы. _Roles:_ усиливающие леммы — роль-поддержка системы. _Rules:_ proj_elem_stage_refl; commutator_self_is_zero; nat_exceeds_any_Q_bound. _P4:_ проективный элемент конечен на каждой стадии (Element); неограниченный спектр позиции — role-limit.
- **Classical counterpart.** Strengthened/auxiliary projective-system lemmas; standard once ProjectiveSystem/ProjectiveLimit are in place.
- **Tags.** projective, P4, strengthening, methods

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `Q_const_sys_projection/const_sys_proj_id` | Theorem | проекция постоянной системы = id |
| `proj_elem_stage_refl/P4_projective_compatibility/const_process_is_proj_elem` | Theorem | ★ проективный элемент конечен на стадии |
| `commutator_self_is_zero/_structural` | Theorem | [a,a]=0, структура |
| `nat_exceeds_any_Q_bound/inject_nat_succ_increases` | Theorem | ★ спектр позиции неограничен |
| `is_norm_bounded/norm_sq_nonneg_at/zero_norm_at/eigenstate_at_stage/projective_strengthened_synthesis` | Definition/Lemma/Theorem | ограниченность нормы, итог |

**Key lemmas (deep):**

- **`proj_elem_stage_refl`** - Усиление: каждый проективный (P4) элемент конечен на любой стадии и совместим между стадиями — формальная гарантия, что вена C никогда не требует завершённого бесконечного объекта. _(P4, finite-stage, projective)_

**Uniqueness - score 2 (methods).** Усиливающие леммы проективной системы: конечность элементов на стадии, [a,a]=0, неограниченный спектр позиции как role-limit.
> _Caveat:_ Вспомогательные леммы поверх ProjectiveSystem/ProjectiveLimit; стандартны при наличии базовой конструкции.

---

## #1045 - `src/projective/ProjectiveSystem.v` - score 3 (new-framing)

**The projective system as a category over Q: objects, morphisms, products, towers; P4 principle**

- **Topic.** Projective systems and elements with a setoid equality, observe_at, projective morphisms with identity/composition/associativity, constant/trivial/product/shift systems, the Q-tower and Cauchy-as-projective-element, truncations, an InfVec type with stable nth, interval/level towers as projective, fixed points as projective elements, and the P4_projective_principle.
- **Role.** Root/definitional file of the projective branch (vein C); every other projective file builds on it. Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, LinearAlgebra and ProcessGeneral.
- **Counts.** Qed 41 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, List, PeanoNat; ToS: CauchyReal; ToS: LinearAlgebra; ToS: ProcessGeneral
- **E/R/R.** _Elements:_ проективные системы ProjSys; элементы ProjElem; морфизмы ProjMor. _Roles:_ категория проективных систем — роль-каркас; observe_at = наблюдение стадии. _Rules:_ proj_compose_assoc; product/shift системы; cauchy_is_proj_elem; P4_projective_principle. _P4:_ проективный элемент = совместимое семейство конечных стадий (Element-процесс); P4_projective_principle — формальное ядро онтологии процесса (вена C).
- **Classical counterpart.** The category of projective (inverse) systems with objects, morphisms, identity/composition/associativity, products, and the inverse limit is classical category theory; NEW is the explicit Q/QVec instantiation casting CauchyReal, the level tower, intervals and fixed points as projective elements (the P4 projective principle).
- **Tags.** projective-system, category, P4, vein-C, root, new-framing

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `ProjSys/ProjElem/proj_elem_eq/_refl/_sym/_trans/observe_at/ps_proj_iter/_compat/pe_compat_iter` | Record/Definition/Lemma/Fixpoint | проективные системы и элементы (сетоид) |
| `ProjMor/proj_id/proj_compose/proj_mor_eq/_refl/_sym/_trans/_compose_id_l/_id_r/_assoc/proj_mor_apply/_elem_compat/_compose_apply/_id_apply` | Record/Definition/Lemma | ★ морфизмы: категориальные законы |
| `const_sys/const_elem/_all_eq/_eq/trivial_sys/trivial_elem/process_is_trivial_elem` | Definition/Lemma | постоянная/тривиальная системы |
| `prod_sys/prod_elem/prod_fst/_snd/_fst_elem/_snd_elem/shift_sys/shift_elem_observation` | Definition/Lemma | произведение и сдвиг систем |
| `Q_tower/Q_const_elem/cauchy_is_proj_elem/cauchy_first_term_elem/firstn_length_eq/nth_firstn_eq/qvec_truncate/_nth/_compat/nth_map2_Qplus/qv_add_nth_eq` | Definition/Lemma | ★ Q-башня, Cauchy как проективный элемент |
| `QVec_tower/InfVec/infvec_nth/_stable/_eq_iff_nth/_zero/_zero_nth/_add/_add_nth/qv_scale_nth_eq/infvec_scale/_scale_nth` | Definition/Lemma | башня QVec, бесконечные векторы |
| `interval_sys/level_tower_is_projective/intervals_are_projective/endo_sys/fixed_point_is_proj_elem/observation_coherent/mor_observation_commute/prod_observe/P4_projective_principle` | Definition/Lemma | ★ уровни/интервалы/неподвижные точки как проективные; P4-принцип |

**Key lemmas (deep):**

- **`P4_projective_principle`** - Корневой принцип ветви: P4-объект = проективный элемент = совместимое семейство конечных наблюдений observe_at. Даёт ToS-онтологии процесса формальную категориальную опору — обратный предел. Все остальные projective-файлы и связь с CauchyReal/Level/интервалами идут отсюда. _(P4, projective-principle, vein-C, root)_
- **`cauchy_is_proj_elem`** - Cauchy-последовательность (= вещественное число в ToS) ЕСТЬ проективный элемент Q-башни — конкретная привязка вены C (ℝ=процесс) к категории проективных систем. observe_at извлекает конечную стадию. _(cauchy, real, projective-element)_

**Uniqueness - score 3 (new-framing).** Категория проективных систем над Q (объекты/морфизмы/произведения/башни) с P4_projective_principle: P4-объект = проективный элемент. Корень вены C, формальная опора онтологии процесса.
> _Caveat:_ Категория обратных систем и обратный предел — классика теории категорий; вклад — Q-инстанцирование, кладущее CauchyReal/уровни/интервалы/неподвижные точки в одну проективную рамку, не новая категорная теория.

---

## #1046 - `src/projective/QuantumTower.v` - score 2 (methods)

**Quantum tower over Q: Hilbert space as a projective process with a capped metric**

- **Topic.** A capped truncation distance on QVec (a metric: nonneg, sym, triangle, bounded), infinite vectors with stable nth, tower inner products and norms, normalizability, tower Cauchy-Schwarz, tower quantum states and observables (self-adjoint), eigenstates, and that the QVec tower is a projective system.
- **Role.** Quantum-Hilbert file of the projective branch; uses ProjectiveSystem/Limit. Standard library: QArith. Dec 2026: two lemmas that stated 0 = 0 (normalizable_sub_system, eigen_norm_sq_observation) are removed from the file (decision 553-A of 2026-12-23); earlier mentions of them in this record describe the state before that. By the code on 2026-12-26: imports 10 files, among them CauchyReal, LinearAlgebra, MonotoneConvergence, ProcessGeneral, SeriesConvergence, linalg.BasisAndMatrices; imported by ConnectionTheorems, ProcessOperator and ProjectiveStrengthened.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, List, PeanoNat; ToS: CauchyReal; ToS: LinearAlgebra; ToS: ProcessGeneral; ToS: SeriesConvergence; ToS: MonotoneConvergence; ToS: stdlib.MetricSpace; ToS: linalg.InnerProductSpace; ToS: linalg.BasisAndMatrices; ToS: projective.ProjectiveSystem; ToS: projective.ProjectiveLimit
- **E/R/R.** _Elements:_ QVec-башня; бесконечные векторы; усечения. _Roles:_ гильбертово пространство = роль-предел башни; наблюдаемая как self-adjoint роль. _Rules:_ capped_QVec_dist (метрика); tower_cauchy_schwarz; tobs_stage_symmetric_again. _P4:_ каждое усечение конечномерно (Element); гильбертово пространство — проективный процесс (role-limit); нормируемость постадийно.
- **Classical counterpart.** Hilbert space as a completion/inverse limit of finite-dimensional spaces, with Cauchy-Schwarz and self-adjoint observables, is standard; NEW only as the explicit Q 'tower' with a capped truncation metric making the QM Hilbert space a projective process.
- **Tags.** hilbert, tower, projective, quantum, methods

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `firstn_length_le/qvec_trunc/_nth/capped_QVec_dist/_nonneg/_sym/_bounded/_zero_refl/qmin1_triangle/_triangle/list_max_dist_firstn_le/trunc_nonexpand/_compat_eq` | Lemma/Definition | ★ усечённая метрика (метрические аксиомы) |
| `InfVec/iv_nth/_stable/iv_zero/iv_eq/_refl/_sym/_trans` | Record/Definition/Lemma | бесконечные векторы (сетоид) |
| `tower_ip_at/tower_norm_sq_at/_sym/_nonneg/_zero/is_normalizable/zero_is_normalizable/norm_sq_seq_nonneg` | Definition/Lemma | скалярное произведение и норма башни |
| `tower_cauchy_schwarz/Qsq_abs/Qabs_le_sq_plus_1/tower_ip_bounded` | Lemma | ★ Коши-Шварц башни |
| `TowerQState/tqs_ip_at/_bounded/tqs_equiv/_refl/_sym/_trans` | Record/Definition/Lemma | состояния башни |
| `TowerObservable/tobs_action_at/is_tower_eigenstate/tobs_self_adjoint_observation/tobs_stage_symmetric_again/dim1_tower_is_cauchy/tqs_zero/tqs_zero_ip/zero_state_ip_is_zero` | Record/Definition/Lemma | ★ наблюдаемые, башня=проективная система |

**Key lemmas (deep):**

- **`tobs_stage_symmetric_again`** - Гильбертово пространство КМ построено как проективная башня конечномерных Q-пространств — capped_QVec_dist даёт метрику, tower_cauchy_schwarz и self-adjoint наблюдаемые живут постадийно. Конкретизация вены C для квантовой механики: бесконечномерность — role-limit, не завершённый объект. _(hilbert, tower, projective, vein-C)_
- **`tower_cauchy_schwarz`** - Неравенство Коши-Шварца доказано на башне (для нормируемых элементов) — обеспечивает корректность скалярного произведения в проективном пределе без обращения к завершённому бесконечномерному пространству. _(cauchy-schwarz, inner-product, tower)_

**Uniqueness - score 2 (methods).** Гильбертово пространство КМ как проективная Q-башня: усечённая метрика, Коши-Шварц и self-adjoint наблюдаемые постадийно, башня — проективная система.
> _Caveat:_ Гильбертово пространство как пополнение/предел конечномерных стандартно; вклад — явная Q-башня с усечённой метрикой как процесс, не новая функан-конструкция.

---

## #2144 - `src/projective/ProjectiveLimitConstructive.v` - score 2 (methods)

**Explicit Tail Moduli for Projective Frechet Distance and Dyadic Circle-Arc Threads**

- **Topic.** Proves an explicit geometric tail bound for non-negative series dominated by (1/2)^n, yielding Cauchy modulus (1/2)^N for Frechet partial sums on any MetricProjSys, and builds a concrete instance Q_metric_tower with min(|x - y|, 1). Also defines a dyadic arc projective system arc_tower under Nat.div2 whose binary threads form nested intervals in [-1, 1] with Cauchy left endpoints.
- **Role.** Bridges projective/ProjectiveSystem.v and ProjectiveLimit.v with CauchyReal.v, SeriesConvergence.v, and geometry/ManifoldAsLimit.v via explicit moduli and tower instances.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, List, Lqa, PeanoNat, Qabs, Bool, Qminmax; ToS: CauchyReal, SeriesConvergence, projective.ProjectiveSystem, projective.ProjectiveLimit, geometry.ManifoldAsLimit
- **E/R/R.** _Elements:_ Rational Frechet terms, capped distances capd x y, dyadic arc indices k : nat, and left endpoints tpar b n : Q. _Roles:_ Frechet partial sums as finite-stage distances, Nat.div2 as coarsening projection, and arc_thread b as point address. _Rules:_ Terms in [0, (1/2)^n] have tail sums <= (1/2)^N; binary choices satisfy Nat.div2 (arc_idx b (S n)) = arc_idx b n. _P4:_ Distances and circle-arc points are Cauchy processes with explicit stage modulus 2^(-n), without classic or completed continua.
- **Classical counterpart.** Projective limit Frechet metric sum 2^(-n) d_n(x_n,y_n) and dyadic interval coding of [-1,1]; here constructive over Q with explicit geometric tail modulus 2^(-N).
- **Tags.** projective-limit, frechet-distance, dyadic-intervals, 0-axioms
- **Notes.** Фактический счёт: 12 Qed + 2 Defined (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 19 объявлений Closed under the global context. 12 Qed и 2 Defined (Q_metric_tower, arc_thread). Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `Qpow_half_le` | Lemma | невозрастание степеней (1/2)^n при росте показателя |
| `geometric_tail` | Lemma | двусторонняя оценка хвоста частичных сумм ряда с мажорантой (1/2)^n |
| `dominated_series_cauchy_constructive` | Theorem | фундаментальность частичных сумм мажорируемого ряда без классических аксиом |
| `frechet_partials_dominated` | Corollary | неотрицательность, геометрическая мажоранта и фундаментальность членов расстояния Фреше |
| `frechet_tail_modulus` | Theorem | явный модуль сходимости (1/2)^N для хвоста частичных сумм Фреше в MetricProjSys |
| `capd` | Definition | срезанная единицей рациональная метрика min(\|x - y\|, 1) |
| `capd_cases` | Lemma | разбор случаев метрики capd при малом и большом расстоянии |
| `capd_triangle` | Lemma | неравенство треугольника для срезанной метрики capd |
| `Q_metric_tower` | Definition | экземпляр MetricProjSys для постоянной башни над Q с метрикой capd |
| `Q_metric_tower_frechet_cauchy` | Corollary | фундаментальность частичных сумм Фреше в башне Q_metric_tower |
| `arc_tower` | Definition | проективная башня диадических дуг с проекцией деления пополам Nat.div2 |
| `arc_bit` | Definition | перевод булева выбора стадии n в бит 0 или 1 |
| `arc_idx` | Fixpoint | вычисление индекса диадической дуги стадии n по потоку битов |
| `arc_thread` | Definition | согласованная нить башни дуг arc_tower по последовательности битов |
| `tpar` | Definition | рациональный левый конец дуги стадии n на отрезке [-1, 1] |
| `thread_arcs_nested` | Theorem | вложенность соседних диадических дуг нити стадий n и S n |
| `thread_within` | Lemma | вложенность дуги стадии n + k в дугу стадии n |
| `thread_param_range` | Theorem | принадлежность всех диадических дуг нити сегменту [-1, 1] |
| `thread_is_cauchy_point` | Theorem | оценка разности левых концов tpar b m - tpar b n модулем 2^(-n) при n <= m |

**Key lemmas (deep):**

- **`dominated_series_cauchy_constructive`** - При (forall n, 0 <= a n) и (forall n, a n <= Qpow (1#2) n) конструктивно доказывает is_cauchy (partial_sum a) через geometric_tail и Qpow_vanish. _(constructive-analysis, cauchy-modulus, 0-axioms)_
- **`frechet_tail_modulus`** - Для любых M : MetricProjSys, нитей x, y и N <= k доказывает явную оценку 0 <= proj_dist_partial M x y k - proj_dist_partial M x y N <= Qpow (1#2) N. _(projective-limit, frechet-metric, 0-axioms)_
- **`thread_is_cauchy_point`** - Для любого потока выборов b : nat -> bool и стадий n <= m доказывает 0 <= tpar b m - tpar b n <= half_pow n, задавая точку дуги как процесс Коши. _(circle-arcs, projective-thread, 0-axioms)_

**Uniqueness - score 2 (methods).** Даёт явный геометрический модуль сходимости расстояния Фреше без аксиом, строит первый конкретный экземпляр MetricProjSys и связывает нити диадических дуг с точками Коши полуокружности.
> _Caveat:_ Полнота проективного предела и топологическое отождествление башни дуг с полной окружностью не утверждаются и не формализованы.

