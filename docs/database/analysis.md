# Database - cluster `analysis`

_Generated from `analysis.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**51 files / 1047 Qed.** Score distribution: s5=0 / s4=1 / s3=11 / s2=20 / s1=19 / s0=0

---

## #16 - `src/analysis/WavePropagation.v` - score 2 (methods)

**Discrete chain wave equation as oscillation+coupling: causal impulse propagation over Q**

- **Topic.** Defines the 1D leapfrog wave step on a finite chain and shows by exact Q computation that an impulse spreads to its neighbour, the wavefront is causal (further vertices stay at rest one step), zero coupling kills propagation, and larger coupling transfers more.
- **Role.** Second file of the acoustics chain (oscillation -> coupling -> propagation). Self-contained over Q (no ToS imports). Reused by VibrationSynthesis (wave_step appears in vibration_wave_connection and the grand synthesis). By the code on 2027-01-01: VibrationSynthesis.v, LatticeFieldEquations.v, named in this record, were removed from the repository on 2027-01-01 with the physics branch; no file imports this one now.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Lia ZArith PeanoNat Lqa
- **E/R/R.** _Elements:_ wave_step, импульс-отклик, фронт волны — конкретные рациональные значения на цепочке из 4 вершин (P4: конечная решётка). _Roles:_ колебание (роль одной вершины) + связь с соседями (роль ребра графа) -> бегущая волна; коэффициент связи c^2 = роль скорости. _Rules:_ delta(v,t+1)=(2-2c^2)*delta(v,t)+c^2*(сосед_лев+сосед_прав)-delta(v,t-1) (= Клейн-Гордон m=0); c^2=0 -> нет переноса. _P4:_ осциллятор один -> вибрация (не звук); связанные осцилляторы на конечном графе -> волна, которая бежит; фронт причинный (за один шаг возмущение доходит только до соседа). Всё на конечной решётке, точные Q-значения.
- **Classical counterpart.** The discrete (leapfrog) wave equation on a 1D chain — equivalently the massless Klein-Gordon / lattice field equation — with finite propagation speed (causal wavefront) and an energy density; all standard numerical wave physics. NEW is only its presentation as 'oscillation + coupling = sound' in the E/R/R chain.
- **Tags.** acoustics, wave-equation, klein-gordon, lattice, causality, methods, P4
- **Notes.** STATUS header says 12 Qed; actual Qed. count = 13 (drift). 0 Admitted, 0 own axioms/Parameters. Файл перенесён 24.12.2026 из src/acoustics/ в src/analysis/ (ответ автора на вопрос 622-А): по формулировкам это шаг разностной схемы волнового уравнения на цепочке и числовые примеры; имена и формулировки прежние.

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `wave_step` | Definition | лип-фрог шаг волнового уравнения на цепочке (с краевыми условиями) |
| `impulse` | Definition | начальный импульс: 1 в v=0, иначе 0 |
| `zero_field` | Definition | нулевое поле (предыдущий слой в покое) |
| `wave_v0` | Lemma | источник v=0 после шага = 3/2 |
| `wave_v1` | Lemma | сосед v=1 после шага = 1/4 (возмущение дошло) |
| `impulse_propagates` | Lemma | ★ возмущение доходит до соседа (0 < wave_step ... 1) |
| `wavefront_causal` | Lemma | ★ v=2 ещё в покое за один шаг (причинность фронта) |
| `wavefront_causal_3` | Lemma | v=3 тоже в покое (фронт не обгоняет) |
| `no_coupling_no_propagation` | Lemma | ★ c^2=0 -> сосед остаётся 0 (нет переноса) |
| `no_coupling_source_stays` | Lemma | c^2=0 -> источник = 2 (стоит на месте, без затухания) |
| `energy_density` | Definition | плотность энергии (кинетическая + связь-потенциальная) |
| `energy_at_source` | Lemma | энергия у источника после импульса = 5/8 |
| `energy_zero_ahead` | Lemma | энергия впереди фронта = 0 (волна ещё не дошла) |
| `wave_v1_fast` | Lemma | c^2=1/2: сосед = 1/2 (быстрее) |
| `fast_propagation` | Lemma | c^2=1/2: 0 < перенос к соседу |
| `faster_coupling_more_transfer` | Lemma | ★ большая связь -> больше энергии соседу (1/4 < 1/2) |
| `wave_propagation_synthesis` | Theorem | ★ синтез: распространение + причинность + нет-связи-нет-волны + энергия + скорость |

**Key lemmas (deep):**

- **`wavefront_causal`** - Машинная причинность: за один шаг импульс из v=0 доходит до v=1, но v=2 строго остаётся 0 (vm_compute, точное Q). Это конечно-разностная конечная скорость распространения (домен зависимости лип-фрог-схемы) — корректность 'волна бежит, а не телепортируется'. Классически известно для дискретного волнового уравнения; ценность здесь — явная демонстрация на инстансе в составе цепочки 'колебание+связь=звук'. _(causality, wavefront, finite-speed)_
- **`no_coupling_no_propagation`** - Контрастная пара: при c^2=0 сосед остаётся 0 (нет переноса), при c^2>0 — переносится; faster_coupling_more_transfer ранжирует перенос по величине связи. Это формализует тезис 'волна = колебание + СВЯЗЬ': без связи каждая вершина колеблется отдельно (вибрация), со связью рождается распространение (звук). Стандартная физика решётки, на точных Q-инстансах. _(coupling, propagation, contrast)_

**Uniqueness - score 2 (methods).** Дискретное волновое уравнение на цепочке как 'колебание + связь = распространение', с точной рациональной проверкой причинного фронта, отсутствия переноса без связи и монотонности переноса по связи.
> _Caveat:_ Дискретное волновое уравнение = безмассовый Клейн-Гордон / решёточное поле — полностью классично (та же схема, что LatticeFieldEquations.v, как отмечает заголовок); новизна только в обрамлении и в 0-аксиомной Q-формализации на единичных инстансах. DRIFT: заголовок STATUS заявляет 12 Qed, фактически 13.

---

## #29 - `src/analysis/BolzanoWeierstrass.v` - score 4 (synthesis+observation)

**Bolzano-Weierstrass without Dependent Choice: deterministic bisection (vein B)**

- **Topic.** A bounded sequence's cluster point is built by a deterministic bisection state machine (bw_step/bw_iter: always take the half with infinitely many terms), giving nested intervals whose endpoints are Cauchy; the limit is a cluster point. Monotone-bounded and decreasing-bounded Cauchy as corollaries.
- **Role.** Vein B FLAGSHIP (no-DC selection). The strongest no-AC result in the repo (per uniqueness-map). Uses classic only for the pigeonhole (infinitely_many_in), NOT for the subsequence. Imports note (hand-written, moved from the imports field 2026-12-23): CauchySeq (CauchyReal).
- **Counts.** Qed 32 / Admitted 0 / axioms 2
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat, Classical_Pred_Type; ToS: ToS_Axioms; ToS: Archimedean_ERR; ToS: CauchyReal; ToS: Completeness; ToS: MonotoneConvergence
- **E/R/R.** _Elements:_ ограниченная последовательность s; интервалы-состояния BWState (lo,hi). _Roles:_ точка сгущения как role-limit; выбор половины = роль ПРАВИЛА (а не DC-оракула). _Rules:_ bw_step: брать половину с бесконечно многими членами; bw_iter итерирует; ширина →0. _P4:_ подпоследовательность заменена ДЕТЕРМИНИРОВАННЫМ правилом (одна Fixpoint bw_iter), не выбором; честно: classic нужен для НЕРАЗРЕШИМОГО критерия «бесконечно много в [lo,hi]» (pigeonhole) — вена B локализует цену.
- **Classical counterpart.** Bolzano-Weierstrass (every bounded sequence has a convergent subsequence) classically uses Dependent Choice to pick the subsequence; NEW is replacing DC by a DETERMINISTIC bisection rule ('go left if the left half holds infinitely many terms') -- one Fixpoint bw_iter, not a choice-extracted subsequence. Honest cost: classic for the undecidable 'infinitely-many-in' pigeonhole.
- **Tags.** bolzano-weierstrass, no-DC, no-AC, vein-B, bisection, deterministic, P4

**Lemmas (21):**

| name | kind | role |
|---|---|---|
| `bounded_seq/infinitely_many_in` | Definition | ограниченность; бесконечно много членов в интервале |
| `bounded_seq_initial` | Lemma |  |
| `infinite_pigeonhole` | Lemma | бесконечно много в [a,b] ⟹ в одной из половин (использует classic) |
| `BWState/bw_mid/bw_step_left/bw_step/bw_iter` | Record/Definition/Fixpoint | ★ детерминированная машина бисекции |
| `bw_step_valid/width/nested_left/nested_right/preserves_infinite` | Lemma | шаг корректен, делит ширину, вложен, сохраняет бесконечность |
| `bw_iter_valid/left_inc/right_dec/preserves_infinite` | Lemma | итерация: валидна, монотонна, сохраняет бесконечность |
| `bw_left_mono/right_mono/width_bound/width_to_zero` | Lemma | концы монотонны, ширина →0 |
| `bw_left_cauchy/right_cauchy/trapped_seq_cauchy/endpoints_equiv` | Lemma | ★ концы — последовательности Коши, эквивалентны |
| `bw_infinitely_many/bw_term_exists` | Lemma | в каждом интервале есть член последовательности |
| `gen_step` | Definition |  |
| `gen_step_valid` | Lemma |  |
| `gen_step_width` | Lemma |  |
| `gen_step_nested` | Lemma |  |
| `bw_step_is_gen_step` | Lemma |  |
| `is_cluster_point` | Definition | точка сгущения как CauchySeq |
| `is_cluster_point_weak` | Definition |  |
| `cluster_point_implies_weak` | Lemma |  |
| `cluster_point_invariant` | Lemma |  |
| `bolzano_weierstrass` | Theorem | ★ всякая ограниченная последовательность имеет точку сгущения (без DC) |
| `monotone_bounded_cauchy/decreasing_bounded_cauchy` | Theorem | монотонная ограниченная — Коши |
| `bw_left_bounded/right_bounded` | Lemma | концы ограничены |

**Key lemmas (deep):**

- **`bolzano_weierstrass`** - Bolzano-Weierstrass БЕЗ Dependent Choice: вместо извлечения подпоследовательности оракулом — ОДНА детерминированная Fixpoint bw_iter, которая на каждом шаге берёт половину с бесконечно многими членами. Точка сгущения = предел концов вложенных интервалов (Cauchy). Сильнейший no-AC результат репо: DC заменён правилом, цена (classic) локализована РОВНО в неразрешимом pigeonhole-критерии. _(bolzano-weierstrass, no-DC, vein-B, deterministic-bisection)_
- **`infinite_pigeonhole`** - Бесконечно много членов в [a,b] ⟹ бесконечно много в одной из половин — единственное место, где нужен classic (критерий «infinitely-many-in» неразрешим, Π-предикат). Честная граница: всё ОСТАЛЬНОЕ (само правило, цепи Коши) аксиомо-свободно. _(pigeonhole, classic, honest-cost)_

**Uniqueness - score 4 (synthesis+observation).** Bolzano-Weierstrass с заменой Dependent Choice ДЕТЕРМИНИРОВАННЫМ правилом бисекции (одна Fixpoint, не выбор подпоследовательности); цена classic локализована в неразрешимом pigeonhole — сильнейший no-AC результат репо (вена B).
> _Caveat:_ Бисекционное доказательство BW стандартно (Bishop); уникальность — в систематической замене DC правилом + честной локализации цены, не в теореме.

---

## #30 - `src/analysis/CauchySchwarz.v` - score 2 (methods)

**Cauchy-Schwarz over rational vectors**

- **Topic.** Dot product and squared norm on list Q, the Cauchy-Schwarz inequality via the nonnegative quadratic norm_sq(t u - v), and concrete 2D/3D examples.
- **Role.** Analysis foundation (inner-product inequality over Q). Self-contained.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ рациональные векторы list Q; скалярное произведение dot. _Roles:_ норма/скалярное произведение как роли; CS-неравенство. _Rules:_ \|u−t·v\|²≥0 ⟹ дискриминантное CS-неравенство. _P4:_ конечномерные Q-векторы, всё вычислимо (Element); CS через неотрицательность квадрата.
- **Classical counterpart.** The Cauchy-Schwarz inequality is classical; NEW: nothing -- an explicit Q-vector (list Q) proof via the discriminant of \|u - t v\|^2 >= 0, with concrete examples.
- **Tags.** cauchy-schwarz, inner-product, Q-vectors, methods

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `dot/norm_sq/scalar_mult/vec_sub/vec_add` | Fixpoint/Definition | операции над Q-векторами |
| `sq_nonneg/norm_sq_nonneg/dot_nil_l/r/dot_comm` | Lemma | квадраты неотрицательны, dot коммутативен |
| `length_scalar_mult/vec_sub/dot_scale/dot_sub_l/norm_sq_sub_expand` | Lemma/Fixpoint | линейность и раскрытие нормы разности |
| `length_vec_sub` | Lemma |  |
| `norm_sq_zero_dot_zero/Qmult_Qdiv_nonneg_helper` | Lemma | вспомогательные |
| `cauchy_schwarz` | Theorem | ★ неравенство Коши-Шварца (через дискриминант) |
| `cs_concrete_34_10/11_11/12_34/3d` | Lemma | конкретные примеры (включая 3-4-5) |

**Key lemmas (deep):**

- **`cauchy_schwarz`** - Коши-Шварц над Q-векторами через неотрицательность квадрата нормы \|u−t·v\|²≥0 (дискриминантный аргумент). Element-сторона: конечномерное, точная Q-арифметика. Та же дискриминантная идея, что в вене A (квадрат ⟺ свойство). _(cauchy-schwarz, discriminant, Q-vectors)_

**Uniqueness - score 2 (methods).** Коши-Шварц над рациональными векторами через дискриминант нормы разности + конкретные примеры.
> _Caveat:_ CS — фундаментальная классика; вклад — явная Q-формализация, не новый результат.

---

## #31 - `src/analysis/CompactOperator.v` - score 1 (exposition)

**Self-adjoint 2x2 operators over Q: eigenpairs, orthogonality, trace/det**

- **Topic.** Linear operators as list-of-lists over Q, trace/det, self-adjointness, eigenpairs of diagonal and symmetric 2x2 matrices, orthogonal eigenvectors, and trace=sum/det=product of eigenvalues.
- **Role.** Finite-dim spectral theory over Q (toward SpectralTheoremCompact). Self-contained.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ операторы list(list Q); 2x2 матрицы; собственные пары. _Roles:_ самосопряжённость как роль; собственное значение/вектор как роли спектра. _Rules:_ trace=сумма, det=произведение собственных значений; ортогональность собственных векторов. _P4:_ конечномерный спектр над Q вычислим точно (Element); связь дискриминанта 2x2 с рациональностью собственных значений (вена A).
- **Classical counterpart.** Self-adjoint operators, real eigenvalues, orthogonal eigenvectors, and trace=sum/det=product of eigenvalues are classical; NEW: nothing -- explicit 2x2 Q-matrix eigenpairs (diagonal and symmetric) with computed orthogonality.
- **Tags.** spectral, self-adjoint, eigenvalue, 2x2, methods

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `l2_inner/l2_norm_sq/vec_scale/vec_add` | Fixpoint/Definition | L2 скалярное произведение над Q |
| `l2_inner_nil_r` | Lemma |  |
| `l2_inner_comm` | Lemma |  |
| `nth_nil_default` | Lemma |  |
| `LinOp/apply_op/mat_entry/mat_trace/det_2x2` | Definition | операторы, след, определитель 2x2 |
| `trace_aux` | Fixpoint |  |
| `is_self_adjoint/is_eigenpair_q` | Definition | самосопряжённость, собственная пара |
| `apply_identity_2x2_concrete` | Lemma |  |
| `trace_2x2/det_2x2_compute` | Lemma | вычисление следа/определителя |
| `diagonal_self_adjoint/symmetric_self_adjoint` | Lemma | диагональные/симметричные самосопряжены |
| `eigenvalue_diagonal_1/2/eigenvectors_orthogonal_diagonal` | Lemma | собственные пары диагональной + ортогональность |
| `eigenvalue_sum_trace/eigenvalue_prod_det` | Lemma | ★ след=сумма, det=произведение собственных значений |
| `eigenpair_symmetric_3/1/eigenvectors_orthogonal_symmetric/trace_det_eigenvalues` | Lemma | собственные пары симметричной 2x2 |
| `rotation_90_apply/projection_x_apply/eigenpair_tail_q` | Lemma | конкретные операторы |

**Key lemmas (deep):**

- **`eigenvalue_sum_trace`** - След = сумма собственных значений (и det=произведение) для 2x2 над Q — конечномерное ядро спектральной теории, точно вычислимое. Дискриминант tr²−4det решает рациональность собственных значений (прямая связь с веной A / BoundaryDecidability). _(spectral, trace, discriminant-link)_

**Uniqueness - score 1 (exposition).** Самосопряжённые 2x2 операторы над Q: собственные пары, ортогональность, след=сумма/det=произведение — конечномерный спектр точно.
> _Caveat:_ Спектральные факты 2x2 классичны; вклад — явная Q-формализация, связь дискриминанта с веной A.

---

## #32 - `src/analysis/Continuity.v` - score 1 (exposition)

**Continuity, uniform continuity, Lipschitz over Q**

- **Topic.** Pointwise/uniform continuity and Lipschitz on an interval over Q; Lipschitz implies uniform continuity, identity is Lipschitz, constants/sums uniformly continuous.
- **Role.** Analysis foundation (continuity over Q). Self-contained.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa
- **E/R/R.** _Elements:_ функции Q→Q на интервале [a,b]; константы Липшица. _Roles:_ непрерывность/равномерная/Липшиц как роли регулярности. _Rules:_ Lipschitz_on K ⟹ uniformly_continuous; замкнутость по сумме. _P4:_ регулярность определена эпсилон-дельта над Q (Element); Липшиц даёт явный модуль.
- **Classical counterpart.** Continuity, uniform continuity, the Lipschitz condition and Lipschitz=>uniform continuity are classical; NEW: nothing -- Q-formalized definitions and basic closure (sum, identity, constants).
- **Tags.** continuity, lipschitz, uniform-continuity, exposition

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `continuous_on/uniformly_continuous_on/Lipschitz_on` | Definition | непрерывность, равномерная, Липшиц над Q |
| `lipschitz_uniform/uniformly_continuous_pointwise` | Theorem | ★ Липшиц ⟹ равномерная ⟹ точечная |
| `uniformly_continuous_const/identity_lipschitz/identity_uniformly_continuous/uniformly_continuous_sum` | Theorem | константы/тождество/сумма |

**Key lemmas (deep):**

- **`lipschitz_uniform`** - Липшицевость даёт равномерную непрерывность с ЯВНЫМ модулем (delta = eps/K) над Q — Element-сторона: регулярность с вычислимым свидетелем, основа всех оценок ошибок в calculus-цепочке (FTC/Picard). _(lipschitz, uniform-continuity, explicit-modulus)_

**Uniqueness - score 1 (exposition).** Непрерывность/равномерная/Липшиц над Q + базовая замкнутость; Липшиц ⟹ равномерная с явным модулем.
> _Caveat:_ Стандартные определения; ценность инфраструктурная (под calculus-цепочку).

---

## #33 - `src/analysis/DominatedConvergence.v` - score 2 (methods)

**Dominated convergence for step functions over Q**

- **Topic.** Step functions over Q, their L1 integral/norm, boundedness and domination, L1 convergence/Cauchy, a dominated-convergence theorem for step functions, monotone-bounded L1-Cauchy, and a worked DCT example.
- **Role.** Constructive integration over Q (DCT, step-function side). Self-contained.
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lqa, Lia
- **E/R/R.** _Elements:_ ступенчатые функции StepFun (list Step); их L1-интеграл/норма. _Roles:_ доминирование как роль-мажоранта; L1-сходимость как роль предела. _Rules:_ dominated M; l1_converges/l1_cauchy; DCT для ступенчатых. _P4:_ DCT на ступенчатых функциях конструктивен (Element); полный DCT для измеримых — role-limit.
- **Classical counterpart.** Lebesgue's dominated convergence theorem is classical and measure-theoretic; NEW: only a step-function (constructive) version over Q with L1 convergence and a worked DCT instance.
- **Tags.** DCT, integration, step-functions, L1, methods

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `Step/StepFun/step_integral/step_fun_integral/abs/norm/diff/bounded` | Record/Definition/Fixpoint | ступенчатые функции и L1-операции |
| `dominated/l1_converges/l1_cauchy/integral_converges/integral_cauchy` | Definition | доминирование и сходимость |
| `le_0_1` | Lemma |  |
| `bounded_nil/singleton/step_integral/total_width/norm_bounded_by_width/norm_nonneg` | Lemma/Definition/Fixpoint | оценки интеграла через ширину |
| `bounded_step_integral` | Lemma |  |
| `total_width_nonneg` | Lemma |  |
| `constant_integral_converges/cauchy/constant_converges/dominated` | Lemma/Definition | константный случай сходится/доминирован |
| `constant_dominated` | Lemma |  |
| `dominated_convergence_step` | Theorem | ★ DCT для ступенчатых функций |
| `monotone_increasing/monotone_bounded_cauchy` | Definition/Lemma | монотонная ограниченная — L1-Коши |
| `example_constant_convergence/dominated/integral_stable/example_dct/zero_fun_integral/bounded_zero_norm/integral_converges_refl` | Lemma | проработанные примеры |
| `example_constant_dominated` | Lemma |  |
| `one_step` | Definition |  |
| `counterexample_dominated` | Lemma |  |
| `counterexample_l1` | Lemma |  |
| `counterexample_integrals` | Lemma |  |
| `l1_convergence_alone_is_not_enough` | Theorem |  |
| `aligned` | Definition |  |
| `step_diff_bound` | Lemma |  |
| `integral_diff_le_norm` | Lemma |  |
| `l1_convergence_integral` | Theorem |  |
| `l1_cauchy_integral_cauchy` | Theorem |  |

**Key lemmas (deep):**

- **`dominated_convergence_step`** - DCT в конструктивной форме для ступенчатых функций над Q: при общей мажоранте M L1-сходимость функций даёт сходимость интегралов. Element-сторона теории интеграла; полный DCT для измеримых — role-limit. _(DCT, step-functions, L1, constructive)_

**Uniqueness - score 2 (methods).** Доминированная сходимость для ступенчатых функций над Q (L1-сходимость ⟹ сходимость интегралов) + проработанный пример.
> _Caveat:_ DCT классична (Лебег); вклад — конструктивная ступенчатая версия над Q, не полный DCT.

---

## #34 - `src/analysis/FourierApplications.v` - score 1 (exposition)

**DFT applications on the 4-cycle over Q: heat kernel, convolution**

- **Topic.** DFT-4 basis, heat-kernel eigenvalues per mode, the convolution-impulse identity, adjacency-squared eigenvalues, normalized heat kernel and the zero-mode spectral gap -- all exact over Q.
- **Role.** Fourier sub-thread (DFT on Z/4 applications). Self-contained.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ сигналы nat→Q на 4-цикле; ДПФ-базис phi_k. _Roles:_ собственные значения теплового ядра/смежности как роли мод. _Rules:_ dft_4; heat_eigenvalue; свёртка = умножение в частотной области. _P4:_ ДПФ на Z/4 — конечное точное вычисление над Q (Element).
- **Classical counterpart.** The discrete Fourier transform on Z/4, the heat-kernel eigenvalues, convolution-as-multiplication and the impulse identity are classical signal processing; NEW: nothing -- exact Q computations on the 4-cycle.
- **Tags.** fourier, DFT, heat-kernel, convolution, exposition

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `cycle_eigenvalue_4/heat_eigenvalue_4/phi_0..3/inner4/dft_4/cycle_adj_4/adj_action_4` | Definition | ДПФ-4 базис, тепловое ядро, смежность |
| `qpower` | Fixpoint |  |
| `heat_eigen0_step1/2/eigen1_vanishes/eigen3_vanishes/eigen2_step1/2` | Lemma | собственные значения теплового ядра по модам |
| `heat_impulse_4/heat_K0_is_impulse/K1_is_adj` | Definition/Lemma | тепловое ядро как импульс/смежность при малом K |
| `conv_4/conv_impulse_identity` | Definition/Lemma | ★ свёртка с импульсом = тождество |
| `f_test1` | Definition |  |
| `f_test2` | Definition |  |
| `adj2_action_4/adj_squared_eigen0/2/heat_K2_via_adj2` | Definition/Lemma | квадрат смежности |
| `normalized_heat_4/normalized_heat_even_j0/spectral_gap_zero_modes` | Definition/Lemma | нормированное ядро, нулевая мода |

**Key lemmas (deep):**

- **`conv_impulse_identity`** - Свёртка с импульсом = тождество — конкретная проверка теоремы о свёртке на Z/4 над Q (свёртка во времени = умножение в частоте). Element-сторона ДПФ: всё точно, конечно. _(DFT, convolution, exact)_

**Uniqueness - score 1 (exposition).** Приложения ДПФ на 4-цикле над Q (тепловое ядро, свёртка-импульс) — точные конечные вычисления.
> _Caveat:_ ДПФ и свёртка классичны; ценность — точная Q-формализация подветки, не новый результат.

---

## #35 - `src/analysis/FourierBasis.v` - score 1 (exposition)

**The DFT eigenbasis on Z/4 over Q: orthogonality and the adjacency spectrum**

- **Topic.** The four DFT modes phi_0..3, the adjacency eigenvalues per mode, pairwise orthogonality, norms, DFT of test signals, IDFT inverts DFT, adjacency symmetric, trace = sum of eigenvalues.
- **Role.** Fourier sub-thread (the eigenbasis). Self-contained.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ ДПФ-моды phi_0..3 на Z/4; оператор смежности. _Roles:_ ДПФ-базис как собственный базис циркулянта; ортогональность. _Rules:_ adj_action; eigenvalue per mode; inner4 ортогональность. _P4:_ собственный базис конечен и точен над Q (Element).
- **Classical counterpart.** The DFT eigenbasis of a circulant (adjacency) operator, orthogonality, Parseval and trace=sum-of-eigenvalues are classical; NEW: nothing -- exact Q verification on Z/4.
- **Tags.** fourier, DFT, eigenbasis, orthogonality, exposition

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `cycle_adj_4/adj_action_4/cycle_eigenvalue_4/phi_0..3/inner4/dft_4/idft_4` | Definition | смежность, ДПФ-базис, прямое/обратное ДПФ |
| `eigenvalue_0_site0/1/all/eigenvalue_2/1/3_all` | Lemma | ★ phi_k — собственные векторы смежности |
| `ortho_01..23/norm_phi0/1` | Lemma | ★ попарная ортогональность и нормы |
| `const3` | Definition |  |
| `dft_constant_3/alternating_1/idft_inverts_dft_concrete` | Lemma | ДПФ тестовых сигналов; обратимость |
| `alt1` | Definition |  |
| `test_f` | Definition |  |
| `adj_symmetric/trace_equals_eigensum` | Lemma | смежность симметрична; след = сумма с.з. |

**Key lemmas (deep):**

- **`eigenvalue_0_all`** - ДПФ-моды phi_k — собственные векторы оператора смежности (циркулянта) над Q, точно. Element-сторона спектральной теории на конечном цикле: диагонализация циркулянта ДПФ-базисом проверена вычислением. _(DFT, eigenbasis, circulant)_

**Uniqueness - score 1 (exposition).** ДПФ-собственный базис циркулянта на Z/4 над Q: ортогональность, спектр смежности, обратимость ДПФ.
> _Caveat:_ Диагонализация циркулянтов ДПФ классична; ценность — точная Q-проверка.

---

## #36 - `src/analysis/FourierBranchSynthesis.v` - score 1 (exposition)

**Fourier branch grand synthesis**

- **Topic.** A six-step synthesis (eigenvalues, Laplacian diagonalized, dispersion, vacuum, reconstruction, transfer) culminating in a grand synthesis theorem over the Fourier sub-branch.
- **Role.** Fourier sub-thread synthesis (cites the other Fourier files). By the code on 2026-12-26: imports FourierBasis, FourierCayleyConnection, FourierDispersion, FourierLaplacian, FourierSpectralDecomp and FourierVacuumEnergy.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lia, Lqa; ToS: analysis.FourierBasis; ToS: analysis.FourierLaplacian; ToS: analysis.FourierDispersion; ToS: analysis.FourierVacuumEnergy; ToS: analysis.FourierSpectralDecomp; ToS: analysis.FourierCayleyConnection
- **E/R/R.** _Elements:_ результаты Fourier-подветки. _Roles:_ синтез-цепочка как роль-сборка. _Rules:_ six steps собраны в grand synthesis. _P4:_ сборка уже доказанных конечных результатов (Element).
- **Classical counterpart.** Assembling DFT diagonalization + dispersion + vacuum energy + reconstruction into one chain is exposition; NEW: nothing -- a synthesis theorem over the Fourier sub-branch results.
- **Tags.** fourier, synthesis, exposition

**Lemmas (2):**

| name | kind | role |
|---|---|---|
| `step1_eigenvalues/step2_laplacian_diagonalized/step3_dispersion/step4_vacuum/step5_reconstruction/step6_transfer` | Theorem | шесть шагов Fourier-подветки |
| `fourier_branch_grand_synthesis` | Theorem | ★ гранд-синтез подветки |

**Key lemmas (deep):**

- **`fourier_branch_grand_synthesis`** - Сборка всей Fourier-подветки в одну цепочку (собственные значения → диагонализация лапласиана → дисперсия → вакуум → реконструкция → передача). Чисто синтез уже доказанных конечных результатов. _(synthesis, fourier)_

**Uniqueness - score 1 (exposition).** Гранд-синтез Fourier-подветки (6 шагов в одну цепочку).
> _Caveat:_ Чистая сборка экспозиции; 0 нового содержания.

---

## #37 - `src/analysis/FourierCayleyConnection.v` - score 1 (exposition)

**Cayley transform linking Fourier eigenvalues to transfer/Green spectra over Q**

- **Topic.** The Cayley eigenvalue map, its values (rational, e.g. 3/5, -5/13), the 4-cycle relation, the transfer eigenvalue, a 2-circulant trace/det, the Green spectral function, and a synthesis.
- **Role.** Fourier sub-thread bridge to Cayley (rational spectra). Self-contained.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, Lqa
- **E/R/R.** _Elements:_ собственные значения; Cayley-отображение лямбда. _Roles:_ Cayley-преобразование как мост лапласиан↔передача/Грин. _Rules:_ cayley_eigenvalue; transfer/green spectral. _P4:_ Cayley-образы РАЦИОНАЛЬНЫ (3/5, −5/13 — пифагоровы!) — Element; связь с RationalSO3/3-4-5.
- **Classical counterpart.** The Cayley transform of an eigenvalue (lambda -> (1-lambda/...)) relating Laplacian and transfer/Green spectra is standard; NEW: only exact Q values linking the Fourier branch to the Cayley/SO transform.
- **Tags.** fourier, cayley, rational-spectrum, new-framing

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `cayley_eigenvalue/qpow_conn/transfer_eigenvalue/circ2_ev_plus/minus/green_spectral` | Definition/Fixpoint | Cayley, передача, Грин-спектр |
| `cayley_zero/two/at_0_is_1/at_1/at_1_le_1/at_3/cycle4_0/1/2` | Lemma | ★ значения Cayley (3/5, −5/13 — рациональны) |
| `transfer_K0/K1/circ2_trace/det/green_K0/K1` | Lemma | передача и Грин при малом K |
| `fourier_cayley_synthesis` | Theorem | синтез связи |

**Key lemmas (deep):**

- **`cayley_at_3`** - Cayley-образ собственного значения = −5/13 (и 3/5 при lambda=1) — РАЦИОНАЛЬНЫЕ значения, причём пифагоровы (3/5, 5/13). Связывает Fourier-спектр с рациональными SO-вращениями (RationalSO3/3-4-5): Element-сторона. _(cayley, rational-spectrum, pythagorean)_

**Uniqueness - score 1 (exposition).** Cayley-преобразование связывает Fourier-собственные значения с передаточным/Грин-спектром РАЦИОНАЛЬНЫМИ (пифагоровыми) значениями — мост к RationalSO3.
> _Caveat:_ Cayley-преобразование спектра стандартно; интересна лишь рациональность/пифагоровость значений.

---

## #38 - `src/analysis/FourierCoefficients.v` - score 1 (exposition)

**DFT-2 coefficients, Parseval, and the i-power cycle over Q**

- **Topic.** DFT-2 of delta/const/oscillating signals, DFT-2 squared, Parseval on Z/2, and the real/imag parts of i^n with period 4.
- **Role.** Fourier sub-thread (smallest DFT + i-powers). Self-contained.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ ДПФ-2 коэффициенты; степени i (re/im). _Roles:_ коэффициенты ДПФ; периодичность i^n. _Rules:_ dft2_apply; parseval_dft2; i_power period 4. _P4:_ ДПФ-2 и цикл i^n — конечные точные вычисления над Q (Element).
- **Classical counterpart.** DFT-2 coefficients, Parseval, and the powers of i (period 4) are classical; NEW: nothing -- exact Q/integer computations on Z/2 and the i-power cycle.
- **Tags.** fourier, DFT-2, parseval, exposition

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `dft2/dft2_apply` | Definition | ДПФ на Z/2 |
| `dft2_delta_0/1/const_0/1/osc_0/1/sq_00/01/11` | Lemma | ДПФ-2 конкретных сигналов и квадратов |
| `parseval_dft2` | Lemma | ★ Парсеваль на Z/2 |
| `i_power_re/im/i_pow_0/1/2/3/period` | Definition/Lemma | степени i, период 4 |
| `fourier_coefficients_synthesis` | Theorem | синтез |

**Key lemmas (deep):**

- **`parseval_dft2`** - Тождество Парсеваля на Z/2 (энергия во времени = энергия в частоте) — точно над Q. Простейший случай сохранения энергии ДПФ, Element-сторона. _(parseval, DFT-2)_

**Uniqueness - score 1 (exposition).** ДПФ-2 коэффициенты, Парсеваль на Z/2 и цикл i^n (период 4) — точные конечные вычисления.
> _Caveat:_ Классика ДПФ; ценность — точная Q-формализация.

---

## #39 - `src/analysis/FourierConvergence.v` - score 1 (exposition)

**Parseval, Bessel and reconstruction on Z/4 over Q**

- **Topic.** DFT-4 of test signals, Parseval for each, Bessel's inequality for partial frequency energy, exact DFT coefficients, time-energy nonnegativity, reconstruction, and DFT linearity.
- **Role.** Fourier sub-thread (convergence/energy). Self-contained.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ сигналы на Z/4; энергии во времени/частоте. _Roles:_ Парсеваль/Бессель как роли сохранения/оценки энергии. _Rules:_ time_energy=freq_energy (Парсеваль); partial ≤ total (Бессель). _P4:_ энергетические тождества точны над Q на конечном цикле (Element).
- **Classical counterpart.** Parseval, Bessel's inequality and Fourier reconstruction are classical; NEW: nothing -- exact Q verification on Z/4 for several test signals.
- **Tags.** fourier, parseval, bessel, exposition

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `phi_0..3/inner4/dft_4/time_energy_4/freq_energy_4` | Definition | ДПФ-4 и энергии |
| `f_const/impulse/alt/ramp/mixed` | Definition | тестовые сигналы |
| `parseval_constant/impulse/alternating/ramp/mixed` | Lemma | ★ Парсеваль для каждого сигнала |
| `partial_freq_1/2/bessel_impulse_1/ramp_2` | Definition/Lemma | ★ неравенство Бесселя (частичная ≤ полная) |
| `dft_impulse_0/1/ramp_0/time_energy_nonneg_const/impulse` | Lemma | коэффициенты и неотрицательность энергии |
| `reconstruct_4/impulse/ramp/mixed/f_sum/dft_linearity_mode0` | Definition/Lemma | реконструкция и линейность |

**Key lemmas (deep):**

- **`bessel_ramp_2`** - Неравенство Бесселя: частичная частотная энергия ≤ полной — проверено над Q для конкретных сигналов. Element-сторона сходимости Фурье: монотонный рост частичных сумм к полной энергии. _(bessel, energy, DFT)_

**Uniqueness - score 1 (exposition).** Парсеваль, Бессель и реконструкция на Z/4 над Q для нескольких сигналов — точные вычисления.
> _Caveat:_ Классика Фурье; ценность — точная Q-проверка.

---

## #40 - `src/analysis/FourierDispersion.v` - score 1 (exposition)

**Lattice dispersion omega^2(k) on Z/4 over Q: massless zero mode**

- **Topic.** omega^2 per mode = Laplacian eigenvalue, the zero mode is massless, the Brillouin cutoff value, nonnegativity, a speed-squared proxy, and a zero mass gap.
- **Role.** Fourier sub-thread (dispersion/physics). Builds on FourierLaplacian.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, Lqa; ToS: analysis.FourierLaplacian; ToS: analysis.FourierBasis
- **E/R/R.** _Elements:_ моды k на Z/4; omega²(k). _Roles:_ дисперсия как роль частота↔мода; нулевая мода = безмассовая. _Rules:_ omega²=лапласиан-собственное значение; mass_gap=omega²(0)=0. _P4:_ дисперсия точна над Q (Element); нулевая мода безмассова.
- **Classical counterpart.** The lattice dispersion relation omega^2(k) from the Laplacian spectrum, the massless zero mode and the Brillouin cutoff are classical lattice physics; NEW: nothing -- exact Q values on Z/4.
- **Tags.** fourier, dispersion, lattice, massless, exposition

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `omega_sq_4/mode0/1/2/3` | Definition/Lemma | дисперсия по модам |
| `zero_mode_massless/brillouin_cutoff/omega_sq_nonneg` | Theorem/Lemma | ★ нулевая мода безмассова; Бриллюэн-обрезание |
| `speed_sq_proxy/speed_sq_value/mass_gap_4/massless_particle` | Definition/Lemma | скорость²; нулевой mass gap |
| `fourier_dispersion_synthesis` | Theorem | синтез |

**Key lemmas (deep):**

- **`zero_mode_massless`** - omega²(0)=0 — нулевая мода безмассова (Goldstone-подобная) на решёточной дисперсии Z/4 над Q. Element-сторона решёточной физики: дисперсия = спектр лапласиана, точно. _(dispersion, massless, lattice)_

**Uniqueness - score 1 (exposition).** Решёточная дисперсия omega²(k) на Z/4 над Q: безмассовая нулевая мода, Бриллюэн-обрезание.
> _Caveat:_ Решёточная дисперсия классична; ценность — точная Q-формализация.

---

## #41 - `src/analysis/FourierGeneralN.v` - score 2 (methods)

**General-N DFT over Q: Hadamard basis, Parseval**

- **Topic.** A general-N Signal type, inner product, DFT/IDFT, time/freq energy, the Hadamard basis with orthogonality, Parseval for N=2, adjacency-squared eigenvalues, and the cycle-4 eigenvalue list.
- **Role.** Fourier sub-thread (general N). Self-contained.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ сигналы nat→Q общей длины N; базис Адамара. _Roles:_ ДПФ/Адамар-базис общего N; ортогональность. _Rules:_ inner_N; had_basis ортогонален; Парсеваль N=2. _P4:_ общий N параметризует, но каждый конкретный N — конечное точное вычисление (Element).
- **Classical counterpart.** The general-N DFT, the Hadamard/Walsh basis orthogonality, Parseval and circulant eigenvalues are classical; NEW: nothing -- a general-N signal type with N=2 Hadamard worked out exactly over Q.
- **Tags.** fourier, DFT, hadamard, general-N, methods

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `Signal/inner_N/dft_N/idft_N/time_energy/freq_energy` | Definition | общий-N ДПФ и энергии |
| `had_basis/had_norm_sq` | Definition | базис Адамара |
| `had_inner_00/11/01/10/had_orthogonal/parseval_N2` | Lemma | ★ ортогональность Адамара; Парсеваль N=2 |
| `adj2/adj2_dft_eigenvalue/_1/cycle4_eigenvalues/ev_count/sum/sq_sum` | Definition/Lemma | квадрат смежности; список собственных значений Z/4 |
| `fourier_general_synthesis` | Theorem | синтез |

**Key lemmas (deep):**

- **`had_orthogonal`** - Ортогональность базиса Адамара (общий N) над Q — связь с Walsh-Hadamard нитью q-kinematics (n-кубитный Element-базис). Element-сторона: ортогональность точна, без √2 (норма²=2, не норма). _(hadamard, orthogonality, walsh)_

**Uniqueness - score 2 (methods).** Общий-N ДПФ над Q + базис Адамара (ортогональность, Парсеваль N=2), связь с Walsh-Hadamard нитью.
> _Caveat:_ Общий ДПФ и Адамар классичны; вклад — параметризация по N + Q-точность.

---

## #42 - `src/analysis/FourierLaplacian.v` - score 1 (exposition)

**The discrete Laplacian on Z/4 over Q: eigenvalues, trace=2N**

- **Topic.** The Z/4 Laplacian action and eigenvalues (0,2,4,2), the DFT modes as eigenvectors, row sums zero, eigenvalue sum, and trace = 2N.
- **Role.** Fourier sub-thread (the Laplacian; feeds dispersion). By the code on 2026-12-26: imports FourierBasis.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, Lqa; ToS: analysis.FourierBasis
- **E/R/R.** _Elements:_ лапласиан на Z/4; моды phi_k. _Roles:_ собственные значения лапласиана по модам; phi_k собственные. _Rules:_ laplacian_eigenvalue; row_sum_zero; trace=2N. _P4:_ лапласиан-спектр точен над Q (Element).
- **Classical counterpart.** The discrete Laplacian on a cycle, its eigenvalues 2-2cos(2pi k/N), row sums zero and trace=2N are classical; NEW: nothing -- exact Q values on Z/4.
- **Tags.** fourier, laplacian, spectrum, exposition

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `laplacian_action_4/laplacian_eigenvalue_4` | Definition | лапласиан и его собственные значения |
| `lap_ev_0/1/2/3` | Lemma | ★ собственные значения (0,2,4,2) |
| `laplacian_phi0/1/2/3/row_sum_zero` | Lemma | phi_k собственные; сумма строки = 0 |
| `lap_eigenvalue_sum/trace_eq_2N` | Lemma | сумма с.з. = след = 2N |
| `fourier_laplacian_synthesis` | Theorem | синтез |

**Key lemmas (deep):**

- **`lap_ev_2`** - Собственные значения лапласиана Z/4 = (0,2,4,2) — точно над Q, диагонализованы ДПФ-модами. Element-сторона: дискретный лапласиан = циркулянт, спектр вычислен. Питает дисперсию (omega²=lap-eigenvalue). _(laplacian, spectrum, circulant)_

**Uniqueness - score 1 (exposition).** Дискретный лапласиан на Z/4 над Q: собственные значения (0,2,4,2), след=2N, диагонализация ДПФ.
> _Caveat:_ Дискретный лапласиан классичен; ценность — точная Q-проверка.

---

## #43 - `src/analysis/FourierProcess.v` - score 2 (new-framing)

**The DFT as a finite P4 process (staged, no infinite sums)**

- **Topic.** Staged signals, staged inner products and DFT coefficients shown finite, energy monotonicity, the DFT as a finite computation, P4 compatibility, and classical-vs-P4 contrast.
- **Role.** Fourier sub-thread with explicit P4 framing. June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). By the code on 2026-12-26: imports process.ProcessCore.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa; ToS: process.ProcessCore
- **E/R/R.** _Elements:_ поэтапные сигналы StagedSignal N; конечные суммы. _Roles:_ ДПФ как конечный поэтапный процесс (P4). _Rules:_ dft_process финитен; энергия монотонна; time_energy_finite_facts. _P4:_ ★ ДПФ — КОНЕЧНОЕ поэтапное вычисление, не бесконечная сумма (Element); явный P4-контраст с классикой.
- **Classical counterpart.** The DFT as a finite computation (no infinite sums) is the constructive view; NEW is only the explicit P4 framing: the DFT is a finite staged process, contrasting classical-vs-P4.
- **Tags.** fourier, DFT, P4, process, new-framing

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `StagedSignal/inner_stage/dft_coeff/dft_process` | Definition/Fixpoint | поэтапный ДПФ June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). |
| `dft_process_finite/inner_stage_self_nonneg/comm/zero` | Lemma | финитность и свойства скалярного произведения June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). |
| `time_energy_N/nonneg/zero/monotone` | Definition/Lemma | энергия монотонна по стадии June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). |
| `dft_is_finite_computation/dft_p4_compatible/time_energy_finite_facts` | Lemma/Theorem | ★ ДПФ конечен, P4-совместим June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). |
| `fourier_process_synthesis` | Theorem | синтез June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). |

**Key lemmas (deep):**

- **`dft_p4_compatible`** - ДПФ — конечное поэтапное вычисление (StagedSignal), не бесконечная сумма: явная P4-формулировка, отделяющая Element-вычислимое от классического предельного. Связь с процесс-онтологией (вена C) в анализе. _(P4, finite-computation, DFT)_

**Uniqueness - score 2 (new-framing).** ДПФ как конечный поэтапный P4-процесс (не бесконечная сумма), с явным classical-vs-P4 контрастом.
> _Caveat:_ Конечность ДПФ очевидна; ново лишь явное P4-обрамление подветки.

---

## #44 - `src/analysis/FourierSpectralDecomp.v` - score 1 (exposition)

**Spectral decomposition and Green function on Z/4 over Q**

- **Topic.** Spectral components, reconstruction (identity), transfer spectral diagonal/offdiagonal, the Green spectral function, and a synthesis.
- **Role.** Fourier sub-thread (spectral decomposition/resolvent). By the code on 2026-12-26: imports FourierBasis and FourierCayleyConnection.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, Lqa; ToS: analysis.FourierBasis; ToS: analysis.FourierCayleyConnection
- **E/R/R.** _Elements:_ спектральные компоненты; передаточная/Грин функции. _Roles:_ спектральное разложение/реконструкция; резольвента (Грин). _Rules:_ spectral_recon = тождество; transfer/green spectral. _P4:_ спектральное разложение точно над Q на конечном цикле (Element).
- **Classical counterpart.** Spectral decomposition / reconstruction and the resolvent (Green function) of a circulant are classical; NEW: nothing -- exact Q reconstruction and transfer/Green values on Z/4.
- **Tags.** fourier, spectral-decomposition, green-function, exposition

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `spectral_comp/spectral_recon/test_sig` | Definition | спектральные компоненты и реконструкция |
| `recon_test_0/1/2/3/reconstruction_identity` | Lemma/Theorem | ★ реконструкция = тождество |
| `transfer_spectral/K0_diag/offdiag/green_spectral_4/green_K1_j0` | Definition/Lemma | передаточная и Грин функции |
| `fourier_spectral_synthesis` | Theorem | синтез |

**Key lemmas (deep):**

- **`reconstruction_identity`** - Спектральная реконструкция = тождество (сигнал восстанавливается из спектральных компонент) над Q. Element-сторона: разложение по собственному базису полно и точно на конечном цикле. _(spectral-decomposition, reconstruction)_

**Uniqueness - score 1 (exposition).** Спектральное разложение и Грин-функция на Z/4 над Q: реконструкция-тождество, резольвента.
> _Caveat:_ Спектральное разложение классично; ценность — точная Q-проверка.

---

## #45 - `src/analysis/FourierSynthesis.v` - score 1 (exposition)

**Fourier grand synthesis: 2-circulant eigenvalues, Ising transfer over Q**

- **Topic.** A 2-circulant, its eigenvalues, the Green function and its growth, an Ising-circulant with concrete plus/minus eigenvalues, and a grand synthesis.
- **Role.** Fourier sub-thread synthesis (2-circulant + Ising). Self-contained.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ 2-циркулянт; Грин-функция; Изинг-передача. _Roles:_ собственные значения циркулянта; передаточная матрица Изинга. _Rules:_ circ2_eigenvalue; green_circ2 растёт; ising eigenvalue. _P4:_ циркулянт-спектр и Грин точны над Q (Element).
- **Classical counterpart.** Circulant eigenvalues, the resolvent/Green function and the Ising transfer matrix are classical; NEW: nothing -- exact Q values tying a 2-circulant to an Ising-like transfer eigenvalue.
- **Tags.** fourier, circulant, ising, exposition

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `circ2/circ2_eigenvalue_0/1/qpow/green_circ2` | Definition/Lemma/Fixpoint | 2-циркулянт, собственные значения, Грин |
| `green_circ2_K0/K1/K2/grows` | Lemma | Грин растёт с K |
| `ising_circ_a/b/ising_eigenvalue_plus/minus` | Definition/Lemma | Изинг-циркулянт собственные значения |
| `fourier_grand_synthesis` | Theorem | ★ гранд-синтез |

**Key lemmas (deep):**

- **`ising_eigenvalue_plus`** - Собственные значения Изинг-подобного 2-циркулянта точно над Q — связь Фурье-диагонализации с передаточной матрицей статфизики. Element-сторона: конечный спектр. _(circulant, ising, transfer-matrix)_

**Uniqueness - score 1 (exposition).** 2-циркулянт, Грин-функция и Изинг-передача над Q — точные конечные вычисления.
> _Caveat:_ Циркулянты и передаточные матрицы классичны; ценность — Q-формализация.

---

## #46 - `src/analysis/FourierTransform.v` - score 1 (exposition)

**2-point cyclic convolution over Q**

- **Topic.** The 2-point convolution conv2 with delta/const/oscillating cases.
- **Role.** Fourier sub-thread (smallest convolution). Self-contained.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ 2-точечная свёртка conv2. _Roles:_ свёртка как роль; конкретные случаи. _Rules:_ conv2 на дельте/константе/осцилляции. _P4:_ 2-точечная свёртка — конечное точное вычисление (Element).
- **Classical counterpart.** Cyclic convolution and its DFT diagonalization are classical; NEW: nothing -- a tiny 2-point convolution with concrete cases.
- **Tags.** fourier, convolution, exposition

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `conv2` | Definition | 2-точечная циклическая свёртка |
| `conv2_delta/const/osc` | Lemma | ★ конкретные свёртки |
| `convolution_theorem_0` | Lemma |  |
| `convolution_theorem_1` | Lemma |  |
| `idft2_apply` | Definition |  |
| `dft2_roundtrip_0` | Lemma |  |
| `dft2_roundtrip_1` | Lemma |  |
| `roundtrip_concrete_0` | Lemma |  |
| `roundtrip_concrete_1` | Lemma |  |
| `dft2_preserves_inner` | Lemma |  |
| `dft2_row_orthogonal` | Lemma |  |
| `dft2_row_norms` | Lemma |  |
| `fourier_transform_synthesis` | Theorem |  |

**Key lemmas (deep):**

- **`conv2_delta`** - Свёртка с дельтой = тождество (2-точечный случай) над Q — простейшая проверка теоремы о свёртке. Element-сторона: конечно, точно. _(convolution, delta)_

**Uniqueness - score 1 (exposition).** 2-точечная циклическая свёртка над Q с конкретными случаями.
> _Caveat:_ Тривиальный случай свёртки; ценность минимальна (часть подветки).

---

## #47 - `src/analysis/FourierVacuumEnergy.v` - score 2 (new-framing)

**Vacuum energy on Z/4 as a finite P4 process over Q**

- **Topic.** The summed mode omega^2 (=2), nonzero mode count, average omega^2, the vacuum energy as a RealProcess of partial sums (monotone, finite at each stage), energy density, contrast with 1D Casimir, and P4 framing.
- **Role.** Fourier sub-thread with P4 vacuum-energy framing. June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). Imports note (hand-written, moved from the imports field 2026-12-23): RealProcess (ProcessCore-style). By the code on 2026-12-26: imports FourierDispersion and process.ProcessCore.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, Lqa; ToS: process.ProcessCore; ToS: analysis.FourierDispersion
- **E/R/R.** _Elements:_ моды omega²; частичные суммы вакуумной энергии. _Roles:_ вакуумная энергия как RealProcess частичных сумм (P4). _Rules:_ partial_omega_sq_sum монотонна; vacuum_process финитен на стадии. _P4:_ ★ вакуумная энергия — КОНЕЧНЫЙ поэтапный процесс (Element), не завершённая расходящаяся сумма; контраст с 1D Casimir.
- **Classical counterpart.** Zero-point (vacuum) energy as a sum of mode frequencies and energy density are classical; NEW is only the P4 framing: the vacuum energy is a finite staged process (partial sums), not a completed divergent sum, contrasted with 1D Casimir.
- **Tags.** fourier, vacuum-energy, P4, process, new-framing

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `omega_sq_quarter_sum_4/vacuum_energy_sq_4_value/nonzero_modes_count/avg_omega_sq_4/avg_omega_sq_value` | Definition/Lemma | суммарное omega², число мод, среднее June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). |
| `partial_omega_sq_sum/vacuum_process/finite/partial_sum_monotone` | Fixpoint/Definition/Lemma | ★ вакуумная энергия как монотонный конечный процесс June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). |
| `omega_sq_quarter_density_4/energy_density_value/density_not_casimir_1d` | Definition/Lemma | плотность энергии; контраст с Casimir June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). |
| `vacuum_energy_p4/fourier_vacuum_synthesis` | Theorem | ★ P4-формулировка вакуумной энергии June 2026 wave-4 sweep: vacuous finiteness-shams (exists q, _ = q) replaced by the by-type finite-ratio form (num#den). |

**Key lemmas (deep):**

- **`vacuum_energy_p4`** - Вакуумная энергия как КОНЕЧНЫЙ поэтапный процесс частичных сумм (RealProcess), монотонный и финитный на каждой стадии — P4-разрешение «расходящейся суммы нулевых колебаний». Вена C в физике анализа: энергия = процесс, не завершённый расходящийся объект. _(vacuum-energy, P4, process, finite)_

**Uniqueness - score 2 (new-framing).** Вакуумная энергия как конечный поэтапный P4-процесс (монотонные частичные суммы), не завершённая расходящаяся сумма — вена C в физике.
> _Caveat:_ Нулевая энергия мод классична; ново лишь P4/процесс-обрамление + контраст с Casimir.

---

## #48 - `src/analysis/FTC.v` - score 3 (new-framing)

**Fundamental theorem of calculus over Q via Lipschitz bounds**

- **Topic.** Lipschitz calculus (const/identity/scale/add/sub/compose), FTC increment bound, monotonicity from a nonnegative derivative, u-substitution (affine), and Riemann-sum manipulation -- all with explicit epsilon control over Q.
- **Role.** Calculus chain core (FTC over Q). By the code on 2026-12-26: imports CauchyReal, Differentiation, EVT_idx, IntegralApplications, MeanValueTheorem, RealField and RiemannIntegration.
- **Counts.** Qed 35 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, Morphisms; ToS: CauchyReal; ToS: RealField; ToS: EVT_idx; ToS: Differentiation; ToS: MeanValueTheorem; ToS: RiemannIntegration; ToS: IntegralApplications
- **E/R/R.** _Elements:_ функции Q→Q и их производные f'; константы Липшица; Риман-суммы. _Roles:_ ФТА как роль связи производной и приращения; Липшиц как роль регулярности. _Rules:_ ftc_increment_bound; монотонность из f'≥0; u-подстановка; epsilon-контроль. _P4:_ ФТА в эпсилон-форме над Q (Element): приближённое приращение с явной ошибкой, не точный интеграл.
- **Classical counterpart.** The Fundamental Theorem of Calculus and the differentiation rules (sum, scale, chain, u-substitution) are classical; NEW is only the constructive Q form: FTC via Lipschitz increment bounds and Riemann sums with explicit epsilon error control, no real analysis.
- **Tags.** FTC, calculus, lipschitz, riemann-sum, new-framing

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `Lipschitz_on/uniformly_continuous_on` | Definition | Липшиц и равномерная непрерывность |
| `lipschitz_const/identity/scale/add/sub/negate/compose/uniform_cont/bounded/affine` | Lemma | алгебра Липшица (замкнутость) |
| `riemann_sum_deriv_nonneg_exact` | Lemma |  |
| `nonneg_deriv_nondecreasing` | Theorem |  |
| `udiff_increment_exact` | Lemma |  |
| `udiff_bounded_deriv_lipschitz` | Theorem |  |
| `udiff_bounded_on` | Theorem |  |
| `riemann_sum_affine_subst` | Lemma |  |
| `ftc_u_substitution_affine_neg` | Lemma |  |
| `ftc_increment_bound/monotone/strict_monotone/difference/absolute_value_bound` | Lemma | ★ ФТА-оценки приращения и монотонность |
| `ftc_sum_rule/constant_function/scale_rule` | Lemma | правила интегрирования |
| `udiff_chain_affine/neg/ftc_u_substitution_affine/sub_interval` | Lemma | ★ u-подстановка (аффинная) |
| `riemann_sum_negate_fn/sub/sandwich/bound_below` | Lemma | манипуляции Риман-сумм |
| `udiff_approx_lipschitz/implies_bounded` | Lemma | связь равномерной дифференцируемости и Липшица |

**Key lemmas (deep):**

- **`ftc_increment_bound`** - ФТА в конструктивной форме: приращение f(b)−f(a) оценивается интегралом f' с явной epsilon-ошибкой через Липшиц. Element-сторона исчисления над Q: вместо точного равенства (требующего R) — приближение с вычислимым контролем ошибки. Ядро calculus-цепочки. _(FTC, lipschitz, epsilon-control)_
- **`ftc_u_substitution_affine`** - Замена переменной (аффинная) с контролем ошибки — нетривиальное правило исчисления, доказанное над Q без вещественных. Демонстрирует, что вся машина дифференцирования работает в эпсилон-форме. _(u-substitution, calculus)_

**Uniqueness - score 3 (new-framing).** ФТА и правила дифференцирования над Q через Липшиц-оценки и Риман-суммы с явным epsilon-контролем (без вещественного анализа) — конструктивное исчисление.
> _Caveat:_ ФТА и правила классичны; ново — систематическое эпсилон-конструктивное исполнение над Q (как вся calculus-цепочка), не новая теорема.

---

## #49 - `src/analysis/FubiniProcess.v` - score 2 (methods)

**Fubini for 2D step functions over Q**

- **Topic.** 1D and 2D step-function integrals over rectangles, iterated xy/yx integrals, Fubini on a single rectangle and on lists (iterated xy = yx = double), with concrete examples, plus a trace-commute synthesis.
- **Role.** Constructive integration over Q (Fubini, step-function side). Self-contained.
- **Counts.** Qed 30 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lqa, Lia, Permutation
- **E/R/R.** _Elements:_ 2D ступенчатые функции (списки прямоугольников); итерированные интегралы. _Roles:_ Фубини как роль перестановки порядка интегрирования. _Rules:_ iterated_xy = iterated_yx = double для прямоугольников и списков. _P4:_ Фубини на ступенчатых функциях точен над Q (Element); полный Фубини для измеримых — role-limit.
- **Classical counterpart.** Fubini's theorem (iterated = double integral) is classical and measure-theoretic; NEW: only a step-function (2D rectangle) version over Q where iterated xy = iterated yx = double, exactly.
- **Tags.** fubini, integration, step-functions, 2D, methods

**Lemmas (28):**

| name | kind | role |
|---|---|---|
| `Step/StepFun/step_integral/Rectangle/StepFun2D/rect_integral/integral_2d` | Record/Definition/Fixpoint | 1D/2D ступенчатые интегралы |
| `step_fun_integral` | Fixpoint |  |
| `iterated_xy/yx/_list` | Definition/Fixpoint | итерированные интегралы |
| `iterated_xy_list` | Fixpoint |  |
| `fubini_rectangle/iterated_eq_double/yx_eq_double` | Lemma | ★ Фубини на прямоугольнике |
| `fubini_step/iterated_xy_eq_2d/yx_eq_2d` | Theorem/Lemma | ★ Фубини на списках прямоугольников |
| `le_0_1` | Lemma |  |
| `le_0_2` | Lemma |  |
| `le_0_3` | Lemma |  |
| `le_1_2` | Lemma |  |
| `example_rect_integral/fubini_concrete/two_rects/fubini_two` | Lemma | конкретные примеры |
| `integral_2d_nil/app/rect_integral_zero_val/width/trace_commute_scalar/fubini_and_trace` | Lemma/Theorem | аддитивность, вырожденные случаи, синтез |
| `slice_x` | Definition |  |
| `slice_y` | Definition |  |
| `inner_x_then_y` | Definition |  |
| `inner_y_then_x` | Definition |  |
| `nested_xy` | Definition |  |
| `nested_yx` | Definition |  |
| `nested_xy_eq_iterated` | Lemma |  |
| `nested_yx_eq_iterated` | Lemma |  |
| `fubini_rectangle_nested` | Theorem |  |
| `nested_eq_double` | Theorem |  |
| `nested_list_xy` | Lemma |  |
| `nested_list_yx` | Lemma |  |
| `fubini_step_nested` | Theorem |  |
| `integral_2d_perm` | Lemma |  |
| `integral_2d_app_comm` | Lemma |  |
| `fubini_step_perm` | Theorem |  |

**Key lemmas (deep):**

- **`fubini_step`** - Фубини для 2D ступенчатых функций над Q: итерированный интеграл xy = yx = двойной, точно. Element-сторона: для конечных списков прямоугольников перестановка порядка интегрирования — вычислимое тождество, без условий измеримости. _(fubini, step-functions, 2D)_

**Uniqueness - score 2 (methods).** Фубини для 2D ступенчатых функций над Q (итерированный = двойной интеграл, оба порядка) точно.
> _Caveat:_ Фубини классична; вклад — конструктивная ступенчатая версия над Q, не полный Фубини.

---

## #50 - `src/analysis/HarmonicDiverges.v` - score 2 (methods)

**The harmonic series diverges (Oresme blocks) over Q**

- **Topic.** Partial sums of 1/n, the 2^k-block lower bound (each block >= 1/2), and divergence as the partial sums exceeding every bound.
- **Role.** Series analysis over Q (a canonical divergence). Self-contained.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, Lqa, PeanoNat
- **E/R/R.** _Elements:_ частичные суммы 1/n; 2^k-блоки. _Roles:_ расходимость как role-limit (нет конечной границы). _Rules:_ каждый блок [2^k,2^{k+1}) ≥ 1/2 ⟹ суммы неограничены. _P4:_ расходимость = role-limit-правило (превосходит любую границу); каждая частичная сумма актуальна (Element).
- **Classical counterpart.** The divergence of the harmonic series (Oresme's 2^k-block argument) is classical; NEW: nothing -- an exact nat/Q formalization of the block lower bound, divergence as unboundedness.
- **Tags.** harmonic-series, divergence, series, role-limit, methods

**Lemmas (25):**

| name | kind | role |
|---|---|---|
| `harmonic partial sums / block bounds` | Definition/Lemma | частичные суммы и блочные оценки (1/2 на блок) |
| `H0` | Lemma |  |
| `H1` | Lemma |  |
| `H2` | Lemma |  |
| `H3` | Lemma |  |
| `H4` | Lemma |  |
| `harmonic_term_pos` | Lemma |  |
| `harmonic_nonneg` | Lemma |  |
| `harmonic_monotone` | Lemma |  |
| `harmonic_monotone_le` | Lemma |  |
| `tail_sum` | Fixpoint |  |
| `harmonic_plus_tail` | Lemma |  |
| `tail_sum_lower_last` | Lemma |  |
| `n_over_2n_eq` | Lemma |  |
| `tail_sum_ge_half` | Lemma |  |
| `harmonic_oresme` | Lemma |  |
| `pow2` | Fixpoint |  |
| `pow2_pos` | Lemma |  |
| `harmonic_pow2_bound` | Lemma |  |
| `archimedean_Q` | Lemma |  |
| `inject_Z_half_bound` | Lemma |  |
| `harmonic_diverges` | Theorem | ★ гармонический ряд расходится (превосходит любую границу) |
| `is_cauchy_Q` | Definition |  |
| `harmonic_gap` | Lemma |  |
| `harmonic_not_cauchy` | Theorem |  |

**Key lemmas (deep):**

- **`harmonic_diverges`** - Расходимость гармонического ряда (аргумент Орема: блок [2^k,2^{k+1}) суммирует ≥1/2, значит частичные суммы превосходят любую границу). Role-limit-узор: расходимость = отсутствие конечной границы, каждая частичная сумма — актуальный Element. _(harmonic-series, divergence, role-limit)_

**Uniqueness - score 2 (methods).** Расходимость гармонического ряда (блоки Орема) точно над Q: каждый 2^k-блок ≥1/2, суммы неограничены.
> _Caveat:_ Аргумент Орема — классика XIV века; вклад — точная Q/nat-формализация, не новый результат.

---

## #51 - `src/analysis/HeineBorelComplete.v` - score 3 (new-framing)

**Heine-Borel over Q via a Lebesgue number (honest non-compactness)**

- **Topic.** Epsilon-nets, open covers and intervals over Q; extracting a finite subcover from a grid given a Lebesgue-number hypothesis, with the genuine non-compactness of [0,1] cap Q acknowledged as the reason the hypothesis is needed.
- **Role.** Analysis (Heine-Borel, honest Q version). By the code on 2026-12-26: imports ToS_Axioms.
- **Counts.** Qed 28 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat, List; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ эпсилон-сети; открытые покрытия интервалами над Q; число Лебега. _Roles:_ компактность как role-limit ([0,1]∩Q НЕ компактно); число Лебега как честная гипотеза. _Rules:_ при заданном числе Лебега из сетки извлекается конечное подпокрытие. _P4:_ [0,1]∩Q ГЕНУИННО не компактно (role-limit); конечное подпокрытие — Element ТОЛЬКО при числе Лебега (честная гипотеза, не хак).
- **Classical counterpart.** Heine-Borel (every open cover of a compact set has a finite subcover) is classical and FAILS for [0,1] over Q (not complete); NEW is only the honest formalization: finite subcover EXTRACTED given a Lebesgue number, with the Q-non-compactness acknowledged.
- **Tags.** heine-borel, compactness, lebesgue-number, honest-limitation, new-framing

**Lemmas (36):**

| name | kind | role |
|---|---|---|
| `Qmult_le_compat_l` | Lemma |  |
| `Qmult_lt_l` | Lemma |  |
| `eps_net` | Definition |  |
| `totally_bounded` | Definition |  |
| `Lipschitz_on` | Definition |  |
| `uniformly_continuous_on` | Definition |  |
| `grid_points` | Fixpoint |  |
| `grid_points_length` | Lemma |  |
| `grid_points_head` | Lemma |  |
| `nat_archimedean_local` | Lemma |  |
| `eps_net_nil` | Lemma |  |
| `eps_net_singleton` | Lemma |  |
| `eps_net_cons` | Lemma |  |
| `grid_covers_aux` | Lemma |  |
| `rational_eps_net` | Lemma |  |
| `totally_bounded_interval` | Theorem |  |
| `eps_net_length_bound` | Lemma |  |
| `lipschitz_bounded_values` | Lemma |  |
| `lipschitz_uniform_cont` | Theorem |  |
| `uniform_cont_sum` | Lemma |  |
| `uniform_cont_scale` | Lemma |  |
| `uniform_cont_composition` | Lemma |  |
| `grid_covers_interval` | Lemma |  |
| `finite_cover_refinement` | Lemma |  |
| `list_min_pos` | Lemma |  |
| `list_forall_in` | Lemma |  |
| `uniform_bound_from_finite_cover` | Lemma |  |
| `udiff_lipschitz_bridge` | Lemma |  |
| `udiff_uniform_cont` | Lemma |  |
| `mono_bounded_is_cauchy` | Theorem |  |
| `uniform_cont_bounded_lipschitz` | Lemma |  |
| `identity_uniformly_continuous` | Lemma |  |
| `constant_uniformly_continuous` | Lemma |  |
| `epsilon-nets / open covers / Lebesgue number` | Definition | сети, покрытия, число Лебега над Q |
| `finite subcover extraction (grid-based)` | Lemma | ★ извлечение конечного подпокрытия по сетке |
| `heine_borel (with Lebesgue number)` | Theorem | ★ Гейне-Борель при гипотезе числа Лебега |

**Key lemmas (deep):**

- **`heine_borel (with Lebesgue number)`** - Гейне-Борель над Q ЧЕСТНО: конечное подпокрытие извлекается из сетки при гипотезе числа Лебега — потому что [0,1]∩Q genuinely НЕ компактно (нет R-полноты). Гипотеза не хак, а точная локализация недостающей полноты (role-limit). Образец честности проекта (CLAUDE.md invariant). _(heine-borel, lebesgue-number, honest-non-compactness)_

**Uniqueness - score 3 (new-framing).** Гейне-Борель над Q с честной гипотезой числа Лебега: [0,1]∩Q НЕ компактно (role-limit), конечное подпокрытие извлекается лишь при явной локализации недостающей R-полноты.
> _Caveat:_ Гейне-Борель классичен; вклад — честное признание Q-некомпактности + локализация цены (число Лебега), не доказательство полного Гейне-Бореля.

---

## #52 - `src/analysis/ImplicitFunction.v` - score 2 (methods)

**Implicit function theorem via damped contraction over Q**

- **Topic.** A function f, damping lambda, the contraction iterates solving f=0 implicitly, and the convergence of the implicit solution as a process.
- **Role.** Analysis (implicit function via fixed point). By the code on 2026-12-26: imports CauchyReal, Completeness, FixedPoint, MonotoneConvergence and SeriesConvergence.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat; ToS: CauchyReal; ToS: Completeness; ToS: MonotoneConvergence; ToS: SeriesConvergence; ToS: FixedPoint
- **E/R/R.** _Elements:_ функция f; демпфирование lambda; итераты. _Roles:_ неявное решение как роль-неподвижная точка; демпфирование как роль сходимости. _Rules:_ демпфированная итерация — сжатие ⟹ сходится к неявному решению. _P4:_ неявное решение = ПРОЦЕСС итераций (Element-стадии), предел — role-limit.
- **Classical counterpart.** The implicit function theorem is classical; NEW is only a constructive contraction-mapping (damped iteration) version over Q producing the implicit solution as a process.
- **Tags.** implicit-function, contraction, fixed-point, process, methods

**Lemmas (25):**

| name | kind | role |
|---|---|---|
| `Qmult_le_compat_l` | Lemma |  |
| `newton_step` | Definition |  |
| `newton_iterate` | Definition |  |
| `strongly_monotone` | Definition |  |
| `newton_step_fixed_is_zero` | Lemma |  |
| `newton_step_zero_is_fixed` | Lemma |  |
| `newton_step_diff` | Lemma |  |
| `newton_contraction_ordered` | Lemma |  |
| `newton_contraction_bound` | Lemma |  |
| `contraction_factor_lt_1` | Lemma |  |
| `contraction_factor_nonneg` | Lemma |  |
| `strongly_monotone_lipschitz` | Lemma |  |
| `newton_self_map` | Lemma |  |
| `newton_is_contraction` | Lemma |  |
| `newton_converges` | Lemma |  |
| `newton_limit_is_zero` | Lemma |  |
| `strongly_monotone_injective` | Lemma |  |
| `newton_unique_zero` | Lemma |  |
| `newton_convergence_rate` | Lemma |  |
| `newton_iterate_in_interval` | Lemma |  |
| `optimal_lambda_factor` | Lemma |  |
| `optimal_factor_lt_1` | Lemma |  |
| `optimal_factor_nonneg` | Lemma |  |
| `f / damping lambda / iterates` | Definition | функция, демпфирование, итераты |
| `contraction / convergence of implicit solution` | Lemma/Theorem | ★ демпфированная итерация сжимает и сходится |

**Key lemmas (deep):**

- **`convergence of implicit solution`** - Неявная функция через демпфированное сжатие: итерация f(x)=0 с демпфированием lambda — сжимающее отображение, сходящееся к неявному решению. Element-сторона: решение строится КАК ПРОЦЕСС итераций (Banach), не как готовый объект. _(implicit-function, contraction, process)_

**Uniqueness - score 2 (methods).** Теорема о неявной функции через демпфированное сжатие над Q: неявное решение как сходящийся процесс итераций.
> _Caveat:_ ТНФ и метод сжатий классичны; вклад — конструктивная Q-версия как процесс.

---

## #53 - `src/analysis/L1Space.v` - score 2 (methods)

**The L1 space of step functions over Q**

- **Topic.** Step functions, the L1 norm, the triangle inequality, L1 Cauchy/convergence, and basic L1 structure over Q.
- **Role.** Functional analysis over Q (L1). Self-contained.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lqa, Lia
- **E/R/R.** _Elements:_ ступенчатые функции; L1-норма. _Roles:_ L1-пространство как роль; норма/сходимость как роли. _Rules:_ L1-норма, треугольное неравенство, L1-Коши. _P4:_ L1 на ступенчатых функциях конструктивен над Q (Element); полнота — процесс Коши.
- **Classical counterpart.** The L1 space (integrable step functions, L1 norm, triangle inequality, completeness-as-Cauchy) is classical functional analysis; NEW: nothing -- a constructive step-function L1 over Q.
- **Tags.** L1, functional-analysis, step-functions, methods

**Lemmas (31):**

| name | kind | role |
|---|---|---|
| `Step` | Record |  |
| `StepFun` | Definition |  |
| `step_integral` | Definition |  |
| `step_fun_integral` | Fixpoint |  |
| `step_fun_abs` | Definition |  |
| `step_fun_norm` | Definition |  |
| `step_fun_diff` | Fixpoint |  |
| `step_fun_add` | Fixpoint |  |
| `step_fun_scale` | Definition |  |
| `le_0_1` | Lemma |  |
| `L1Process` | Record |  |
| `l1_integral_approx` | Definition |  |
| `integral_diff_le_norm_single` | Lemma |  |
| `qabs_nn` | Lemma |  |
| `norm_nn` | Lemma |  |
| `l1_equiv` | Definition |  |
| `diff_self_norm` | Lemma |  |
| `l1_equiv_refl` | Lemma |  |
| `l1_equiv_integral` | Lemma |  |
| `step_to_l1` | Definition |  |
| `step_to_l1_integral` | Lemma |  |
| `step_integral_app` | Lemma |  |
| `integral_empty` | Lemma |  |
| `integral_fun_scale` | Lemma |  |
| `norm_nil` | Lemma |  |
| `norm_singleton` | Lemma |  |
| `integral_unit` | Lemma |  |
| `l1_constant_integral` | Lemma |  |
| `l1_integral_constant_stable` | Lemma |  |
| `step functions / L1 norm` | Definition | ступенчатые функции и L1-норма |
| `L1 triangle inequality / L1 Cauchy / convergence` | Lemma | ★ норма-аксиомы, Коши/сходимость |

**Key lemmas (deep):**

- **`L1 triangle inequality`** - Треугольное неравенство L1-нормы на ступенчатых функциях над Q — делает L1 настоящим нормированным пространством. Element-сторона: конструктивная функциональная аналитика без вещественной меры. _(L1, norm, triangle-inequality)_

**Uniqueness - score 2 (methods).** L1-пространство ступенчатых функций над Q: норма, треугольное неравенство, L1-Коши.
> _Caveat:_ L1 классичен; вклад — конструктивная ступенчатая версия над Q.

---

## #54 - `src/analysis/L2Space.v` - score 2 (methods)

**The L2 space of step functions over Q**

- **Topic.** Step functions with an L2 inner product, the L2 norm, Cauchy-Schwarz, the triangle inequality, and L2 Cauchy structure over Q.
- **Role.** Functional analysis over Q (L2/Hilbert). Self-contained.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ ступенчатые функции; L2-скалярное произведение/норма. _Roles:_ L2-гильбертово пространство как роль; скалярное произведение. _Rules:_ L2-норма, Коши-Шварц, треугольное неравенство. _P4:_ L2 на ступенчатых функциях конструктивен над Q (Element); полнота — процесс.
- **Classical counterpart.** The L2 Hilbert space (inner product, L2 norm, Cauchy-Schwarz, completeness-as-Cauchy) is classical; NEW: nothing -- a constructive step-function L2 over Q.
- **Tags.** L2, hilbert, functional-analysis, step-functions, methods

**Lemmas (26):**

| name | kind | role |
|---|---|---|
| `l2_inner` | Fixpoint |  |
| `l2_norm_sq` | Definition |  |
| `vec_add` | Fixpoint |  |
| `vec_scale` | Fixpoint |  |
| `vec_sub` | Fixpoint |  |
| `sq_nonneg` | Lemma |  |
| `l2_inner_nil_l` | Lemma |  |
| `l2_inner_nil_r` | Lemma |  |
| `l2_inner_comm` | Lemma |  |
| `l2_norm_sq_nonneg` | Lemma |  |
| `l2_inner_scale_l` | Lemma |  |
| `l2_inner_scale_r` | Lemma |  |
| `l2_inner_add_l` | Lemma |  |
| `l2_inner_sub_l` | Lemma |  |
| `l2_norm_sq_scale` | Lemma |  |
| `l2_norm_sq_add` | Lemma |  |
| `l2_inner_orthogonal_basis` | Lemma |  |
| `l2_norm_sq_345` | Lemma |  |
| `l2_inner_symmetric_ortho` | Lemma |  |
| `l2_norm_sq_unit` | Lemma |  |
| `l2_norm_sq_zero` | Lemma |  |
| `l2_inner_self_positive` | Lemma |  |
| `l2_cauchy_schwarz_2d` | Lemma |  |
| `l2_cauchy_schwarz_concrete` | Lemma |  |
| `step functions / L2 inner product / norm` | Definition | ступенчатые функции, скалярное произведение, норма |
| `L2 Cauchy-Schwarz / triangle inequality / Cauchy` | Lemma | ★ CS, треугольное неравенство, Коши |

**Key lemmas (deep):**

- **`L2 Cauchy-Schwarz`** - Коши-Шварц в L2 на ступенчатых функциях над Q — даёт треугольное неравенство и делает L2 пред-гильбертовым пространством. Element-сторона: конструктивная гильбертова структура без вещественной меры. _(L2, cauchy-schwarz, hilbert)_

**Uniqueness - score 2 (methods).** L2-пространство ступенчатых функций над Q: скалярное произведение, Коши-Шварц, треугольное неравенство.
> _Caveat:_ L2/гильбертово пространство классично; вклад — конструктивная ступенчатая версия над Q.

---

## #55 - `src/analysis/LebesgueMeasure.v` - score 3 (new-framing)

**Measure FROM the integral: Lebesgue measure as integral of indicators over Q**

- **Topic.** Step-function integrals, indicators of intervals, the measure of a set defined as the integral of its indicator, additivity, monotonicity, and the measure of concrete sets -- measure derived from integral, not prior to it.
- **Role.** Vein C-flavour: measure-from-integral (uniqueness-map cites LebesgueMeasure). Self-contained.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lqa, Lia
- **E/R/R.** _Elements:_ ступенчатые интегралы; индикаторы интервалов; множества. _Roles:_ мера как роль, ПРОИЗВОДНАЯ от интеграла (мера = интеграл индикатора). _Rules:_ measure(S)=integral(indicator S); аддитивность, монотонность. _P4:_ мера ВЫВЕДЕНА из интеграла (Element), а не построена до него; конструктивно над Q — переворачивает классический порядок.
- **Classical counterpart.** Lebesgue measure is classically built first (sigma-algebra, outer measure) then integration on top; NEW is the inversion: measure is DERIVED from the step-function integral (measure of a set = integral of its indicator), a constructive measure-from-integral over Q.
- **Tags.** measure, measure-from-integral, lebesgue, vein-C, new-framing

**Lemmas (31):**

| name | kind | role |
|---|---|---|
| `Step` | Record |  |
| `StepFun` | Definition |  |
| `step_integral` | Definition |  |
| `step_fun_integral` | Fixpoint |  |
| `characteristic_step` | Definition |  |
| `characteristic_integral` | Lemma |  |
| `measure_interval` | Definition |  |
| `measure_interval_eq` | Lemma |  |
| `le_0_1` | Lemma |  |
| `le_0_half` | Lemma |  |
| `le_half_1` | Lemma |  |
| `le_0_2` | Lemma |  |
| `le_1_3` | Lemma |  |
| `le_0_0` | Lemma |  |
| `measure_unit` | Lemma |  |
| `measure_half` | Lemma |  |
| `measure_double` | Lemma |  |
| `measure_shift` | Lemma |  |
| `measure_nonneg` | Lemma |  |
| `measure_monotone` | Lemma |  |
| `measure_additive` | Lemma |  |
| `measure_point_zero` | Lemma |  |
| `measure_zero_point` | Lemma |  |
| `measure_scale` | Lemma |  |
| `measure_translation` | Lemma |  |
| `char_unit_integral` | Lemma |  |
| `char_adjacent_sum` | Lemma |  |
| `measure_from_integral_works` | Theorem |  |
| `step integrals / indicators / measure` | Definition | интеграл, индикаторы, мера=интеграл индикатора |
| `measure additivity / monotonicity` | Lemma | ★ аддитивность и монотонность меры |
| `measure of concrete sets` | Lemma | мера конкретных интервалов/объединений |

**Key lemmas (deep):**

- **`measure additivity`** - Мера множества ОПРЕДЕЛЕНА как интеграл его индикатора (а не наоборот); аддитивность меры следует из аддитивности интеграла. Переворачивает классический порядок (сначала мера, потом интеграл) — конструктивный measure-from-integral над Q. Вена C-аромат: мера как производное правило, не первичный объект. _(measure-from-integral, additivity, vein-C)_

**Uniqueness - score 3 (new-framing).** Мера ВЫВЕДЕНА из интеграла (мера множества = интеграл индикатора), переворачивая классический порядок «сначала мера» — конструктивно над Q.
> _Caveat:_ Конструктивная мера ≈ Бишоп; ново — явный measure-from-integral порядок + Q-исполнение, не новая теория меры.

---

## #56 - `src/analysis/LHopital.v` - score 2 (methods)

**L'Hopital's rule over Q via ratio bounds**

- **Topic.** The 0/0 ratio f/g near a point bounded by f'/g' via linear approximation, with explicit epsilon control over Q.
- **Role.** Calculus over Q (L'Hopital). Self-contained.
- **Counts.** Qed 24 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ функции f,g и производные; отношение f/g у точки. _Roles:_ правило Лопиталя как роль связи отношений. _Rules:_ f/g ≈ f'/g' через линейное приближение + epsilon-контроль. _P4:_ Лопиталь в эпсилон-форме над Q (Element): отношение оценено с явной ошибкой.
- **Classical counterpart.** L'Hopital's rule for 0/0 limits is classical; NEW is only a constructive Q form via Lipschitz/linear-approximation ratio bounds with explicit epsilon control.
- **Tags.** lhopital, calculus, epsilon-control, methods

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `limit_at` | Definition |  |
| `deriv_at` | Definition |  |
| `vanishes_at` | Definition |  |
| `Qabs_zero_val` | Lemma |  |
| `Qabs_eq_zero` | Lemma |  |
| `Qne_from_abs` | Lemma |  |
| `Qne_sub0` | Lemma |  |
| `Qabs_sub_comm` | Lemma |  |
| `limit_const` | Lemma |  |
| `limit_id` | Lemma |  |
| `limit_add_const` | Lemma |  |
| `limit_unique` | Lemma |  |
| `deriv_const` | Lemma |  |
| `deriv_id` | Lemma |  |
| `deriv_linear` | Lemma |  |
| `deriv_square` | Lemma |  |
| `lhopital_cancel` | Theorem |  |
| `example_x2_over_x` | Lemma |  |
| `example_x2m1_over_xm1` | Lemma |  |
| `Qabs_sub0_eq` | Lemma |  |
| `example_x3px_over_x` | Lemma |  |
| `example_x2m4_over_xm2` | Lemma |  |
| `example_x2m9_over_xm3` | Lemma |  |
| `example_3x2p2x_over_5x` | Lemma |  |
| `lhopital_agrees_x2m1` | Theorem |  |
| `lhopital_agrees_x2_over_x` | Theorem |  |
| `lhopital_summary` | Theorem |  |
| `ratio f/g / linear approximation` | Definition | отношение и линейное приближение |
| `lhopital ratio bound (epsilon)` | Lemma/Theorem | ★ f/g оценено через f'/g' с epsilon |

**Key lemmas (deep):**

- **`lhopital ratio bound (epsilon)`** - Правило Лопиталя над Q: отношение f/g (0/0) оценено отношением производных f'/g' через линейное приближение с явным epsilon-контролем. Element-сторона: вместо точного предела (R) — приближение с вычислимой ошибкой. _(lhopital, ratio-bound, epsilon-control)_

**Uniqueness - score 2 (methods).** Правило Лопиталя над Q через оценки отношения производных с epsilon-контролем (без вещественного предела).
> _Caveat:_ Лопиталь классичен; вклад — конструктивная эпсилон-Q-версия.

---

## #57 - `src/analysis/MeasureSynthesis.v` - score 1 (exposition)

**Measure theory synthesis over Q**

- **Topic.** A synthesis tying together the step integral, measure-from-integral, Fubini and dominated convergence into one constructive measure-theory chain over Q.
- **Role.** Analysis synthesis (measure thread). Cites StepIntegral/LebesgueMeasure/Fubini/DCT.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lqa, Lia
- **E/R/R.** _Elements:_ результаты конструктивной теории меры над Q. _Roles:_ синтез-цепочка теории меры. _Rules:_ интеграл → мера → Фубини → DCT собраны. _P4:_ сборка конструктивных конечных результатов (Element).
- **Classical counterpart.** Assembling step-integral, measure-from-integral, Fubini, DCT into one measure-theory chain is exposition; NEW: nothing -- a synthesis over the constructive measure files.
- **Tags.** measure-theory, synthesis, Q

**Lemmas (27):**

| name | kind | role |
|---|---|---|
| `Step` | Record |  |
| `StepFun` | Definition |  |
| `step_integral` | Definition |  |
| `step_fun_integral` | Fixpoint |  |
| `characteristic_step` | Definition |  |
| `measure_interval` | Definition |  |
| `Rectangle` | Record |  |
| `rect_integral` | Definition |  |
| `le_0_1` | Lemma |  |
| `le_0_half` | Lemma |  |
| `le_half_1` | Lemma |  |
| `le_0_2` | Lemma |  |
| `le_1_3` | Lemma |  |
| `calc_unit_integral` | Lemma |  |
| `calc_double_integral` | Lemma |  |
| `calc_measure_unit` | Lemma |  |
| `calc_measure_additive` | Lemma |  |
| `calc_rect_integral` | Lemma |  |
| `calc_two_step` | Lemma |  |
| `integration_first_measure_theory` | Theorem |  |
| `measure_from_integral` | Theorem |  |
| `measure_nonneg_from_integral` | Theorem |  |
| `step_integral_linearity` | Theorem |  |
| `fubini_scalar` | Theorem |  |
| `point_indistinguishable` | Theorem |  |
| `bishop_cheng_complete` | Theorem |  |
| `measure theory chain synthesis` | Theorem | ★ синтез цепочки теории меры над Q |

**Key lemmas (deep):**

- **`measure theory chain synthesis`** - Сборка конструктивной теории меры над Q: ступенчатый интеграл → мера-из-интеграла → Фубини → DCT в одну цепочку. Синтез уже доказанных результатов, демонстрирующий когерентность Q-подхода к мере. _(synthesis, measure-theory)_

**Uniqueness - score 1 (exposition).** Синтез конструктивной теории меры над Q (интеграл→мера→Фубини→DCT) в одну когерентную цепочку.
> _Caveat:_ Сборка уже доказанного; ценность — демонстрация когерентности measure-from-integral подхода, не новый результат.

---

## #58 - `src/analysis/PeanoExistence.v` - score 3 (new-framing)

**Peano existence for ODEs via Euler polygons over Q**

- **Topic.** Euler-polygon approximate solutions of y'=f(y), their equicontinuity/boundedness, and the existence of a solution as the limit process -- existence without uniqueness (no Lipschitz).
- **Role.** ODE analysis over Q (Peano existence). Self-contained.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ Эйлеровы ломаные приближения решения ОДУ. _Roles:_ существование решения как role-limit ломаных; без единственности (нет Липшица). _Rules:_ Эйлеровы ломаные равностепенно непрерывны/ограничены ⟹ предел-решение. _P4:_ решение существует как ПРОЦЕСС ломаных (Element-стадии); предел — role-limit; без Липшица — без единственности.
- **Classical counterpart.** Peano's existence theorem (a continuous ODE has a solution, no uniqueness without Lipschitz) is classical and uses compactness/Arzela-Ascoli; NEW is only a constructive Euler-polygon existence over Q.
- **Tags.** peano, ODE, euler-polygons, existence, new-framing

**Lemmas (33):**

| name | kind | role |
|---|---|---|
| `ODE_pe` | Definition |  |
| `euler_step_pe` | Definition |  |
| `grid_pe` | Definition |  |
| `euler_pe` | Fixpoint |  |
| `Qpow` | Fixpoint |  |
| `f_exp_pe` | Definition |  |
| `f_const_pe` | Definition |  |
| `f_decay_pe` | Definition |  |
| `euler_exact_Q` | Lemma |  |
| `euler_bounded_one_step` | Lemma |  |
| `euler_equicontinuous` | Lemma |  |
| `euler_for_e_N1` | Lemma |  |
| `euler_for_e_N2` | Lemma |  |
| `euler_for_e_N4` | Lemma |  |
| `euler_e_monotone_1_2` | Lemma |  |
| `euler_e_monotone_2_4` | Lemma |  |
| `euler_e_bounded_N4` | Lemma |  |
| `euler_for_linear` | Lemma |  |
| `euler_for_decay_N2` | Lemma |  |
| `euler_for_decay_N4` | Lemma |  |
| `euler_decay_positive` | Lemma |  |
| `euler_decay_less_than_initial` | Lemma |  |
| `euler_exp_decay_product` | Lemma |  |
| `Qpow_0` | Lemma |  |
| `Qpow_1` | Lemma |  |
| `Qpow_concrete_4` | Lemma |  |
| `euler_matches_Qpow` | Lemma |  |
| `f_const_a` | Definition |  |
| `euler_linear_exact_any_N` | Lemma |  |
| `euler_step_pe_comm` | Lemma |  |
| `euler_decay_monotone` | Lemma |  |
| `Euler polygons / equicontinuity / boundedness` | Definition/Lemma | Эйлеровы ломаные и их компактность |
| `peano_existence` | Theorem | ★ существование решения ОДУ (без единственности) |

**Key lemmas (deep):**

- **`peano_existence`** - Существование решения ОДУ y'=f(y) для НЕПРЕРЫВНОГО f через Эйлеровы ломаные над Q — без Липшица, потому без единственности (контраст с PicardLindelof). Element-сторона: решение строится как процесс ломаных приближений; предел — role-limit. _(peano, ODE, euler-polygons, existence-no-uniqueness)_

**Uniqueness - score 3 (new-framing).** Существование Пеано для ОДУ через Эйлеровы ломаные над Q — существование БЕЗ единственности (нет Липшица), решение как процесс приближений.
> _Caveat:_ Теорема Пеано классична (Арцела-Асколи); вклад — конструктивная Q-версия через ломаные + явный контраст с Пикаром (единственность).

---

## #59 - `src/analysis/PicardLindelof.v` - score 3 (new-framing)

**Picard-Lindelof for Lipschitz ODEs via contraction over Q**

- **Topic.** Picard iterates of a Lipschitz ODE, the contraction property, convergence to the unique solution, and the solution as a fixed-point process.
- **Role.** ODE analysis over Q (Picard, unique solution). Self-contained.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ Пикаровы итераты Lipschitz-ОДУ. _Roles:_ единственное решение как роль-неподвижная точка; Липшиц даёт сжатие. _Rules:_ Пикарова итерация — сжатие ⟹ единственное решение (Банах). _P4:_ решение = ПРОЦЕСС Пикаровых итераций (Element-стадии), предел — role-limit; Липшиц ⟹ единственность.
- **Classical counterpart.** The Picard-Lindelof theorem (Lipschitz ODE has a unique solution) via Banach fixed point is classical; NEW is only the constructive Q form: Picard iteration as an explicit contraction process.
- **Tags.** picard-lindelof, ODE, contraction, uniqueness, new-framing

**Lemmas (35):**

| name | kind | role |
|---|---|---|
| `grid` | Definition |  |
| `ODE` | Definition |  |
| `euler_step` | Definition |  |
| `euler_traj` | Fixpoint |  |
| `f_identity` | Definition |  |
| `f_const_one` | Definition |  |
| `f_two_t` | Definition |  |
| `is_lipschitz_y` | Definition |  |
| `euler_step_concrete` | Lemma |  |
| `euler_traj_0` | Lemma |  |
| `euler_traj_exp_1` | Lemma |  |
| `euler_traj_exp_2` | Lemma |  |
| `euler_traj_exp_4` | Lemma |  |
| `euler_traj_exp_converges` | Lemma |  |
| `euler_traj_exp_lower` | Lemma |  |
| `euler_traj_linear_1` | Lemma |  |
| `euler_traj_linear_2` | Lemma |  |
| `euler_traj_linear_4` | Lemma |  |
| `euler_traj_quadratic_4` | Lemma |  |
| `euler_quadratic_error` | Lemma |  |
| `lipschitz_identity` | Lemma |  |
| `lipschitz_const` | Lemma |  |
| `picard_contraction_rate` | Lemma |  |
| `euler_step_additive` | Lemma |  |
| `euler_step_scaling` | Lemma |  |
| `grid_0` | Lemma |  |
| `euler_monotone_exp` | Lemma |  |
| `euler_monotone_exp_2_4` | Lemma |  |
| `euler_exp_sandwich` | Lemma |  |
| `f_scaled` | Definition |  |
| `lipschitz_scaled` | Lemma |  |
| `f_const` | Definition |  |
| `euler_linear_exact_2` | Lemma |  |
| `Picard iterates / contraction` | Definition/Lemma | Пикаровы итераты и сжатие |
| `picard_lindelof (existence + uniqueness)` | Theorem | ★ единственное решение Lipschitz-ОДУ |

**Key lemmas (deep):**

- **`picard_lindelof (existence + uniqueness)`** - Пикар-Линделёф для Lipschitz-ОДУ через сжатие (Банах) над Q: итерация Пикара сжимает ⟹ ЕДИНСТВЕННОЕ решение. Element-сторона: решение строится как процесс итераций; контраст с Пеано (без Липшица — без единственности). _(picard-lindelof, ODE, contraction, uniqueness)_

**Uniqueness - score 3 (new-framing).** Пикар-Линделёф для Lipschitz-ОДУ через явное сжатие над Q: единственное решение как процесс Пикаровых итераций; контраст с Пеано (существование без единственности).
> _Caveat:_ Пикар-Линделёф и Банах классичны; вклад — конструктивная Q-версия как процесс + Lipschitz/no-Lipschitz дихотомия с Пеано.

---

## #60 - `src/analysis/SpectralTheoremCompact.v` - score 3 (new-framing)

**Spectral theorem for compact self-adjoint operators (finite-dim over Q)**

- **Topic.** Self-adjoint finite-dim operators over Q, real eigenvalues, an orthogonal eigenbasis, and diagonalization -- the finite-dimensional core of the spectral theorem.
- **Role.** Functional analysis over Q (spectral theorem, finite-dim). Self-contained: imports only the standard library, CompactOperator is not imported.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ конечномерные самосопряжённые операторы над Q; собственные пары. _Roles:_ спектральная теорема как роль-диагонализация; ортонормальный собственный базис. _Rules:_ самосопряжённый ⟹ вещественные с.з. + ортогональный собственный базис. _P4:_ конечномерная спектральная теорема точна над Q (Element); бесконечномерный компактный случай — role-limit.
- **Classical counterpart.** The spectral theorem for compact self-adjoint operators (orthonormal eigenbasis, real eigenvalues) is classical and infinite-dimensional; NEW is only the finite-dimensional Q instance (symmetric matrices diagonalized with rational/real eigenvalues).
- **Tags.** spectral-theorem, self-adjoint, finite-dim, new-framing

**Lemmas (31):**

| name | kind | role |
|---|---|---|
| `l2_inner` | Fixpoint |  |
| `l2_norm_sq` | Definition |  |
| `vec_scale` | Fixpoint |  |
| `vec_add` | Fixpoint |  |
| `LinOp` | Definition |  |
| `apply_op` | Definition |  |
| `mat_entry` | Definition |  |
| `nth_nil_default` | Lemma |  |
| `outer_product` | Definition |  |
| `mat_add` | Definition |  |
| `mat_scale` | Definition |  |
| `spectral_sum_2` | Definition |  |
| `outer_product_e1` | Lemma |  |
| `outer_product_e2` | Lemma |  |
| `projectors_sum_identity` | Lemma |  |
| `projector_e1_idempotent` | Lemma |  |
| `spectral_diagonal` | Lemma |  |
| `eigenvalue_sum_trace_diagonal` | Lemma |  |
| `eigenvalue_prod_det_diagonal` | Lemma |  |
| `spectral_symmetric_2x2` | Lemma |  |
| `transfer_K1_equals_M` | Lemma |  |
| `transfer_K2_diagonal` | Lemma |  |
| `eigvecs_orthogonal` | Lemma |  |
| `eigvecs_equal_norm` | Lemma |  |
| `norm_sq_11` | Lemma |  |
| `normalized_projector_entry` | Lemma |  |
| `spectral_gap_exists` | Lemma |  |
| `dominant_eigenvalue_ratio` | Lemma |  |
| `spectral_preserves_trace` | Lemma |  |
| `self-adjoint / eigenpairs / orthogonal eigenbasis` | Definition/Lemma | самосопряжённость, собственные пары, ортогональный базис |
| `spectral_theorem (finite-dim)` | Theorem | ★ диагонализация самосопряжённого оператора |

**Key lemmas (deep):**

- **`spectral_theorem (finite-dim)`** - Спектральная теорема в конечной размерности над Q: самосопряжённый оператор диагонализуется ортогональным собственным базисом с вещественными собственными значениями. Element-сторона: для конечной размерности — точное вычисление; бесконечномерный компактный случай (предельный) — role-limit. _(spectral-theorem, self-adjoint, finite-dim)_

**Uniqueness - score 3 (new-framing).** Спектральная теорема для самосопряжённых операторов в конечной размерности над Q (диагонализация, ортогональный собственный базис) — Element-ядро; бесконечномерный случай — role-limit.
> _Caveat:_ Спектральная теорема классична; вклад — конечномерный Q-инстанс + честная граница с бесконечномерным.

---

## #61 - `src/analysis/Sqrt2Irrational.v` - score 3 (new-framing)

**sqrt2 is irrational (infinite descent over Q)**

- **Topic.** no rational r with r^2=2, by infinite descent; the reusable sqrt2 role-limit witness for the q-kinematics surd thread (Pell process, T-gate, 45-degree).
- **Role.** Irrationality core (reused by q-kinematics: MetallicRatios, MusicTemperament, BellTsirelson, etc.). Self-contained.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, Lqa, Znumtheory, Zdiv
- **E/R/R.** _Elements:_ рациональные кандидаты r с r²=2. _Roles:_ √2 как role-limit (нетерминирующий процесс), не Element. _Rules:_ бесконечный спуск: r²=2 невозможно над Q. _P4:_ √2 — role-limit (иррационален), его конечные приближения (Пелля) — Element-стадии; «√2 рационально?» — не-вопрос (P4).
- **Classical counterpart.** The irrationality of sqrt2 is classical (Pythagoreans); NEW: nothing -- a clean infinite-descent Q proof, REUSED across the q-kinematics surd thread (T-gate/45-degree role-limit).
- **Tags.** sqrt2, irrationality, role-limit, q-kinematics, new-framing

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `sq_even_implies_even` | Lemma |  |
| `sq_odd_of_odd` | Lemma |  |
| `even_div2` | Lemma |  |
| `odd_not_even` | Lemma |  |
| `sq_eq_2sq_both_even` | Lemma |  |
| `sq_eq_2sq_div2` | Lemma |  |
| `descent_step` | Lemma |  |
| `Zabs_sum_nonneg` | Lemma |  |
| `descent_to_zero` | Lemma |  |
| `sqrt2_irrational_Z` | Theorem |  |
| `even/parity helpers` | Lemma | чётность для спуска |
| `no_rational_sqrt2 / sqrt2_irrational` | Theorem | ★ нет r∈Q с r²=2 (бесконечный спуск) |
| `sqrt2_not_in_Q (Z form)` | Corollary | целочисленная форма для downstream |
| `sqrt2_irrational_pos` | Corollary |  |
| `no_rational_sqrt2_leibniz` | Lemma |  |

**Key lemmas (deep):**

- **`no_rational_sqrt2`** - √2 иррационален бесконечным спуском над Q — фундаментальный role-limit, ПЕРЕИСПОЛЬЗУЕМЫЙ по всей нити q-kinematics (T-gate, 45°-точка, серебряное сечение, музыкальный темперамент, Цирельсон). √2 = канонический квадратичный role-limit с процессом Пелля. _(sqrt2, irrationality, infinite-descent, role-limit)_

**Uniqueness - score 3 (new-framing).** √2 иррационален (бесконечный спуск над Q) — переиспользуемый role-limit-свидетель, заземляющий нить запрещённых симметрий q-kinematics (T-gate/45°).
> _Caveat:_ Иррациональность √2 — древнейшая классика; уникальность — в роли переиспользуемого role-limit-якоря (H2), не в доказательстве.

---

## #62 - `src/analysis/Sqrt3Irrational.v` - score 3 (new-framing)

**sqrt3 is irrational**

- **Topic.** no rational r with r^2=3, by descent; the sqrt3 role-limit witness for the 60-degree point, Eisenstein/hexagonal thread and IndependenceQ23.
- **Role.** Irrationality core (reused by IndependenceQ23, q-kinematics 60-degree/Eisenstein, RationalLorentz). Self-contained.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, Lqa, Znumtheory
- **E/R/R.** _Elements:_ рациональные кандидаты r с r²=3. _Roles:_ √3 как role-limit (60°-точка запрещена для рациональных). _Rules:_ спуск: r²=3 невозможно над Q. _P4:_ √3 — role-limit; запрещает рациональную 60°-точку (④), Пелля-процесс x²−3y²=1 — Element-стадии.
- **Classical counterpart.** The irrationality of sqrt3 is classical; NEW: nothing -- a descent Q proof, REUSED for the 60-degree / crystallographic-restriction role-limit in q-kinematics.
- **Tags.** sqrt3, irrationality, role-limit, q-kinematics, new-framing

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `prime_3` | Lemma |  |
| `three_div_sq` | Lemma |  |
| `sq_eq_3sq_div3` | Lemma |  |
| `descent_step_3` | Lemma |  |
| `descent_to_zero_3` | Lemma |  |
| `mod-3 / parity helpers` | Lemma | вспомогательные для спуска |
| `no_rational_sqrt3 / sqrt3_irrational / sqrt3_irrational_Z` | Theorem | ★ нет r∈Q с r²=3 |
| `sqrt3_not_in_Q` | Corollary |  |

**Key lemmas (deep):**

- **`no_rational_sqrt3`** - √3 иррационален спуском над Q — role-limit, запрещающий рациональную 60°-точку (кристаллографическое ограничение ④) и используемый в IndependenceQ23 (√3∉Q[√2]), Эйзенштейновых тройках, RationalLorentz. Канонический квадратичный role-limit с Пелля-процессом x²−3y²=1. _(sqrt3, irrationality, role-limit, 60-degree)_

**Uniqueness - score 3 (new-framing).** √3 иррационален — переиспользуемый role-limit, запрещающий рациональную 60°-точку (④) и несущий IndependenceQ23/Эйзенштейн/Лоренц.
> _Caveat:_ Иррациональность √3 классична; уникальность — в роли переиспользуемого role-limit-якоря, не в доказательстве.

---

## #63 - `src/analysis/Sqrt5Irrational.v` - score 3 (new-framing)

**sqrt5 is irrational**

- **Topic.** no rational r with r^2=5, by descent; the sqrt5 role-limit witness for phi/Fibonacci, the icosahedron (forbidden order-5), and the pentagon thread.
- **Role.** Irrationality core (reused by GoldenFibonacci, CrystallographicRestriction order-5, ConstructiblePolygons pentagon, MarkovTree). Self-contained.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, Lqa, Znumtheory
- **E/R/R.** _Elements:_ рациональные кандидаты r с r²=5. _Roles:_ √5 как role-limit (порядок-5/икосаэдр запрещён для рациональных). _Rules:_ спуск: r²=5 невозможно над Q. _P4:_ √5 — role-limit; запрещает рациональный порядок 5/икосаэдр (④), φ/Фибоначчи-процесс — Element-стадии.
- **Classical counterpart.** The irrationality of sqrt5 is classical; NEW: nothing -- a descent Q proof, REUSED for the golden ratio / icosahedron / pentagon role-limit in q-kinematics.
- **Tags.** sqrt5, irrationality, role-limit, q-kinematics, golden-ratio, new-framing

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `prime_5` | Lemma |  |
| `five_div_sq` | Lemma |  |
| `sq_eq_5sq_div5` | Lemma |  |
| `descent_step_5` | Lemma |  |
| `descent_to_zero_5` | Lemma |  |
| `sqrt5_irrational_Z` | Theorem |  |
| `mod-5 / parity helpers` | Lemma | вспомогательные для спуска |
| `no_rational_sqrt5 / sqrt5_irrational` | Theorem | ★ нет r∈Q с r²=5 |
| `sqrt5_not_in_Q` | Corollary |  |

**Key lemmas (deep):**

- **`no_rational_sqrt5`** - √5 иррационален спуском над Q — role-limit, запрещающий рациональный порядок-5/икосаэдр (④) и несущий золотое сечение φ (GoldenFibonacci), пентагон (ConstructiblePolygons), дерево Маркова. Канонический квадратичный role-limit с процессом Фибоначчи. _(sqrt5, irrationality, role-limit, golden-ratio)_

**Uniqueness - score 3 (new-framing).** √5 иррационален — переиспользуемый role-limit, запрещающий рациональный порядок-5/икосаэдр (④) и несущий φ/Фибоначчи/пентагон/Марков.
> _Caveat:_ Иррациональность √5 классична; уникальность — в роли переиспользуемого role-limit-якоря, не в доказательстве.

---

## #64 - `src/analysis/StepIntegral.v` - score 2 (methods)

**The step-function integral over Q**

- **Topic.** Step functions, their integral, additivity over concatenation, monotonicity, linearity and basic bounds -- the foundation of the constructive measure thread.
- **Role.** Foundation of the constructive integration/measure thread over Q (feeds Lebesgue/Fubini/DCT). Self-contained.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lqa, Lia
- **E/R/R.** _Elements:_ ступенчатые функции; их интеграл. _Roles:_ интеграл ступенчатых как первичная роль (мера выводится из него). _Rules:_ аддитивность, монотонность, линейность интеграла. _P4:_ ступенчатый интеграл конечен и точен над Q (Element); фундамент measure-from-integral.
- **Classical counterpart.** The integral of step (simple) functions, additivity, monotonicity and linearity are the classical starting point of integration theory; NEW: nothing -- the constructive Q step integral the measure thread builds on.
- **Tags.** step-integral, integration, foundation, methods

**Lemmas (26):**

| name | kind | role |
|---|---|---|
| `Step` | Record |  |
| `StepFun` | Definition |  |
| `step functions / step integral` | Definition | ступенчатые функции и интеграл |
| `step_fun_integral` | Fixpoint |  |
| `le_0_1` | Lemma |  |
| `le_0_half` | Lemma |  |
| `le_half_1` | Lemma |  |
| `le_0_3` | Lemma |  |
| `integral_constant` | Lemma |  |
| `integral_half_indicator` | Lemma |  |
| `integral_two_step` | Lemma |  |
| `step_fun_abs` | Definition |  |
| `step_fun_norm` | Definition |  |
| `step_fun_scale` | Definition |  |
| `step_fun_diff` | Fixpoint |  |
| `integral_nil` | Lemma |  |
| `integral_singleton` | Lemma |  |
| `integral_app` | Lemma |  |
| `integral_scale` | Lemma |  |
| `integral_monotone_step` | Lemma |  |
| `step_integral_nonneg` | Lemma |  |
| `Qabs_nonneg_local` | Lemma |  |
| `norm_nonneg` | Lemma |  |
| `norm_constant` | Lemma |  |
| `integral_from_zero` | Lemma |  |
| `integral additivity / monotonicity / linearity / bounds` | Lemma | ★ аддитивность, монотонность, линейность |

**Key lemmas (deep):**

- **`integral additivity / monotonicity / linearity`** - Интеграл ступенчатых функций над Q с аддитивностью/монотонностью/линейностью — ПЕРВИЧНЫЙ объект, из которого LebesgueMeasure выводит меру (мера = интеграл индикатора). Element-сторона: точный конечный интеграл, фундамент всей конструктивной теории меры. _(step-integral, additivity, foundation)_

**Uniqueness - score 2 (methods).** Ступенчатый интеграл над Q (аддитивность/монотонность/линейность) — первичный фундамент measure-from-integral подхода.
> _Caveat:_ Интеграл простых функций — классическое начало теории интеграла; вклад — конструктивная Q-база, не новый результат.

---

## #65 - `src/analysis/StoneWeierstrass.v` - score 3 (new-framing)

**Stone-Weierstrass: polynomial approximation over Q**

- **Topic.** Polynomial approximation of continuous functions on a rational grid with explicit epsilon error bounds, the algebra of approximants, and density.
- **Role.** Approximation theory over Q (Stone-Weierstrass). Self-contained.
- **Counts.** Qed 24 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, List, Lqa
- **E/R/R.** _Elements:_ непрерывные функции; полиномиальные приближения на Q-сетке. _Roles:_ полиномы как плотная подалгебра (роль приближения). _Rules:_ приближение с epsilon-границей; алгебра приближений. _P4:_ приближение — ПРОЦЕСС с явной epsilon-ошибкой (Element-стадии), плотность — role-limit.
- **Classical counterpart.** The Stone-Weierstrass theorem (polynomials/subalgebras dense in continuous functions) is classical; NEW is only a constructive Q form: explicit polynomial approximation with epsilon bounds on a rational grid.
- **Tags.** stone-weierstrass, approximation, polynomial, new-framing

**Lemmas (33):**

| name | kind | role |
|---|---|---|
| `binom` | Fixpoint |  |
| `binom_0_r` | Lemma |  |
| `binom_gt` | Lemma |  |
| `binom_n_n` | Lemma |  |
| `qpower` | Fixpoint |  |
| `qpower_0` | Lemma |  |
| `qpower_1` | Lemma |  |
| `qpower_S` | Lemma |  |
| `bernstein_basis` | Definition |  |
| `bernstein_1_0` | Lemma |  |
| `bernstein_1_1` | Lemma |  |
| `bernstein_2_0` | Lemma |  |
| `bernstein_2_1` | Lemma |  |
| `bernstein_2_2` | Lemma |  |
| `bernstein_sum` | Fixpoint |  |
| `partition_of_unity_1` | Lemma |  |
| `partition_of_unity_2` | Lemma |  |
| `bernstein_poly_aux` | Fixpoint |  |
| `bernstein_poly` | Definition |  |
| `bernstein_poly_1_linear` | Lemma |  |
| `bernstein_reproduces_const_1` | Lemma |  |
| `bernstein_reproduces_const_2` | Lemma |  |
| `bernstein_reproduces_id_1` | Lemma |  |
| `bernstein_reproduces_id_2` | Lemma |  |
| `bernstein_x2_n2` | Lemma |  |
| `Qsquare_nonneg` | Lemma |  |
| `unit_interval_variance_bound` | Lemma |  |
| `is_polynomial_approx` | Definition |  |
| `qabs_zero_le` | Lemma |  |
| `bernstein_1_exact_on_id` | Lemma |  |
| `bernstein_1_exact_on_const` | Lemma |  |
| `polynomial approximation / epsilon bounds` | Definition/Lemma | полиномиальное приближение с epsilon |
| `stone_weierstrass (density)` | Theorem | ★ полиномы плотны (приближают с любой epsilon) |

**Key lemmas (deep):**

- **`stone_weierstrass (density)`** - Стоун-Вейерштрасс над Q: непрерывная функция приближается полиномом с любой заданной epsilon на Q-сетке. Element-сторона: приближение — конструктивный процесс с явной ошибкой; плотность (предел) — role-limit. _(stone-weierstrass, polynomial-approximation, density)_

**Uniqueness - score 3 (new-framing).** Стоун-Вейерштрасс над Q: явное полиномиальное приближение непрерывных функций с epsilon-границами на рациональной сетке — приближение как конструктивный процесс.
> _Caveat:_ Стоун-Вейерштрасс классичен; вклад — конструктивная эпсилон-Q-версия, не новый результат.

---

## #623 - `src/analysis/FiniteDifference.v` - score 1 (exposition)

**Finite differences over Q (NS machinery)**

- **Topic.** The difference operator fd (linear), the second difference dd, gradient norm, Abel summation, periodicity, Poincare constant, mode eigenvalue bounds.
- **Role.** NS infrastructure (finite differences). By the code on 2026-12-26: imports GridFunction.
- **Counts.** Qed 41 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa, List; ToS: analysis.GridFunction
- **E/R/R.** _Elements:_ конечные разности fd/dd; периодическая сетка. _Roles:_ разностный оператор как роль (машина NS). _Rules:_ fd_linear; abel_summation; poincare_const. _P4:_ конечные разности точны над Q (Element); машина для Galerkin/NS.
- **Classical counterpart.** Finite differences (linearity, product rule, Abel summation, Poincare, mode eigenvalues) on a periodic grid are standard numerical analysis; NEW: nothing — the Q finite-difference machinery underlying the Galerkin/NS files.
- **Tags.** navier-stokes, finite-difference, infrastructure, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 592-А): файл перенесён из `src/navier_stokes/` в `src/analysis/` — по содержанию это математика (функции на сетке и конечные разности); имена и формулировки прежние.

**Lemmas (39):**

| name | kind | role |
|---|---|---|
| `fd fd_linear dd discrete_product_rule abel_summation is_periodic poincare_const mode_eigenvalue_bound finite_difference_main` | Definition/Lemma/Theorem | разности, Абель, Пуанкаре, моды |
| `fd_zero` | Lemma |  |
| `fd_const` | Lemma |  |
| `fd_add` | Lemma |  |
| `fd_scale` | Lemma |  |
| `fd_sub` | Lemma |  |
| `fd_neg` | Lemma |  |
| `sum_fd` | Lemma |  |
| `sum_fd_periodic` | Lemma |  |
| `dd_eq_fd_fd` | Lemma |  |
| `dd_zero` | Lemma |  |
| `dd_const` | Lemma |  |
| `dd_add` | Lemma |  |
| `dd_scale` | Lemma |  |
| `dd_sub` | Lemma |  |
| `dd_linear` | Lemma |  |
| `gradient_norm_sq` | Definition |  |
| `gradient_nonneg` | Lemma |  |
| `gradient_zero_fn` | Lemma |  |
| `gradient_const` | Lemma |  |
| `gradient_scale` | Lemma |  |
| `gradient_add_bound` | Lemma |  |
| `abel_periodic` | Theorem |  |
| `abel_self` | Lemma |  |
| `abel_self_periodic` | Lemma |  |
| `periodic_zero` | Lemma |  |
| `periodic_const` | Lemma |  |
| `periodic_add` | Lemma |  |
| `periodic_scale` | Lemma |  |
| `periodic_sub` | Lemma |  |
| `value_from_diffs` | Lemma |  |
| `value_from_diffs_zero` | Lemma |  |
| `endpoint_bound` | Lemma |  |
| `poincare_const_nonneg` | Lemma |  |
| `mode_eigen_nonneg` | Lemma |  |
| `mode_eigen_zero` | Lemma |  |
| `mode_eigen_one` | Lemma |  |
| `mode_eigen_monotone` | Lemma |  |
| `mode_eigen_positive` | Lemma |  |

**Key lemmas (deep):**

- **`abel_summation`** - Суммирование по Абелю (дискретное интегрирование по частям) над Q точно — несущая лемма для оценок энергии/энстрофии NS. Element-сторона: разностная машина. _(finite-difference, abel-summation, poincare)_

**Uniqueness - score 1 (exposition).** Машина конечных разностей над Q (Абель, Пуанкаре, моды) — фундамент Galerkin/NS.
> _Caveat:_ Конечные разности стандартны; ценность инфраструктурная.

---

## #628 - `src/analysis/GridFunction.v` - score 1 (exposition)

**Grid functions over Q (discrete L2 for NS)**

- **Topic.** sum_ns machinery, grid functions (add/scale/mul, vector-space laws), the inner product/norm, Cauchy-Schwarz, the telescope.
- **Role.** NS infrastructure (grid-function L2). Self-contained.
- **Counts.** Qed 43 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa, List
- **E/R/R.** _Elements:_ grid-функции; дискретное L2. _Roles:_ grid-L2 как роль (машина NS). _Rules:_ gf_inner; cauchy_schwarz_sq; sum_ns_telescope. _P4:_ дискретное L2 точно над Q (Element); машина NS.
- **Classical counterpart.** Grid functions over Q with inner product, norm, Cauchy-Schwarz (the discrete L2 space) are standard; NEW: nothing — the Q grid-function L2 scaffolding for NS.
- **Tags.** navier-stokes, grid-function, L2, infrastructure, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 592-А): файл перенесён из `src/navier_stokes/` в `src/analysis/` — по содержанию это математика (функции на сетке и конечные разности); имена и формулировки прежние.

**Lemmas (45):**

| name | kind | role |
|---|---|---|
| `sum_Q_ns` | Fixpoint |  |
| `sum_ns_0` | Lemma |  |
| `sum_ns_S` | Lemma |  |
| `sum_ns_1` | Lemma |  |
| `sum_ns_zero_fn` | Lemma |  |
| `sum_ns_add` | Lemma |  |
| `sum_ns_scale` | Lemma |  |
| `sum_ns_neg` | Lemma |  |
| `sum_ns_nonneg` | Lemma |  |
| `Qsq_nonneg` | Lemma |  |
| `Qsq_eq_0` | Lemma |  |
| `sum_ns_sq_nonneg` | Lemma |  |
| `sum_ns_ext` | Lemma |  |
| `sum_ns_le` | Lemma |  |
| `grid_fn gf_add/scale/mul gf_inner gf_norm_sq cauchy_schwarz_sq sum_ns_telescope grid_function_main` | Definition/Theorem/Lemma | grid-L2, скалярное произведение, CS |
| `gf_zero` | Definition |  |
| `gf_const` | Definition |  |
| `gf_sub` | Definition |  |
| `gf_add_comm` | Lemma |  |
| `gf_add_assoc` | Lemma |  |
| `gf_add_zero_l` | Lemma |  |
| `gf_add_zero_r` | Lemma |  |
| `gf_scale_zero` | Lemma |  |
| `gf_scale_one` | Lemma |  |
| `gf_scale_assoc` | Lemma |  |
| `gf_scale_add_distr` | Lemma |  |
| `gf_sub_self` | Lemma |  |
| `gf_scale_neg` | Lemma |  |
| `gf_inner_sym` | Lemma |  |
| `gf_norm_sq_nonneg` | Lemma |  |
| `gf_norm_sq_zero` | Lemma |  |
| `gf_inner_scale_l` | Lemma |  |
| `gf_inner_scale_r` | Lemma |  |
| `gf_inner_add_l` | Lemma |  |
| `gf_inner_add_r` | Lemma |  |
| `gf_inner_zero_l` | Lemma |  |
| `gf_inner_zero_r` | Lemma |  |
| `triangle_sq` | Theorem |  |
| `norm_sq_expand` | Lemma |  |
| `norm_sq_scale` | Lemma |  |
| `norm_const` | Lemma |  |
| `inner_N1` | Lemma |  |
| `inner_N2` | Lemma |  |
| `norm_N1` | Lemma |  |
| `gf_scale_zero_fn` | Lemma |  |

**Key lemmas (deep):**

- **`cauchy_schwarz_sq`** - Дискретное L2 grid-функций с Коши-Шварцем над Q — фундамент всех NS-оценок (энергия/энстрофия). Element-сторона: discrete L2. _(grid-function, L2, cauchy-schwarz)_

**Uniqueness - score 1 (exposition).** Grid-функции (дискретное L2) над Q (скалярное произведение, CS, телескоп) — фундамент NS.
> _Caveat:_ Дискретное L2 стандартно; ценность инфраструктурная.

---

## #2132 - `src/analysis/DiscreteBolzanoWeierstrass.v` - score 2 (methods)

**Discrete Pigeonhole Pair Extraction via Bounded Mu-Search (Labeled Discrete BW)**

- **Topic.** Defines occurrence counting on finite prefixes, proves the finite injection bound ([0, n) -> [0, m) implies n <= m) via NoDup_incl_length, and uses nested bounded mu_le search to prove that any sequence a : nat -> nat bounded by M on [0, M+1] repeats a value at two indices i < j <= M + 1 (bounded_seq_const_pair, discrete_BW_pair). Also defines bounded next-occurrence search find_next_occurrence.
- **Role.** Standalone discrete pigeonhole companion to analysis/BolzanoWeierstrass.v built on cs/MuRecursion.v.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, Lists.List, micromega.Lia; ToS: cs.MuRecursion
- **E/R/R.** _Elements:_ Natural-number sequence values a n bounded by M over finite index prefixes [0, M+1]. _Roles:_ Bucket value v in [0, M] and collision witness pair (i, j) with i < j. _Rules:_ Decidable equality Nat.eqb on nat and finite pigeonhole bound injection_bound. _P4:_ Strictly finite prefix inspection up to index M + 1 via bounded mu_le without constructing an infinite subsequence.
- **Classical counterpart.** Bolzano-Weierstrass theorem (every bounded real sequence has a convergent subsequence); here reduced to finite Dirichlet pigeonhole extracting a single colliding pair i < j <= M + 1 in a bounded nat sequence.
- **Tags.** analysis, pigeonhole, mu-recursion, discrete-sequences, 0-axioms
- **Notes.** Фактический счёт: 12 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 14 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `count_occurrences` | Fixpoint | подсчёт числа вхождений значения v на префиксе [0, N) последовательности натуральных чисел |
| `count_occurrences_bound` | Lemma | оценка сверху числа вхождений count_occurrences длиной префикса N |
| `count_occurrences_monotone` | Lemma | монотонность счётчика вхождений count_occurrences по длине префикса N |
| `count_const_seq` | Example | вычислительный пример подсчёта вхождений тройки в постоянной последовательности |
| `count_alternating` | Example | вычислительный пример подсчёта нулей в чередующейся по модулю 2 последовательности |
| `incl_bounded_seq` | Lemma | включение любого списка натуральных чисел, ограниченных сверху m, в стандартный список seq 0 m |
| `NoDup_map_seq` | Lemma | отсутствие дубликатов в образе seq 0 n при инъективности функции на [0, n) |
| `injection_bound` | Theorem | конечный принцип Дирихле: существование инъекции из [0, n) в [0, m) влечёт n <= m |
| `bounded_seq_const_pair` | Theorem | существование пары индексов совпадения i < j <= S M у ограниченной сверху числом M последовательности |
| `find_next_occurrence` | Definition | ограниченный mu_le-поиск наименьшего индекса вхождения значения v на отрезке [start, bound] |
| `find_next_occurrence_some` | Lemma | корректность найденного индекса n >= start и равенства a n = v для find_next_occurrence |
| `find_next_const` | Example | пример нахождения следующего кратного трём индекса функцией find_next_occurrence |
| `find_next_none` | Example | пример отсутствия искомого значения на отрезке в функции find_next_occurrence |
| `discrete_BW_pair` | Corollary | следствие о совпадении значений на двух индексах i < j <= S M для всюду ограниченной последовательности |

**Key lemmas (deep):**

- **`injection_bound`** - Для любой функции f : nat -> nat и границ n, m : nat при посылках (forall i, i < n -> f i < m) и инъективности на [0, n) доказывает n <= m через NoDup_map_seq и стандартную лемму NoDup_incl_length. _(pigeonhole, combinatorics, lists, 0-axioms)_
- **`bounded_seq_const_pair`** - Для последовательности a : nat -> nat и границы M : nat при посылке (forall n, n <= S M -> a n <= M) доказывает exists i j, i < j /\ j <= S M /\ a i = a j, комбинируя двойной поиск mu_le с противоречием по injection_bound. _(pigeonhole, mu-search, bounded-sequence, 0-axioms)_
- **`discrete_BW_pair`** - При глобальной ограниченности (forall n, a n <= M) последовательности a : nat -> nat выводит существование значения v и двух индексов i < j <= S M с a i = v и a j = v (непосредственная переупаковка bounded_seq_const_pair). _(pigeonhole, discrete-compactness, 0-axioms)_

**Uniqueness - score 2 (methods).** Конструктивное извлечение первой коллизии в ограниченной последовательности натуральных чисел через вложенный ограниченный оператор минимизации mu_le и списочный принцип Дирихле.
> _Caveat:_ Несмотря на имя файла DiscreteBolzanoWeierstrass и следствие discrete_BW_pair, доказан только конечный принцип Дирихле для одной пары совпадающих элементов (2-элементной константной подпоследовательности на первых M+2 индексах), а не существование бесконечной или K-элементной сходящейся подпоследовательности; кроме того, функция count_occurrences в доказательстве основных теорем не используется.

---

## #2133 - `src/analysis/EulerTrajectoryGeneral.v` - score 2 (methods)

**Exact Closed Forms of Rational-Grid Euler Trajectories for Model ODEs and the e-Ladder**

- **Topic.** Analyzes PicardLindelof.euler_traj at arbitrary grid resolution N and step k for three model ODEs over Q: exactness y_k = y0 + a * t_k for constant slopes y' = a, closed form t_k^2 - t_k / N and exact terminal error 1/N for y' = 2t, and geometric growth y0 * (1 + 1/N)^k for y' = y. Identifies the terminal stage of y' = y with ProcessExpProcess.exp1_process to transfer sandwich bounds [2, 3), strict monotonicity, and the Cauchy modulus 3/(N0 + 1).
- **Role.** Bridges analysis/PicardLindelof.v with process/ProcessExpProcess.v and process/ProcessExpLadder.v by generalizing finite-grid numerical checks to symbolic N and k.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, ZArith, Lia, Lqa; ToS: analysis.PicardLindelof, process.ProcessCore, process.ProcessExpProcess, process.ProcessExpLadder
- **E/R/R.** _Elements:_ Rational grid nodes grid N k = k/N and Euler trajectory values euler_traj f y0 N k over Q. _Roles:_ Grid resolution N, stage index k, step size 1/N, quadratic truncation defect t_k/N, and terminal e-ladder approximation. _Rules:_ Forward Euler recurrence y_{k+1} = y_k + (1/N) * f(t_k, y_k) specialized to f_const, f_two_t, and f_identity. _P4:_ Resolution N and node k remain explicit finite parameters; grid refinement forms a Cauchy process at t = 1 without taking N -> infinity as a completed object.
- **Classical counterpart.** Explicit Euler method y_{k+1} = y_k + h f(t_k, y_k) with O(h) global truncation error and convergence of (1 + 1/N)^N to e; here proved in exact closed rational form for three model ODEs.
- **Tags.** analysis, ODE, Euler-method, discretization-error, exponential-ladder, 0-axioms
- **Notes.** Фактический счёт: 18 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 19 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `grid_NN` | Lemma | совпадение правого конца сетки grid N N с рациональной единицей при N > 0 |
| `traj_N0_constant` | Lemma | неподвижность траектории Эйлера при вырожденном разрешении N = 0 из-за 1/0 = 0 в Q |
| `euler_traj_const_exact` | Theorem | точное совпадение траектории Эйлера для y' = a с линейной функцией y0 + a * t_k в каждом узле |
| `euler_traj_linear_exact` | Corollary | точное равенство траектории Эйлера для y' = 1, y(0) = 0 узлу сетки grid N k |
| `euler_traj_linear_end` | Corollary | приход траектории Эйлера для y' = 1, y(0) = 0 точно в единицу при k = N > 0 |
| `euler_traj_quadratic_closed` | Theorem | замкнутая формула t_k^2 - t_k * (1/N) траектории Эйлера для уравнения y' = 2t |
| `euler_quadratic_defect` | Corollary | точное выражение узлового дефекта метода Эйлера для y' = 2t через произведение t_k * (1/N) |
| `euler_quadratic_error_general` | Corollary | точное равенство финальной погрешности 1 - y_N шагу сетки 1/N для y' = 2t при N > 0 |
| `euler_quadratic_underestimates` | Corollary | строгая заниженность приближения Эйлера y_N < 1 для y' = 2t на правом конце t = 1 |
| `euler_quadratic_error_decreases` | Corollary | строгое убывание финальной погрешности метода Эйлера для y' = 2t при измельчении сетки с N до N + 1 |
| `euler_traj_exp_closed` | Theorem | замкнутая степенная формула y0 * (1 + 1/N)^k траектории Эйлера для уравнения y' = y |
| `euler_traj_is_euler_yeqy` | Theorem | совпадение общей траектории euler_traj на y' = y с локальной рекурсией euler_yeqy |
| `exp1_is_euler_traj` | Theorem | совпадение лестницы экспоненты exp1_process N с финальным узлом траектории Эйлера при разрешении S N |
| `euler_traj_exp_lower_all` | Corollary | оценка снизу двойкой финального значения траектории Эйлера для y' = y при всех N |
| `euler_traj_exp_sandwich_all` | Corollary | двусторонняя вилка 2 <= (1 + 1/(N+1))^(N+1) < 3 на траектории Эйлера для y' = y |
| `euler_traj_exp_increasing` | Corollary | строгий рост финальных значений траектории Эйлера для y' = y с увеличением разрешения N |
| `euler_exp_ladder` | Definition | процесс финальных значений траектории Эйлера для y' = y, y(0) = 1 в момент t = 1 |
| `euler_exp_ladder_modulus` | Theorem | явный модуль сходимости Коши 3 / (N0 + 1) для лестницы Эйлера euler_exp_ladder |
| `euler_exp_ladder_is_Cauchy` | Theorem | фундаментальность последовательности приближений Эйлера euler_exp_ladder в точке t = 1 |

**Key lemmas (deep):**

- **`euler_traj_quadratic_closed`** - Для любых натуральных N, k без дополнительных посылок (включая N = 0 за счёт 1/0 == 0 в Q) доказывает индукцией по k точную формулу euler_traj f_two_t 0 N k == (grid N k)^2 - grid N k * (1 / N). _(Euler-method, ODE, truncation-error, 0-axioms)_
- **`exp1_is_euler_traj`** - Для каждого натурального N доказывает exp1_process N == euler_traj f_identity 1 (S N) (S N), отождествляя канонический процесс приближений числа e из ProcessExpProcess.v со значением траектории Эйлера задачи y' = y, y(0) = 1 в точке t = 1. _(Euler-method, exponential, bridge-lemma, 0-axioms)_
- **`euler_exp_ladder_modulus`** - Для любых разрешений m, n >= N0 доказывает оценку \|euler_exp_ladder m - euler_exp_ladder n\| < 3 / (N0 + 1), перенося количественный модуль фундаментальности exp1_modulus из ProcessExpLadder.v через тождество exp1_is_euler_traj. _(Cauchy-modulus, Euler-method, exponential, 0-axioms)_

**Uniqueness - score 2 (methods).** Символьные по N и k замкнутые формулы метода Эйлера для линейного, квадратичного и экспоненциального ОДУ над Q со строгой склейкой PicardLindelof.euler_traj и лестницы экспоненты ProcessExpLadder.
> _Caveat:_ Слово General в названии файла означает произвольное разрешение сетки N и произвольный узел k (в отличие от конкретных численных сеток в PicardLindelof.v), а не общую теорему сходимости метода Эйлера для произвольной липшицевой правой части f : ODE — содержательные формулы доказаны только для трёх модельных уравнений y' = a, y' = 2t и y' = y.

---

## #2134 - `src/analysis/KnasterTarski.v` - score 1 (exposition)

**Smallest Fixed Point of Inflationary Maps on [0, M] via Bounded Mu-Search**

- **Topic.** Defines smallest_fixed_point on [0, M] via mu_le and iterated application iter_fix, proving that any function f : nat -> nat preserving [0, M] and satisfying x <= f x on [0, M] has a fixed point (knaster_tarski_above_id) and hence a smallest fixed point returned by mu_le (smallest_fixed_point_exists). Includes three concrete vm_compute examples.
- **Role.** Elementary discrete fixed-point module in src/analysis built directly on cs/MuRecursion.v.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, micromega.Lia; ToS: cs.MuRecursion
- **E/R/R.** _Elements:_ Natural numbers x in the bounded discrete interval [0, M]. _Roles:_ Boolean fixed-point test Nat.eqb (f x) x and smallest fixed-point witness selected by mu_le. _Rules:_ Range preservation f x <= M and inflationary condition x <= f x on [0, M]. _P4:_ Finite-step iteration and bounded linear search on [0, M] without transfinite recursion, lattices, or Zorn's lemma.
- **Classical counterpart.** Knaster-Tarski / Kleene fixed-point theorem on complete lattices; here narrowed to inflationary ('above-identity', x <= f x) self-maps on the finite nat interval [0, M].
- **Tags.** analysis, fixed-point, mu-recursion, finite-interval, exposition, 0-axioms
- **Notes.** Фактический счёт: 10 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 13 объявлений Closed under the global context. В заголовочном комментарии заявлено совпадение итерационного метода из нуля и поиска smallest_fixed_point («Both methods agree»), но монотонность f в теоремах не предполагается и леммы о равенстве двух методов в файле нет. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `smallest_fixed_point` | Definition | ограниченный mu_le-поиск наименьшей неподвижной точки f x = x на отрезке [0, M] |
| `smallest_fixed_point_some_iff` | Lemma | спецификация smallest_fixed_point как наименьшего индекса x <= M со свойством f x = x |
| `iter_fix` | Fixpoint | хвостово-рекурсивная k-кратная итерация функции f из начальной точки x |
| `iter_fix_S` | Lemma | развёртка внешнего шага итерации iter_fix f (S k) x = f (iter_fix f k x) |
| `iter_fix_bound` | Lemma | инвариантность верхней границы M при итерациях функции, сохраняющей отрезок [0, M] |
| `iter_fix_grows` | Lemma | неубывание траектории iter_fix для инфляционной (x <= f x) функции на [0, M] |
| `iter_fix_at_least_k` | Lemma | нижняя оценка iter_fix f k 0 >= k при строгом росте на первых k шагах |
| `knaster_tarski_above_id` | Theorem | существование неподвижной точки на [0, M] у ограниченной инфляционной функции |
| `smallest_fixed_point_exists` | Theorem | успешное нахождение наименьшей неподвижной точки оператором smallest_fixed_point при условиях x <= f x <= M |
| `cap_succ` | Definition | усечённый на уровне M сдвиг на единицу min(S x, M) |
| `cap_succ_fixed_point` | Example | вычислительный пример неподвижной точки 5 для функции cap_succ 5 на [0, 10] |
| `identity_fp` | Example | вычислительный пример наименьшей неподвижной точки 0 у тождественной функции |
| `constant_7_fp` | Example | вычислительный пример неподвижной точки 7 у константной функции на [0, 10] |

**Key lemmas (deep):**

- **`knaster_tarski_above_id`** - Для f : nat -> nat и M : nat при посылках (forall x, x <= M -> f x <= M) и (forall x, x <= M -> x <= f x) доказывает exists x, x <= M /\ f x = x через стабилизацию iter_fix f k 0 за M шагов (хотя при этих посылках точка x = M уже тривиально удовлетворяет f M = M). _(fixed-point, inflationary-map, finite-interval, 0-axioms)_
- **`smallest_fixed_point_exists`** - При тех же двух посылках (f x <= M и x <= f x для всех x <= M) доказывает exists x, smallest_fixed_point f M = Some x, передавая существование неподвижной точки из knaster_tarski_above_id в mu_process_finds_smallest. _(fixed-point, mu-search, canonical-witness, 0-axioms)_

**Uniqueness - score 1 (exposition).** Учебная демонстрация извлечения наименьшей неподвижной точки на конечном отрезке [0, M] через ограниченный оператор mu_le и стабилизацию итераций инфляционного отображения.
> _Caveat:_ Существенное сужение относительно классической теоремы Кнастера—Тарского и теоремы Клини: вместо монотонности x <= y -> f x <= f y на полной решётке приняты посылки f x <= M и x <= f x на [0, M], из которых равенство f M = M следует в одну строку при подстановке x = M; кроме того, вопреки комментарию в шапке («Both methods agree»), без монотонности итерация из 0 не обязана попадать в наименьшую неподвижную точку (например, f 0 = 2, f 1 = 1, f 2 = 2), и теорема об их совпадении в файле отсутствует.

---

## #2135 - `src/analysis/SignChange.v` - score 1 (exposition)

**Discrete Sign-Change Location via Mu-Search and Integer Interval Bisection**

- **Topic.** Uses bounded mu_le search to locate the smallest index k <= M where an integer-valued sequence f : nat -> Z jumps from f k < 0 to 0 <= f (S k) given f 0 < 0 and 0 <= f (S M) (discrete_IVT). Also defines integer midpoint halving bisect_step / bisect_iter on Z and proves sign-bracket preservation across n iterations.
- **Role.** Small discrete root-bracketing companion to DiscreteBolzanoWeierstrass.v based on cs/MuRecursion.v.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, ZArith.ZArith, micromega.Lia; ToS: cs.MuRecursion
- **E/R/R.** _Elements:_ Integer-valued sequences f : nat -> Z on [0, M+1] and integer bracket endpoints (a, b) : Z * Z. _Roles:_ Negative-to-nonnegative sign transition between k and S k, and canonical smallest transition index found by mu_le. _Rules:_ Boolean sign test f k < 0 && 0 <= f (S k) and integer midpoint selection m = (a + b) / 2. _P4:_ Finite scan over [0, M] and n-step integer bracket updates without infinite root extraction.
- **Classical counterpart.** Intermediate Value Theorem / Sturm sign-change location and interval bisection; here discretized to integer-valued functions on nat / Z.
- **Tags.** analysis, sign-change, discrete-IVT, bisection, mu-recursion, exposition, 0-axioms
- **Notes.** Фактический счёт: 6 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 9 объявлений Closed under the global context. В оглавлении шапки (строка 30) указана лемма [bisect_iter_width] о геометрическом сжатии ширины, которой в коде файла нет (вместо неё доказана bisect_iter_preserves). Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `find_sign_change` | Definition | ограниченный mu_le-поиск наименьшего индекса k <= M смены знака с f k < 0 на 0 <= f (S k) |
| `find_sign_change_some_iff` | Lemma | спецификация find_sign_change как первого перехода от отрицательного значения к неотрицательному |
| `discrete_IVT` | Theorem | существование наименьшего индекса смены знака на [0, M] при посылках f 0 < 0 и 0 <= f (S M) |
| `bisect_step` | Definition | один шаг целочисленной бисекции интервала [a, b] в Z по знаку в точке (a + b) / 2 |
| `bisect_step_correct` | Theorem | сохранение вложенности концов и знаковой вилки f a' < 0 <= f b' за один шаг bisect_step |
| `bisect_iter` | Fixpoint | рекурсивная n-шаговая итерация целочисленного деления отрезка пополам bisect_step |
| `bisect_iter_preserves` | Theorem | сохранение знаковой вилки и вложенности интервала после n шагов целочисленной бисекции |
| `sign_change_linear` | Example | вычислительный пример нахождения смены знака при k = 4 для линейной функции k - 5 |
| `bisect_linear` | Example | вычислительный пример трёх шагов целочисленной бисекции для функции x - 3 на [0, 10] |

**Key lemmas (deep):**

- **`discrete_IVT`** - Для любой целочисленной последовательности f : nat -> Z и границы M : nat при посылках (f 0 < 0)%Z и (0 <= f (S M))%Z доказывает exists k, find_sign_change f M = Some k индуктивным опровержением случая всюду отрицательных значений. _(discrete-IVT, sign-change, mu-search, 0-axioms)_
- **`bisect_iter_preserves`** - Для любой функции f : Z -> Z, числа шагов n и целых концов a < b при (f a < 0)%Z, (0 <= f b)%Z и bisect_iter f a b n = (a', b') доказывает a <= a', b' <= b, a' < b' и сохранение знаков f a' < 0 <= f b'. _(bisection, invariant, integer-intervals, 0-axioms)_

**Uniqueness - score 1 (exposition).** Компактная формализация дискретного скачка знака на конечной сетке через mu_le и сохранения знаковой вилки при целочисленном делении отрезка пополам.
> _Caveat:_ Теорема discrete_IVT находит лишь соседнюю пару индексов смены знака f k < 0 <= f (S k) для произвольной последовательности nat -> Z (без обращения в нуль), а бисекция определена на целых числах Z через целочисленное деление (a + b) / 2 (останавливающееся при ширине b - a = 1); заявленная в шапке лемма bisect_iter_width о геометрическом сжатии ширины в файле отсутствует.

---

## #2208 - `src/analysis/SeriesEvaluation.v` - score 2 (methods)

**From a series to its values: where a value exists, and what the values determine**

- **Topic.** A geometric bound on the coefficients gives a value for |x| R < 1; the series of n! x^n has no value at any x <> 0. Values near zero fix every coefficient; the product of values is the value of the convolution; the formal derivative is the derivative of the values.
- **Role.** Places the bridge eval of FPSEval.v: which series it applies to, and that nothing is lost in passing to values.
- **Counts.** Qed 36 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, Setoid, Morphisms, Ring; ToS: CauchyReal; ToS: RealField; ToS: MonotoneConvergence; ToS: SeriesConvergence; ToS: PowerSeries; ToS: CauchyProduct; ToS: ExpFunctionalEquation; ToS: FormalPowerSeries; ToS: FPSEval
- **E/R/R.** _Elements:_ частичные суммы ряда в рациональной точке _Roles:_ значение ряда; коэффициент; производная значений _Rules:_ \|a_n\| ≤ B·R^n даёт значение при \|x\|·R<1; остаток второго порядка для производной _P4:_ ряд дан всегда; значение дано там, где частичные суммы — процесс Коши
- **Classical counterpart.** Radius of convergence, identity theorem for power series, term-by-term differentiation — classical.
- **Tags.** power series, evaluation, derivative, P4
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVI, 342-а). Все объявления Closed under the global context.

**Lemmas (41):**

| name | kind | role |
|---|---|---|
| `stage` | Definition |  |
| `stage_S` | Lemma |  |
| `tail` | Definition |  |
| `stage_head` | Lemma |  |
| `geom_bounded/geom_bounded_converges` | Definition/Theorem | ★ оценка коэффициентов даёт значение |
| `term_bound` | Lemma |  |
| `scaled_geometric_cauchy` | Lemma |  |
| `ratio_nonneg` | Lemma |  |
| `geom_bounded_abs_converges` | Lemma |  |
| `Qabs_pos_of_nonzero` | Lemma |  |
| `factorial_fps` | Definition |  |
| `factorial_series_diverges` | Theorem | ★ у Σ n!x^n значения нет ни в одной точке, кроме нуля |
| `stage_bound` | Lemma |  |
| `tail_geom_bounded` | Lemma |  |
| `small_point` | Lemma |  |
| `vanishes_near_zero` | Definition |  |
| `first_coefficient_zero` | Lemma |  |
| `tail_vanishes` | Lemma |  |
| `identity_theorem/function_fixes_coefficients` | Theorem | ★ значения определяют коэффициенты |
| `stage_sub` | Lemma |  |
| `Qmult_le_l_nonneg` | Lemma |  |
| `geom_bounded_weaken` | Lemma |  |
| `geom_bounded_sub` | Lemma |  |
| `pow_two_bound` | Lemma |  |
| `partial_sum_const_bound` | Lemma |  |
| `geom_bounded_mul` | Lemma |  |
| `product_of_values_is_convolution` | Theorem | ★ закон умножения вынужден значениями |
| `tri` | Fixpoint |  |
| `inject_nat_nonneg` | Lemma |  |
| `tri_nonneg` | Lemma |  |
| `remainder` | Definition |  |
| `remainder_step` | Lemma |  |
| `abs_pow_le` | Lemma |  |
| `square_abs` | Lemma |  |
| `square_nonneg` | Lemma |  |
| `remainder_bound` | Lemma |  |
| `running_sum_bound` | Lemma |  |
| `tri_sum_bound` | Lemma |  |
| `stage_increment` | Theorem |  |
| `formal_derivative_is_derivative` | Theorem | ★ формальная производная есть производная значений |
| `evaluation_capstone` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`function_fixes_coefficients`** - Два ряда с геометрической оценкой, у которых частичные суммы сходятся к одному на малых точках, равны покоэффициентно. _(identity theorem)_
- **`formal_derivative_is_derivative`** - Разностное отношение частичных сумм отличается от значения производной не более чем на постоянную, умноженную на шаг. _(derivative)_

**Uniqueness - score 2 (methods).** Связь двух производных и двух умножений ряда — формальных и значений — без аксиом.
> _Caveat:_ Классические теоремы; точки рациональные, сходимость берётся по геометрической оценке.

---

## #2209 - `src/analysis/ExponentialPositive.v` - score 1 (exposition)

**Values of the process exponential are positive; every positive rational is a value**

- **Topic.** exp_R P is the square of exp_R (P/2) and is never zero, hence positive; every positive rational number is exp_R of some Cauchy process.
- **Role.** States the image of exp_R for Chapter 16.4: positive processes, not all invertible ones.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, Setoid; ToS: CauchyReal; ToS: RealField; ToS: SeriesConvergence; ToS: PowerSeries; ToS: Log2Process; ToS: ExpFunctionalEquation; ToS: ProcessExp; ToS: LnMulReduction; ToS: LnMulClosed
- **E/R/R.** _Elements:_ процессы Коши и их экспоненты _Roles:_ значение экспоненты; обратное к нему — экспонента противоположного _Rules:_ exp(P+R)=exp P·exp R; значение — квадрат значения на половине _P4:_ значение отделено от нуля положительным рациональным запасом на поздних стадиях
- **Classical counterpart.** exp maps the reals onto the positive reals — classical.
- **Tags.** exp, positivity
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVI, 342-а). Все объявления Closed under the global context.

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `half` | Definition |  |
| `half_twice` | Lemma |  |
| `exp_R_square` | Lemma | значение есть квадрат |
| `exp_R_positive/exp_R_not_zero` | Theorem/Corollary | ★ всякое значение положительно |
| `geometric_limit_value` | Lemma |  |
| `exp_R_onto_above_one` | Lemma |  |
| `exp_R_onto_positive_rationals` | Theorem | ★ всякое положительное рациональное число есть значение |
| `exponential_values_capstone` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`exp_R_positive`** - Квадрат неотрицателен, а произведение на экспоненту противоположного равно единице, поэтому нуль исключён. _(exp, positivity)_

**Uniqueness - score 1 (exposition).** 
> _Caveat:_ Классический факт. Что всякий положительный процесс есть значение экспоненты, доказано отдельно: analysis/RealLogarithmAndExpSurjectivity.v (exp_R_onto_positive_processes, 18.12.2026).

---

## #2210 - `src/analysis/ElementByEquality.v` - score 3 (new-framing)

**Element and role-limit by equality to a finitely given object, not by stopping**

- **Topic.** A number-process is an Element when it equals a rational; a series when it equals a finite list. For series ending is a property of the series; for numbers stopping is a property of the record: every rational has a record that stops and one that never stops. The square root of two equals no rational.
- **Role.** The exact form of the cut Element / role-limit used in Chapters 16.1 and 16.6.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, List; ToS: CauchyReal; ToS: RealField; ToS: SeriesConvergence; ToS: FormalPowerSeries; ToS: stdlib.RefinementSqrt; ToS: Sqrt2Processes; ToS: analysis.Sqrt2Irrational
- **E/R/R.** _Elements:_ рациональные числа; конечные списки коэффициентов _Roles:_ Element — объект равен конечному данному; role-limit — ни одному _Rules:_ равенство уровня: ряды покоэффициентно, числа — разность стремится к нулю _P4:_ остановка процесса числа принадлежит записи; рациональность принадлежит числу
- **Classical counterpart.** A real number is rational or not independently of the Cauchy sequence that represents it — classical.
- **Tags.** Element, role-limit, representation, P4
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVI, 342-а). Все объявления Closed under the global context.

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `number_element/stops` | Definition | равен рациональному; запись останавливается |
| `number_element_by_equality` | Lemma |  |
| `stops_is_element` | Lemma |  |
| `record_cauchy` | Lemma |  |
| `halving_record` | Definition |  |
| `halving_record_gives` | Lemma |  |
| `halving_record_decreases` | Lemma |  |
| `halving_record_never_stops` | Lemma |  |
| `both_records` | Theorem | ★ у всякого рационального есть запись с остановкой и запись без остановки |
| `square_two_is_not_element/square_root_of_two_exists` | Theorem | ★ корень из двух дан процессом и не равен ни одному рациональному |
| `series_of_list` | Definition |  |
| `polynomial_is_finitely_given/polynomial_by_equality` | Theorem | ★ многочлен = равен конечному списку; свойство ряда, а не записи |
| `element_by_equality` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`both_records`** - Пара записей одного числа: q, q, q, … и q + 1/2^n. Вторая убывает и не повторяет ни одного значения. _(representation, Element)_
- **`element_by_equality`** - Общий для уровней разрез — равенство конечному данному; само равенство у каждого уровня своё. _(Element, role-limit)_

**Uniqueness - score 3 (new-framing).** Граница Element / role-limit сформулирована инвариантно: через равенство уровня, а не через поведение записи.
> _Caveat:_ Независимость от представителя — обычное требование; новое в корпусе — формула разреза.

---

## #2255 - `src/analysis/RealLogarithmAndExpSurjectivity.v` - score 2 (methods)

**Full asymmetric Mertens theorem, two-sided (-1, 1) logarithmic bridge and functional equation, constructive real logarithm ln_R_pos, and surjectivity of exp_R onto all positive Cauchy processes**

- **Topic.** Asymmetric Mertens Cauchy product theorem mertens_asymmetric_0ax, signed logarithmic process ln_signed on |z| < 1, two-sided Tannery bridge exp_R_ln_signed_is_inv_1mz, two-sided functional equation ln_mul_two_sided and dual sign cancellation ln_signed_dual_cancel, total rational logarithm ln_Q glued across 1 with uniform compact Lipschitz estimate ln_Q_lipschitz_compact, constructive real logarithm ln_R_pos via Completeness.diagonal_limit, full surjectivity exp_R_onto_positive_processes and bijection exp_R_bijection_onto_pos, group isomorphism ln_R_pos_mul, and strict order isomorphisms exp_R_strict_mono_iff / ln_R_pos_strict_mono_iff.
- **Role.** Closes the asymmetric Mertens gap and the positive-process surjectivity horizon of Chapter 16.4, as well as the (-1, 1) vs [0, 1) domain gap XVI-P2 of Chapters 16.3 and 16.5, all with 0 axioms.
- **Counts.** Qed 44 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, Setoid; ToS: CauchyReal; ToS: RealField; ToS: Completeness; ToS: SeriesConvergence; ToS: PowerSeries; ToS: CauchyProduct; ToS: ExpFunctionalEquation; ToS: zeta.LogZeta; ToS: Log2Process; ToS: Log2FunctionalEq; ToS: FormalPowerSeries; ToS: FPSEval; ToS: LnMulComposition; ToS: Tannery; ToS: ProcessExp; ToS: LnMulReduction; ToS: LnMulClosed; ToS: analysis.ExponentialPositive
- **E/R/R.** _Elements:_ частичные суммы знакопеременных рядов на стадиях n; рациональные приближения положительного процесса P, усечённые снизу барьером q/2; компактный радиус мажорации rho(q, M) в (1/2, 1). _Roles:_ асимметричная свёртка Мертенса; двусторонний логарифм ln_signed на (-1, 1); рациональный логарифм ln_Q, склеенный в точке 1; вещественный логарифм ln_R_pos как двусторонний обратный оператор к exp_R. _Rules:_ оценка внедиагонального блока Мертенса через ограниченность простых частичных сумм и хвост модулей одного ряда; теорема Таннери с неотрицательной мажорантой в точке \|z\|; сквозная оценка Липшица ln_Q через точку r = 1 во всех четырёх знаковых режимах; диагональная полнота meta_cauchy. _P4:_ вещественный логарифм ln_R_pos строится как диагональный Коши-процесс по рациональным приближениям положительного процесса без аксиом исключённого третьего и выбора, замыкая биективный порядково-групповой изоморфизм между (CauchySeq, +) и положительными процессами (50/50 объявлений замкнуты по Print Assumptions).
- **Classical counterpart.** Mertens' asymmetric Cauchy product theorem (Mertens 1875: one series absolutely convergent, the other merely convergent), the Taylor series -ln(1 - z) and its functional equation on the whole symmetric interval (-1, 1), and the constructive real logarithm ln : R_{>0} -> R establishing the order-preserving group isomorphism (R, +) <-> (R_{>0}, *) (Bishop & Bridges, Constructive Analysis, Ch. 2.5) are classical real analysis. NEW: 0-axiom formalization over ToS Q-Cauchy processes closing audit gap XVI-P2 (extending LnMulClosed from [0, 1) to (-1, 1)) and closing the explicit open horizon of Chapter 16.4 (surjectivity of exp_R onto all positive Cauchy processes).
- **Tags.** Mertens theorem, logarithm, exponential, surjectivity, Cauchy process, Part XVI, methods
- **Notes.** Создан Carbon (передача «часть-16-второй-проход», заморожена 18.12.2026); принят аудитом 18.12.2026: прочитаны все определения и формулировки, файл пересобран в принятой сборке, все 50 объявлений Closed under the global context, coqchk пройден. Код и комментарии не менялись. Поля caveat, tags и разборы главных теорем написаны при приёмке (Claude Fable 5.2).

**Lemmas (50):**

| name | kind | role |
|---|---|---|
| `abs_cauchy_to_cauchy` | Lemma | конструктивный вывод сходимости по Коши ряда из сходимости по Коши ряда его модулей |
| `mertens_asymmetric_diff_vanish` | Lemma | зануление внедиагонального разностного блока A_n B_n - C_n при абсолютной сходимости только первого ряда и простой сходимости второго |
| `mertens_asymmetric_conv_cauchy` | Theorem | сходимость по Коши ряда-свёртки в асимметричных условиях теоремы Мертенса |
| `mertens_asymmetric_0ax` | Theorem | полная асимметричная теорема Мертенса (1875) за 0 аксиом: произведение абсолютно сходящегося и условно сходящегося Коши-рядов сходится к произведению их пределов |
| `abs_eval_terms_signed` | Lemma | тождество модуля члена знакопеременного степенного ряда: \|a_n x^n\| = \|a_n\| \|x\|^n |
| `eval_terms_cauchy_signed_le1` | Lemma | сходимость по Коши степенного ряда с ограниченными коэффициентами \|a_n\| <= 1 на всём двустороннем интервале \|x\| < 1 |
| `abs_conv_signed_eval_cauchy` | Lemma | извлечение сходимости ряда в точке произвольного знака из абсолютной сходимости при \|x\| |
| `eval_mul_signed` | Lemma | мультипликативность аналитической оценки свёртки рядов при произвольном знаке точки x |
| `eval_one_signed` | Lemma | значение единичного формального ряда fps_one в произвольной рациональной точке равно 1 |
| `eval_pow_signed` | Lemma | закон степени для аналитической оценки формального ряда при знакопеременном аргументе |
| `eval_geom_signed_value` | Lemma | двустороннее тождество суммы геометрического ряда sum_{n>=0} z^n ~~ 1 / (1 - z) для всех рациональных \|z\| < 1 |
| `ln_signed_cauchy` | Lemma | сходимость по Коши логарифмического ряда -ln(1 - z) = sum_{m>=1} z^m / m на всём двустороннем интервале \|z\| < 1 |
| `ln_signed` | Definition | конструктивный двусторонний логарифм-процесс L(z) = -ln(1 - z) для \|z\| < 1 |
| `ln_signed_agrees_with_ln_proc` | Lemma | совпадение двустороннего процесса ln_signed с односторонним ln_proc из Log2Process.v при 0 <= z < 1 |
| `eval_log1m_signed` | Lemma | совпадение аналитической оценки формального ряда log1m_fps с процессом ln_signed на всём интервале \|z\| < 1 |
| `ln_signed_stage_abs_bound` | Lemma | мажорация модуля частичной суммы знакопеременного ряда логарифма частичной суммой в точке \|z\| |
| `exp_R_ln_signed_is_inv_1mz` | Theorem | двусторонний аналитический мост Таннери за 0 аксиом: exp_R(L(z)) ~~ 1 / (1 - z) для всех рациональных \|z\| < 1 |
| `ln_mul_two_sided` | Theorem | полное двустороннее функциональное уравнение логарифма L(x) + L(y) ~~ L(x + y - x*y) при \|x\| < 1, \|y\| < 1 и \|x + y - x*y\| < 1 |
| `ln_signed_zero` | Lemma | зануление двустороннего логарифма-процесса в нуле: L(0) ~~ 0 |
| `ln_signed_dual_cancel` | Corollary | двойственное сокращение знаков через нуль: L(x) + L(-x / (1 - x)) ~~ 0 при \|x\| < 1 и \|-x / (1 - x)\| < 1 |
| `inv_above_one_in_unit` | Lemma | отображение r > 1 в точку 1 - 1/r интервала (0, 1) для редукции рационального логарифма выше единицы |
| `sub_below_one_in_unit` | Lemma | отображение 0 < r <= 1 в точку 1 - r полуинтервала [0, 1) для редукции рационального логарифма ниже единицы |
| `ln_Q` | Definition | тотальный рациональный логарифм Q -> CauchySeq, склеенный из L(1 - 1/r) при r > 1 и -L(1 - r) при 0 < r <= 1 |
| `exp_R_ln_Q` | Theorem | обращение экспоненты на всех положительных рациональных числах: exp_R(ln_Q r) ~~ r при r > 0 |
| `log_series_partial_zero` | Lemma | точное зануление частичных сумм логарифмического ряда в нуле на каждой стадии |
| `log_series_term_lipschitz` | Lemma | почленная оценка Липшица членов логарифмического ряда на компакте [0, rho] |
| `log_series_partial_lipschitz` | Lemma | равномерная оценка Липшица частичных сумм логарифмического ряда с константой 1 / (1 - rho) |
| `log_series_partial_uniform_tail` | Lemma | равномерная геометрическая оценка хвоста логарифмического ряда на [0, rho] subset [0, 1) |
| `ln_compact_delta` | Definition | явный барьер отделимости от единицы delta(q, M) = q / (2 * (1 + q) * M) для компактного отрезка [q, M] subset (0, +inf) |
| `ln_compact_rho` | Definition | компактный радиус мажорации rho(q, M) = 1 - delta(q, M) внутри интервала (1/2, 1) |
| `ln_compact_rho_props` | Lemma | конструктивные границы 1/2 <= rho < 1 и попадание обоих редуцированных аргументов 1 - r и 1 - 1/r в [0, rho] для всех r из [q, M] |
| `ln_Q_stage_bound_compact` | Lemma | равномерная ограниченность всех стадий ln_Q на положительном отрезке [q, M] |
| `ln_Q_uniform_tail_compact` | Lemma | равномерная малость хвостов (equi-Cauchy) семейства процессов ln_Q r на компактном отрезке [q, M] |
| `ln_Q_lipschitz_compact` | Lemma | сквозная равномерная оценка Липшица стадий ln_Q через точку склейки r = 1 во всех четырёх знаковых режимах с константой 1 / (q * (1 - rho)) |
| `clamp_above` | Definition | усечение рациональных приближений положительного процесса снизу положительным барьером q / 2 |
| `clamp_above_bounds` | Lemma | гарантия попадания усечённых приближений положительного ограниченного процесса в компактный отрезок [q/2, B_P + q] |
| `ln_R_meta_cauchy` | Lemma | свойство meta_cauchy последовательности процессов ln_Q от усечённых приближений всякого положительного Коши-процесса |
| `ln_R_pos` | Definition | конструктивный вещественный логарифм ln_R_pos положительного Коши-процесса через диагональный предел полноты |
| `exp_R_ln_R_pos` | Theorem | правая обратность вещественного логарифма: exp_R(ln_R_pos P) ~~ P для всякого положительного Коши-процесса P |
| `exp_R_onto_positive_processes` | Theorem | закрытие горизонта Главы 16.4: сюръективность вещественной экспоненты exp_R на все положительные Коши-процессы за 0 аксиом |
| `exp_R_bijection_onto_pos` | Theorem | существование и единственность (с точностью до ~~) вещественного прообраза exp_R для каждого положительного Коши-процесса |
| `ln_R_pos_wd` | Theorem | независимость вещественного логарифма ln_R_pos от выбора свидетеля положительности и представителя класса эквивалентности |
| `ln_R_pos_exp_R` | Theorem | левая обратность вещественного логарифма: ln_R_pos(exp_R A) ~~ A для любого Коши-процесса A |
| `ln_R_pos_mul` | Theorem | изоморфизм групп на положительных процессах: ln_R_pos(P * R) ~~ ln_R_pos P + ln_R_pos R |
| `ln_R_pos_one` | Theorem | значение вещественного логарифма на единице: ln_R_pos 1 ~~ 0 |
| `ln_R_pos_inv` | Theorem | логарифм мультипликативно обратного положительного процесса: ln_R_pos(P^{-1}) ~~ - ln_R_pos P |
| `cauchy_pos_wd` | Lemma | инвариантность предиката положительности Коши-процесса cauchy_pos относительно эквивалентности ~~ |
| `cauchy_pos_mul_compat` | Lemma | замкнутость положительных Коши-процессов относительно умножения |
| `exp_R_strict_mono_iff` | Theorem | строгий порядковый изоморфизм вещественной экспоненты: A < B <-> exp_R A < exp_R B за 0 аксиом |
| `ln_R_pos_strict_mono_iff` | Corollary | строгая монотонность вещественного логарифма в обе стороны: P < R <-> ln_R_pos P < ln_R_pos R |

**Key lemmas (deep):**

- **`mertens_asymmetric_0ax`** - Если ряд модулей первого ряда сходится по Коши, а второй ряд просто сходится по Коши, то ряд-свёртка сходится к произведению сумм. Теорема Мертенса; прежде в корпусе была версия с абсолютной сходимостью обоих рядов. _(Mertens theorem, Cauchy product)_
- **`exp_R_ln_signed_is_inv_1mz`** - Для всякого рационального z с \|z\| < 1 экспонента от суммы ряда −ln(1 − z) эквивалентна 1/(1 − z). Прежний мост был доказан на [0, 1). _(logarithm, two-sided)_
- **`ln_mul_two_sided`** - L(x) + L(y) ~~ L(x + y − xy) для рациональных x, y при \|x\| < 1, \|y\| < 1, \|x + y − xy\| < 1, где L — сумма ряда −ln(1 − z). Отрицательные аргументы допущены. _(functional equation, logarithm)_
- **`exp_R_ln_R_pos`** - Экспонента от логарифма процесса эквивалентна самому процессу: exp_R (ln_R_pos P …) ~~ P, для всякого процесса со свидетелем положительности. _(logarithm, inverse)_
- **`exp_R_bijection_onto_pos`** - Три утверждения вместе: exp_R A положителен; из exp_R A ~~ exp_R B следует A ~~ B; у всякого положительного процесса есть прообраз, и он единствен с точностью до ~~. _(bijection, surjectivity)_
- **`exp_R_strict_mono_iff`** - B − A положителен тогда и только тогда, когда exp_R B − exp_R A положителен: экспонента сохраняет и отражает строгий порядок. _(order, monotone)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом доказаны теорема Мертенса о произведении рядов (один сходится абсолютно, другой — просто), функциональное уравнение логарифмического ряда на всём интервале |x| < 1 и построен логарифм положительного процесса Коши ln_R_pos; экспонента exp_R взаимно однозначна между процессами Коши и положительными процессами Коши и сохраняет строгий порядок.
> _Caveat:_ Всё содержание классическое (Мертенс 1875; Бишоп — Бриджес). Логарифм берётся от процесса вместе со свидетелем положительности: рациональная граница q > 0 и номер N, с которого стадии выше q; от выбора свидетеля значение не зависит (ln_R_pos_wd). ln_Q на неположительных рациональных равен нулю — служебное значение. Двустороннее уравнение ln_mul_two_sided — для рациональных x, y при |x| < 1, |y| < 1 и |x + y − xy| < 1, в переменной ряда −ln(1 − z). Все равенства — эквивалентность процессов ~~; «положительный» — cauchy_pos (стадии с некоторого места выше рациональной границы). Все 50 объявлений замкнуты по Print Assumptions.

---

## #2256 - `src/analysis/BishopFunctionAndWeierstrass.v` - score 2 (methods)

**Uniformly continuous functions Q -> Q with a modulus on [a,b] (record BishopFun), separation from power series via |x - 1/2|, all-degree Bernstein moment identities, and 0-axiom Bernstein-Weierstrass approximation inside FPS**

- **Topic.** Record BishopFun a b with explicit modulus bf_mod, real process evaluation bf_eval and extensionality bf_eval_wd, compactness-free uniform boundedness bf_bounded, vector-space algebra and Lipschitz constructor mkLipschitzBishopFun, embedding of FPS stages fps_stage_to_bf, non-differentiable kink abs_half_bf with abs_half_not_differentiable_at_half and abs_half_not_power_series_on_unit_interval, Pascal master recurrence bernstein_master_step, all-degree moments bernstein_partition_of_unity_all, bernstein_first_moment_all, bernstein_variance_identity_all, FPS reification bernstein_fps with bernstein_fps_is_polynomial and bernstein_fps_stage_eq, and quantitative Weierstrass theorem bernstein_weierstrass_uniform_0ax.
- **Role.** Closes the explicit Bishop-function horizon of Chapter 16.6 beyond the analytic FPS case and links the Element polynomial layer of Chapter 16.1 to uniform approximation of every BishopFun 0 1 (rational-valued at rational points) on [0, 1].
- **Counts.** Qed 57 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, List, Setoid; ToS: CauchyReal; ToS: RealField; ToS: SeriesConvergence; ToS: PowerSeries; ToS: CauchyProduct; ToS: ExpFunctionalEquation; ToS: FormalPowerSeries; ToS: ProcessExp; ToS: Tannery; ToS: FPSEval; ToS: algebra.FormalSeriesRing; ToS: algebra.FormalSeriesLayers; ToS: analysis.SeriesEvaluation; ToS: analysis.StoneWeierstrass
- **E/R/R.** _Elements:_ рациональные значения f(x) на точках отрезка [a, b]; явный рациональный модуль непрерывности omega(eps) > 0; узловые значения f(k/n) и коэффициенты полиномиальных рядов bernstein_fps. _Roles:_ запись BishopFun a b — равномерно непрерывная функция Q → Q с модулем (значения в рациональных точках рациональны), за пределами аналитических рядов; функция излома abs_half_bf как свидетель выхода за FPS; оператор Бернштейна bernstein_fps как проектор в Element-слой многочленов. _Rules:_ рекуррентность Паскаля bernstein_master_step для моментов Бернштейна порядка 0, 1, 2 при всех n; количественное расщепление по дельта-окрестности с оценкой дисперсии 1 / (4 n); единственность коэффициентов степенного ряда по значениям. _P4:_ непрерывная функция за пределами аналитических рядов реифицирована парой (отображение на Q, модуль непрерывности), не является единым степенным рядом (свидетель \|x - 1/2\|), но равномерно приближается последовательностью конечных Element-многочленов bernstein_fps с вычислимой скоростью за 0 аксиом (78/78 объявлений замкнуты по Print Assumptions).
- **Classical counterpart.** Bishop's constructive continuous functions on a compact interval equipped with an explicit modulus of uniform continuity, uniform boundedness without compactness axioms, non-analyticity of piecewise-linear kinks, and Bernstein's constructive proof (1912) of the Weierstrass uniform polynomial approximation theorem for all degrees n via the variance bound x(1 - x)/n <= 1/(4n) (Bishop & Bridges, Constructive Analysis, Ch. 2.4 & Ch. 4) are classical constructive analysis. NEW: 0-axiom record BishopFun in ToS (uniformly continuous Q -> Q with a modulus; rational values at rational points), separation from analytic FormalPowerSeries via \|x - 1/2\|, all-degree Pascal-Bernstein moment identities extending analysis/StoneWeierstrass.v beyond degrees <= 2, and reification of every Bernstein approximant directly inside the Element layer is_polynomial of FPS.
- **Tags.** uniform continuity, modulus of continuity, Bernstein polynomials, Weierstrass approximation, non-analytic, Part XVI, methods
- **Notes.** Создан Carbon (передача «часть-16-второй-проход», заморожена 18.12.2026); принят аудитом 18.12.2026: прочитаны все определения и формулировки, файл пересобран в принятой сборке, все 78 объявлений Closed under the global context, coqchk пройден. При приёмке в комментариях файла сужено: о записи BishopFun сказано, что это функции Q → Q с рациональными значениями в рациональных точках и что приближение доказано в рациональных точках отрезка. Код не менялся. Поля caveat, tags и разборы главных теорем написаны при приёмке (Claude Fable 5.2).

**Lemmas (78):**

| name | kind | role |
|---|---|---|
| `BishopFun` | Record | запись реифицированной непрерывной по Бишопу функции на отрезке [a, b] с явным модулем равномерной непрерывности |
| `bf_eq` | Definition | экстенсиональное равенство функций Бишопа на рациональных точках отрезка [a, b] |
| `clamp_seg` | Definition | 1-липшицева проекция рациональной прямой Q на отрезок [a, b] |
| `clamp_seg_in_range` | Lemma | принадлежность проекции clamp_seg a b x отрезку [a, b] при a <= b |
| `clamp_seg_id` | Lemma | неподвижность точек самого отрезка [a, b] под действием проекции clamp_seg |
| `clamp_seg_lipschitz` | Lemma | нерастягивающее свойство проекции clamp_seg: \|clamp x - clamp y\| <= \|x - y\| |
| `bf_eval_is_cauchy` | Lemma | сохранение сходимости по Коши при вычислении функции Бишопа на усечённых приближениях вещественного аргумента |
| `bf_eval` | Definition | конструктивный оператор вычисления функции Бишопа на вещественном аргументе-процессе P : CauchySeq |
| `bf_eval_wd` | Theorem | совместная экстенсиональность оператора bf_eval по эквивалентности функций bf_eq и процессов ~~ |
| `bf_eval_on_rational` | Lemma | согласованность вещественного вычисления bf_eval с исходным рациональным отображением в рациональных точках отрезка |
| `archimedean_pos_nat` | Lemma | конструктивный выбор положительного натурального числа m > L по рациональной границе L |
| `bf_bounded` | Theorem | конструктивная равномерная ограниченность всякой функции Бишопа на отрезке [a, b] через конечное разбиение по модулю непрерывности omega(1) |
| `bf_const_wd` | Lemma | уважение постоянной функции к равенству Qeq |
| `bf_const_mod_pos` | Lemma | положительность модуля непрерывности постоянной функции Бишопа |
| `bf_const_uc` | Lemma | равномерная непрерывность постоянной функции на [a, b] |
| `bf_const` | Definition | постоянная функция как объект типа BishopFun a b (0 Defined) |
| `bf_id_wd` | Lemma | уважение тождественной функции к равенству Qeq |
| `bf_id_mod_pos` | Lemma | положительность линейного модуля непрерывности eps для тождественной функции |
| `bf_id_uc` | Lemma | равномерная непрерывность тождественной функции на [a, b] |
| `bf_id` | Definition | тождественная функция x \|-> x как объект типа BishopFun a b |
| `bf_add_wd` | Lemma | уважение поточечной суммы двух функций Бишопа к равенству Qeq |
| `bf_add_mod_pos` | Lemma | положительность комбинированного модуля min(omega_f(eps/2), omega_g(eps/2)) для суммы функций Бишопа |
| `bf_add_uc` | Lemma | равномерная непрерывность суммы двух функций Бишопа |
| `bf_add` | Definition | сложение в алгебре функций Бишопа BishopFun a b |
| `bf_scale_wd` | Lemma | уважение масштабированной функции Бишопа к равенству Qeq |
| `bf_scale_mod_pos` | Lemma | положительность модуля непрерывности при умножении функции Бишопа на рациональный скаляр |
| `bf_scale_uc` | Lemma | равномерная непрерывность масштабированной функции Бишопа |
| `bf_scale` | Definition | умножение функции Бишопа на рациональную константу |
| `bf_neg` | Definition | противоположная функция Бишопа -f |
| `bf_sub` | Definition | разность функций Бишопа f - g |
| `lipschitz_bf_mod_pos` | Lemma | положительность модуля eps / (L + 1) для конструктора липшицевых функций Бишопа |
| `lipschitz_bf_uc` | Lemma | вывод равномерной непрерывности из условия Липшица с неотрицательной константой L |
| `mkLipschitzBishopFun` | Definition | общий конструктор объекта BishopFun a b из любой липшицевой на [a, b] рациональной функции |
| `poly_lip_term` | Definition | почленный вклад k \|a_k\| M^{k-1} в константу Липшица частичной суммы степенного ряда |
| `poly_lip_const` | Definition | явная константа Липшица полиномиального усечения формального ряда на отрезке [-M, M] |
| `poly_lip_term_nonneg` | Lemma | неотрицательность почленных вкладов poly_lip_term при M >= 0 |
| `poly_lip_const_pos` | Lemma | строгая положительность константы Липшица poly_lip_const |
| `stage_wd_x` | Lemma | морфизм Qeq по аргументу x для конечной частичной суммы stage формального ряда |
| `stage_lipschitz_on_seg` | Lemma | оценка Липшица конечного усечения stage формального ряда на любом ограниченном отрезке [a, b] |
| `fps_stage_to_bf` | Definition | каноническое вложение всякого полиномиального усечения формального ряда FPS в пространство BishopFun a b |
| `abs_half_q` | Definition | неаналитическая непрерывная функция излома \|x - 1/2\| на рациональных точках |
| `abs_half_wd` | Lemma | морфизм Qeq для функции излома abs_half_q |
| `abs_half_lipschitz` | Lemma | 1-липшицевость функции излома \|x - 1/2\| |
| `abs_half_bf` | Definition | функция излома \|x - 1/2\| как реифицированный объект пространства BishopFun 0 1 |
| `has_derivative_at` | Definition | предикат поточечной дифференцируемости рациональной функции в точке x_0 с вещественной производной-процессом L |
| `abs_half_not_differentiable_at_half` | Theorem | отсутствие производной у функции \|x - 1/2\| в точке x = 1/2 из-за расхождения правого наклона +1 и левого наклона -1 |
| `abs_half_not_power_series_on_unit_interval` | Theorem | строгое отделение пространства BishopFun 0 1 от аналитического слоя FPS: никакой ряд с геометрической оценкой коэффициентов не представляет \|x - 1/2\| на [0, 1] |
| `qpower_eq_Qpow` | Lemma | совпадение локальной степени qpower из StoneWeierstrass.v со стандартной степенью Qpow корпуса |
| `bernstein_basis_0_0` | Lemma | краевое значение базисного многочлена Бернштейна B_{0,0}(x) == 1 |
| `bernstein_basis_Sn_0` | Lemma | левый краевой базисный многочлен Бернштейна B_{n+1,0}(x) == (1 - x) B_{n,0}(x) |
| `bernstein_basis_Sn_Sn` | Lemma | правый краевой базисный многочлен Бернштейна B_{n+1,n+1}(x) == x B_{n,n}(x) |
| `bernstein_basis_pascal` | Lemma | тождество треугольника Паскаля для внутренних базисных многочленов Бернштейна степени n + 1 |
| `bernstein_basis_nonneg` | Lemma | неотрицательность всех базисных многочленов Бернштейна B_{n,k}(x) >= 0 при x из [0, 1] |
| `bernstein_weighted` | Definition | обобщённая взвешенная сумма базисных многочленов Бернштейна sum_{k=0}^m w(k) B_{n,k}(x) |
| `bernstein_weighted_ext` | Lemma | экстенсиональность взвешенной суммы Бернштейна по весовой функции на индексах k <= m |
| `bernstein_weighted_add` | Lemma | аддитивность взвешенной суммы Бернштейна по весам |
| `bernstein_weighted_scale` | Lemma | однородность взвешенной суммы Бернштейна при умножении весов на скаляр |
| `bernstein_weighted_mono` | Lemma | монотонность взвешенной суммы Бернштейна по весам при x из [0, 1] |
| `bernstein_sum_eq_weighted` | Lemma | совпадение bernstein_sum из StoneWeierstrass.v со взвешенной суммой единичных весов |
| `bernstein_poly_eq_weighted` | Lemma | представление многочлена Бернштейна bernstein_poly как взвешенной суммы узловых значений f(k/n) |
| `bernstein_master_step` | Theorem | главная рекуррентность Паскаля для взвешенных сумм Бернштейна произвольной степени n + 1 |
| `bernstein_partition_of_unity_all` | Theorem | нулевой момент (разбиение единицы) для всех степеней n: sum_{k=0}^n B_{n,k}(x) == 1 |
| `bernstein_sum_partition_of_unity_all` | Corollary | следствие о разбиении единицы в терминах функции bernstein_sum из StoneWeierstrass.v для всех n |
| `bernstein_first_moment_all` | Theorem | первый момент Бернштейна для всех степеней n: sum_{k=0}^n k B_{n,k}(x) == n * x |
| `bernstein_reproduces_linear_all` | Corollary | точное воспроизведение аффинных функций c_0 + c_1 x оператором Бернштейна при всех n >= 1 |
| `bernstein_variance_identity_all` | Theorem | точное центральное тождество дисперсии Бернштейна для всех n: sum_{k=0}^n (k - n x)^2 B_{n,k}(x) == n x (1 - x) |
| `bernstein_variance_bound_all` | Corollary | равномерная оценка квадратичного отклонения Бернштейна на [0, 1] величиной 1 / (4 n) при всех n >= 1 |
| `bernstein_basis_fps` | Definition | реификация базисного многочлена Бернштейна B_{n,k} непосредственно как формального ряда в FPS |
| `bernstein_node_val` | Definition | узловое значение функции в точке k / n (с канонической обработкой n = 0) |
| `bernstein_fps` | Definition | реификация аппроксимирующего многочлена Бернштейна B_n(f) как объекта формального ряда FPS |
| `stage_extend_zero` | Lemma | неизменность частичной суммы stage при расширении горизонта суммирования за пределы носителя многочлена |
| `fps_mul_deg_and_stage` | Lemma | одновременная оценка степени и мультипликативность конечной оценки stage для свёртки двух многочленов в FPS |
| `linear_pow_deg_and_stage` | Lemma | степень и точное значение конечной оценки stage для степени линейного двучлена (c + d X)^m в FPS |
| `bernstein_basis_fps_deg_and_stage` | Lemma | ограничение носителя степенью n и совпадение оценки bernstein_basis_fps с bernstein_basis при всех x |
| `bernstein_fps_is_polynomial` | Theorem | принадлежность каждого ряда Бернштейна bernstein_fps fn n Element-слою многочленов is_polynomial в FPS |
| `bernstein_fps_stage_eq` | Theorem | точное совпадение полиномиальной оценки ряда bernstein_fps на стадии n со значением bernstein_poly fn n x |
| `bernstein_weierstrass_uniform_0ax` | Theorem | конструктивная теорема Вейерштрасса — Бернштейна за 0 аксиом с явной количественной скоростью равномерного приближения всякой BishopFun 0 1 |
| `bernstein_is_polynomial_approx_all` | Corollary | плотность Element-слоя многочленов FPS во всём пространстве непрерывных по Бишопу функций BishopFun 0 1 за 0 аксиом |

**Key lemmas (deep):**

- **`bf_bounded`** - Всякая функция записи BishopFun на отрезке ограничена: есть рациональное M > 0 с \|f(x)\| ≤ M во всех рациональных точках отрезка. Граница берётся с конечной сетки шага, данного модулем; теорема о компактности не нужна. _(boundedness, modulus)_
- **`abs_half_not_differentiable_at_half`** - У функции \|x − 1/2\| нет производной в точке 1/2: никакой процесс L не служит пределом разностных отношений (справа наклон +1, слева −1). _(non-differentiable, kink)_
- **`abs_half_not_power_series_on_unit_interval`** - Никакой степенной ряд с центром в нуле и оценкой \|a_n\| ≤ B·R^n при R < 1 не равен \|x − 1/2\| во всех рациональных точках [0,1]. _(non-analytic, separation)_
- **`bernstein_variance_identity_all`** - Для всех n: сумма (k − n·x)²·B_{n,k}(x) равна n·x·(1 − x). Вместе с разбиением единицы и первым моментом получено из одной рекуррентности Паскаля (bernstein_master_step); прежде в корпусе тождества стояли для степеней не выше двух. _(Bernstein moments, variance)_
- **`bernstein_weierstrass_uniform_0ax`** - Для всякой f записи BishopFun 0 1 и всякого eps > 0 есть N: при всех n ≥ N многочлен Бернштейна степени n отличается от f меньше чем на eps во всех рациональных точках [0,1], и этот многочлен есть ряд слоя is_polynomial. _(Weierstrass approximation, uniform)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом оформлен класс равномерно непрерывных функций с рациональными значениями в рациональных точках и явным модулем непрерывности (запись BishopFun); показано, что |x − 1/2| в него входит, а степенным рядом на [0,1] не задаётся; доказана теорема Вейерштрасса — Бернштейна для функций этого класса при всех степенях n, и каждое приближение есть многочлен слоя Элементов.
> _Caveat:_ Всё содержание классическое (Бернштейн 1912; Бишоп — Бриджес). Запись BishopFun a b — функция Q → Q с модулем равномерной непрерывности на рациональных точках отрезка: значения в рациональных точках рациональны. Функции с иррациональными значениями в рациональных точках (экспонента, корень) в запись не входят; общий класс непрерывных по Бишопу функций, у которых значения — процессы, не оформлен. Приближение Бернштейна доказано в рациональных точках [0,1]; на процессы Коши функция переносится через bf_eval (срезка на отрезок), перенос самой теоремы о приближении на процессы не доказан. Отделение от рядов: |x − 1/2| не задаётся на [0,1] степенным рядом с центром в нуле и геометрической оценкой коэффициентов при R < 1 (радиус сходимости больше единицы); отдельно доказано, что в точке 1/2 у неё нет производной. Все 78 объявлений замкнуты по Print Assumptions.

---

## #2257 - `src/analysis/ProcessFunctionals.v` - score 2 (methods)

**Third rung of the reification ladder: formal antiderivative fps_integ, sharp Level-3 Element/role-limit boundary on functionals, termwise power-series Riemann integration, and calculus of ProcessFunctionals on BishopFun 0 1**

- **Topic.** Formal antiderivative fps_integ with formal FTC (fps_deriv_integ, fps_integ_deriv, fps_integ_geom_is_log1m, fps_integ_exp_is_expm1), Level-3 finitization predicate is_element_functional via finite weight lists list Q, Element witnesses delta0_is_element_functional and coeff_functional_is_element, sharp role-limit characterizations eval_functional_element_iff_zero and integ_functional_element_iff_zero, Record ProcessFunctional on BishopFun 0 1 with vector addition pf_plus, Bernstein approximation pf_bernstein_convergence_0ax, evaluation pf_eval_at, Riemann integral pf_riemann_01, quadrature convergence riemann_bernstein_quadrature_convergence_0ax, and analytic termwise power-series integration termwise_integration_power_series_0ax.
- **Role.** Closes the explicit third-rung functional horizon of Chapter 16.1 (§16.1.5 table) and Chapter 16.6 (§16.6.4), establishing the Element/role-limit finitization boundary on functionals and connecting Chapter 5 Riemann integration with Chapter 16 formal power series.
- **Counts.** Qed 40 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, List, Setoid, Morphisms, Ring; ToS: CauchyReal; ToS: RealField; ToS: Completeness; ToS: SeriesConvergence; ToS: PowerSeries; ToS: CauchyProduct; ToS: ExpFunctionalEquation; ToS: FormalPowerSeries; ToS: ProcessExp; ToS: Tannery; ToS: FPSEval; ToS: LnMulReduction; ToS: algebra.FormalSeriesRing; ToS: algebra.FormalSeriesLayers; ToS: algebra.FormalSeriesStrictHierarchyAndInversion; ToS: analysis.SeriesEvaluation; ToS: analysis.StoneWeierstrass; ToS: analysis.RealLogarithmAndExpSurjectivity; ToS: analysis.BishopFunctionAndWeierstrass; ToS: process.ProcessCore; ToS: process.ProcessArithmetic; ToS: process.ProcessDerivative; ToS: process.ProcessIntegral; ToS: process.ProcessMCT; ToS: process.ProcessFubiniGeneral; ToS: Differentiation; ToS: MeanValueTheorem; ToS: RiemannIntegration; ToS: process.ProcessRiemannComplete
- **E/R/R.** _Elements:_ конечные списки рациональных весов w : list Q для финитных функционалов; левые суммы Римана на равномерных сетках; значения функционалов на полиномиальных аппроксимантах Бернштейна B_n(f). _Roles:_ формальная первообразная fps_integ; финитные Element-функционалы (delta_0 и k-й коэффициент Тейлора) против role-limit функционалов аналитической оценки и определённого интеграла при x_0 <> 0; запись ProcessFunctional на пространстве BishopFun 0 1. _Rules:_ лемма аннулирования конечного весового списка на мономах высокого порядка X^N; количественная оценка квадратуры монома через остаток Тейлора первого порядка; липшицева устойчивость функционалов в равномерной норме \|Phi(f) - Phi(g)\| <= \|\|Phi\|\| \|\|f - g\|\|_inf. _P4:_ третья ступень лестницы реификации (число -> функция -> функционал) подчиняется тому же разрезу P4: функционал является Element тогда и только тогда, когда он сводится к конечному списку весов (в точке x_0 == 0), а при 0 < \|x_0\| < 1 вычисление и интеграл суть role-limit процессы, сходящиеся вдоль полиномиальных приближений за 0 аксиом (54/54 объявлений замкнуты по Print Assumptions).
- **Classical counterpart.** Formal antiderivatives of power series, Riesz/Bishop bounded linear functionals on C([0, 1]) in the uniform norm, convergence of Bernstein quadratures, and termwise Riemann integration of uniformly convergent power series inside their disk of convergence (Bishop & Bridges, Constructive Analysis, Ch. 2.6 & Ch. 4) are classical functional and real analysis. NEW: 0-axiom formalization of the third rung (number -> function -> functional) of the reification ladder of Chapters 16.1 and 16.6, proving sharp iff criteria for the Level-3 Element/role-limit boundary on evaluation and integration functionals and bridging ProcessRiemannComplete.integral_process with FormalPowerSeries via fps_integ.
- **Tags.** functional, formal antiderivative, termwise integration, Bernstein quadrature, finitization boundary, Part XVI, methods
- **Notes.** Создан Carbon (передача «часть-16-второй-проход», заморожена 18.12.2026); принят аудитом 18.12.2026: прочитаны все определения и формулировки, файл пересобран в принятой сборке, все 55 объявлений Closed under the global context, coqchk пройден. При приёмке в комментариях файла сужено: у почленного интегрирования названо условие — сумма ряда рациональна в рациональных точках (экспонента вне условия); слово «FULL» снято. Код не менялся. Поля caveat, tags и разборы главных теорем написаны при приёмке (Claude Fable 5.2).

**Lemmas (55):**

| name | kind | role |
|---|---|---|
| `fps_integ` | Definition | формальная первообразная (интеграл от 0 до X) коэффициент-процесса: (int f)_0 = 0, (int f)_{n+1} = f_n / (n + 1) |
| `fps_integ_at_0` | Lemma | зануление свободного члена формальной первообразной в нуле |
| `fps_integ_proper` | Instance | согласованность формальной первообразной fps_integ с равенством рядов fps_eq |
| `fps_integ_add` | Lemma | аддитивность формальной первообразной на коэффициент-процессах |
| `fps_integ_scale` | Lemma | однородность формальной первообразной относительно умножения на скаляр |
| `fps_integ_is_polynomial` | Lemma | сохранение Element-класса многочленов is_polynomial под действием формального интегрирования |
| `fps_deriv_integ` | Theorem | первая основная теорема формального исчисления: производная формальной первообразной равна исходному ряду |
| `fps_integ_deriv` | Theorem | вторая основная теорема формального исчисления (формула Ньютона — Лейбница на коэффициентах): int (f') == f - f(0) |
| `fps_integ_geom_is_log1m` | Theorem | формальная первообразная геометрического ряда geom_fps совпадает с логарифмическим рядом log1m_fps |
| `fps_integ_exp_is_expm1` | Theorem | формальная первообразная экспоненциального ряда exp_fps совпадает с exp_fps - 1 |
| `fps_integ_coeff_le` | Lemma | сохранение геометрической мажоранты коэффициентов \|a_n\| <= B R^n при переходе к формальной первообразной |
| `fps_integ_coeff_le1` | Lemma | сохранение единичной ограниченности коэффициентов \|a_n\| <= 1 у формальной первообразной |
| `geom_bounded_integ_converges` | Theorem | сохранение аналитической сходимости внутри круга \|x\| R < 1 при почленном формальном интегрировании ряда |
| `eval_weight_list` | Fixpoint | вычисление линейной комбинации первых коэффициентов формального ряда по конечному списку рациональных весов |
| `finitary_fps_functional` | Definition | финитный рациональный функционал на FPS, заданный конечным списком весов list Q |
| `BoundedFPSFunctional` | Definition | тип функционалов третьего уровня из единично ограниченных формальных рядов в вещественные процессы Коши |
| `is_element_functional` | Definition | предикат Element-стороны третьего уровня лестницы реификации: эквивалентность функционала конечному списку весов |
| `delta0_functional` | Definition | функционал вычисления значения формального ряда в начале координат delta_0(a) = a_0 |
| `delta0_is_element_functional` | Lemma | принадлежность функционала вычисления в нуле delta0_functional Element-стороне третьего уровня (список весов [1]) |
| `unit_weight_at` | Fixpoint | конечный список весов с единицей на позиции k и нулями на остальных местах |
| `eval_unit_weight_at` | Lemma | извлечение ровно k-го коэффициента Тейлора a_k действием весового списка unit_weight_at k |
| `coeff_functional` | Definition | функционал извлечения k-го коэффициента Тейлора формального ряда |
| `coeff_functional_is_element` | Theorem | принадлежность функционала k-го коэффициента Тейлора Element-стороне третьего уровня при каждом k |
| `eval_weight_list_high_order` | Lemma | лемма аннулирования: всякий конечный список весов длины N зануляется на любом ряде порядка >= N |
| `X_pow_coeff_le1` | Lemma | принадлежность монома X^m носителю единично ограниченных формальных рядов |
| `cauchy_const_inj` | Lemma | инъективность вложения рациональных констант cauchy_const относительно эквивалентности процессов ~~ |
| `Qpow_nonzero` | Lemma | необращение в нуль степени ненулевого рационального числа x_0^k <> 0 |
| `eval_functional` | Definition | функционал аналитического вычисления формального ряда в точке x_0 (\|x_0\| < 1) |
| `eval_X_pow_at` | Lemma | значение функционала вычисления eval_functional в точке x_0 на мономе X^m равно константе x_0^m |
| `eval_functional_element_iff_zero` | Theorem | точная граница финитизации 3-го уровня для вычисления значения: eval_{x_0} является Element-функционалом тогда и только тогда, когда x_0 == 0 |
| `integ_functional` | Definition | функционал определённого интегрирования формального ряда на [0, x_0] при \|x_0\| < 1 |
| `integ_functional_element_iff_zero` | Theorem | точная граница финитизации 3-го уровня для определённого интеграла: I_{[0,x_0]} является Element-функционалом тогда и только тогда, когда x_0 == 0 |
| `monomial_taylor1_remainder_bound` | Lemma | точная оценка остатка Тейлора первого порядка для монома: 0 <= b^k - a^k - k a^{k-1}(b - a) <= k^2 M^{k-2}(b - a)^2 |
| `riemann_monomial_rate_0_x` | Lemma | количественная скорость сходимости левых сумм Римана монома t^k к x^{k+1}/(k+1) порядка O(1/M) |
| `riemann_stage_fps_integ` | Theorem | формула Ньютона — Лейбница для сумм Римана полиномиального усечения формального ряда на [0, x] |
| `ProcessFunctional` | Record | запись реифицированного линейного ограниченного в sup-норме процесс-функционала на пространстве BishopFun 0 1 |
| `pf_wd` | Lemma | экстенсиональность всякого процесс-функционала ProcessFunctional относительно равенства функций Бишопа bf_eq |
| `pf_plus_norm_nonneg` | Lemma | неотрицательность нормы суммы двух процесс-функционалов |
| `pf_plus_add` | Lemma | линейность по сложению для суммы двух процесс-функционалов |
| `pf_plus_scale` | Lemma | однородность по умножению на скаляр для суммы двух процесс-функционалов |
| `pf_plus_lip` | Lemma | липшицева ограниченность в sup-норме для суммы двух процесс-функционалов |
| `pf_plus` | Definition | операция сложения в пространстве процесс-функционалов ProcessFunctional (0 Defined) |
| `pf_bernstein_convergence_0ax` | Theorem | общая теорема сходимости процесс-функционалов вдоль аппроксимаций Бернштейна Phi(B_n(f)) -> Phi(f) с явной оценкой скорости за 0 аксиом |
| `pf_eval_at_add` | Lemma | аддитивность точечного функционала вычисления на функциях Бишопа |
| `pf_eval_at_scale` | Lemma | однородность точечного функционала вычисления на функциях Бишопа |
| `pf_eval_at_lip` | Lemma | 1-ограниченность точечного функционала вычисления в равномерной норме на [0, 1] |
| `pf_eval_at` | Definition | точечное вычисление в рациональной или вещественной точке отрезка [0, 1] как обитатель ProcessFunctional |
| `bf_ucont_on` | Lemma | вложение всякой функции Бишопа BishopFun 0 1 в предикат равномерной непрерывности ucont_on из ProcessRiemannComplete.v |
| `bf_riemann_01` | Definition | конструктивный определённый интеграл Римана на [0, 1] для любой функции из BishopFun 0 1 |
| `bf_riemann_01_add` | Lemma | линейность интеграла Римана bf_riemann_01 по сложению функций Бишопа |
| `bf_riemann_01_scale` | Lemma | однородность интеграла Римана bf_riemann_01 по умножению на рациональный скаляр |
| `bf_riemann_01_lip` | Lemma | 1-липшицева устойчивость интеграла Римана bf_riemann_01 в равномерной норме на [0, 1] |
| `pf_riemann_01` | Definition | конструктивный интеграл Римана на [0, 1] как обитатель типа ProcessFunctional (третья ступень лестницы реификации) |
| `riemann_bernstein_quadrature_convergence_0ax` | Theorem | сходимость квадратур Бернштейна к интегралу Римана для любой непрерывной по Бишопу функции на [0, 1] за 0 аксиом |
| `termwise_integration_power_series_0ax` | Theorem | теорема о почленном интегрировании сходящегося степенного ряда на [0, x]: совпадение интеграла Римана суммы ряда со значением формальной первообразной eval (fps_integ a) x за 0 аксиом |

**Key lemmas (deep):**

- **`fps_integ_deriv`** - Формальная первообразная производной ряда равна f − f(0). В паре с fps_deriv_integ (производная первообразной равна f) — формула Ньютона — Лейбница на коэффициентах. _(formal antiderivative, FTC)_
- **`eval_functional_element_iff_zero`** - При \|x0\| < 1 вычисление ряда в точке x0 равно конечной взвешенной сумме коэффициентов тогда и только тогда, когда x0 = 0. _(point evaluation, finitization boundary)_
- **`integ_functional_element_iff_zero`** - При \|x0\| < 1 интеграл ряда по [0, x0] равен конечной взвешенной сумме коэффициентов тогда и только тогда, когда x0 = 0. _(integration, finitization boundary)_
- **`pf_bernstein_convergence_0ax`** - Для всякого ограниченного линейного функционала Φ на BishopFun 0 1 значения на многочленах Бернштейна функции f сходятся к Φ(f). _(functional, Bernstein)_
- **`riemann_bernstein_quadrature_convergence_0ax`** - Интеграл Римана по [0,1] от многочлена Бернштейна равен значению его формальной первообразной в точке 1, и эти числа сходятся к интегралу f. _(Bernstein quadrature, Riemann integral)_
- **`termwise_integration_power_series_0ax`** - Если коэффициенты ряда оценены геометрически, 0 < x, R·x < 1 и сумма ряда на [0, x] дана функцией f записи BishopFun 0 x, то интеграл Римана f по [0, x] эквивалентен значению формальной первообразной ряда в точке x. _(termwise integration, power series)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом построена третья ступень — функционалы над рядами и над функциями записи BishopFun 0 1; для вычисления в точке и интеграла по [0, x0] доказан критерий: функционал равен конечной взвешенной сумме коэффициентов ровно при x0 = 0; доказаны почленное интегрирование по Риману через формальную первообразную fps_integ для рядов с рациональной суммой в рациональных точках и сходимость квадратур Бернштейна.
> _Caveat:_ Всё содержание классическое (Рис; Бишоп — Бриджес). «Элемент» здесь — функционал, равный конечной взвешенной сумме коэффициентов ряда (конечный список рациональных весов), на рядах с |a_n| ≤ 1; вычисление в точке x0 и интеграл по [0, x0] при |x0| < 1 таковы ровно при x0 = 0. Слово «роль-предел» для остальных — чтение корпуса: теоремы утверждают «не равен никакой конечной взвешенной сумме коэффициентов». ProcessFunctional — линейный функционал на BishopFun 0 1 с рациональной оценкой нормы; BishopFun — функции Q → Q. Почленное интегрирование (termwise_integration_power_series_0ax) требует, чтобы сумма ряда на [0, x] была задана функцией записи BishopFun 0 x, то есть была рациональной в рациональных точках: геометрический ряд подходит, экспонента — нет; условия — 0 < x и R·x < 1. Все 55 объявлений (с экземпляром Proper) замкнуты по Print Assumptions.

---

## #2270 - `src/analysis/ConstructiveBaireHahnBanachAndTychonoff.v` - score 2 (methods)

**Baire category with explicit density witnesses on Cantor space and on a rational interval; Hahn-Banach on c00(Q) given a gap-selection rule, with explicit norm-attaining functionals; compactness of countable products of finite sets for inductive bars; nets of the Hilbert cube; a constant subsequence of every monotone 0/1-sequence is equivalent to LPO**

- **Topic.** has_prefix, DenseOpenCantorFamily and baire_cantor_space_0ax; BaireIntervalFamily, baire_real_interval_0ax and baire_reals_not_countable_singletons_0ax; c00_Q, is_sublinear_c00, banach_one_step_gap_0ax, banach_one_step_extension_0ax, hb_stage and separable_hahn_banach_c00_0ax; l1_norm_attaining_hahn_banach_0ax and linf_norm_attaining_hahn_banach_0ax; shift_invariant_functional_sends_alt_to_zero_0ax, cesaro_mean_alt_converges_zero_0ax, zero_one_complement_functional_gives_WLPO; ProductBar and countable_tychonoff_finite_product_bar_compact_0ax; hilbert_cube_totally_bounded_0ax; monotone_bool_subsequence_iff_LPO; ultrafilter_tychonoff_box_shadow.
- **Role.** For Chapter 20.6: first theorems on the countable and separable road that the chapter names as horizon (Baire, Hahn-Banach, Tychonoff). The density witness, the gap-selection rule and the inductive bar are data or premises of the theorems.
- **Counts.** Qed 66 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, Arith, List, Bool; ToS: CauchyReal; ToS: ProcessTypes; ToS: foundation.RoleLimitLadder; ToS: foundation.QuestionsAboutANumber; ToS: nonstandard.StandardPart; ToS: nonstandard.UltrafilterMeasure; ToS: nonstandard.GermFieldByMeasure
- **E/R/R.** _Elements:_ конечные двоичные приставки list bool; рациональные вложенные отрезки [a_n, b_n]; рациональные векторы с конечным носителем c00_Q = list Q; конечные кортежи list nat над конечными множителями. _Roles:_ правило дописывания приставки doc_ext — свидетель плотности открытого множества — и правило выбора подотрезка bif_lo / bif_hi; сублинейный функционал p и точка зазора Банаха step_alpha; индуктивный бар ProductBar и конечная сеть. _Rules:_ по правилам дописывания строится двоичный процесс (или процесс Коши на отрезке), лежащий во всех множествах семейства; по правилу выбора точки зазора линейный функционал продолжается на все координаты c00(Q) с сохранением оценки p; из индуктивного бара извлекается конечное подпокрытие; для всякого eps строится конечная сеть гильбертова куба. _P4:_ каждая ступень работает с конечной приставкой, рациональным отрезком или конечным кортежем; бесконечное произведение читается через конечные начала; точка пересечения — процесс.
- **Classical counterpart.** Baire category theorem (Baire 1899); Hahn-Banach extension (Hahn 1927, Banach 1929), in the separable case by induction along a countable basis without Zorn's lemma; Tychonoff compactness and the fan theorem for finitely branching trees; total boundedness of the Hilbert cube. Constructive forms of the Baire theorem and of the separable Hahn-Banach theorem are standard in Bishop-style analysis (Bishop and Bridges, Constructive Analysis, 1985); that the Bolzano-Weierstrass property of 0/1-sequences needs LPO is a standard fact of constructive reverse mathematics.
- **Tags.** Baire category, Hahn-Banach, Tychonoff, fan theorem, Hilbert cube, LPO, WLPO, c00(Q), Part XX, methods
- **Notes.** Создан Carbon (передача «часть-20-второй-проход», заморожена 19.12.2026); принят аудитом 20.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, прочитаны все комментарии, файл пересобран в принятой сборке, все 113 объявлений Closed under the global context, coqchk пройден. Комментарии приведены к доказанному, код не менялся: в заголовке «closing the countable/separable road» заменено на «first theorems on the … road» и добавлен раздел HONEST SCOPE: свидетель плотности — часть данных, правило выбора точки зазора — посылка, компактность — для индуктивных баров (теорема о веере не доказана); у теоремы о функционале на 0/1-последовательностях снято слово «multiplicative» (в посылках его нет) и сказано «a lower bound»; у теоремы о компактности названо, что покрытие дано индуктивным баром. Подписи объявлений — Carbon; поля карточки и подписи главных теорем — приёмка (Claude Fable 5.2). 21.12.2026 (аудит тома, вопрос 468): теорема `multiplicative_linf_extension_costs_WLPO` переименована в `zero_one_complement_functional_gives_WLPO`; формулировка и доказательство прежние.

**Lemmas (113):**

| name | kind | role |
|---|---|---|
| `has_prefix` | Definition | предикат совпадения начального участка двоичного процесса BinProcess с конечным булевым префиксом sigma |
| `has_prefix_nil` | Lemma | тривиальная принадлежность всякого двоичного процесса цилиндру пустого префикса [] |
| `bp_prefix_matches_has_prefix` | Lemma | восстановление префикса bp_prefix p (length sigma) = sigma по условию has_prefix sigma p |
| `DenseOpenCantorFamily` | Record | запись счётного семейства открытых всюду плотных множеств на канторовом пространстве 2^N с L5-правилом дописывания префикса doc_ext |
| `baire_cantor_chain` | Fixpoint | рекурсивная возрастающая цепь конечных булевых префиксов, поочерёдно входящих в открытые плотные множества D_m |
| `baire_cantor_chain_step_prefix` | Lemma | согласованность соседних префиксов цепи Бэра baire_cantor_chain на всех позициях предыдущего шага |
| `baire_cantor_chain_len_mono` | Lemma | строгое возрастание длины булева префикса baire_cantor_chain на каждом шаге итерации |
| `baire_cantor_chain_len_ge` | Lemma | линейная оценка снизу length sigma0 + k <= length (baire_cantor_chain F sigma0 k) |
| `baire_cantor_chain_coherent` | Lemma | устойчивость i-го бита цепи Бэра baire_cantor_chain между любыми двумя шагами k <= m |
| `baire_cantor_witness` | Definition | диагональный двоичный процесс: на месте i стоит i-й знак приставки baire_cantor_chain F sigma0 (S i) |
| `baire_cantor_witness_extends_chain` | Lemma | продолжение каждого конечного префикса цепи Бэра построенным диагональным процессом baire_cantor_witness |
| `baire_cantor_space_0ax` | Theorem | теорема Бэра на канторовом пространстве 2^N (0 аксиом): для счётного семейства открытых плотных множеств, данных с правилом дописывания приставки, во всяком цилиндре есть процесс, лежащий во всех множествах |
| `cantor_not_meager_closed_trees_0ax` | Corollary | следствие: если для каждого дерева T n дано правило escape, выводящее всякую приставку из дерева, то во всяком цилиндре есть процесс, не являющийся путём ни одного из деревьев |
| `in_closed_qinterval` | Definition | принадлежность вещественного процесса CauchySeq замкнутому рациональному отрезку [a, b] с произвольным допуском eps > 0 |
| `BaireIntervalFamily` | Record | запись счётного семейства открытых плотных подмножеств вещественного отрезка с L5-правилом выбора сжимающегося рационального подынтервала |
| `baire_qivl` | Fixpoint | рекурсивная последовательность вложенных рациональных отрезков Бэра с геометрическим сжатием длины вдвое на каждом шаге |
| `baire_qivl_valid` | Lemma | невырожденность левого и правого концов отрезка Бэра baire_qivl и оценка его ширины через (b0 - a0) * 2^{-k} |
| `baire_qivl_step_nested` | Lemma | вложенность (k+1)-го рационального отрезка Бэра baire_qivl в k-й отрезок |
| `baire_qivl_nested` | Lemma | транзитивная вложенность рациональных отрезков Бэра baire_qivl при любых индексах k <= m |
| `baire_qivl_left_is_cauchy` | Lemma | фундаментальность по Коши последовательности левых концов вложенных отрезков Бэра baire_qivl |
| `baire_real_witness` | Definition | вещественный процесс Коши CauchySeq, порождённый левыми концами вложенных отрезков Бэра |
| `baire_real_witness_in_stage` | Lemma | принадлежность вещественного свидетеля baire_real_witness каждому k-му рациональному отрезку цепи Бэра |
| `baire_real_interval_0ax` | Theorem | теорема Бэра на рациональном отрезке [a0, b0] (0 аксиом): для семейства множеств, данных с правилом выбора подотрезка, есть процесс Коши на отрезке, лежащий во всех множествах |
| `avoid_stage` | Definition | вычислимый номер шага приближения для гарантированного обхода n-го регулярного вещественного процесса на четверти отрезка |
| `avoid_stage_small` | Lemma | оценка погрешности half (avoid_stage a b) <= (b - a) / 12 на выбранном шаге избегания |
| `avoid_lo` | Definition | левый конец L5-выбранной четверти отрезка [a, b], отстоящей от значения регулярного процесса f_n |
| `avoid_hi` | Definition | правый конец L5-выбранной четверти отрезка [a, b], отстоящей от значения регулярного процесса f_n |
| `baire_reals_not_countable_singletons_0ax` | Theorem | вывод несчётности отрезка [a0, b0] для регулярных процессов непосредственно из конструктивной теоремы Бэра о категориях за 0 аксиом |
| `c00_Q` | Definition | пространство финитных рациональных последовательностей list Q с конечным носителем |
| `c00_at` | Definition | извлечение i-й координаты финитного вектора c00_Q с продолжением нулём за пределами длины списка |
| `c00_add` | Fixpoint | покоординатное сложение финитных рациональных векторов в пространстве c00_Q |
| `c00_scale` | Definition | умножение финитного рационального вектора из c00_Q на скаляр c : Q |
| `c00_opp` | Definition | противоположный вектор в пространстве финитных последовательностей c00_Q |
| `c00_sub` | Definition | покоординатная разность двух финитных векторов в пространстве c00_Q |
| `c00_basis` | Definition | k-й базисный вектор e_k = [0; ...; 0; 1] пространства c00_Q |
| `c00_eq` | Definition | покоординатное рациональное равенство двух представителей финитных векторов в c00_Q |
| `nth_nil_q0` | Lemma | вспомогательное тождество обращения i-го элемента пустого списка Q в нуль |
| `c00_at_add` | Lemma | покоординатная аддитивность операции сложения c00_add |
| `c00_at_scale` | Lemma | покоординатная однородность операции масштабирования c00_scale |
| `c00_at_opp` | Lemma | покоординатное знакообращение операции c00_opp |
| `c00_at_sub` | Lemma | покоординатная формула разности c00_sub |
| `c00_at_basis_same` | Lemma | единичное значение k-й координаты базисного вектора c00_basis k |
| `c00_at_basis_diff` | Lemma | обнуление всех координат i != k базисного вектора c00_basis k |
| `supported_below` | Definition | принадлежность финитного вектора конечномерному подпространству W_k векторов с носителем на индексах < k |
| `c00_supported_length` | Lemma | сосредоточенность всякого вектора x : c00_Q на первых length x координатах |
| `is_sublinear_c00` | Definition | предикат сублинейного функционала (полунормы / калибра Минковского) на пространстве c00_Q |
| `is_linear_on_subspace` | Definition | предикат Q-линейного функционала, заданного и экстенсионального на подпространстве W_k |
| `is_linear_c00` | Definition | предикат глобального экстенсионального Q-линейного функционала на всём пространстве c00_Q |
| `supported_below_add` | Lemma | замкнутость конечномерного подпространства W_k относительно сложения векторов |
| `supported_below_scale` | Lemma | замкнутость конечномерного подпространства W_k относительно умножения на скаляр |
| `supported_below_mono` | Lemma | монотонное вложение конечномерных подпространств W_k в W_m при k <= m |
| `banach_one_step_gap_0ax` | Theorem | ключевое одношаговое неравенство зазора Банаха f(w1) - p(w1 - v) <= p(w2 + v) - f(w2) без леммы Цорна |
| `banach_one_step_extension_0ax` | Theorem | одношаговая лемма продолжения Хана — Банаха: всякий выбор alpha из зазора Банаха сохраняет мажорирование сублинейным функционалом p на W_k + Q*v |
| `c00_trunc` | Definition | проекция усечения вектора из c00_Q на первые k координат |
| `c00_at_trunc_lt` | Lemma | сохранение координат i < k при усечении вектора оператором c00_trunc k |
| `c00_at_trunc_ge` | Lemma | обнуление координат i >= k при усечении вектора оператором c00_trunc k |
| `c00_trunc_supported` | Lemma | принадлежность усечённого вектора c00_trunc k x подпространству W_k |
| `c00_decomp_step` | Lemma | разложение вектора из W_{k+1} в сумму его проекции на W_k и скалярного кратного базисного вектора e_k |
| `hb_stage` | Fixpoint | индуктивное покоординатное продолжение линейного функционала с W_{k0} на W_{k0 + d} по правилу выбора step_alpha |
| `hb_stage_ext_below` | Lemma | зависимость d-го шага продолжения Хана — Банаха hb_stage только от первых k0 + d координат вектора |
| `hb_stage_agrees_on_subspace` | Lemma | согласованность всех последующих шагов продолжения hb_stage d2 с шагом hb_stage d1 на подпространстве W_{k0 + d1} |
| `hb_stage_linear` | Lemma | глобальная Q-линейность каждого промежуточного функционала hb_stage на c00_Q |
| `hb_global` | Definition | глобальное продолжение Хана — Банаха на всём сепарабельном ядре c00_Q без леммы Цорна |
| `hb_global_eq_stage` | Lemma | совпадение глобального функционала hb_global с конечным шагом hb_stage d на всём подпространстве W_{k0 + d} |
| `separable_hahn_banach_c00_0ax` | Theorem | продолжение Хана — Банаха на c00_Q без леммы Цорна (0 аксиом) при посылке — правиле step_alpha, дающем точку зазора Банаха на каждом шаге: линейный функционал, совпадающий с исходным на первых k0 координатах, с оценкой -p(-x) <= F(x) <= p(x) |
| `l1_norm_c00` | Fixpoint | рациональная l^1-норма вектора с конечным носителем в пространстве c00_Q |
| `qsign` | Definition | рациональный знак: +1 при a >= 0 и -1 при a < 0 |
| `qsign_mul_self` | Lemma | тождество qsign a * a == Qabs a для всякого рационального числа a |
| `qsign_abs_bound` | Lemma | оценка модуля произведения \|qsign a * b\| <= \|b\| |
| `l1_dual_of` | Fixpoint | явный нормодостигающий сопряжённый функционал к вектору u на (c00_Q, \|\|.\|\|_1) |
| `l1_dual_nil_sum` | Lemma | оценка модуля сопряжённого функционала при пустом образце через l^1-норму |
| `l1_norm_attaining_hahn_banach_0ax` | Theorem | безусловное существование нормодостигающего функционала Хана — Банаха для каждого вектора u в (c00_Q, \|\|.\|\|_1) за 0 аксиом |
| `linf_norm_c00` | Fixpoint | рациональная sup-норма \|\|x\|\|_infty вектора с конечным носителем в пространстве c00_Q |
| `linf_norm_nonneg` | Lemma | неотрицательность sup-нормы linf_norm_c00 на пространстве c00_Q |
| `linf_norm_ge_at` | Lemma | мажорирование модуля каждой координаты \|x_i\| sup-нормой linf_norm_c00 x |
| `linf_argmax` | Fixpoint | L5-выбор первого индекса координаты, на которой достигается максимум модуля вектора u |
| `linf_argmax_attains` | Lemma | sup-норма linf_norm_c00 u достигается на координате с номером linf_argmax u |
| `linf_dual_of` | Definition | линейный функционал на (c00_Q, \|\|.\|\|_infty), достигающий нормы на векторе u (берётся первая наибольшая по модулю координата) |
| `linf_norm_attaining_hahn_banach_0ax` | Theorem | безусловная теорема о нормодостигающем функционале Хана — Банаха на (c00_Q, \|\|.\|\|_infty) через L5-выбор первой максимальной координаты за 0 аксиом |
| `seq_shift` | Definition | оператор левого сдвига бесконечной рациональной последовательности x(n) \|-> x(n+1) |
| `alt_plus_shift_zero` | Lemma | поточечное взаимное сокращение осциллятора StandardPart.alt и его сдвига seq_shift alt |
| `shift_invariant_functional_sends_alt_to_zero_0ax` | Theorem | всякий функционал на рациональных последовательностях, уважающий поточечное равенство, аддитивный и не меняющийся при сдвиге, даёт на осцилляторе alt значение 0 |
| `prefix_sum_q` | Fixpoint | конечная частичная сумма первых n + 1 членов рациональной последовательности |
| `cesaro_mean` | Definition | среднее Чезаро первых n + 1 членов рациональной последовательности |
| `prefix_sum_alt_zero_or_one` | Lemma | чередование частичных сумм осциллятора alt между значениями 1 и 0 |
| `cesaro_mean_alt_converges_zero_0ax` | Theorem | средние Чезаро осциллятора alt сходятся к 0 (0 аксиом) |
| `zero_one_complement_functional_gives_WLPO` | Theorem | из функционала со значениями 0 и 1 на всех 0/1-последовательностях, равного 0 на последовательностях, ложных с некоторого места, и уважающего дополнение, следует WLPO (оценка снизу; мультипликативность в посылки не входит) |
| `valid_branch_profile` | Definition | условие непустоты всех конечных сомножителей счётного произведения b(k) >= 1 |
| `in_finite_product` | Definition | принадлежность бесконечной траектории alpha счётному произведению конечных множеств prod_k {0, ..., b(k)-1} |
| `tuple_prefix` | Definition | срез первых n координат траектории alpha в виде конечного кортежа list nat |
| `ProductBar` | Inductive | индуктивное бар-покрытие счётного произведения конечных множеств цилиндрическими окрестностями |
| `tuple_prefix_snoc` | Lemma | дописывание n-й координаты alpha n при переходе от префикса длины n к длине n + 1 |
| `product_bar_subcover_from` | Lemma | извлечение явного конечного подпокрытия из индуктивного бар-покрытия над произвольным узлом u |
| `countable_tychonoff_finite_product_bar_compact_0ax` | Theorem | конечное подпокрытие счётного произведения конечных множеств для покрытий, данных индуктивным баром ProductBar (0 аксиом); что всякое поточечное покрытие есть такой бар, не доказывается |
| `in_hilbert_cube` | Definition | принадлежность бесконечной рациональной последовательности гильбертову кубу [0, 1]^N |
| `hilbert_prefix_dist` | Fixpoint | взвешенная сумма покоординатных расстояний с весами 2^{-(k+1)} на первых K координатах гильбертова куба |
| `half_sum` | Fixpoint | конечная геометрическая сумма весов 1/2 + 1/4 + ... + 1/2^K |
| `half_sum_identity` | Lemma | замкнутая формула суммы весов half_sum K == 1 - 2^{-K} |
| `hilbert_prefix_dist_le_uniform` | Lemma | оценка префиксного расстояния hilbert_prefix_dist через равномерную покоординатную погрешность delta |
| `dyadic_midpoints` | Fixpoint | конечная двоично-рациональная сетка середин глубины r на отрезке [lo, hi] |
| `dyadic_midpoints_in_unit` | Lemma | принадлежность всех узлов двоичной сетки dyadic_midpoints единичному отрезку [0, 1] |
| `dyadic_midpoints_cover` | Lemma | аппроксимация любой точки отрезка [lo, hi] узлом сетки dyadic_midpoints с точностью (hi - lo) * 2^{-(r+1)} |
| `cartesian_grids` | Fixpoint | конечное K-мерное декартово произведение двоичных сеток для аппроксимации гильбертова куба |
| `pad_grid_point` | Definition | вложение конечного K-мерного узла сетки в гильбертов куб [0, 1]^N продолжением нулями |
| `cartesian_grids_in_cube` | Lemma | принадлежность всех продолженных узлов декартовой сетки cartesian_grids гильбертову кубу [0, 1]^N |
| `cartesian_grids_approx` | Lemma | покоординатная аппроксимация любой точки гильбертова куба узлом конечной сетки на первых K координатах |
| `hilbert_cube_totally_bounded_0ax` | Theorem | вполне ограниченность (предкомпактность) гильбертова куба [0, 1]^N в тихоновской метрике произведения за 0 аксиом |
| `is_monotone_bool` | Definition | предикат монотонной булевой последовательности (после первого true остаётся true) |
| `has_constant_subseq` | Definition | существование бесконечной постоянной подпоследовательности у булевой последовательности |
| `monotone_bool_stays_true` | Lemma | сохранение значения true монотонной булевой последовательностью на всех последующих номерах |
| `monotone_bool_subsequence_iff_LPO` | Theorem | утверждение «у всякой монотонной 0/1-последовательности одно из значений принимается на сколь угодно далёких местах» равносильно LPO |
| `ultrafilter_tychonoff_box_shadow` | Theorem | при посылке — ультрафильтре m — у всякой последовательности точек счётного параллелепипеда prod_k [a_k, b_k] каждая координата имеет тень по m: процесс Коши y_k, к которому она сколь угодно близка на множествах меры m |
| `constructive_functional_analysis_trio_capstone` | Theorem | свод модуля: теорема Бэра на 2^N и на [a0, b0]; функционалы, достигающие норм l^1 и l^infty; сходимость средних Чезаро осциллятора alt к 0; конечное подпокрытие для индуктивного бара; конечные сети гильбертова куба; равносильность LPO для монотонных 0/1-последовательностей. Продолжение с правилом выбора точки зазора в свод не входит |

**Key lemmas (deep):**

- **`baire_cantor_space_0ax`** - По правилу doc_ext приставка sigma0 дописывается шаг за шагом: на шаге n — так, что всякий процесс с новой приставкой лежит в D n. Процесс, читающий эту цепь приставок, начинается с sigma0 и лежит во всех D n. _()_
- **`baire_real_interval_0ax`** - По правилам bif_lo / bif_hi отрезок сужается не меньше чем вдвое на каждом шаге, и всякая точка нового отрезка лежит в U n; концы образуют процесс Коши, лежащий в исходном отрезке и во всех U n. _()_
- **`baire_reals_not_countable_singletons_0ax`** - Для всякой последовательности нормированных процессов f n и отрезка [a0, b0] есть процесс Коши x на этом отрезке, не равный ни одному из f n: дополнение точки дано с явным правилом выбора подотрезка. _()_
- **`separable_hahn_banach_c00_0ax`** - Дано: сублинейный p, линейный f0 на первых k0 координатах с f0 <= p и правило step_alpha, которое для всякого линейного f <= p на первых k координатах даёт число в зазоре Банаха для вектора e_k. Тогда hb_global линеен на всём c00(Q), совпадает с f0 на первых k0 координатах и лежит между −p(−x) и p(x). _()_
- **`l1_norm_attaining_hahn_banach_0ax`** - Для всякого u функционал l1_dual_of u аддитивен, однороден, по модулю не больше нормы l^1 и на самом u равен его норме. Без посылок. Для нормы l^∞ — linf_norm_attaining_hahn_banach_0ax. _()_
- **`shift_invariant_functional_sends_alt_to_zero_0ax`** - Всякий функционал на рациональных последовательностях, уважающий поточечное равенство, аддитивный и не меняющийся при сдвиге, даёт на осцилляторе alt значение 0: alt и его сдвиг в сумме дают нуль. _()_
- **`countable_tychonoff_finite_product_bar_compact_0ax`** - Если множество кортежей P — индуктивный бар (ProductBar b P []), то есть конечный список кортежей из P, начала которых встречаются у всякой точки произведения. Индукция по построению бара. _()_
- **`hilbert_cube_totally_bounded_0ax`** - Для всякого eps > 0 есть горизонт K и конечный список точек куба, такой что всякая точка куба ближе eps к одной из них в весовой метрике с хвостом 2^{-K}. _()_
- **`monotone_bool_subsequence_iff_LPO`** - Утверждение «у всякой монотонной 0/1-последовательности есть значение, принимаемое бесконечно часто» равносильно LPO. _()_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом доказаны теорема Бэра для счётных семейств открытых плотных множеств, данных вместе с явным свидетелем плотности, — на канторовом пространстве и на рациональном отрезке, и отсюда несчётность отрезка для нормированных процессов; продолжение Хана — Банаха на c00(Q) при посылке — правиле, выбирающем точку зазора Банаха на каждом шаге, — и явные функционалы, достигающие нормы, для норм l^1 и l^∞ без посылок; компактность счётного произведения конечных множеств для покрытий, данных индуктивным баром; конечные сети гильбертова куба; равносильность LPO и выбора постоянной подпоследовательности у всякой монотонной 0/1-последовательности.
> _Caveat:_ Содержание классическое (Бэр, Хан, Банах, Тихонов; конструктивные формы есть у Бишопа и Бриджеса). Свидетель плотности — часть данных: для произвольного открытого плотного множества теоремы нет. Правило выбора точки зазора — посылка: над Q зазор может не содержать рациональной точки. Компактность доказана для индуктивных баров; что всякое поточечное покрытие есть такой бар — теорема о веере, она не доказана. Функционал на 0/1-последовательностях даёт WLPO — оценка снизу; ультрафильтр всюду стоит посылкой. Пространства — c00(Q) и рациональные последовательности; банаховых пространств в файле нет.

