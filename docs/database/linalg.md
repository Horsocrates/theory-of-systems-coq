# Database - cluster `linalg`

_Generated from `linalg.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**13 files / 289 Qed.** Score distribution: s5=0 / s4=0 / s3=1 / s2=6 / s1=6 / s0=0

---

## #602 - `src/linalg/EigenvalueSynthesis.v` - score 2 (methods)

**Eigenvalue synthesis over Q: localization tied to ionization**

- **Topic.** Localized diagonal eigenvalues, the power method finding eigenvalues, hydrogen eigenvalue bounds, the ground-state spectral gap, eigenvalue<->ionization connection, Rayleigh variational bound, Gershgorin for hydrogen, 2x2 verifications, and a verified/open list.
- **Role.** Synthesis node of the linalg branch, bridging to atomic ionization. Standard library: QArith. By the code on 2026-12-26: imports 13 files, among them CauchyReal, LinearAlgebra, MonotoneConvergence, SeriesConvergence, experimental.CoulombFull3D, experimental.CoulombTower.
- **Counts.** Qed 14 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, QArith.Qabs, List, Lia, ZArith, Lqa; ToS: LinearAlgebra; ToS: CauchyReal; ToS: SeriesConvergence; ToS: MonotoneConvergence; ToS: linalg.InnerProductSpace; ToS: linalg.BasisAndMatrices; ToS: experimental.CoulombTower; ToS: experimental.CoulombFull3D; ToS: linalg.MatrixOps; ToS: linalg.EigenvalueTheory; ToS: linalg.GershgorinDiscs; ToS: linalg.PowerMethod; ToS: linalg.IonizationThreshold
- **E/R/R.** _Elements:_ собственные значения; диагональные матрицы; спектральный зазор. _Roles:_ локализация = роль (Гершгорин/Рэлей); ионизация как роль-накопление спектра. _Rules:_ rayleigh_basis_vec_diag_entry; rayleigh_at_eigenvector; ionization_from_accumulation. _P4:_ конечные собственные значения над Q (Element); ионизация = точка накопления спектра (role-limit).
- **Classical counterpart.** Eigenvalue localization (Gershgorin, Rayleigh, power method) is standard numerical linear algebra; NEW only as a synthesis tying eigenvalue accumulation to the atomic ionization threshold over Q.
- **Tags.** eigenvalue, ionization, synthesis, methods

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `eigenvalue_localized_diag/rayleigh_basis_vec_diag_entry/hydrogen_eigenvalues_bound/spectral_gap_ground` | Theorem | локализация, степенной метод, зазор |
| `diag_entry_is_eigenvalue/rayleigh_at_eigenvector/rayleigh_extracts_diagonal/ionization_from_accumulation/gershgorin_hydrogen_diag` | Theorem | ★ ионизация из накопления спектра |
| `verification_2x2_diag/_2x2_symmetric/verified_results/open_questions/eigenvalue_ionization_main/total_count` | Theorem | верификации, итог |

**Key lemmas (deep):**

- **`ionization_from_accumulation`** - Связывает накопление собственных значений с порогом ионизации — спектральная точка накопления как граница связанных/свободных состояний (role-limit). Содержательная привязка линалгебры к атомной ветви, но на стандартных методах. _(eigenvalue, ionization, accumulation)_

**Uniqueness - score 2 (methods).** Синтез собственных значений над Q: локализация (Гершгорин/Рэлей) + связь накопления спектра с порогом ионизации.
> _Caveat:_ Локализация собственных значений — стандартная числ. линалгебра; вклад — привязка к ионизации, не новый спектральный результат.

---

## #603 - `src/linalg/EigenvalueTheory.v` - score 2 (methods)

**Eigenvalue theory over Q: char poly, discriminant, Pauli eigenvalues**

- **Topic.** Matrix-vector linearity, eigenvector/eigenvalue definitions, eigenvalues of diagonal/identity/zero/scaled/shifted matrices, the 2x2 determinant, characteristic polynomial and discriminant, symmetric 2x2 has real discriminant, and Pauli sigma_z/sigma_x eigenvalues.
- **Role.** Core eigenvalue definitions of the linalg branch. Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, LinearAlgebra, BasisAndMatrices, InnerProductSpace, MatrixOps and Orthogonality.
- **Counts.** Qed 24 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, List, Lia, ZArith, Lqa; ToS: LinearAlgebra; ToS: CauchyReal; ToS: linalg.InnerProductSpace; ToS: linalg.Orthogonality; ToS: linalg.BasisAndMatrices; ToS: linalg.MatrixOps
- **E/R/R.** _Elements:_ матрицы над Q; собственные векторы/значения. _Roles:_ собственное значение = роль-инвариант действия; характеристический многочлен. _Rules:_ char_poly_2x2; discriminant_2x2; symmetric_2x2_disc_nonneg. _P4:_ конечные 2x2-матрицы над Q, всё вычислимо (Element); симметрия → неотрицательный дискриминант.
- **Classical counterpart.** Eigenvectors/eigenvalues, the 2x2 characteristic polynomial and discriminant, eigenvalues of diagonal/identity/zero matrices and Pauli matrices are textbook linear algebra; here an exact Q formalization.
- **Tags.** eigenvalue, discriminant, pauli, methods

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `mat_vec_mul_add/_scale/is_eigenvector/is_eigenvalue/eigenvector_nonzero` | Definition/Lemma | линейность, собственные векторы |
| `eigenvalue_of_diag/_of_id/eigenvectors_scale/eigenvalue_shift/_scale_mat/_of_zero_mat/zero_eigenvalue_kernel/eigenvectors_add_same` | Lemma | собственные значения базовых матриц |
| `det_2x2/char_poly_2x2/discriminant_2x2/det_2x2_id/_diag/_symmetric/symmetric_2x2_disc_nonneg` | Definition/Lemma | ★ det, char poly, дискриминант |
| `qvec2/_nth_0/_nth_1/qmat2x2/eigenvalue_sigma_z_plus/_z_minus/_x_plus/_x_minus/eigenvalue_2x2_example_3/_1/diag_eigenstate_eigenvalue` | Definition/Lemma | Pauli-собственные значения |

**Key lemmas (deep):**

- **`symmetric_2x2_disc_nonneg`** - Симметричная 2x2-матрица имеет неотрицательный дискриминант → вещественные собственные значения — точная Q-формализация спектральной теоремы в размерности 2. Связь дискриминанта (вена A) с симметрией. _(discriminant, symmetric, spectral)_

**Uniqueness - score 2 (methods).** Теория собственных значений над Q: char poly/дискриминант 2x2, неотрицательный дискриминант симметричной матрицы, Pauli-собственные значения.
> _Caveat:_ 2x2 спектральная теория — учебная линалгебра; вклад — точная Q-формализация, не новый результат.

---

## #604 - `src/linalg/GershgorinDiscs.v` - score 2 (methods)

**Gershgorin discs over Q: 2x2 eigenvalue localization**

- **Topic.** Existence of a nonzero eigenvector component, eigenvalue 2x2 equations, the Gershgorin disc containing the diagonal center, Gershgorin for identity/diagonal, a max helper, spectral-radius bound, strict diagonal dominance excludes zero eigenvalue, and eigenvalues in an interval.
- **Role.** Eigenvalue-localization file of the linalg branch (feeds EigenvalueSynthesis). Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, LinearAlgebra, BasisAndMatrices, EigenvalueTheory, InnerProductSpace, MatrixOps and Orthogonality; imported by EigenvalueSynthesis.
- **Counts.** Qed 19 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, QArith.Qabs, List, Lia, ZArith, Lqa, Classical; ToS: LinearAlgebra; ToS: CauchyReal; ToS: linalg.InnerProductSpace; ToS: linalg.BasisAndMatrices; ToS: linalg.Orthogonality; ToS: linalg.MatrixOps; ToS: linalg.EigenvalueTheory
- **E/R/R.** _Elements:_ 2x2-матрицы; диски Гершгорина (центр+радиус). _Roles:_ диск Гершгорина = роль-локализатор собственных значений. _Rules:_ gershgorin_2x2; spectral_radius_bound_2x2; strictly_diag_dominant_no_zero_ev. _P4:_ конечные диски над Q (Element); локализация спектра без решения характеристического уравнения.
- **Classical counterpart.** The Gershgorin disc theorem (eigenvalues lie in discs centered at diagonal entries) and the spectral-radius / diagonal-dominance corollaries are classical; here a 2x2 Q instance.
- **Tags.** gershgorin, spectral-radius, localization, methods

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `nonzero_component_exists/_positive_abs/eigenvalue_component/dot_product_2/eigenvalue_2x2_equations` | Lemma | компонента собственного вектора |
| `gershgorin_2x2/gershgorin_disc_contains_center/gershgorin_id/gershgorin_diag` | Theorem/Lemma | ★ диск Гершгорина содержит спектр |
| `Qmax2/_le_l/_le_r/spectral_radius_bound_2x2/_correct/is_strictly_diag_dominant_2x2/strictly_diag_dominant_no_zero_ev` | Definition/Lemma/Theorem | ★ спектральный радиус, диаг. доминирование |
| `eigenvalue_in_interval_2x2/gershgorin_2x2_example/gershgorin_shift_2x2/col_sum_equals_row_sum_symmetric/diag_dominant_positive_eigenvalues_2x2/gershgorin_summary` | Theorem/Lemma | интервал собственных значений, итог |

**Key lemmas (deep):**

- **`strictly_diag_dominant_no_zero_ev`** - Строгая диагональная доминантность исключает нулевое собственное значение (матрица обратима) — классическое следствие Гершгорина, точно над Q. Локализация спектра без решения характеристического уравнения. _(gershgorin, diagonal-dominance, invertible)_

**Uniqueness - score 2 (methods).** Диски Гершгорина над Q (2x2): локализация спектра, оценка спектрального радиуса, диагональное доминирование исключает нулевое собственное значение.
> _Caveat:_ Теорема Гершгорина классична; вклад — точный 2x2 Q-инстанс, не новый результат локализации.

---

## #605 - `src/linalg/IonizationThreshold.v` - score 2 (methods)

**Ionization threshold over Q: bound/free dichotomy, ionization as supremum**

- **Topic.** Ionization energy, bound vs free states, energy levels, all states bound below threshold, increasing energies, the ground-state minimum and gaps, decreasing spacing, ionization as a supremum, finitely many bound states, infinite accumulation, and an honest limitation.
- **Role.** Spectral file bridging linalg to atomic ionization. Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, MonotoneConvergence, SeriesConvergence, experimental.CoulombFull3D and experimental.CoulombTower; imported by EigenvalueSynthesis.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, List, Lia, ZArith, Lqa; ToS: CauchyReal; ToS: SeriesConvergence; ToS: MonotoneConvergence; ToS: experimental.CoulombTower; ToS: experimental.CoulombFull3D
- **E/R/R.** _Elements:_ уровни энергии; связанные/свободные состояния. _Roles:_ порог ионизации = роль-граница (bound/free); ионизация как супремум. _Rules:_ is_bound_state/is_free_state; ionization_is_supremum; finite_bound_states_below. _P4:_ конечное число связанных состояний (Element); точка накопления спектра (континуум) — role-limit; honest_limitation фиксирует границу.
- **Classical counterpart.** The bound/free dichotomy at the ionization threshold, the spectrum accumulating at the continuum, and ionization as a supremum are standard spectral theory; here a Q formalization with an honest limitation about the continuum accumulation.
- **Tags.** ionization, spectrum, bound-free, honest-limitation, methods

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `ionization_energy/is_bound_state/is_free_state/energy_level/ionization_energy_value` | Definition/Lemma | энергия ионизации, дихотомия |
| `ground_state_energy/first_excited_energy/second_excited_energy/all_states_bound/ground_state_bound/energy_increasing/ground_state_minimum` | Lemma/Theorem/Corollary | уровни, минимум, монотонность |
| `energy_spacing_positive/ground_state_gap/first_excited_gap/energy_spacing_decreases/ionization_at_zero` | Theorem/Lemma | зазоры убывают |
| `ionization_is_supremum/finite_bound_states_below/infinite_accumulation/energy_3d_converges/centrifugal_vanishes/energy_ratio/spectral_transition/honest_limitation/ionization_main_theorem` | Theorem | ★ ионизация=супремум; honest_limitation |

**Key lemmas (deep):**

- **`ionization_is_supremum`** - Энергия ионизации = супремум связанных уровней (точка накопления спектра): конечно много состояний ниже порога (finite_bound_states_below), бесконечное накопление к континууму (role-limit). honest_limitation честно фиксирует, что континуум — предельный, не актуальный объект. _(ionization, supremum, accumulation, honest)_

**Uniqueness - score 2 (methods).** Порог ионизации над Q: дихотомия bound/free, ионизация как супремум уровней, конечно связанных состояний с накоплением к континууму + honest_limitation.
> _Caveat:_ Спектральная дихотомия и порог ионизации стандартны; вклад — Q-формализация-процесс с честной фиксацией предельного континуума, не новая спектральная теория.

---

## #606 - `src/linalg/MatrixOps.v` - score 1 (infrastructure)

**Matrix operations over Q: algebra, transpose, multiplication, trace**

- **Topic.** Zero matrix, columns, add/scale/sub (entrywise), commutativity/associativity, transpose (involutive, symmetric), matrix multiplication (id/zero/scale/distribute laws), trace (additive, scaling, of identity/diagonal), and a shift matrix.
- **Role.** Infrastructure of the linalg branch (matrix algebra). Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, LinearAlgebra, BasisAndMatrices, InnerProductSpace and Orthogonality.
- **Counts.** Qed 32 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, List, Lia, ZArith, Lqa; ToS: LinearAlgebra; ToS: CauchyReal; ToS: linalg.InnerProductSpace; ToS: linalg.Orthogonality; ToS: linalg.BasisAndMatrices
- **E/R/R.** _Elements:_ матрицы над Q; строки/столбцы; след. _Roles:_ операции-матрицы как роли-преобразования; транспонирование/умножение. _Rules:_ mat_mul_id_l/r; mat_transpose_involutive; mat_trace_add/scale. _P4:_ конечные матрицы над Q, все законы алгебры (Element); чистая инфраструктура.
- **Classical counterpart.** Matrix addition/scaling/transpose/multiplication, trace, identity/zero laws over a field are textbook; here a clean Q formalization (infrastructure).
- **Tags.** matrix, algebra, trace, infrastructure

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `zero_mat/_entry/mat_col/_nth/mat_add/_scale/_sub/_add_entry/_scale_entry/_sub_entry` | Definition/Lemma | нулевая матрица, поэлементные операции |
| `mat_add_comm/_assoc/mat_scale_one/_assoc/_distrib_add/mat_transpose/_entry/_involutive/_symmetric` | Lemma/Definition | ★ законы сложения, транспонирование инволютивно |
| `mat_mul_row_vec/_nth/mat_mul/_entry/dot_product_ext/_r/mat_mul_id_l/_id_r/_zero_l/_zero_r/_scale_l/_distrib_r` | Definition/Lemma | ★ умножение: id/zero/scale/распределение |
| `sum_Q/mat_trace/sum_Q_ext/_plus/_scale/mat_trace_add/_scale/_id/_diag/mat_shift/_entry/_symmetric` | Fixpoint/Definition/Lemma | след: аддитивность, масштаб |

**Key lemmas (deep):**

- **`mat_mul_id_l`** - Единичная матрица — нейтраль умножения (id_l/id_r) с полным набором законов (zero/scale/distribute) — корректная Q-формализация матричной алгебры. Инфраструктура для остальной линалгебры. _(matrix-algebra, identity, infrastructure)_

**Uniqueness - score 1 (infrastructure).** Матричная алгебра над Q: сложение/масштаб/транспонирование/умножение/след со всеми законами.
> _Caveat:_ Учебная матричная алгебра; чистая инфраструктура без собственного результата.

---

## #607 - `src/linalg/PowerMethod.v` - score 2 (methods)

**Power method over Q: Rayleigh quotient and convergence rate**

- **Topic.** The Rayleigh quotient (scale-invariant, of identity/diagonal basis), power iteration (zero/step/identity/diagonal/scale/add), the Rayleigh quotient constant on a diagonal basis, self-adjoint Rayleigh, a diagonal convergence-rate bound, and decreasing power ratios.
- **Role.** Iterative-eigenvalue file of the linalg branch. Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, LinearAlgebra, SeriesConvergence, BasisAndMatrices, EigenvalueTheory, InnerProductSpace, MatrixOps and Orthogonality; imported by gauge.TransferMatrix, EigenvalueSynthesis and stdlib.PerronFrobenius. By the code on 2027-01-01: TransferMatrix.v, named in this record, was removed from the repository on 2027-01-01 with the physics branch.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, List, Lia, ZArith, Lqa; ToS: LinearAlgebra; ToS: CauchyReal; ToS: linalg.InnerProductSpace; ToS: linalg.BasisAndMatrices; ToS: linalg.Orthogonality; ToS: SeriesConvergence; ToS: linalg.MatrixOps; ToS: linalg.EigenvalueTheory
- **E/R/R.** _Elements:_ степенные итерации; отношение Рэлея. _Roles:_ степенной метод = роль-процесс приближения доминирующего собственного значения. _Rules:_ rayleigh_scale_invariant; power_iterate_diag_basis; Qpow_le_1_below_1. _P4:_ каждая итерация конечна над Q (Element); сходимость к собственному значению — role-limit процесса.
- **Classical counterpart.** The power iteration and the Rayleigh quotient (scale-invariant, extracts the dominant eigenvalue, self-adjoint) are standard numerical linear algebra; here a Q formalization with a diagonal convergence-rate bound.
- **Tags.** power-method, rayleigh, convergence, methods

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `rayleigh_quotient/_eigenvalue/_scale_invariant/_of_id/_of_diag_basis` | Definition/Theorem | ★ отношение Рэлея, масштаб-инвариантность |
| `power_iterate/_zero/_step/_id/diag_row_dot_basis/_diag_basis/Qpow_nonzero` | Fixpoint/Lemma/Theorem | степенная итерация |
| `rayleigh_diag_basis_constant/power_iterate_scale/_add/rayleigh_symmetric_selfadjoint/_nonneg_diag_basis` | Theorem | Рэлей постоянен на базисе, self-adjoint |
| `Qpow_le_1_below_1/power_ratio_decreasing/power_method_summary` | Theorem | ★ скорость сходимости |

**Key lemmas (deep):**

- **`Qpow_le_1_below_1`** - Степенной метод сходится к доминирующему собственному значению с оценённой скоростью (power_ratio_decreasing) — собственное значение как role-limit итерационного процесса. Стандартный численный метод, формализованный над Q. _(power-method, convergence, rayleigh)_

**Uniqueness - score 2 (methods).** Степенной метод над Q: отношение Рэлея (масштаб-инвариантно, self-adjoint) + оценка скорости сходимости к доминирующему собственному значению.
> _Caveat:_ Степенной метод и отношение Рэлея — стандартная числ. линалгебра; вклад — Q-формализация-процесс, не новый алгоритм.

---

## #669 - `src/linalg/InnerProductSpace.v` - score 1 (exposition)

**Inner product space over Q (quantum scaffolding)**

- **Topic.** Q-vector inner product (bilinear, scale/add laws), norm_sq, Cauchy-Schwarz, triangle, the process inner product Cauchy.
- **Role.** Linear algebra over Q (inner product), moved from physics/ on 2026-12-24. Underlies QState/QObservable. Imports CauchyReal and LinearAlgebra.
- **Counts.** Qed 36 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, List, Lia, ZArith, Lqa; ToS: LinearAlgebra; ToS: CauchyReal
- **E/R/R.** _Elements:_ Q-векторы; скалярное произведение. _Roles:_ гильбертова структура как роль. _Rules:_ dot bilinear; cauchy_schwarz; process_ip_cauchy. _P4:_ конечномерное скалярное произведение точно над Q; процессное — Cauchy (Element).
- **Classical counterpart.** A finite-dim inner-product space over Q (bilinearity, Cauchy-Schwarz, triangle, process inner product Cauchy) is standard; NEW: nothing — the Q Hilbert-space scaffolding for the quantum files.
- **Tags.** physics, inner-product, hilbert, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 592-А): файл перенесён из `src/physics/` в `src/linalg/` — по содержанию это линейная алгебра над Q; имена и формулировки прежние.

**Lemmas (34):**

| name | kind | role |
|---|---|---|
| `Qeq_Qle` | Lemma |  |
| `qv_neg` | Definition |  |
| `qv_neg_nth` | Lemma |  |
| `qv_add_zero_r` | Lemma |  |
| `qv_add_neg_r` | Lemma |  |
| `nth_map2_Qeq` | Lemma |  |
| `fold_left_Qplus_init_shift` | Lemma |  |
| `fold_left_Qplus_scale` | Lemma |  |
| `fold_left_Qplus_split` | Lemma |  |
| `dot_product_zero_left` | Lemma |  |
| `dot_scale_r_raw` | Lemma |  |
| `dot_product_scale_r` | Theorem |  |
| `dot_product_scale_l` | Theorem |  |
| `dot_add_r_raw` | Lemma |  |
| `dot_product_add_r` | Theorem |  |
| `dot_product_add_l` | Theorem |  |
| `dot_product_neg_r` | Lemma |  |
| `dot_product_neg_l` | Lemma |  |
| `dot_product_scale/add norm_sq cauchy_schwarz norm_sq_triangle process_ip process_ip_cauchy norm_sq_process_cauchy` | Definition/Lemma | билинейность, CS, процессное ск. произведение |
| `fold_left_Qplus_sq_nonneg` | Lemma |  |
| `norm_sq_nonneg` | Theorem |  |
| `norm_sq_scale` | Theorem |  |
| `norm_sq_expand` | Theorem |  |
| `norm_sq_shift_nonneg` | Lemma |  |
| `cauchy_schwarz_abs` | Corollary |  |
| `process_ip_comm` | Lemma |  |
| `finite_bound` | Lemma |  |
| `cauchy_bounded` | Lemma |  |
| `Qdiv_lt_0_compat` | Lemma |  |
| `inject_Z_pos` | Lemma |  |
| `cauchy_mul_is_cauchy` | Lemma |  |
| `finite_max_N` | Lemma |  |
| `fold_left_Qplus_diff_le` | Lemma |  |
| `process_ip_nonneg` | Lemma |  |

**Key lemmas (deep):**

- **`process_ip_cauchy`** - Процессное скалярное произведение (для бесконечномерных состояний) — Cauchy над Q, с CS и треугольным. Element-сторона: гильбертово пространство QM как процесс; основа QState/QObservable. _(inner-product, hilbert, cauchy)_

**Uniqueness - score 1 (exposition).** Скалярное произведение над Q (билинейность, CS, треугольное, процессное Cauchy) — каркас QM.
> _Caveat:_ Гильбертова структура стандартна; ценность — каркас для quantum-файлов.

---

## #674 - `src/linalg/Orthogonality.v` - score 1 (exposition)

**Orthogonality over Q: projection, Pythagoras, Bessel**

- **Topic.** Orthogonal/pairwise-orthogonal, projection and residual (orthogonal), Pythagoras, the projection norm decomposition, Bessel's inequality, a Gram-Schmidt step.
- **Role.** Linear algebra over Q (orthogonality), moved from physics/ on 2026-12-24. Imports CauchyReal, LinearAlgebra and linalg.InnerProductSpace.
- **Counts.** Qed 27 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lia, ZArith, Lqa; ToS: LinearAlgebra; ToS: CauchyReal; ToS: linalg.InnerProductSpace
- **E/R/R.** _Elements:_ Q-векторы; проекции/остатки. _Roles:_ ортогональность/проекция как роли. _Rules:_ residual_orthogonal; pythagorean_theorem; bessel_inequality. _P4:_ ортогонализация точна над Q (Element).
- **Classical counterpart.** Gram-Schmidt, projection/residual, Pythagoras, Bessel's inequality over an inner-product space are standard; NEW: nothing — exact Q Gram-Schmidt and Bessel.
- **Tags.** physics, orthogonality, bessel, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 592-А): файл перенесён из `src/physics/` в `src/linalg/` — по содержанию это линейная алгебра над Q; имена и формулировки прежние.

**Lemmas (28):**

| name | kind | role |
|---|---|---|
| `orthogonal project residual residual_orthogonal pythagorean_theorem norm_sq_decomposition bessel_inequality gs_step gs_step_orthogonal` | Definition/Lemma | проекция, Пифагор, Бессель, Грам-Шмидт |
| `pairwise_orthogonal` | Definition |  |
| `is_approx_normalized` | Definition |  |
| `is_orthogonal_family` | Definition |  |
| `orthogonal_comm` | Lemma |  |
| `orthogonal_zero_l` | Lemma |  |
| `orthogonal_zero_r` | Lemma |  |
| `orthogonal_scale_l` | Lemma |  |
| `orthogonal_scale_r` | Lemma |  |
| `project_idempotent` | Theorem |  |
| `project_ip_preserved` | Lemma |  |
| `pythagorean_neg` | Lemma |  |
| `project_norm_sq` | Lemma |  |
| `sum_proj_sq` | Fixpoint |  |
| `dot_product_residual_orthogonal` | Lemma |  |
| `orthogonal_family_tail` | Lemma |  |
| `orthogonal_family_head_tail` | Lemma |  |
| `sum_proj_sq_residual` | Lemma |  |
| `proj_term_eq` | Lemma |  |
| `sum_proj_sq_nonneg` | Lemma |  |
| `gs_step_orthogonal_each` | Lemma |  |
| `gs_step_singleton` | Lemma |  |
| `qv_add_nth` | Lemma |  |
| `qv_scale_nth` | Lemma |  |
| `qv_zero_nth` | Lemma |  |
| `project_zero` | Lemma |  |
| `residual_zero` | Lemma |  |
| `project_norm_bounded` | Lemma |  |

**Key lemmas (deep):**

- **`bessel_inequality`** - Неравенство Бесселя (сумма квадратов проекций ≤ норма²) над Q точно, с Пифагором и Грам-Шмидтом. Element-сторона гильбертовой геометрии QM. _(orthogonality, bessel, gram-schmidt)_

**Uniqueness - score 1 (exposition).** Ортогональность над Q (проекция/остаток, Пифагор, Бессель, Грам-Шмидт).
> _Caveat:_ Гильбертова геометрия стандартна; ценность — Q-точность.

---

## #675 - `src/linalg/QObservable.v` - score 1 (exposition)

**Quantum observables over Q: symmetric matrices, eigenstates**

- **Topic.** Matrix-vector action, symmetric observables, the identity/diagonal observables, basis extraction, diagonal eigenstates, observable equivalence.
- **Role.** Linear algebra over Q (observables as matrices), moved from physics/ on 2026-12-24. Imports CauchyReal, LinearAlgebra and linalg InnerProductSpace/BasisAndMatrices/Orthogonality/QState.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lia, ZArith, Lqa; ToS: LinearAlgebra; ToS: CauchyReal; ToS: linalg.InnerProductSpace; ToS: linalg.Orthogonality; ToS: linalg.BasisAndMatrices; ToS: linalg.QState
- **E/R/R.** _Elements:_ наблюдаемые QObservable; симметричные матрицы. _Roles:_ наблюдаемая как роль (самосопряжённая). _Rules:_ obs_symmetric; diag_eigenstate. _P4:_ наблюдаемые точны над Q (Element).
- **Classical counterpart.** Symmetric (self-adjoint) observables, identity/diagonal matrices, eigenstates of a diagonal observable, over an inner-product space, are standard; NEW: nothing — exact Q observables.
- **Tags.** physics, observable, quantum, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 592-А): линейная алгебра файла — `mat_row`, `mat_entry`, `nth_map_general`, `nth_map_vec_Q`, `mat_vec_mul_nth`, `is_symmetric`, `id_mat`, `id_mat_entry`, `id_mat_symmetric`, `fold_left_Qplus_single_val`, `dot_basis_extracts`, `diag_mat`, `diag_mat_entry`, `diag_mat_symmetric` — перенесена в `src/linalg/BasisAndMatrices.v`; файл подключает её оттуда (`Require Export`). Счёт после переноса: 7 Qed. 24.12.2026 (ответ автора 603-А: файл-математика переносится в математическую папку): файл перенесён из `src/physics/` в `src/linalg/` — по формулировкам это линейная алгебра над процессами рациональных векторов; имена и формулировки прежние.

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `QObservable obs_action obs_symmetric id_observable diag_observable is_eigenstate diag_eigenstate obs_equiv` | Definition/Lemma | симметричные наблюдаемые, собственные состояния |
| `obs_at` | Definition |  |
| `obs_action_at` | Definition |  |
| `obs_symmetric_at` | Lemma |  |
| `id_action_identity` | Lemma |  |
| `diag_action_basis` | Lemma |  |
| `obs_equiv_refl` | Lemma |  |
| `obs_equiv_sym` | Lemma |  |
| `obs_equiv_trans` | Lemma |  |

**Key lemmas (deep):**

- **`diag_eigenstate`** - Диагональная наблюдаемая имеет базисные собственные состояния над Q; симметричность (самосопряжённость) проверена. Element-сторона: наблюдаемые QM над точной арифметикой. _(observable, self-adjoint, eigenstate)_

**Uniqueness - score 1 (exposition).** Квантовые наблюдаемые над Q (симметричные, собственные состояния диагональной).
> _Caveat:_ Наблюдаемые стандартны; ценность — Q-точность.

---

## #676 - `src/linalg/QState.v` - score 1 (exposition)

**Quantum states over Q: basis, inner product, normalization**

- **Topic.** QState, basis vectors (orthogonal, normalized, distinct), state inner product (Cauchy, linear), Cauchy-Schwarz.
- **Role.** Linear algebra over Q (state vectors), moved from physics/ on 2026-12-24. Underlies Qubit/SpinChain. Imports CauchyReal, LinearAlgebra, ProcessGeneral and linalg InnerProductSpace/BasisAndMatrices/Orthogonality. By the code on 2027-01-01: SpinChain.v, named in this record, was removed from the repository on 2027-01-01 with the physics branch.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lia, ZArith, Lqa; ToS: LinearAlgebra; ToS: CauchyReal; ToS: ProcessGeneral; ToS: linalg.InnerProductSpace; ToS: linalg.Orthogonality; ToS: linalg.BasisAndMatrices
- **E/R/R.** _Elements:_ квантовые состояния QState; базис. _Roles:_ состояние как роль; базис ортонормирован. _Rules:_ basis_orthogonal; basis_state_normalized. _P4:_ состояния точны над Q (Element).
- **Classical counterpart.** Quantum states (basis vectors, inner product, orthonormality, normalization) over Q are standard; NEW: nothing — exact Q state scaffolding.
- **Tags.** physics, quantum-state, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 592-А): линейная алгебра файла — `basis_vec`, `basis_vec_same`, `basis_vec_diff`, `nth_map_nat_Q`, `fold_left_Qplus_zero_terms`, `fold_left_Qplus_single_one` — перенесена в `src/linalg/BasisAndMatrices.v`; файл подключает её оттуда (`Require Export`). Счёт после переноса: 14 Qed. 24.12.2026 (ответ автора 603-А: файл-математика переносится в математическую папку): файл перенесён из `src/physics/` в `src/linalg/` — по формулировкам это линейная алгебра над процессами рациональных векторов; имена и формулировки прежние.

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `QState basis_vec basis_state basis_orthogonal basis_state_normalized state_ip state_cauchy_schwarz` | Definition/Lemma | состояния, ортонормированный базис |
| `state_at` | Definition |  |
| `state_equiv` | Definition |  |
| `state_equiv_refl` | Lemma |  |
| `state_equiv_sym` | Lemma |  |
| `state_equiv_trans` | Lemma |  |
| `const_state` | Definition |  |
| `basis_state_at` | Lemma |  |
| `state_ip_at` | Definition |  |
| `state_ip_cauchy` | Theorem |  |
| `state_ip_comm` | Lemma |  |
| `state_ip_linear_scale` | Lemma |  |
| `state_ip_nonneg` | Lemma |  |
| `state_scale` | Definition |  |
| `state_add` | Definition |  |
| `state_scale_compat` | Lemma |  |
| `basis_orthogonal_direct` | Lemma |  |
| `basis_self_ip` | Lemma |  |
| `basis_state_distinct` | Lemma |  |

**Key lemmas (deep):**

- **`basis_orthogonal`** - Базисные состояния ортогональны и нормированы над Q точно. Element-сторона: каркас состояний QM (для Qubit/SpinChain). _(quantum-state, basis, orthonormal)_

**Uniqueness - score 1 (exposition).** Квантовые состояния над Q (ортонормированный базис, скалярное произведение).
> _Caveat:_ Состояния стандартны; ценность — каркас.

---

## #681 - `src/linalg/SpectralDichotomy.v` - score 2 (new-framing)

**Spectral dichotomy over Q: discrete XOR continuous (honest: framing not theorem)**

- **Topic.** Eigenspaces, the spectral dichotomy (discrete enumerable / continuous perfect, no intermediate), discrete/continuous spectrum, finite-dim discrete, the full Cantor space perfect.
- **Role.** Linear algebra over Q (spectral dichotomy, vein C/E), moved from physics/ on 2026-12-24. Reuses PCH dichotomy. Honestly framing-level (audit rejected over-claim).
- **Counts.** Qed 30 / Admitted 0 / axioms 2
- **Imports.** Stdlib: QArith, Qabs, List, Lia, ZArith, Lqa; ToS: ToS_Axioms; ToS: CauchyReal; ToS: ProcessTypes; ToS: ProcessDiagonal; ToS: ProcessContinuumHypothesis; ToS: LinearAlgebra; ToS: linalg.InnerProductSpace; ToS: linalg.QState; ToS: linalg.QObservable
- **E/R/R.** _Elements:_ собственные пространства; спектр. _Roles:_ спектр как дихотомия (дискретно/непрерывно). _Rules:_ spectral_dichotomy; no_intermediate_spectrum. _P4:_ спектр подчиняется ТОЙ ЖЕ дихотомии (счётно/совершенно), что PCH — дискретно XOR непрерывно (вена C/E).
- **Classical counterpart.** A spectrum being either discrete (enumerable eigenspace) or continuous (perfect/non-enumerable), with no intermediate, mirrors descriptive set theory; NEW is only the process-dichotomy framing (same as PCH) — but an Explore agent OVER-CLAIMED this as a novelty; per the audit it is a new-FRAMING, not a new theorem.
- **Tags.** physics, spectral-dichotomy, PCH, vein-C, new-framing
- **Notes.** Audit (project-uniqueness-map): an Explore agent over-claimed spectral_dichotomy as novelty; it is new-framing (PCH dichotomy), not a new theorem. 16.12.2026 (аудит тома, Часть XX, 365-а; только шапка): речь о состояниях при одном собственном значении; перечислимая сторона там пуста — `DirectionsAtAnEigenvalue.v`. 24.12.2026 (ответ автора 603-А: файл-математика переносится в математическую папку): файл перенесён из `src/physics/` в `src/linalg/` — по формулировкам это линейная алгебра над процессами рациональных векторов; имена и формулировки прежние.

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `eigenspace spectral_dichotomy has_discrete/continuous_spectrum no_intermediate_spectrum discrete_spectrum_all_enum continuous_spectrum_witness finite_dim_discrete full_cantor_space_perfect` | Definition/Lemma | ★ дихотомия спектра (дискретно/непрерывно) |
| `eigenspace_has_eigenstate` | Lemma |  |
| `eigenspace_bp_eq_closed` | Lemma |  |
| `eigenspace_empty_if_no_eigenstates` | Lemma |  |
| `empty_eigenspace_enumerable` | Lemma |  |
| `spectral_structural` | Theorem |  |
| `has_discrete_eigenspace` | Definition |  |
| `has_continuous_eigenspace` | Definition |  |
| `has_discrete_spectrum` | Definition |  |
| `has_continuous_spectrum` | Definition |  |
| `not_discrete_implies_continuous` | Lemma |  |
| `not_continuous_implies_discrete` | Lemma |  |
| `trivial_discrete` | Lemma |  |
| `singleton_eigenspace_discrete` | Lemma |  |
| `list_processes_enumerable` | Lemma |  |
| `finitely_many_discrete` | Lemma |  |
| `diag_eigenspace_contains_basis` | Lemma |  |
| `diag_discrete_from_list` | Lemma |  |
| `discrete_continuous_exhaust` | Lemma |  |
| `continuous_implies_not_discrete` | Lemma |  |
| `spectral_cases_complete` | Lemma |  |
| `discrete_spectrum_no_continuous` | Lemma |  |
| `full_cantor_space_not_enum` | Lemma |  |
| `empty_collection_enum` | Lemma |  |
| `singleton_collection_enum` | Lemma |  |
| `subcollection_enum` | Lemma |  |
| `countable_union_enumerable` | Lemma |  |
| `spectral_classification` | Theorem |  |
| `observable_spectral_type` | Theorem |  |

**Key lemmas (deep):**

- **`spectral_dichotomy`** - Спектр либо ДИСКРЕТЕН (счётное собственное пространство), либо НЕПРЕРЫВЕН (совершенное/несчётное), без промежуточного — ТА ЖЕ структурная дихотомия, что ProcessContinuumHypothesis. Честно: это переобрамление PCH-дихотомии в спектральный язык (вена C/E), а НЕ новая теорема (audit отверг over-claim). _(spectral-dichotomy, discrete-continuous, PCH, vein-C)_

**Uniqueness - score 2 (new-framing).** Спектральная дихотомия над Q: спектр дискретен XOR непрерывен (совершенное подмножество), без промежуточного — спектральное переобрамление PCH (вена C/E).
> _Caveat:_ ★ Audit отверг over-claim: это new-FRAMING (= PCH-дихотомия в спектре), НЕ новая теорема. Дискретно/непрерывный спектр классичен.

---

## #2244 - `src/linalg/DirectionsAtAnEigenvalue.v` - score 3 (new-framing)

**Eigenvalues are a list, states are not, and the dichotomy of the spectrum runs through directions**

- **Topic.** The eigenvalues of a diagonal observable are exactly the entries of its list. The states at one eigenvalue are never exhausted by a list once there is a nonzero rational state, so the enumerable side of spectral_dichotomy is empty there. An eigenvalue that stands in the list once has one direction; an eigenvalue that stands twice has more directions than any list with a known rate. The list itself decides which holds.
- **Role.** Core of Chapter 20.1, the section on the spectrum; corrects the reading of spectral_dichotomy.
- **Counts.** Qed 30 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lia, Lqa, Arith, ZArith; ToS: CauchyReal; ToS: LinearAlgebra; ToS: linalg.InnerProductSpace; ToS: linalg.QState; ToS: linalg.QObservable; ToS: ProcessTypes; ToS: linalg.SpectralDichotomy; ToS: ShrinkingIntervals_ERR; ToS: UnitIntervalUncountableGeneral; ToS: foundation.RoleLimitLadder; ToS: foundation.QuestionsAboutANumber
- **E/R/R.** _Elements:_ рациональные числа списка; координаты состояния на каждой ступени _Roles:_ собственное значение — место в списке; состояние — вектор; направление — состояние с точностью до множителя _Rules:_ список решает и собственное значение, и его кратность _P4:_ список конечен; состояние — процесс в каждой координате
- **Classical counterpart.** Eigenvalues and multiplicity of a diagonal matrix; uncountability of a segment.
- **Tags.** spectrum, eigenvalue, multiplicity, uncountability, QObservable
- **Notes.** Создан 16.12.2026 (аудит тома «Математика», Часть XX, 362-а). Все объявления Closed under the global context. 24.12.2026 (ответ автора 603-А: файл-математика переносится в математическую папку): файл перенесён из `src/physics/` в `src/linalg/` — по формулировкам это линейная алгебра над процессами рациональных векторов; имена и формулировки прежние.

**Lemmas (36):**

| name | kind | role |
|---|---|---|
| `nth_add` | Lemma |  |
| `nth_scale` | Lemma |  |
| `is_cauchy_ext` | Lemma |  |
| `line_is_cauchy` | Lemma |  |
| `on_line` | Definition |  |
| `on_line_coord` | Lemma |  |
| `action_on_line` | Lemma |  |
| `in_unit` | Definition |  |
| `the_line_stays_at_the_eigenvalue` | Lemma | кратные состояния остаются при том же значении |
| `clamp` | Definition |  |
| `clamp_unit` | Lemma |  |
| `clamp_near` | Lemma |  |
| `clamp_id` | Lemma |  |
| `zpos_of_nat` | Lemma |  |
| `share` | Definition |  |
| `share_unit` | Lemma |  |
| `share_near` | Lemma |  |
| `on_line_listed` | Lemma |  |
| `a_whole_bound` | Lemma |  |
| `a_rated_list_misses_the_line` | Theorem | ★ список с известной скоростью пропускает кратное |
| `every_list_misses_the_line` | Theorem | всякий список; классические посылки |
| `zero_is_an_eigenstate` | Lemma |  |
| `the_states_at_an_eigenvalue_are_not_a_list` | Theorem | ★ состояния списком не даны |
| `the_enumerable_side_is_empty` | Theorem | ★ перечислимая сторона дихотомии пуста |
| `diag_action` | Lemma |  |
| `vanishes` | Definition |  |
| `off_the_eigenvalue_vanishes` | Lemma |  |
| `an_entry_or_none` | Lemma |  |
| `the_eigenvalues_are_the_list` | Theorem | ★ собственные значения — ровно список |
| `once_or_again` | Theorem | один раз или повторно — решает список |
| `one_direction` | Theorem | направление одно |
| `normed_at` | Definition |  |
| `normed_direction_is_a_state` | Lemma |  |
| `more_directions_than_a_list` | Theorem | направлений больше, чем в списке |
| `the_dichotomy_of_directions` | Theorem | ★ КАПСТОУН: дихотомия направлений |
| `a_code_of_states_costs_WLPO` | Theorem | цена кода состояний |

**Key lemmas (deep):**

- **`the_enumerable_side_is_empty`** - Посылка — код, различающий состояния, и одно ненулевое рациональное состояние. _(spectral dichotomy, enumerability)_
- **`the_dichotomy_of_directions`** - Вопрос о спектре решается конечным списком, без аксиом. _(multiplicity, directions)_

**Uniqueness - score 3 (new-framing).** Разделены три предмета, которые слово «спектр» сливало: значение, состояние, направление.
> _Caveat:_ Сами факты о диагональной матрице известны; две теоремы о всяком списке имеют классические посылки.

---

## #2286 - `src/linalg/BasisAndMatrices.v` - score 1 (exposition)

**Basis vectors, matrix entries, identity and diagonal matrices over Q**

- **Topic.** basis_vec and its entries; mat_row, mat_entry; mat_vec_mul row formula; is_symmetric; id_mat and diag_mat with entry formulas and symmetry; dot product with a basis vector; action of the identity and of a diagonal matrix on a vector.
- **Role.** Linear algebra base for src/linalg, src/projective and the matrix files of src/stdlib; imported (Require Export) by linalg/QState.v, QObservable.v, SpinChain.v, BornRule.v. By the code on 2027-01-01: SpinChain.v, BornRule.v, named in this record, were removed from the repository on 2027-01-01 with the physics branch.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lia, ZArith, Lqa; ToS: LinearAlgebra; ToS: linalg.InnerProductSpace; ToS: linalg.Orthogonality
- **E/R/R.** _Elements:_ Векторы QVec и матрицы QMat над Q. _Roles:_ Базисный вектор e_j; строка и элемент матрицы; единичная и диагональная матрицы. _Rules:_ Формулы элементов; симметричность; (e_i, v) = v_i; действие единичной и диагональной матриц на вектор. _P4:_ Всё конечно и точно над Q (Element).
- **Classical counterpart.** Standard linear algebra over a field: basis vectors, matrix entries, the identity matrix, diagonal matrices. NEW: nothing — the definitions and lemmas were gathered from four files of src/physics.
- **Tags.** linear-algebra, basis, matrix, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 592-А): файл создан переносом линейной алгебры из `src/linalg/QState.v`, `QObservable.v`, `SpinChain.v`, `BornRule.v`: математический файл не импортирует файл физики.

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `basis_vec` | Definition |  |
| `nth_map_nat_Q` | Lemma |  |
| `basis_vec_same` | Lemma |  |
| `basis_vec_diff` | Lemma |  |
| `fold_left_Qplus_zero_terms` | Lemma |  |
| `fold_left_Qplus_single_one` | Lemma |  |
| `fold_left_Qplus_single_val` | Lemma |  |
| `mat_row` | Definition |  |
| `mat_entry` | Definition |  |
| `nth_map_general` | Lemma |  |
| `nth_map_vec_Q` | Lemma |  |
| `mat_vec_mul_nth` | Lemma |  |
| `is_symmetric` | Definition |  |
| `id_mat` | Definition |  |
| `id_mat_entry` | Lemma |  |
| `id_mat_symmetric` | Lemma |  |
| `dot_basis_extracts` | Lemma |  |
| `id_mat_vec_mul` | Lemma |  |
| `diag_mat` | Definition |  |
| `diag_mat_entry` | Lemma |  |
| `diag_mat_symmetric` | Lemma |  |
| `diag_mat_action` | Lemma |  |

**Key lemmas (deep):**

- **`dot_basis_extracts`** - Скалярное произведение базисного вектора e_i с вектором v равно i-й координате v. Опора для формул действия единичной и диагональной матриц. _(basis, dot-product)_

**Uniqueness - score 1 (exposition).** Стандартные определения и леммы линейной алгебры над Q: базисный вектор, элемент матрицы, единичная и диагональная матрицы.
> _Caveat:_ Нового нет. Файл собран 24.12.2026 из частей четырёх файлов src/physics; имена, формулировки и доказательства прежние.

