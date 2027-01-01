# Database - cluster `experimental`

_Generated from `experimental.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**6 files / 217 Qed.** Score distribution: s5=0 / s4=0 / s3=0 / s2=5 / s1=1 / s0=0

---

## #139 - `src/experimental/BernoulliNumbers.v` - score 2 (methods)

**Bernoulli numbers over Q: recursion, Faulhaber, zeta(-n)**

- **Topic.** Rational Bernoulli numbers B0..B8 via the binomial recursion, odd Bernoulli vanish (B3=B5=B7=0), sign pattern, Faulhaber power sums, and negative-argument zeta values zeta(-0..-3).
- **Role.** Arithmetic engine of the Casimir/zeta-regularization branch (feeds CasimirProcess, ZetaNegative, VacuumEnergy). Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, MonotoneConvergence, SeriesConvergence and stdlib.Combinatorics. By the code on 2027-01-01: CasimirProcess.v, VacuumEnergy.v, named in this record, were removed from the repository on 2027-01-01 (the second step after the physics branch).
- **Counts.** Qed 37 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, List, PeanoNat; ToS: stdlib.Combinatorics; ToS: SeriesConvergence; ToS: CauchyReal; ToS: MonotoneConvergence
- **E/R/R.** _Elements:_ рациональные числа Бернулли B_n; биномы/факториалы. _Roles:_ B_n как коэффициенты-роли в Фаульхабере и zeta(-n). _Rules:_ биномиальная рекурсия Бернулли; нечётные B=0; zeta_neg n = −B⁺_{n+1}/(n+1), где B⁺₁ = +1/2 (bernoulli_plus); при n ≥ 1 это −B_{n+1}/(n+1). _P4:_ каждое B_n — точное Q-число (Element); расходящиеся степенные суммы — role-limit, регуляризованные через B_n.
- **Classical counterpart.** Bernoulli numbers, the recursion, Faulhaber power-sum formulas and zeta(-n) = -B_{n+1}/(n+1) are classical; NEW only as an exact rational Coq instance (B0..B8, odd-vanishing, Faulhaber, zeta_neg values).
- **Tags.** bernoulli, faulhaber, zeta-negative, methods

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `qbinom/qfact/qfact_pos/qbinom_0_r/_n_n/_gt` | Definition/Lemma | рациональные биномы и факториалы |
| `bernoulli_list/bernoulli/bernoulli_list_length` | Fixpoint/Definition/Lemma | список чисел Бернулли |
| `B0_value..B8_value` | Lemma | значения B0..B8 |
| `B_odd_3/_5/_7` | Lemma | ★ нечётные числа Бернулли = 0 |
| `B2_pos/B4_neg/B6_pos` | Lemma | знаковый паттерн |
| `bernoulli_recursion_1..4` | Theorem | рекурсия Бернулли |
| `power_sum/power_sum_1_example/faulhaber_1/power_sum_grows_1/_3/qpow_ge_1/power_sum_diverges` | Definition/Lemma/Theorem | степенные суммы Фаульхабера, расходимость |
| `bernoulli_plus/bernoulli_plus_1/bernoulli_plus_eq/zeta_neg/zeta_neg_0/zeta_neg_ordinary/zeta_neg_1/_2/_3` | Definition/Lemma/Theorem | ★ zeta(-n) через Бернулли |

**Key lemmas (deep):**

- **`zeta_neg_1`** - zeta(-1) = -B2/2 = -1/12 как ТОЧНОЕ Q-число через числа Бернулли — расходящаяся сумма 1+2+3+... регуляризуется в рациональное значение. Питает Casimir/Vacuum-ветвь. P4: правило (Бернулли) даёт Element там, где наивная сумма — role-limit. _(zeta-negative, bernoulli, -1/12)_
- **`B_odd_3`** - Нечётные числа Бернулли зануляются (B3=B5=B7=0) — отвечает за тривиальные нули zeta при отрицательных чётных аргументах (см. ZetaNegative). Структурный факт, доказанный над Q. _(odd-vanishing, trivial-zeros)_

**Uniqueness - score 2 (methods).** Числа Бернулли над Q (рекурсия, нечётные=0, Фаульхабер) и zeta(-n)=−B_{n+1}/(n+1) точно — арифметический движок ветви регуляризации.
> _Caveat:_ Числа Бернулли, Фаульхабер и zeta(-n) — классика анализа; вклад — точная рациональная формализация, не новый результат. [05.12.2026, Часть XIII, шаг 3, решение автора 48-а: формула слоя взята с B₁ = +1/2 (bernoulli_plus): zeta_neg k = −B⁺_{k+1}/(k+1); zeta_neg_0 = −1/2 (прежде +1/2 при классическом ζ(0) = −1/2); при k ≥ 1 значения прежние (zeta_neg_ordinary).]

---

## #141 - `src/experimental/CoulombFull3D.v` - score 2 (methods)

**3D Coulomb on a lattice: hydrogen spectrum as a process, honest about degeneracy**

- **Topic.** Scaled 3D Coulomb energies with a centrifugal term, the hydrogen limit, the n^2 degeneracy as a sum, energy ordering by angular momentum, convergence of the s-wave, ionization, and an explicit honest limitation that accidental degeneracy is only partial on the lattice.
- **Role.** Atomic file (3D Coulomb) of the experimental branch; parallels CoulombTower. Standard library: QArith. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. By the code on 2026-12-26: imports CauchyReal, MonotoneConvergence, SeriesConvergence and CoulombTower; imported by LambShiftTower, linalg.EigenvalueSynthesis and linalg.IonizationThreshold.
- **Counts.** Qed 50 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, PeanoNat; ToS: CauchyReal; ToS: SeriesConvergence; ToS: MonotoneConvergence; ToS: experimental.CoulombTower
- **E/R/R.** _Elements:_ масштабированные энергии 3D-Кулона; центробежный член l(l+1). _Roles:_ предел сетки = роль (водородный спектр); вырождение n² как роль-кратность. _Rules:_ scaled_energy_3d; hydrogen_limit_3d; degeneracy_sum = n²; energy_ordering по l. _P4:_ конечная сетка точна (Element); водородный спектр — role-limit процесса (degeneracy_is_cauchy → 0); ПОЛНОЕ (случайное) вырождение НЕ воспроизводится — честное ограничение.
- **Classical counterpart.** The hydrogen 3D Coulomb spectrum E_n ~ -1/n^2, the n^2 degeneracy and centrifugal l(l+1) term are textbook; NEW only as a finite Q-lattice approximation that recovers the spectrum as a convergent PROCESS and is HONEST that full (accidental) degeneracy is not reproduced on the lattice.
- **Tags.** coulomb, hydrogen, honest-limitation, process, methods

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `centrifugal_scaled/scaled_energy_3d/hydrogen_limit_3d/principal_n/degeneracy_process/sum_nat` | Definition/Fixpoint | энергии, центробежный член, кратность June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `centrifugal_scaled_l0/_nonneg/_positive/_at_l1/_at_l2` | Lemma | свойства центробежного члена June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `scaled_energy_3d_l0` | Lemma |  |
| `degeneracy_sum_1/_2/_3/_general` | Lemma | ★ кратность уровня = n² June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `energy_3d_3_0_0/_3_0_1/_3_1_0/_9_0_1/hydrogen_limit_3d_ground/_eq_1d` | Lemma | значения энергий, предел = 1D June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `partial_degeneracy/no_false_degeneracy/limit_3d_negative/s_wave_ratios/angular_momentum_raises/energy_ordering_s_wave/ground_state_minimum/ground_negative_3d` | Theorem/Lemma | вырождение, упорядочение по l June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `p4_finiteness_3d/finite_splitting/principal_n_examples/energy_at_principal/deviation_3d_formula/_positive` | Lemma/Theorem | конечность, расщепление, отклонение June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `degeneracy_process_formula/_l0/_positive/centrifugal_upper_bound/Q_bound_over_K/convergence_3d/splitting_vanishes/splitting_rate/degeneracy_is_cauchy/degeneracy_limit_zero/convergence_3d_s_wave` | Theorem/Lemma | ★ сходимость спектра как процесс |
| `ionization_3d/coulomb_3d_summary/coulomb_3d_honest_limitation/principal_energy_ratio/no_accidental_degeneracy/partial_vs_full_degeneracy/coulomb_3d_complete/process_view_degeneracy/coulomb_3d_main_theorem` | Theorem | ★ ионизация, ЧЕСТНОЕ ограничение про вырождение |

**Key lemmas (deep):**

- **`coulomb_3d_honest_limitation`** - ЧЕСТНОЕ ограничение: диагональная сетка воспроизводит главный спектр −1/n² и n²-кратность, но НЕ полное «случайное» вырождение водорода (no_accidental_degeneracy). Файл явно фиксирует, что именно НЕ доказано — образец калибровки, а не over-claim. _(honest-limitation, degeneracy, hydrogen)_
- **`degeneracy_is_cauchy`** - Водородный спектр восстанавливается как СХОДЯЩИЙСЯ процесс (splitting → 0, degeneracy_limit_zero) на измельчающейся сетке — вена C: спектр есть role-limit правила, а не завершённый объект. _(process, convergence, vein-C)_

**Uniqueness - score 2 (methods).** 3D-Кулон на конечной Q-сетке: спектр −1/n² и n²-кратность как сходящийся процесс, с ЯВНЫМ честным ограничением о невоспроизведении полного вырождения.
> _Caveat:_ Водородный спектр — учебная классика; вклад — конечная Q-аппроксимация-процесс + честная фиксация того, что не доказано, не новая спектроскопия.

---

## #142 - `src/experimental/CoulombTower.v` - score 2 (methods)

**Coulomb tower over Q: hydrogen spectrum as a convergent diagonalization process**

- **Topic.** A grid Coulomb Hamiltonian with kinetic/Coulomb coefficients, optimal grid length, scaled energies, the hydrogen limit matching textbook -1/n^2 with positive but decreasing deviation, ionization, and explicit diagonal-limitation honesty.
- **Role.** Atomic file (1D Coulomb tower); parallels CoulombFull3D. Standard library: QArith. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. By the code on 2026-12-26: imports CauchyReal, MonotoneConvergence and SeriesConvergence; imported by CoulombFull3D, LambShiftTower, linalg.EigenvalueSynthesis and linalg.IonizationThreshold.
- **Counts.** Qed 42 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, PeanoNat; ToS: CauchyReal; ToS: SeriesConvergence; ToS: MonotoneConvergence
- **E/R/R.** _Elements:_ сеточный гамильтониан Кулона; диагональные энергии. _Roles:_ башня сеток = роль (водородный предел); оптимальная длина сетки. _Rules:_ diag_energy; scaled_energy; hydrogen_limit; deviation_decreases. _P4:_ каждая сетка конечна и точна (Element); водородный спектр — role-limit (convergence_uniform); диагональная аппроксимация имеет честную ошибку.
- **Classical counterpart.** The 1D hydrogen-like spectrum and variational diagonalization are standard; NEW only as a finite Q 'tower' that recovers the textbook spectrum as a convergent process, honest about diagonal-approximation error.
- **Tags.** coulomb, hydrogen, process, honest-limitation, methods

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `inject_Z_S_pos/_neq_0/pos_Q_mul_nonzero/four_n_neq_0/Q_div_swap` | Lemma | Q-арифметические леммы June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `grid_dx/kinetic_coeff/coulomb_coeff/diag_energy/optimal_L/energy_at_opt/scaled_energy/hydrogen_limit/textbook_hydrogen` | Definition | сетка, коэффициенты, энергии June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `grid_dx_example/diag_energy_2_9_0/optimal_L_2/energy_at_opt_2_0/scaled_energy_1_0/_3_0/_9_0/_3_1/_formula` | Lemma/Theorem | конкретные значения June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `ground_scaled/_negative/excited_scaled/energy_increases_with_n/_closer_with_N` | Lemma | основное/возбуждённые, монотонность June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `deviation_formula/_positive/_decreases/convergence_general/_uniform` | Theorem/Lemma | ★ отклонение убывает, равномерная сходимость June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `hydrogen_limit_ground/_excited/_n2/limit_negative/_increases/ionization/limit_ratio/textbook_ground/_excited/_ratio` | Lemma/Theorem | ★ водородный предел = учебный −1/n² June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `diagonal_honest/both_ground_negative/p4_finiteness/hydrogen_convergence_theorem/diagonal_limitation_theorem/hydrogen_summary/coulomb_tower_complete/process_well_defined` | Theorem/Lemma | ★ честность диагональной аппроксимации June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |

**Key lemmas (deep):**

- **`hydrogen_convergence_theorem`** - Водородный спектр −1/n² восстанавливается как РАВНОМЕРНО СХОДЯЩИЙСЯ процесс измельчения сетки (deviation_decreases, convergence_uniform) — вена C. Спектр — role-limit правила-диагонализации, не платонистский объект. _(process, convergence, hydrogen, vein-C)_
- **`diagonal_limitation_theorem`** - Честно фиксирует, что диагональная (без вне-диагональных членов) аппроксимация имеет систематическое отклонение — diagonal_honest. Образец калибровки: что воспроизводится (отношения уровней) и что нет. _(honest-limitation, diagonal)_

**Uniqueness - score 2 (methods).** Кулоновская башня над Q: водородный спектр −1/n² как равномерно сходящийся процесс диагонализации сеток, с честной фиксацией ошибки диагонального приближения.
> _Caveat:_ 1D-водородный спектр и вариационная диагонализация стандартны; вклад — конечная Q-башня-процесс + честность, не новая модель.

---

## #144 - `src/experimental/LambShiftTower.v` - score 2 (methods)

**Lamb-shift tower over Q: honest that the splitting is a lattice artifact, not QED**

- **Topic.** 2S/2P energies and their splitting as a convergent process; the splitting is order-one and nonzero, but the file explicitly argues it is an artifact of breaking accidental degeneracy on the diagonal lattice — the off-diagonal coupling that would give the real Lamb shift is zero.
- **Role.** Atomic file (Lamb shift) with an explicit honest-assessment; phase-3 experimental. Standard library: QArith. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. By the code on 2026-12-26: imports CauchyReal, MonotoneConvergence, SeriesConvergence, CoulombFull3D and CoulombTower; imported by process.ProcessLambShiftConnection. By the code on 2027-01-01: ProcessLambShiftConnection.v, named in this record, was removed from the repository on 2027-01-01 (the second step after the physics branch); no file imports this one now.
- **Counts.** Qed 42 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, PeanoNat; ToS: CauchyReal; ToS: SeriesConvergence; ToS: MonotoneConvergence; ToS: experimental.CoulombTower; ToS: experimental.CoulombFull3D
- **E/R/R.** _Elements:_ энергии 2S/2P; расщепление как процесс. _Roles:_ расщепление = роль; но здесь — АРТЕФАКТ снятия случайного вырождения, не физический сдвиг Лэмба. _Rules:_ energy_2S/2P; lamb_splitting; off_diagonal_is_zero; splitting_artifact_not_lamb_shift. _P4:_ конечные энергии (Element); расщепление сходится, но честно помечено как артефакт — нужен вне-диагональный член (full_hamiltonian_needed).
- **Classical counterpart.** The Lamb shift is a genuine QED effect splitting the (accidentally degenerate) 2S/2P levels; this file is HONEST that its diagonal lattice splitting is an ARTIFACT of breaking accidental degeneracy, NOT the physical Lamb shift (off-diagonal coupling is zero here).
- **Tags.** lamb-shift, honest, negative-result, atomic, methods

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `energy_2S/energy_2P/lamb_splitting/splitting_limit/off_diagonal_coupling` | Definition | энергии, расщепление, вне-диагональный член June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `energy_2S_at_3/2P_at_3/splitting_at_1/_3/_9/_19/_0/_computable/_limit_value` | Lemma | значения расщепления June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `centrifugal_01/splitting_formula/_deviation/_converges/_is_cauchy/_nonzero/_monotone` | Lemma/Theorem | ★ сходимость расщепления June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `energy_2S_converges/2P_converges/limits_differ/2S_nonpositive/splitting_deviation_abs/_rate_bound/our_splitting_is_order_one` | Theorem/Lemma | сходимость энергий, порядок величины June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `textbook_2S_2P_degenerate/diagonal_breaks_accidental/splitting_artifact_not_lamb_shift/off_diagonal_is_zero/full_hamiltonian_needed` | Theorem/Lemma | ★ ЧЕСТНО: расщепление = артефакт, не сдвиг Лэмба June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `p4_splitting_computable/energy_gap_shrinks/splitting_crosses_zero/framework_established/lamb_shift_convergence_theorem/_honest_assessment/_process_view/_framework_theorem` | Lemma/Theorem | ★ честная оценка, рамка June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `phase3_verified_results/phase3_open_questions/lamb_shift_complete/experimental_phase3_main/verification_table_entry_partial_degeneracy/_centrifugal_splitting` | Theorem | верифицированное vs открытое |

**Key lemmas (deep):**

- **`splitting_artifact_not_lamb_shift`** - ЯРКИЙ образец честности: файл доказывает, что наблюдаемое расщепление 2S/2P — артефакт снятия случайного вырождения диагональной сеткой, а НЕ физический сдвиг Лэмба (off_diagonal_is_zero, full_hamiltonian_needed). Отрицательный результат с явной формулировкой того, чего не хватает. _(honest, negative-result, lamb-shift, artifact)_
- **`phase3_open_questions`** - Явно перечисляет открытые вопросы фазы 3 рядом с verified-результатами — встроенная калибровка над-claim против реально доказанного. _(honest, open-questions)_

**Uniqueness - score 2 (methods).** Башня сдвига Лэмба над Q со СХОДЯЩИМСЯ расщеплением 2S/2P, но с явным доказательством, что оно — артефакт диагональной сетки, не физический сдвиг Лэмба (нужен вне-диагональный член).
> _Caveat:_ Сдвиг Лэмба — настоящий КЭД-эффект; здесь его НЕТ — ценность файла в честной фиксации артефакта и открытых вопросов, а не в воспроизведении физики.

---

## #146 - `src/experimental/TwoParticleLattice.v` - score 1 (exposition)

**Two-particle lattice over Q: tensor index, nuclear attraction, electron repulsion**

- **Topic.** A two-particle Coulomb lattice: the product dimension (quadratic in grid), an injective flatten index, nuclear potential at center, electron repulsion (same-site/adjacent), and per-particle kinetic energy.
- **Role.** Atomic-composition infrastructure (two-electron). Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, MonotoneConvergence and SeriesConvergence.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, PeanoNat; ToS: CauchyReal; ToS: SeriesConvergence; ToS: MonotoneConvergence
- **E/R/R.** _Elements:_ двухчастичное пространство (тензор); индекс flatten. _Roles:_ flatten = роль-кодирование пары в один индекс; потенциалы как роли. _Rules:_ two_particle_dim = K²; flatten_injective; nuclear/repulsion потенциалы. _P4:_ конечная двухчастичная сетка (Element); размерность растёт квадратично.
- **Classical counterpart.** Two-particle Hilbert space as a tensor product with nuclear attraction + electron repulsion is standard; here only a small Q-lattice with an explicit flatten index.
- **Tags.** two-particle, tensor, atomic, exposition

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `two_particle_dim/flatten/nat_dist/nuclear_potential/electron_repulsion/kinetic_per_particle/two_particle_diag` | Definition | размерность, индекс, потенциалы |
| `dim_K3/_K4/_K5/dim_quadratic` | Lemma | размерность = K² |
| `flatten_bound/_injective/_origin` | Lemma | ★ flatten инъективен |
| `nuclear_He_at_center/repulsion_same/_adjacent/_same_site/_symmetric/kinetic_at_K3/nat_dist_sym` | Lemma | потенциалы, симметрия |

**Key lemmas (deep):**

- **`flatten_injective`** - Инъективное кодирование пары частиц в один индекс (flatten) — корректная тензорная индексация над конечной сеткой. Инфраструктура для двухэлектронных оценок. _(tensor, flatten, injective)_

**Uniqueness - score 1 (exposition).** Двухчастичная Q-сетка: квадратичная размерность, инъективный flatten-индекс, ядерное притяжение и электронное отталкивание.
> _Caveat:_ Стандартная тензорная конструкция двухчастичного пространства; инфраструктура без нового результата.

---

## #148 - `src/experimental/ZetaNegative.v` - score 2 (methods)

**Negative-argument zeta over Q: zeta(-n) via Bernoulli, trivial zeros, finite vs divergent**

- **Topic.** zeta(-4..-8) via Bernoulli, the trivial zeros at -2,-4,-6,-8 (from odd Bernoulli vanishing), Faulhaber power sums, the contrast that naive natural/cube sums diverge while zeta(-1),zeta(-3) are finite, and that zeta(-1),zeta(-3) are nonzero.
- **Role.** Companion to BernoulliNumbers; the trivial-zeros file. Standard library: QArith. By the code on 2026-12-26: imports CauchyReal, MonotoneConvergence, SeriesConvergence, BernoulliNumbers and zeta.ZetaProcess; imported by AbelRegularization, CasimirProcess and VacuumEnergy. By the code on 2027-01-01: AbelRegularization.v, CasimirProcess.v, VacuumEnergy.v, named in this record, were removed from the repository on 2027-01-01 (the second step after the physics branch); no file imports this one now.
- **Counts.** Qed 32 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, PeanoNat; ToS: CauchyReal; ToS: SeriesConvergence; ToS: MonotoneConvergence; ToS: experimental.BernoulliNumbers; ToS: zeta.ZetaProcess
- **E/R/R.** _Elements:_ значения zeta(-n); числа Бернулли B_{n+1}. _Roles:_ тривиальный нуль = роль (zeta(-2k)=0 из B_odd=0); регуляризованное конечное значение. _Rules:_ zeta_neg n = −B_{n+1}/(n+1); trivial_zero_at_2/4/6/8; naive_sum_diverges vs zeta_neg_finite. _P4:_ наивные суммы — role-limit (расходятся); zeta(-n) — конечный Element через Бернулли; тривиальные нули — точные рациональные нули.
- **Classical counterpart.** zeta(-n) = -B_{n+1}/(n+1), the trivial zeros at negative even integers, and Faulhaber sums are classical; NEW only as exact rational Coq values plus the honest contrast that naive sums diverge while regularized zeta(-n) is finite.
- **Tags.** zeta-negative, bernoulli, trivial-zeros, methods

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `zeta_neg_4/_5/_6/_7/_8/B9_odd_zero` | Theorem/Lemma | значения zeta(-4..-8) |
| `trivial_zero_at_2/_4/_6/_8/_via_bernoulli_3/_5/_7` | Lemma | ★ тривиальные нули из B_odd=0 |
| `power_sum_2_example/faulhaber_2_at_3/3_at_2/3_square/3_square_5` | Lemma | суммы Фаульхабера |
| `harmonic_diverges/sum_of_naturals_diverges/sum_of_cubes_diverges/naive_sum_exceeds_100` | Theorem/Lemma | ★ наивные суммы расходятся |
| `zeta_neg_1_is_finite/_3_is_finite/zeta_2_converges/_3_converges/_neg_1_uses_B2/_neg_3_uses_B4/zeta_2_bounded` | Theorem/Lemma | ★ регуляризованные конечны |
| `zeta_neg_1_nonzero/_neg_3_nonzero/_neg_5_nonzero` | Lemma | zeta(-1),(-3),(-5) ≠ 0 |

**Key lemmas (deep):**

- **`trivial_zero_at_2`** - Тривиальный нуль zeta(-2)=0 выводится из зануления нечётных чисел Бернулли (B3=0) — точный рациональный нуль, а не приближение. Связывает арифметику Бернулли с нулями дзеты (ср. zeta/ кластер). _(trivial-zero, bernoulli, zeta)_
- **`sum_of_cubes_diverges`** - Наивная сумма кубов расходится (role-limit), тогда как zeta(-3) конечна через B4 — честный контраст «расходящееся правило vs регуляризованный Element». Питает Casimir/Vacuum. _(divergence, honest, regularization)_

**Uniqueness - score 2 (methods).** zeta(-n) над Q через Бернулли: тривиальные нули из B_odd=0, точные конечные значения против расходящихся наивных сумм.
> _Caveat:_ zeta(-n)=−B_{n+1}/(n+1) и тривиальные нули — классика; вклад — точные Q-значения + честный контраст конечного и расходящегося, не новый результат.

