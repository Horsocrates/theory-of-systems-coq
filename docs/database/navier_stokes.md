# Database - cluster `navier_stokes`

_Generated from `navier_stokes.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**36 files / 728 Qed.** Score distribution: s5=0 / s4=1 / s3=4 / s2=6 / s1=25 / s0=0

---

## #612 - `src/navier_stokes/AdvectionEnergyConservation.v` - score 1 (exposition)

**Advection conserves energy over Q (flux telescopes)**

- **Topic.** Energy flux for transport/Burgers, the flux telescoping (sums cancel), advection energy conservation derived.
- **Role.** NS (energy conservation of advection). By the code on 2026-12-26: imports analysis.FiniteDifference and analysis.GridFunction.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: analysis.FiniteDifference
- **E/R/R.** _Elements:_ поток энергии адвекции. _Roles:_ сохранение энергии адвекцией как роль. _Rules:_ transport/burgers_flux_telescopes; conserves_energy. _P4:_ телескоп потока даёт сохранение точно над Q (Element).
- **Classical counterpart.** That the advection (transport/Burgers) term conserves energy (the flux telescopes) is standard NS structure; NEW: nothing — exact Q telescoping energy conservation.
- **Tags.** navier-stokes, energy-conservation, advection, exposition

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `sum_ns_congr` | Lemma |  |
| `energy_flux_transport/burgers transport_flux_telescopes burgers_conserves_energy advection_energy_conservation_derived` | Definition/Lemma/Theorem | поток адвекции телескопирует ⟹ сохранение энергии |
| `burgers_flux_telescopes` | Lemma |  |
| `transport_conserves_energy` | Theorem |  |
| `transport_via_abel` | Lemma |  |

**Key lemmas (deep):**

- **`advection_energy_conservation_derived`** - Адвективный член сохраняет энергию (поток телескопирует, суммы сокращаются) над Q — структурное свойство NS, ВЫВЕДЕННОЕ, а не постулированное. Element-сторона (связь с антисимметрией B). _(advection, energy-conservation, telescope)_

**Uniqueness - score 1 (exposition).** Сохранение энергии адвекцией над Q (телескоп потока).
> _Caveat:_ Стандартная структура NS; ценность — Q-вывод.

---

## #613 - `src/navier_stokes/AttackSynthesis.v` - score 1 (exposition)

**NS attack synthesis over Q (three attacks, honest gap)**

- **Topic.** Three attacks (splitting, Ep interpolation, helicity/conditional), unconditional 2D/energy/Gronwall results, the millennium gap precise, the alpha gap.
- **Role.** NS (regularity attacks synthesis). By the code on 2026-12-26: imports 9 files, among them analysis.GridFunction, Depletion, EnergyConstraint, EnergyEstimate, EnstrophyProduction, FrequencySplit.
- **Counts.** Qed 24 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.Vorticity; ToS: navier_stokes.EnstrophyProduction; ToS: navier_stokes.GronwallAnalysis; ToS: navier_stokes.FrequencySplit; ToS: navier_stokes.EnergyConstraint; ToS: navier_stokes.Depletion
- **E/R/R.** _Elements:_ три атаки на регулярность; безусловные/условные результаты. _Roles:_ синтез атак как роль; честный gap. _Rules:_ unconditional_2d; millennium_gap_precise. _P4:_ безусловные результаты (2D, энергия) отделены от условного 3D — честный gap (Element).
- **Classical counterpart.** Multiple proof 'attacks' on NS regularity (splitting, interpolation, depletion) with unconditional 2D and conditional 3D results is the standard regularity toolbox; NEW: only the honest synthesis bundling them + the explicit alpha-gap.
- **Tags.** navier-stokes, attacks, honest, new-framing

**Lemmas (31):**

| name | kind | role |
|---|---|---|
| `attack_a_splitting` | Theorem |  |
| `attack_a_low_bounded` | Theorem |  |
| `attack_a_high_controlled` | Theorem |  |
| `attack_a_small_energy` | Theorem |  |
| `attack_b_ep_interpolation` | Theorem |  |
| `attack_b_norm_hierarchy` | Theorem |  |
| `attack_b_young_preserves` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `attack_c_conditional` | Theorem |  |
| `attack_c_2d_complete` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `attack_c_helicity` | Theorem |  |
| `attack_a/b/c three_attacks_summary unconditional_2d/gronwall millennium_gap_precise attack_synthesis_main` | Definition/Lemma | три атаки, безусловные результаты, точный gap |
| `unconditional_2d` | Theorem |  |
| `young_preserves_exponent` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `frequency_reduces_to_energy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `energy_threshold_comparison` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `depletion_still_bounded` | Theorem |  |
| `hierarchy_structure` | Theorem |  |
| `alpha_2_robust` | Theorem |  |
| `upper_bound_quadratic` | Theorem |  |
| `fixed_K_bounded` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `rate_grows` | Theorem |  |
| `blowup_sensitivity` | Theorem |  |
| `growth_ge_1` | Lemma |  |
| `blowup_positive` | Lemma |  |
| `unconditional_monotone` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `unconditional_2d_enstrophy` | Theorem |  |
| `unconditional_gronwall` | Theorem |  |
| `unconditional_helicity` | Theorem |  |
| `unconditional_alignment` | Theorem |  |
| `the_gap` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `unconditional_energy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`millennium_gap_precise`** - Три атаки на NS-регулярность дают безусловные 2D/энергия-результаты, но 3D остаётся УСЛОВНЫМ — gap назван точно (millennium_gap_precise). Честное разделение доказанного и стены. _(navier-stokes, attacks, honest-gap)_

**Uniqueness - score 1 (exposition).** Свод: повторы и конъюнкции утверждений пяти других файлов; для первой атаки — числовое условие на постоянные.
> _Caveat:_ Оценка снижена 25.12.2026 по чтению приёмки (ответ автора 656-А): своего результата сверх названного файл не несёт.

---

## #614 - `src/navier_stokes/BKMCriterion.v` - score 1 (exposition)

**BKM criterion over Q**

- **Topic.** Bounds of finite sums: vorticity_bounded_bkm, sublinear_implies_finite_bkm, galerkin_max_vort_bounded, galerkin_bkm_finite, bkm_process_finite, bkm_from_2d, bkm_integral_monotone. The Beale-Kato-Majda criterion itself is not proved here. Two statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (BKM criterion). By the code on 2026-12-26: imports analysis.FiniteDifference, analysis.GridFunction, EnergyEstimate, GalerkinSystem and Vorticity.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: analysis.FiniteDifference; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.Vorticity
- **E/R/R.** _Elements:_ BKM-интеграл; завихренность. _Roles:_ BKM как критерий регулярности. _Rules:_ galerkin_bkm_finite; bkm_process_finite. _P4:_ BKM-интеграл конечен ⟹ регулярность (Element); галёркинский BKM финитен.
- **Classical counterpart.** The Beale-Kato-Majda criterion (no blowup iff the vorticity time-integral is finite) is classical; NEW: nothing — exact Q BKM with a bootstrap and finite Galerkin BKM.
- **Tags.** navier-stokes, BKM, vorticity, exposition

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `blowup_at no_blowup bkm_integral vorticity_bounded_bkm galerkin_bkm_finite bkm_main` | Definition/Theorem/Lemma | BKM-критерий, bootstrap, финитность |
| `no_blowup_nonneg` | Lemma |  |
| `no_blowup_bound` | Lemma |  |
| `blowup_no_blowup_contra` | Theorem |  |
| `bkm_integral_nonneg` | Lemma |  |
| `bkm_integral_monotone` | Lemma |  |
| `vorticity_bounded` | Definition |  |
| `velocity_gradient_bound` | Definition |  |
| `velocity_gradient_nonneg` | Lemma |  |
| `bootstrap_bound` | Definition |  |
| `bootstrap_bound_at_zero` | Lemma |  |
| `bootstrap_bound_monotone` | Lemma |  |
| `min_blowup_rate` | Definition |  |
| `min_blowup_rate_positive` | Lemma |  |
| `sublinear_implies_finite_bkm` | Theorem |  |
| `galerkin_max_vort_bounded` | Theorem |  |
| `bkm_from_2d` | Theorem |  |
| `bkm_process_finite` | Theorem |  |
| `bkm_bounded_implies_regularity` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `bootstrap_regularity` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`galerkin_bkm_finite`** - Оценка конечной суммы: если энстрофия на каждом шаге не больше M, сумма по T шагам не больше T·K·2M (galerkin_bkm_finite, bkm_process_finite). Сам критерий Била — Като — Майды здесь не доказан (шапка файла говорит об этом). 24.12.2026: прежняя ключевая теорема bkm_bounded_implies_regularity повторяла посылку и снята (ответ автора 652-А). _(BKM, vorticity, regularity)_

**Uniqueness - score 1 (exposition).** Оценки конечных сумм завихренности для галёркинских состояний. Критерий Била — Като — Майды в файле не доказан.
> _Caveat:_ BKM классичен; ценность — Q-формализация.

---

## #616 - `src/navier_stokes/ConcentrationBound.v` - score 1 (exposition)

**Concentration bound over Q**

- **Topic.** Max amplitude squared, the split of the energy (energy_split), the product of two modes against the sum of their squares (amgm_mode_product), worst-pair forcing and the uniform forcing bound as defined numbers with their monotonicity (worst_pair_forcing_linear, uniform_forcing_linear). Whether concentration of energy can break the per-mode bound is not decided by the statements. Seven statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (concentration estimate). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, GalerkinSystem, PerModeBound and TriadicInteraction.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound
- **E/R/R.** _Elements:_ концентрация мод; форсинг. _Roles:_ оценка концентрации как роль. _Rules:_ energy_split; amgm_mode_product; uniform_forcing_linear. _P4:_ концентрация не помогает blowup'у (Element); равномерная оценка форсинга.
- **Classical counterpart.** Bounding concentrated forcing / worst-case mode amplitude (concentration doesn't help blowup) is a standard regularity estimate; NEW: nothing — exact Q concentration bounds.
- **Tags.** navier-stokes, concentration, regularity, exposition

**Lemmas (21):**

| name | kind | role |
|---|---|---|
| `max_amplitude_sq worst_pair_forcing uniform_forcing_bound conditional_regularity_theorem concentration_bound_main` | Definition/Theorem | оценка концентрации, равномерный форсинг |
| `max_amplitude_sq_nonneg` | Lemma |  |
| `energy_split` | Lemma |  |
| `active_modes_bound` | Definition |  |
| `active_modes_bound_nonneg` | Lemma |  |
| `threshold_sq_monotone` | Lemma |  |
| `worst_pair_forcing_nonneg` | Lemma |  |
| `worst_pair_forcing_linear` | Lemma |  |
| `concentrated_forcing_bounded` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `amgm_mode_product` | Lemma |  |
| `damping_forcing_ratio` | Definition |  |
| `damping_forcing_ratio_grows` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `uniform_forcing_nonneg` | Lemma |  |
| `uniform_forcing_linear` | Lemma |  |
| `uniform_per_mode_is_per_mode` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `uniform_per_mode_positive` | Lemma |  |
| `uniform_per_mode_decreasing` | Lemma |  |
| `enstrophy_at_k_bounded` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `iterated_uniform` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `single_mode_energy_bound` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `concentration_does_not_help` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`amgm_mode_product`** - Малые леммы о числах: произведение двух мод не больше суммы их квадратов (amgm_mode_product), разбиение энергии (energy_split), монотонность чисел вынуждения. Вопрос шапки — может ли сосредоточение энергии сломать оценку моды — формулировками не решается. 24.12.2026: прежняя ключевая теорема concentration_does_not_help утверждала знак чисел и снята вместе с шестью утверждениями того же рода (ответ автора 652-А). _(concentration, forcing, regularity)_

**Uniqueness - score 1 (exposition).** Малые леммы о числах: разбиение энергии, монотонности, неравенство о среднем для произведения мод. Вопрос о сосредоточении энергии формулировками не решается.
> _Caveat:_ Стандартная оценка; условная регулярность.

---

## #617 - `src/navier_stokes/Depletion.v` - score 1 (exposition)

**Depletion over Q**

- **Topic.** Alignment parameter, depletion factor, depleted stretching, conditional depletion regularity, modal helicity, full 2D depletion regularity.
- **Role.** NS (depletion). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, GalerkinSystem and Vorticity.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.Vorticity
- **E/R/R.** _Elements:_ выравнивание; фактор истощения. _Roles:_ истощение нелинейности как роль. _Rules:_ depleted_stretching; depletion_2d_regularity. _P4:_ истощение даёт 2D-регулярность над Q (Element).
- **Classical counterpart.** Nonlinearity depletion (alignment reducing stretching, conditional regularity) and 2D depletion are standard; NEW: nothing — exact Q depletion factor and 2D regularity.
- **Tags.** navier-stokes, depletion, regularity, exposition

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `alignment_param depletion_factor depleted_stretching conditional_depletion_regularity modal_helicity depletion_2d_regularity depletion_main` | Definition/Theorem | истощение, 2D-регулярность, спиральность |
| `alignment_param_nonneg` | Lemma |  |
| `alignment_param_le_1` | Lemma |  |
| `alignment_param_zero` | Lemma |  |
| `alignment_param_full` | Lemma |  |
| `depletion_nonneg` | Lemma |  |
| `depleted_le_full` | Lemma |  |
| `depletion_rate` | Definition |  |
| `critical_depletion` | Definition |  |
| `critical_depletion_positive` | Lemma |  |
| `depletion_below_critical` | Theorem |  |
| `modal_helicity_nonneg` | Lemma |  |
| `helicity_energy_bound` | Theorem |  |
| `depletion_factor_2d` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `depletion_2d_complete` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`depletion_2d_regularity`** - Истощение нелинейности (выравнивание уменьшает растяжение) даёт 2D NS-регулярность над Q; 3D условно. Element-сторона. _(depletion, 2D-regularity, helicity)_

**Uniqueness - score 1 (exposition).** Истощение нелинейности над Q (фактор истощения, 2D-регулярность, спиральность).
> _Caveat:_ Депление стандартно; 3D условно.

---

## #618 - `src/navier_stokes/EnergyConstraint.v` - score 1 (exposition)

**Energy constraint over Q: E-Omega-P triangle**

- **Topic.** Enstrophy/energy/palinstrophy as inner products, Ep interpolation, palinstrophy lower bound, optimal Young, the full norm hierarchy, time-integrated enstrophy bound.
- **Role.** NS (energy/enstrophy interpolation). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, EnstrophyProduction, GalerkinSystem and Vorticity.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.Vorticity; ToS: navier_stokes.EnstrophyProduction
- **E/R/R.** _Elements:_ энергия/энстрофия/палинстрофия. _Roles:_ E-Ω-P интерполяция как роль. _Rules:_ ep_interpolation; full_norm_hierarchy. _P4:_ интерполяционные оценки точны над Q (Element).
- **Classical counterpart.** The E-Omega-P interpolation triangle (Cauchy-Schwarz Omega^2<=EP, Young, the Sobolev hierarchy) is standard NS analysis; NEW: nothing — exact Q interpolation constraints.
- **Tags.** navier-stokes, interpolation, enstrophy, exposition

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `two_enstrophy_as_inner` | Lemma |  |
| `two_energy_as_norm` | Lemma |  |
| `two_palinstrophy_as_norm` | Lemma |  |
| `ep_interpolation palinstrophy_lower_bound full_norm_hierarchy time_integrated_enstrophy_bound energy_constraint_main` | Theorem/Definition | E-Ω-P интерполяция, иерархия норм |
| `ep_interpolation_with_bound` | Theorem |  |
| `refined_effective_constant` | Definition |  |
| `refined_constant_positive` | Lemma |  |
| `refined_constant_eq` | Lemma |  |
| `young_preserves_alpha2` | Theorem |  |
| `hyperpalinstrophy` | Definition |  |
| `hyperpalinstrophy_nonneg` | Lemma |  |
| `palinstrophy_le_hyper` | Theorem |  |
| `oh_interpolation` | Theorem |  |
| `hierarchy_repeats` | Theorem |  |
| `time_integrated_bound_nonneg` | Lemma |  |
| `time_integrated_bound_positive` | Lemma |  |
| `average_enstrophy_bound` | Definition |  |
| `average_bound_positive` | Lemma |  |
| `average_bound_decreasing` | Lemma |  |
| `optimal_young_parameter` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`ep_interpolation`** - Интерполяция Ω²≤E·P (Коши-Шварц) и иерархия норм над Q точно — ядро NS-оценок энстрофии. Element-сторона. _(interpolation, enstrophy, sobolev)_

**Uniqueness - score 1 (exposition).** E-Ω-P интерполяция над Q (Ω²≤EP, Young, иерархия норм).
> _Caveat:_ Интерполяция стандартна; ценность — Q-точность.

---

## #619 - `src/navier_stokes/EnergyEstimate.v` - score 1 (exposition)

**Energy estimate over Q: monotone decay**

- **Topic.** Time series energy (decreasing, bounded by initial, monotone), enstrophy, integrated enstrophy, 2D full regularity, dissipation rate, exponential decay.
- **Role.** NS (energy estimate). By the code on 2026-12-26: imports analysis.FiniteDifference, analysis.GridFunction and GalerkinSystem.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa, List; ToS: analysis.GridFunction; ToS: analysis.FiniteDifference; ToS: navier_stokes.GalerkinSystem
- **E/R/R.** _Elements:_ энергия во времени; диссипация. _Roles:_ энергетическая оценка как роль. _Rules:_ energy_decreasing; dissipation_rate; energy_exponential_decay. _P4:_ энергия убывает, ограничена начальной над Q (Element).
- **Classical counterpart.** The basic NS energy estimate (energy decreasing, bounded by initial, dissipation rate, exponential decay) is classical; NEW: nothing — exact Q energy/enstrophy estimates with telescoping.
- **Tags.** navier-stokes, energy-estimate, exposition

**Lemmas (32):**

| name | kind | role |
|---|---|---|
| `time_series` | Definition |  |
| `energy_at` | Definition |  |
| `energy_step` | Definition |  |
| `energy_decreasing energy_bounded_by_initial enstrophy_decreasing_2d full_regularity_2d dissipation_rate energy_exponential_decay_rate energy_estimate_main` | Definition/Lemma | убывание энергии, диссипация, 2D-регулярность |
| `energy_at_nonneg` | Lemma |  |
| `energy_step_nonpos_iff` | Lemma |  |
| `energy_decreasing_step` | Lemma |  |
| `energy_monotone` | Theorem |  |
| `energy_in_range` | Theorem |  |
| `enstrophy_at` | Definition |  |
| `enstrophy_at_nonneg` | Lemma |  |
| `enstrophy_ge_energy_at` | Lemma |  |
| `integrated_enstrophy` | Definition |  |
| `integrated_enstrophy_nonneg` | Lemma |  |
| `energy_telescope` | Lemma |  |
| `sum_nonpos_steps` | Lemma |  |
| `enstrophy_decreasing` | Definition |  |
| `enstrophy_bounded_2d` | Theorem |  |
| `enstrophy_monotone_2d` | Theorem |  |
| `vortex_stretching_bound` | Definition |  |
| `enstrophy_rate_3d` | Definition |  |
| `enstrophy_rate_subcritical` | Lemma |  |
| `conditionally_regular` | Definition |  |
| `regularity_3d_small_data` | Theorem |  |
| `galerkin_energy` | Definition |  |
| `galerkin_energy_nonneg` | Lemma |  |
| `galerkin_energy_zero` | Lemma |  |
| `galerkin_enstrophy_bounds_energy` | Lemma |  |
| `uniform_energy_structure` | Theorem |  |
| `dissipation_rate_nonneg` | Lemma |  |
| `energy_rate_is_neg_dissipation` | Lemma |  |
| `dissipation_lower_bound` | Lemma |  |

**Key lemmas (deep):**

- **`energy_bounded_by_initial`** - Энергия NS убывает и ограничена начальной (телескоп диссипации) над Q; 2D полностью регулярна. Element-сторона базовой оценки энергии. _(energy-estimate, dissipation, 2D)_

**Uniqueness - score 1 (exposition).** Энергетическая оценка над Q (энергия убывает/ограничена начальной, диссипация, 2D-регулярность).
> _Caveat:_ Базовая оценка энергии классична; ценность — Q-точность.

---

## #620 - `src/navier_stokes/EnstrophyConvergence.v` - score 1 (exposition)

**Enstrophy convergence over Q**

- **Topic.** Enstrophy tail bound, partial enstrophy (monotone), bootstrap improving decay, thermalization time, self-consistent bound, convergence.
- **Role.** NS (enstrophy convergence). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, GalerkinSystem, PerModeBound and TriadicInteraction.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound
- **E/R/R.** _Elements:_ энстрофия; хвостовые оценки. _Roles:_ сходимость энстрофии как роль. _Rules:_ enstrophy_tail_bound; bootstrap_improves_decay. _P4:_ энстрофия сходится как процесс над Q (Element).
- **Classical counterpart.** Enstrophy tail bounds, Cauchy diagnostics, thermalization-time and bootstrap decay are standard NS estimates; NEW: nothing — exact Q enstrophy convergence.
- **Tags.** navier-stokes, enstrophy, convergence, exposition

**Lemmas (31):**

| name | kind | role |
|---|---|---|
| `enstrophy_tail_bound partial_enstrophy_monotone bootstrap_improves_decay thermalization_time` | Definition/Lemma/Theorem | хвост энстрофии, bootstrap, сходимость |
| `tail_bound_nonneg` | Lemma |  |
| `tail_bound_monotone_C` | Lemma |  |
| `tail_numer_grows_slowly` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `inject_Z_pos` | Lemma |  |
| `inject_Z_nonneg` | Lemma |  |
| `inv_sq_sum` | Definition |  |
| `inv_sq_sum_nonneg` | Lemma |  |
| `enstrophy_term_nonneg` | Lemma |  |
| `partial_enstrophy` | Definition |  |
| `partial_enstrophy_nonneg` | Lemma |  |
| `enstrophy_increment` | Definition |  |
| `enstrophy_increment_nonneg` | Lemma |  |
| `enstrophy_diff_bounded` | Theorem |  |
| `tail_bounded_for_all_M` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `cauchy_diagnostic` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `sobolev_contribution` | Definition |  |
| `sobolev_contribution_nonneg` | Lemma |  |
| `sobolev_s1_is_enstrophy` | Lemma |  |
| `nth_iteration_amplitude` | Definition |  |
| `nth_iteration_nonneg` | Lemma |  |
| `thermalization_time_pos` | Lemma |  |
| `mode_therm_time` | Definition |  |
| `mode_therm_time_pos` | Lemma |  |
| `mode_denom_monotone` | Lemma |  |
| `mode_therm_decreasing` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `denom_grows` | Lemma |  |
| `post_thermalization_bound` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `enstrophy_convergence_summary` | Theorem |  |
| `self_consistent_bound` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `enstrophy_convergence_main` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`bootstrap_improves_decay`** - Bootstrap улучшает затухание энстрофии (хвостовая оценка убывает) над Q; термализация конечна. Element-сторона сходимости энстрофии NS. _(enstrophy, bootstrap, convergence)_

**Uniqueness - score 1 (exposition).** Сходимость энстрофии над Q (хвостовые оценки, bootstrap-затухание, термализация).
> _Caveat:_ Стандартные оценки; ценность — Q-точность.

---

## #621 - `src/navier_stokes/EnstrophyProduction.v` - score 1 (exposition)

**Enstrophy production over Q: the quadratic wall**

- **Topic.** Defined numbers: the right-hand side C*Omega^2, the time 1/(C*Omega0), the energy threshold; their monotonicity (enstrophy_ode_rhs_monotone, linear_rate_grows_with_K); below the energy threshold the coefficient is negative (small_energy_negative_rate). The stretching bound is assumed, not proved. Three statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (enstrophy production). By the code on 2026-12-26: imports analysis.FiniteDifference, analysis.GridFunction, EnergyEstimate, GalerkinSystem and Vorticity.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: analysis.FiniteDifference; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.Vorticity
- **E/R/R.** _Elements:_ производство энстрофии; квадратичная стена. _Roles:_ ODE энстрофии как роль. _Rules:_ small_energy_negative_rate; enstrophy_ode_rhs_monotone. _P4:_ ODE энстрофии точна над Q; квадратичная стена (Element).
- **Classical counterpart.** The enstrophy ODE (stretching interpolation, the quadratic wall, blowup time, small-energy regularity) is standard NS; NEW: nothing — exact Q enstrophy production ODE.
- **Tags.** navier-stokes, enstrophy, quadratic-wall, new-framing

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `stretching_interpolation effective_quadratic_constant enstrophy_ode_rhs ode_blowup_time enstrophy_production_main` | Definition/Theorem | растяжение, квадратичная стена, малая энергия |
| `stretching_interpolation_nonneg` | Lemma |  |
| `stretching_interpolation_zero_omega` | Lemma |  |
| `stretching_interpolation_zero_P` | Lemma |  |
| `effective_constant_positive` | Lemma |  |
| `effective_constant_nonneg` | Lemma |  |
| `enstrophy_ode_rhs_nonneg` | Lemma |  |
| `enstrophy_ode_rhs_zero` | Lemma |  |
| `enstrophy_ode_rhs_monotone` | Lemma |  |
| `ode_blowup_time_positive` | Lemma |  |
| `critical_energy_cs` | Definition |  |
| `critical_energy_positive` | Lemma |  |
| `enstrophy_rate_coefficient` | Definition |  |
| `small_energy_negative_rate` | Lemma |  |
| `linear_rate_constant` | Definition |  |
| `linear_rate_constant_nonneg` | Lemma |  |
| `linear_rate_grows_with_K` | Lemma |  |
| `enstrophy_at_fixed_K` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `the_quadratic_wall` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `small_energy_regularity` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`small_energy_negative_rate`** - Ниже порога энергии коэффициент в принятой оценке скорости энстрофии отрицателен. Оценка вытяжения C·Ω² принята, не доказана (шапка файла говорит об этом). 24.12.2026: прежняя ключевая теорема the_quadratic_wall утверждала положительность числа и снята вместе с двумя утверждениями (ответ автора 652-А). _(enstrophy, quadratic-wall, ODE)_

**Uniqueness - score 1 (exposition).** Определения чисел (правая часть C·Ω², порог энергии), их знак и монотонность; ниже порога энергии коэффициент отрицателен. Оценка вытяжения принята, не доказана.
> _Caveat:_ Оценка снижена 25.12.2026 по чтению приёмки (ответ автора 656-А): своего результата сверх названного файл не несёт.

---

## #622 - `src/navier_stokes/FatouRegularity.v` - score 1 (exposition)

**Fatou regularity over Q: a.e. regular (blowup measure zero)**

- **Topic.** Integrated enstrophy bound (uniform, all time), time-average enstrophy bounded, Markov fraction vanishing, blowup measure zero, a.e. regularity, stronger than Leray.
- **Role.** NS (a.e./partial regularity). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, GalerkinSystem and TriadicInteraction.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction
- **E/R/R.** _Elements:_ интегрированная энстрофия; мера blowup. _Roles:_ п.в.-регулярность как роль (мера 0). _Rules:_ blowup_measure_zero; ae_regularity. _P4:_ blowup имеет меру 0 (Element); регулярность почти всюду.
- **Classical counterpart.** Almost-everywhere (Fatou/Markov) partial regularity — blowup set of measure zero — is classical (Caffarelli-Kohn-Nirenberg flavour); NEW: nothing — exact Q a.e.-regularity via Markov.
- **Tags.** navier-stokes, fatou, ae-regularity, methods

**Lemmas (28):**

| name | kind | role |
|---|---|---|
| `Qdiv_pos` | Lemma |  |
| `Qdiv_le_compat_pos` | Lemma |  |
| `Qmult_lt_compat_l_local` | Lemma |  |
| `Qdiv_lt_compat_pos` | Lemma |  |
| `integrated_enstrophy_bound time_average_enstrophy fraction_vanishes blowup_measure_zero ae_regularity fatou_regularity_main` | Definition/Theorem | п.в.-регулярность, мера blowup 0 |
| `integrated_bound_positive` | Theorem |  |
| `integrated_bound_uniform` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `integrated_bound_all_time` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `energy_dissipation` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `time_avg_bounded` | Theorem |  |
| `large_count_bound` | Definition |  |
| `large_count_positive` | Theorem |  |
| `count_large` | Fixpoint |  |
| `count_large_S` | Lemma |  |
| `count_large_le_N` | Lemma |  |
| `inject_Z_nat_succ` | Lemma |  |
| `markov_count_bound` | Lemma |  |
| `markov_large_set_bounded` | Lemma |  |
| `partial_regularity` | Theorem |  |
| `regularity_most_times` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `large_enstrophy_fraction` | Definition |  |
| `large_fraction_positive` | Theorem |  |
| `fraction_example` | Theorem |  |
| `fraction_decreases` | Theorem |  |
| `enstrophy_rarely_large` | Theorem |  |
| `time_avg_finite` | Theorem |  |
| `markov_fraction` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `stronger_than_leray` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`blowup_measure_zero`** - Множество blowup имеет меру 0 (через Марков + ограниченную интегрированную энстрофию) над Q ⟹ регулярность почти всюду, сильнее Лере. Element-сторона частичной регулярности (CKN-аромат). _(fatou, ae-regularity, measure-zero)_

**Uniqueness - score 1 (exposition).** Дискретное неравенство Маркова для конечной последовательности отсчётов: число отсчётов с большой энстрофией ограничено. Леммы Фату, меры и предела по числу мод в файле нет.
> _Caveat:_ Оценка снижена 25.12.2026 по чтению приёмки (ответ автора 656-А): своего результата сверх названного файл не несёт.

---

## #624 - `src/navier_stokes/FrequencySplit.v` - score 1 (exposition)

**Frequency split over Q: low/high enstrophy**

- **Topic.** Low/high enstrophy split, low-mode energy uniform/finite, high-mode viscous rate, critical frequency, high modes controlled, small-energy condition.
- **Role.** NS (frequency split). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, EnstrophyProduction and GalerkinSystem.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.EnstrophyProduction
- **E/R/R.** _Elements:_ низкие/высокие моды энстрофии. _Roles:_ частотное разбиение как роль. _Rules:_ low_mode_uniform; high_modes_controlled. _P4:_ частотное разбиение точно над Q (Element).
- **Classical counterpart.** Splitting enstrophy into low/high modes (low uniform, high viscously controlled) is standard NS analysis; NEW: nothing — exact Q frequency split.
- **Tags.** navier-stokes, frequency-split, exposition

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `enstrophy_low/high enstrophy_split low_mode_uniform high_mode_rate_viscosity critical_frequency high_modes_controlled frequency_split_main` | Definition/Theorem/Lemma | низкие/высокие моды, вязкий контроль |
| `enstrophy_low_nonneg` | Lemma |  |
| `enstrophy_high_nonneg` | Lemma |  |
| `enstrophy_low_le` | Lemma |  |
| `enstrophy_high_le` | Lemma |  |
| `enstrophy_low_zero_cutoff` | Lemma |  |
| `enstrophy_high_full_cutoff` | Lemma |  |
| `low_mode_energy_bound` | Theorem |  |
| `low_mode_finite` | Lemma |  |
| `high_mode_rate` | Definition |  |
| `high_mode_rate_at_zero` | Lemma |  |
| `critical_frequency_nonneg` | Lemma |  |
| `high_mode_rate_cutoff` | Lemma |  |
| `freq_split_threshold` | Definition |  |
| `freq_split_threshold_positive` | Lemma |  |
| `freq_split_energy_condition` | Definition |  |
| `freq_split_small_energy` | Theorem |  |
| `freq_split_vs_phase2` | Theorem |  |
| `phase2_stronger_for_large_C` | Theorem |  |

**Key lemmas (deep):**

- **`high_modes_controlled`** - Высокие моды вязко контролируются, низкие равномерно ограничены над Q (частотное разбиение энстрофии). Element-сторона условной регулярности. _(frequency-split, viscous, modes)_

**Uniqueness - score 1 (exposition).** Частотное разбиение энстрофии над Q (низкие равномерны, высокие вязко контролируются).
> _Caveat:_ Стандартный приём; ценность — Q-точность.

---

## #625 - `src/navier_stokes/FullRegularity.v` - score 1 (exposition)

**Full NS regularity over Q (per-mode, CONDITIONAL)**

- **Topic.** navier_stokes_regularity, regularity_per_mode, regularity_boundary_controlled: initial data with decay C0/k, C0 <= nu/C_B, lie in the region, and at its boundary the forcing bound is at most the damping; the millennium regularity chain collects these facts. No statement is about a trajectory in time. Thirteen statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (full regularity, conditional). Rests on TriadicInteraction's coupling bound. By the code on 2026-12-26: imports 10 files, among them analysis.GridFunction, EnergyEstimate, EnstrophyConvergence, GalerkinSystem, InvariantRegion, PerModeBound.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound; ToS: navier_stokes.EnstrophyConvergence; ToS: navier_stokes.InvariantRegion; ToS: navier_stokes.SmoothInitialData; ToS: navier_stokes.TransientClosure; ToS: navier_stokes.ProcessNS
- **E/R/R.** _Elements:_ per-mode оценки; цепь регулярности. _Roles:_ полная регулярность как роль (УСЛОВНАЯ). _Rules:_ navier_stokes_regularity; millennium_regularity_chain. _P4:_ полная регулярность собрана как per-mode процесс над Q — но УСЛОВНА (опирается на B_coeff_bounded).
- **Classical counterpart.** The full (conditional) NS regularity chain (per-mode bound, self-consistency, the millennium statement) is the target theorem; NEW: only the per-mode/process framing — but the result is CONDITIONAL (rests on the coupling bound).
- **Tags.** navier-stokes, full-regularity, conditional, methods
- **Notes.** Conditional on TriadicInteraction's load-bearing axiom B_coeff_bounded; NOT an unconditional Millennium solution. Imports note (hand-written, moved from the imports field 2026-12-23): TriadicInteraction (coupling bound).

**Lemmas (23):**

| name | kind | role |
|---|---|---|
| `navier_stokes_regularity millennium_regularity_chain millennium_statement full_regularity_main` | Theorem | per-mode регулярность, millennium-цепь |
| `regularity_implies_energy_bound` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `regularity_enstrophy_bound` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `regularity_per_mode` | Theorem |  |
| `regularity_boundary_controlled` | Theorem |  |
| `energy_can_be_large` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `our_approach_avoids_wall` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `self_consistency_well_defined` | Theorem |  |
| `low_mode_count` | Definition |  |
| `low_mode_count_positive` | Lemma |  |
| `high_modes_in_region` | Theorem |  |
| `low_modes_finite` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `low_modes_energy_bounded` | Theorem |  |
| `smooth_always_finite_energy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `general_smooth_regularity` | Theorem |  |
| `rescaled_always_in_R` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `millennium_enstrophy_bounded` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `millennium_partial_enstrophy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `regularity_process_view` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `uniform_in_K` | Theorem |  |
| `per_mode_is_stronger` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `key_inequality_drives_regularity` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `argument_is_elementary` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`millennium_regularity_chain`** - Полная NS-регулярность собрана как per-mode цепь над Q (key inequality ведёт регулярность). КРИТИЧНО: результат УСЛОВНЫЙ — опирается на B_coeff_bounded (TriadicInteraction, load-bearing axiom). НЕ безусловное решение Millennium. _(full-regularity, per-mode, conditional)_

**Uniqueness - score 1 (exposition).** Свод: начальные данные с убыванием C₀/k при C₀ ≤ ν/C_B лежат в области, на её границе вынуждение не больше затухания. О траектории во времени утверждений нет.
> _Caveat:_ Оценка снижена 25.12.2026 по чтению приёмки (ответ автора 656-А): своего результата сверх названного файл не несёт.

---

## #627 - `src/navier_stokes/GalerkinSystem.v` - score 2 (methods)

**Galerkin system over Q: modal ODE (1 Parameter; B_antisym axiom eliminated 06.2026)**

- **Topic.** Modal state/coefficient, modal energy/enstrophy, viscous decay, the nonlinear energy rate zero (via antisymmetry), energy rate = dissipation, Galerkin smooth/global — with B_antisym a Lemma (antisymmetrization, June 2026) and B_raw a parameter.
- **Role.** NS (Galerkin ODE system). 0 axioms + 1 Parameter (B_raw) since June 2026: B_coeff := antisymmetrization of B_raw, B_antisym is a Lemma (ring). By the code on 2026-12-26: imports analysis.FiniteDifference and analysis.GridFunction.
- **Counts.** Qed 27 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa, List; ToS: analysis.GridFunction; ToS: analysis.FiniteDifference
- **E/R/R.** _Elements:_ модальное состояние; коэффициент mode. _Roles:_ галёркинская ODE как роль; антисимметрия B. _Rules:_ nonlinear_energy_zero (через B_antisym); energy_rate_equals_dissipation. _P4:_ ★ нелинейный член сохраняет энергию через антисимметрию ПО ПОСТРОЕНИЮ (June 2026: B_coeff = антисимметризация Parameter B_raw, B_antisym = Lemma); 1 допущение (Parameter B_raw).
- **Classical counterpart.** The Galerkin ODE system for the modal coefficients (energy rate = dissipation, the advection antisymmetry conserving energy) is standard NS; the antisymmetry B(k,l,m)=-B(k,m,l) WAS an axiom until June 2026; now B_coeff := B_raw k l m - B_raw k m l (antisymmetrization of an abstract raw Parameter), so antisymmetry is a Lemma by ring — the file carries 1 assumption (Parameter B_raw).
- **Tags.** navier-stokes, galerkin, axiom, methods
- **Notes.** June 2026: axiom B_antisym ELIMINATED — B_coeff is now the antisymmetrization of Parameter B_raw, antisymmetry a Lemma (ring). Print Assumptions of NS millennium capstones: C_B_positive + Parameter C_B only. Remaining assumption here: Parameter B_raw. axioms=1.

**Lemmas (39):**

| name | kind | role |
|---|---|---|
| `modal_state mode_coeff modal_energy/enstrophy viscous_energy_decay nonlinear_energy_zero energy_rate_equals_dissipation critical_enstrophy galerkin_main` | Definition/Theorem | галёркинская ODE, антисимметрия, диссипация |
| `ms_zero` | Definition |  |
| `ms_scale` | Definition |  |
| `ms_add` | Definition |  |
| `ms_zero_coeff` | Lemma |  |
| `ms_scale_coeff` | Lemma |  |
| `ms_add_coeff` | Lemma |  |
| `modal_energy_nonneg` | Lemma |  |
| `modal_energy_zero` | Lemma |  |
| `modal_energy_scale` | Lemma |  |
| `modal_enstrophy_nonneg` | Lemma |  |
| `modal_enstrophy_zero` | Lemma |  |
| `enstrophy_ge_energy` | Theorem |  |
| `viscous_energy_rate` | Definition |  |
| `viscous_dissipation` | Theorem |  |
| `NSCoupling` | Class |  |
| `NSCoupling_inhabited` | Lemma |  |
| `B_coeff` | Definition |  |
| `B_antisym` | Lemma |  |
| `sum_ns_swap` | Lemma |  |
| `triple_sum` | Definition |  |
| `inner_double_sum` | Definition |  |
| `inner_term_neg` | Lemma |  |
| `inner_double_sum_self_neg` | Lemma |  |
| `nonlinear_energy_rate` | Definition |  |
| `nonlinear_rate_zero` | Theorem |  |
| `total_energy_rate` | Definition |  |
| `energy_rate_nonpositive` | Theorem |  |
| `energy_rate_decay` | Theorem |  |
| `energy_rate_formula` | Theorem |  |
| `energy_rate_at_zero` | Lemma |  |
| `energy_rate_scale` | Lemma |  |
| `enstrophy_energy_tradeoff` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `enstrophy_nonlinear_2d` | Definition |  |
| `enstrophy_nonlinear_2d_zero` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `critical_enstrophy_positive` | Lemma |  |
| `critical_enstrophy_increases_with_nu` | Lemma |  |
| `galerkin_smooth` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `galerkin_global` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`energy_rate_equals_dissipation`** - Галёркинская энергия убывает со скоростью диссипации: нелинейный член НЕ производит энергию (nonlinear_energy_zero через антисимметрию B). June 2026: антисимметрия более НЕ постулат — B_coeff определён как антисимметризация Parameter B_raw, B_antisym = Lemma (ring); грид-спуск содержания: AdvectionEnergyConservation. _(galerkin, energy-conservation, antisymmetry, axiom)_

**Uniqueness - score 2 (methods).** Галёркинская система над Q: состояния мод, энергия и энстрофия, запись посылок NSCoupling, тождество скорости энергии. При антисимметрии связи по двум последним местам нелинейный член каждой моды равен нулю.
> _Caveat:_ Сырое сопряжение и его граница — поля записи посылок, не аксиомы.

---

## #629 - `src/navier_stokes/GronwallAnalysis.v` - score 1 (exposition)

**Gronwall analysis over Q**

- **Topic.** Growth factor, iterated growth (monotone), linear Gronwall bound, discrete Gronwall, blowup step, the exponent gap, log correction, corrected rate strictly better.
- **Role.** NS (discrete Gronwall). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, EnstrophyProduction, GalerkinSystem, Vorticity and process.ProcessGrowthExponentGap.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.Vorticity; ToS: navier_stokes.EnstrophyProduction; ToS: process.ProcessGrowthExponentGap
- **E/R/R.** _Elements:_ факторы роста; Гронуолл. _Roles:_ дискретный Гронуолл как роль. _Rules:_ discrete_gronwall; log_correction; the_exponent_gap. _P4:_ дискретный Гронуолл точен над Q (Element).
- **Classical counterpart.** Discrete Gronwall (growth factors, iterated growth, blowup step, log-correction) is standard; NEW: nothing — exact Q discrete Gronwall with a log-corrected rate.
- **Tags.** navier-stokes, gronwall, exposition
- **Notes.** 24.12.2026 (ответ автора на вопрос 597-А): добавлена связка `k_dependent_rate_unbounded` (константа линейной оценки не ограничена по K) — следствие числовой теоремы `k_rate_unbounded` из `src/process/ProcessGrowthExponentGap.v`; доказательств 21.

**Lemmas (21):**

| name | kind | role |
|---|---|---|
| `growth_factor iterated_growth linear_gronwall_bound discrete_gronwall blowup_step the_exponent_gap log_correction corrected_strictly_better gronwall_main` | Definition/Fixpoint/Theorem | Гронуолл, log-коррекция, exponent gap |
| `k_dependent_rate_unbounded` | Theorem |  |
| `growth_factor_pos` | Lemma |  |
| `growth_factor_ge_1` | Lemma |  |
| `iterated_growth_0` | Lemma |  |
| `iterated_growth_S` | Lemma |  |
| `iterated_growth_pos` | Lemma |  |
| `iterated_growth_monotone` | Lemma |  |
| `iterated_growth_step_monotone` | Lemma |  |
| `linear_gronwall_pos` | Lemma |  |
| `linear_gronwall_monotone` | Lemma |  |
| `blowup_step_positive` | Lemma |  |
| `blowup_step_small_data` | Lemma |  |
| `blowup_step_more_viscosity` | Lemma |  |
| `k_dependent_rate` | Definition |  |
| `fixed_K_no_blowup` | Theorem |  |
| `rate_grows_with_K` | Theorem |  |
| `log_correction_at_initial` | Lemma |  |
| `log_correction_nonneg` | Lemma |  |
| `corrected_rate` | Definition |  |
| `k_dependent_rate_unbounded` | Theorem | связка с process/ProcessGrowthExponentGap.v: константа линейной оценки k_dependent_rate не ограничена по числу мод K (следствие числовой теоремы k_rate_unbounded) |

**Key lemmas (deep):**

- **`the_exponent_gap`** - Дискретный Гронуолл с log-коррекцией над Q; назван the_exponent_gap (структурное препятствие). Element-сторона NS-оценок роста. _(gronwall, exponent-gap, log-correction)_

**Uniqueness - score 1 (exposition).** Дискретный Гронуолл над Q (log-коррекция, exponent gap).
> _Caveat:_ Гронуолл классичен; ценность — Q-точность + honest gap.

---

## #630 - `src/navier_stokes/HonestAssessment.v` - score 1 (exposition)

**Honest assessment over Q: the NS wall is structural (the alpha gap)**

- **Topic.** Inequalities of the wall: the per-mode threshold (wall_face_2_permode: for A > nu/C_B the forcing C_B*A^2 exceeds the damping nu*A; at_threshold), the shifted amplitude (wall_face_3_rdt, rdt_excess_grows), their conjunction (wall_is_structural, honest_assessment_main). Equivalence of the formulations is not proved. Twenty statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (honest meta-assessment). By the code on 2026-12-26: imports 9 files, among them analysis.GridFunction, EnergyEstimate, EnstrophyProduction, GalerkinSystem, GronwallAnalysis, InvariantRegion.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound; ToS: navier_stokes.EnstrophyProduction; ToS: navier_stokes.GronwallAnalysis; ToS: navier_stokes.InvariantRegion; ToS: navier_stokes.TransientClosure
- **E/R/R.** _Elements:_ три грани стены; alpha-gap. _Roles:_ оценка как честная роль (стена структурна). _Rules:_ wall_face_2_permode; wall_face_3_rdt; wall_is_structural. _P4:_ ★ NS-стена СТРУКТУРНА (the_alpha_gap, alpha=2 sharp); честно: что решено (2D/условно) vs не решено (3D безусловно).
- **Classical counterpart.** An honest assessment of the NS regularity 'wall' (the alpha-gap, three faces, what is/isn't solved) is meta-commentary; NEW is only the explicit honest ledger: the wall is STRUCTURAL, alpha=2 sharp, the alpha gap named, conditional vs unconditional.
- **Tags.** navier-stokes, wall, alpha-gap, honest, synthesis

**Lemmas (25):**

| name | kind | role |
|---|---|---|
| `wall_is_structural honest_assessment_main` | Theorem | ★ три грани стены, alpha-gap, структурность |
| `wall_face_2_permode` | Theorem |  |
| `threshold_exact` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `at_threshold` | Theorem |  |
| `wall_face_3_rdt` | Theorem |  |
| `rdt_failure_quantitative` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `rdt_excess_grows` | Theorem |  |
| `three_faces_one_wall` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `young_preserves_degree` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `cauchy_schwarz_preserves` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `interpolation_preserves` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `gronwall_alpha_2` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `gronwall_alpha_1` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `need_cancellation` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `condition_type` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `vs_small_energy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `vs_prodi_serrin` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `conditional_result_gives` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `wall_face_1_alpha` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `alpha_two_sharp` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `the_alpha_gap` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `condition_is_sharp` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `solved_results` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `not_solved` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `p4_contribution` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`wall_is_structural`** - Конъюнкция двух неравенств: при A > ν/C_B вынуждение C_B·A² больше затухания ν·A; (C₀ + ν/C_B)² > (ν/C_B)² при C₀ > 0. Равносильность трёх формулировок «стены» в файле не доказана. 24.12.2026: двадцать утверждений о знаке чисел и развёртки определений (the_alpha_gap, condition_is_sharp, alpha_two_sharp и другие) сняты (ответ автора 652-А). _(navier-stokes, wall, alpha-gap, honest)_

**Uniqueness - score 1 (exposition).** Два алгебраических неравенства: выше порога ν/C_B квадратичное вынуждение больше линейного затухания; то же для сдвинутой амплитуды. Равносильность трёх формулировок стены не доказана.
> _Caveat:_ Оценка снижена 25.12.2026 по чтению приёмки (ответ автора 656-А): своего результата сверх названного файл не несёт.

---

## #631 - `src/navier_stokes/InvariantRegion.v` - score 1 (exposition)

**Invariant region over Q**

- **Topic.** The amplitude A_inv, the region (convex, scales, contains zero), the boundary estimate: at the boundary of the region the forcing bound is at most the damping (boundary_flow_all_modes, boundary_flow_nonpositive, via harmonic_linear_bound), the region implies per-mode and square bounds, euler_damps. No trajectory enters the statements. Three statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (invariant region). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, GalerkinSystem, PerModeBound and TriadicInteraction.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound
- **E/R/R.** _Elements:_ инвариантная область; граничный поток. _Roles:_ инвариантная область как роль (условная регулярность). _Rules:_ boundary_flow_nonpositive; boundary_flow_all_modes. _P4:_ область инвариантна под Эйлер-шагом над Q (Element).
- **Classical counterpart.** Constructing an invariant region (boundary flow nonpositive, region invariant under the Euler step) for conditional regularity is standard dynamical-systems analysis; NEW: nothing — exact Q invariant region.
- **Tags.** navier-stokes, invariant-region, regularity, exposition

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `A_inv in_region region_convex boundary_flow_nonpositive euler_step region_implies_energy_bound invariant_region_main` | Definition/Lemma | инвариантная область, граничный поток, индукция |
| `A_inv_positive` | Lemma |  |
| `A_inv_nonneg` | Lemma |  |
| `A_inv_scale` | Lemma |  |
| `region_scale` | Lemma |  |
| `region_contains_zero` | Theorem |  |
| `in_region_mode_bound` | Lemma |  |
| `forcing_in_region` | Definition |  |
| `forcing_in_region_nonneg` | Lemma |  |
| `A_inv_sq_simplify` | Lemma |  |
| `boundary_damping` | Definition |  |
| `boundary_velocity` | Definition |  |
| `boundary_damping_positive` | Lemma |  |
| `harmonic_vs_linear_2` | Lemma |  |
| `harmonic_vs_linear_3` | Lemma |  |
| `harmonic_vs_linear_4` | Lemma |  |
| `two_div_Sn_le_1` | Lemma |  |
| `harmonic_linear_bound` | Theorem |  |
| `harmonic_bound_for_boundary` | Theorem |  |
| `boundary_flow_mode_1` | Theorem |  |
| `boundary_flow_all_modes` | Theorem |  |
| `euler_damps` | Lemma |  |
| `discrete_invariance_step` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `region_implies_per_mode` | Theorem |  |
| `region_implies_sq_bound` | Theorem |  |
| `sum_sq_nonneg` | Lemma |  |
| `region_energy_bound` | Theorem |  |
| `region_invariant` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `invariance_by_induction` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`boundary_flow_all_modes`** - На границе области вынуждение не больше затухания для каждой моды (через 2·H_{k−1} ≤ k). Траектории в формулировках нет; инвариантность вдоль траектории при посылке — в GalerkinEnstrophyRegion.v (region_invariant_iter). 24.12.2026: прежняя ключевая теорема region_invariant повторяла эту оценку с лишними посылками и снята вместе с двумя утверждениями (ответ автора 652-А). _(invariant-region, boundary-flow, regularity)_

**Uniqueness - score 1 (exposition).** На границе области оценка вынуждения моды не больше её затухания. Траектории в утверждениях нет; инвариантность вдоль траектории — в GalerkinEnstrophyRegion.v.
> _Caveat:_ Инвариантные области стандартны; условная регулярность.

---

## #632 - `src/navier_stokes/LowModeControl.v` - score 1 (exposition)

**Low mode control over Q**

- **Topic.** The energy ball: inside it the square of every mode is at most 2*E0 (energy_ball_bounded), sums over the ball (sum_Q_ns_term_le, energy_ball_sum_bound), scaling of the ball (energy_ball_scale); definitions of numbers used by other files (rhs_bound, low_mode_bound, total_enstrophy_bound). Solutions of the ODE do not enter the statements. Seventeen statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (low-mode control). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, GalerkinSystem, InvariantRegion, TransientClosure and TriadicInteraction.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.InvariantRegion; ToS: navier_stokes.TransientClosure
- **E/R/R.** _Elements:_ энергетический шар; низкие моды. _Roles:_ контроль низких мод как роль. _Rules:_ energy_ball_bounded; energy_ball_sum_bound. _P4:_ низкие моды контролируются, конечная ODE без blowup над Q (Element).
- **Classical counterpart.** Controlling low modes (energy ball invariant, finite ODE global/smooth, no finite-time singularity) is standard; NEW: nothing — exact Q low-mode control.
- **Tags.** navier-stokes, low-mode, regularity, exposition

**Lemmas (35):**

| name | kind | role |
|---|---|---|
| `in_energy_ball low_modes_energy_bounded low_mode_control_main` | Definition/Theorem | энергетический шар, конечная ODE без blowup |
| `energy_ball_contains_zero` | Theorem |  |
| `energy_ball_nonneg` | Theorem |  |
| `sum_Q_ns_nonneg` | Lemma |  |
| `sum_Q_ns_term_le` | Lemma |  |
| `energy_ball_bounded` | Theorem |  |
| `rhs_bound` | Definition |  |
| `rhs_bound_positive` | Theorem |  |
| `rhs_bounded_on_ball` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `finite_ode_energy_preserved` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `finite_ode_energy_bounded` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `low_mode_bound` | Definition |  |
| `low_mode_bound_positive` | Theorem |  |
| `low_mode_amplitude` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `enstrophy_low_bound` | Definition |  |
| `enstrophy_low_bound_nonneg` | Theorem |  |
| `enstrophy_low_finite` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `total_enstrophy_bound` | Definition |  |
| `total_enstrophy_bound_positive` | Theorem |  |
| `unconditional_enstrophy_bound` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `energy_controls_all` | Theorem |  |
| `low_high_complete` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `energy_ball_scale` | Theorem |  |
| `energy_ball_region_compatible` | Theorem |  |
| `low_mode_bound_tight` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `enstrophy_low_scales` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `total_bound_decomposition` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `rhs_decomposition` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `energy_ball_sum_bound` | Theorem |  |
| `energy_ball_invariant` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `finite_ode_global` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `finite_ode_smooth` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `finite_ode_no_blowup` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `no_finite_time_singularity` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `low_modes_analytic` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`energy_ball_bounded`** - В энергетическом шаре квадрат каждой моды не больше 2·E₀. Решения уравнения в формулировки файла не входят. 24.12.2026: прежняя ключевая теорема no_finite_time_singularity утверждала положительность числа rhs_bound и 0 ≤ E₀ и снята вместе с шестнадцатью утверждениями того же рода (ответ автора 652-А). _(low-mode, energy-ball, no-blowup)_

**Uniqueness - score 1 (exposition).** В энергетическом шаре квадрат каждой моды не больше 2E₀; оценки конечных сумм.
> _Caveat:_ Стандартно; ценность — Q-точность.

---

## #633 - `src/navier_stokes/MillenniumComplete.v` - score 2 (synthesis+observation)

**Millennium complete over Q (NS+YM chain, CONDITIONAL, with axiom list)**

- **Topic.** The phase/layer chain, ns_galerkin_bound_chain, the key inequality / integer minimum, A=exists, regularity unconditional? (with an explicit axiom_list and file_count), the thirty-file chain.
- **Role.** NS (Millennium assembly, conditional). Lists its own axioms. By the code on 2026-12-26: imports 16 files, among them analysis.GridFunction, gauge.Continuum3DSynthesis, gauge.DimensionLadder, gauge.StripSpectrum, gauge.StripSynthesis, EnergyEstimate.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound; ToS: navier_stokes.EnstrophyConvergence; ToS: navier_stokes.InvariantRegion; ToS: navier_stokes.SmoothInitialData; ToS: navier_stokes.TransientClosure; ToS: navier_stokes.FullRegularity; ToS: navier_stokes.LowModeControl; ToS: navier_stokes.UniformBounds; ToS: gauge.StripSpectrum; ToS: gauge.StripSynthesis; ToS: gauge.DimensionLadder; ToS: gauge.Continuum3DSynthesis
- **E/R/R.** _Elements:_ фазовая/слойная цепь NS+YM. _Roles:_ Millennium-сборка как роль (УСЛОВНАЯ). _Rules:_ ns_galerkin_bound_chain; axiom_list; key_inequality. _P4:_ ★ Millennium-цепь собрана над Q с ЯВНЫМ axiom_list — NS-регулярность УСЛОВНА (зависит от B_coeff_bounded).
- **Classical counterpart.** A complete NS+YM Millennium proof chain (phases, layers, key inequality, A=exists) is the target; NEW: only the assembled chain + the explicit axiom_list/file_count — but NS regularity is CONDITIONAL (the axiom list includes the load-bearing bound).
- **Tags.** navier-stokes, millennium, conditional, honest, synthesis

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `chain_phase1..6 ns_galerkin_bound_chain key_inequality key_integer_minimum a_equals_exists axiom_list file_count thirty_file_chain millennium_reading2_capstone` | Definition/Lemma | Millennium-цепь, явный axiom_list |
| `chain_phase23` | Theorem |  |
| `layer1_energy` | Theorem |  |
| `layer2_per_mode` | Theorem |  |
| `layer3_invariant` | Theorem |  |
| `layer4_bootstrap` | Theorem |  |
| `layer5_classical` | Theorem |  |
| `proof_architecture` | Theorem |  |
| `ym_strip_gap_value` | Theorem |  |
| `ns_harmonic_bound_final` | Theorem |  |
| `phase_chain_complete` | Theorem |  |
| `energy_monotone` | Theorem |  |
| `enstrophy_bounded_final` | Theorem |  |
| `low_mode_final` | Theorem |  |
| `sobolev_final` | Theorem |  |
| `both_elementary_final` | Theorem |  |
| `two_walls_key_facts` | Theorem |  |
| `process_perspective` | Theorem |  |
| `regularity_bounds_positive` | Theorem |  |
| `uniqueness_sobolev_positive` | Theorem |  |
| `ym_gap_hierarchy` | Theorem |  |
| `ns_harmonic_base` | Theorem |  |
| `ns_harmonic_step` | Theorem |  |
| `both_walls_positive_bounds` | Theorem |  |

**Key lemmas (deep):**

- **`ns_galerkin_bound_chain`** - NS+YM Millennium-цепь собрана над Q (фазы/слои, key inequality, A=exists) с ЯВНЫМ axiom_list и file_count. КРИТИЧНО: NS-регулярность УСЛОВНА — axiom_list честно включает load-bearing допущения (B_coeff_bounded). НЕ безусловное решение. _(millennium, conditional, axiom-list, honest)_

**Uniqueness - score 2 (synthesis+observation).** Millennium NS+YM цепь над Q с ЯВНЫМ axiom_list/file_count — собрана, но УСЛОВНА (NS зависит от B_coeff_bounded).
> _Caveat:_ ★ НЕ безусловное решение Millennium; честно перечисляет свои аксиомы. NS-регулярность conditional на load-bearing bound.

---

## #634 - `src/navier_stokes/NSComplete.v` - score 3 (synthesis+observation)

**NS complete over Q: unconditional vs conditional ledger**

- **Topic.** Unconditional results (energy, 2D, integrated, Fatou, Galerkin, resolution), conditional results (invariant, bootstrap, Sobolev, Galerkin, smooth), the_wall, closing the gap, ns_axiom_count.
- **Role.** NS (results ledger). June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. By the code on 2026-12-26: imports 17 files, among them analysis.GridFunction, gauge.StripSpectrum, AttackSynthesis, EnergyEstimate, EnstrophyProduction, FatouRegularity.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound; ToS: navier_stokes.EnstrophyProduction; ToS: navier_stokes.InvariantRegion; ToS: navier_stokes.TransientClosure; ToS: navier_stokes.FullRegularity; ToS: navier_stokes.LowModeControl; ToS: navier_stokes.UniformBounds; ToS: navier_stokes.HonestAssessment; ToS: navier_stokes.FatouRegularity; ToS: navier_stokes.ResolutionRegularity; ToS: navier_stokes.AttackSynthesis; ToS: navier_stokes.ProcessNS; ToS: gauge.StripSpectrum
- **E/R/R.** _Elements:_ безусловные/условные NS-результаты. _Roles:_ реестр результатов как честная роль. _Rules:_ ns_unconditional; ns_conditional; the_wall; ns_axiom_count. _P4:_ ★ безусловные (u1-u6) отделены от условных (c1-c5) и the_wall; ns_axiom_count явно — честный реестр.
- **Classical counterpart.** Stating the NS results (unconditional u1-u6, conditional c1-c5, the wall, publication framing) is meta; NEW is only the explicit unconditional/conditional ledger + ns_axiom_count.
- **Tags.** navier-stokes, ledger, wall, honest, synthesis

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `ns_u1..u6 ns_unconditional ns_c1..c5 ns_conditional the_wall closing_the_gap ns_axiom_count ns_synthesis_main` | Definition/Lemma | ★ безусловное vs условное vs стена, счёт аксиом June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `proved_conditional` | Theorem |  |
| `not_proved_wall` | Theorem |  |
| `gap_identified` | Theorem |  |
| `main_results` | Theorem |  |
| `combined_with_ym` | Theorem |  |
| `novelty` | Theorem |  |

**Key lemmas (deep):**

- **`ns_conditional`** - ★ Честный реестр NS: безусловные результаты (энергия, 2D, Fatou, Galerkin) ОТДЕЛЕНЫ от условных (c1-c5) и the_wall; ns_axiom_count явно перечислен. Образец честности: что доказано безусловно vs где стена/аксиомы. _(navier-stokes, unconditional-conditional, wall, honest)_

**Uniqueness - score 3 (synthesis+observation).** NS-реестр над Q: безусловные (u1-u6) vs условные (c1-c5) vs the_wall, с явным ns_axiom_count — честное разделение.
> _Caveat:_ НЕ решение Millennium; ценность — машинно-точный честный реестр доказанного/условного/аксиом.

---

## #635 - `src/navier_stokes/NSProcessFinal.v` - score 2 (new-framing)

**NS process final over Q: the P4 view**

- **Topic.** NS energy bounded/monotone as a process, 2D regular, 3D conditional, the quadratic bound, finite-K linear, attacks fail, finite-K well-behaved, K-limit difficulty, p4_process_is_physics.
- **Role.** NS (P4 process view). June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. By the code on 2026-12-26: imports 12 files, among them analysis.GridFunction, AttackSynthesis, Depletion, EnergyConstraint, EnergyEstimate, EnstrophyProduction.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.Vorticity; ToS: navier_stokes.EnstrophyProduction; ToS: navier_stokes.GronwallAnalysis; ToS: navier_stokes.ProcessNS; ToS: navier_stokes.ProcessVorticity; ToS: navier_stokes.FrequencySplit; ToS: navier_stokes.EnergyConstraint; ToS: navier_stokes.Depletion; ToS: navier_stokes.AttackSynthesis
- **E/R/R.** _Elements:_ NS-результаты как процесс. _Roles:_ P4-взгляд на NS как роль. _Rules:_ ns_process_energy; finite_K_wellbehaved; k_limit_difficulty. _P4:_ ★ NS как процесс: конечный-K хорошо ведёт себя (Element), K→∞ предел = трудность (role-limit); p4_process_is_physics.
- **Classical counterpart.** Viewing the NS results through the P4 process lens (energy bounded, 2D regular, 3D conditional, finite-K well-behaved) is the project's framing; NEW: only the P4 process reading.
- **Tags.** navier-stokes, P4, process, new-framing

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `ns_energy_bounded ns_process_energy ns_2d_process ns_3d_process_smooth finite_K_wellbehaved k_limit_difficulty p4_process_is_physics navier_stokes_complete` | Theorem | NS как процесс, конечный-K vs K-предел |
| `ns_energy_monotone` | Theorem |  |
| `ns_2d_regular` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `ns_2d_enstrophy` | Theorem |  |
| `ns_3d_conditional` | Theorem |  |
| `ns_quadratic_bound` | Theorem |  |
| `ns_fixed_K_linear` | Theorem |  |
| `ns_rate_grows` | Theorem |  |
| `ns_attacks_fail` | Theorem |  |
| `ns_ep_constraint` | Theorem |  |
| `ns_helicity_constraint` | Theorem |  |
| `ym_comparison_process` | Theorem |  |
| `wellformed_complete` | Theorem |  |
| `wellformed_bounded` | Theorem |  |
| `two_millennium_problems_one_principle` | Theorem |  |

**Key lemmas (deep):**

- **`k_limit_difficulty`** - NS как P4-процесс: при КОНЕЧНОМ K всё хорошо ведёт себя (Element), трудность — в пределе K→∞ (role-limit). p4_process_is_physics: конечно-актуальная физика регулярна, континуум-предел = стена. Честная P4-локализация. _(navier-stokes, P4, finite-K, K-limit)_

**Uniqueness - score 2 (new-framing).** NS через P4-процесс: конечный-K хорошо ведёт себя (Element), K→∞ = role-limit-трудность; p4_process_is_physics.
> _Caveat:_ P4-переобрамление NS; не решение. Локализует трудность в континуум-пределе.

---

## #636 - `src/navier_stokes/PerModeBound.v` - score 1 (exposition)

**Per-mode bound over Q**

- **Topic.** Per-mode amplitude (positive, decreasing), harmonic sums and their bounds (harmonic_bound_k, harmonic_bound, harmonic_sum_monotone), the convolution bound (convolution_bound: at most 4), the self-consistent amplitude, bootstrap_consistency (for A at most the self-consistent amplitude the forcing is at most the damping), the iterated bound. The per-mode bound of a solution is a heuristic not proved here. Four statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (per-mode bound). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, GalerkinSystem and TriadicInteraction.
- **Counts.** Qed 24 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction
- **E/R/R.** _Elements:_ per-mode амплитуды; гармонические суммы. _Roles:_ per-mode оценка как роль. _Rules:_ convolution_bound; bootstrap_consistency. _P4:_ per-mode оценки точны над Q (Element).
- **Classical counterpart.** Per-mode amplitude bounds (harmonic sums, convolution bound, bootstrap closing, self-consistent amplitude) are standard NS estimates; NEW: nothing — exact Q per-mode bounds.
- **Tags.** navier-stokes, per-mode, bootstrap, exposition

**Lemmas (30):**

| name | kind | role |
|---|---|---|
| `per_mode_amplitude enstrophy_contribution harmonic_sum/bound convolution_bound self_consistent_amplitude iterated_bound_crude per_mode_main` | Definition/Fixpoint/Lemma/Theorem | per-mode амплитуда, bootstrap, свёртка |
| `per_mode_amplitude_eq_ssb` | Lemma |  |
| `per_mode_positive` | Lemma |  |
| `per_mode_decreasing` | Lemma |  |
| `per_mode_sq` | Definition |  |
| `per_mode_sq_nonneg` | Lemma |  |
| `enstrophy_contribution_nonneg` | Lemma |  |
| `enstrophy_contribution_formula` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `first_iteration_enstrophy_constant` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `harmonic_sum_0` | Lemma |  |
| `harmonic_sum_1` | Lemma |  |
| `harmonic_term_nonneg` | Lemma |  |
| `harmonic_sum_nonneg` | Lemma |  |
| `harmonic_sum_monotone` | Lemma |  |
| `harmonic_term_le_1` | Lemma |  |
| `harmonic_bound_k` | Lemma |  |
| `harmonic_bound_2k` | Lemma |  |
| `convolution_sum` | Definition |  |
| `convolution_sum_nonneg` | Lemma |  |
| `self_consistent_positive` | Lemma |  |
| `bootstrap_forcing` | Definition |  |
| `bootstrap_forcing_nonneg` | Lemma |  |
| `bootstrap_consistency` | Theorem |  |
| `iterated_amplitude` | Definition |  |
| `iterated_amplitude_nonneg` | Lemma |  |
| `iterated_enstrophy_term` | Definition |  |
| `iterated_enstrophy_nonneg` | Lemma |  |
| `iterated_decays_comparison` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `per_mode_summary` | Theorem |  |
| `bootstrap_closes` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`bootstrap_consistency`** - При A не больше самосогласованной амплитуды вынуждение не больше затухания; свёрточная сумма не больше 4 (convolution_bound). Оценка моды решения — эвристика, здесь не доказанная (шапка файла говорит об этом). 24.12.2026: прежняя ключевая теорема bootstrap_closes развёртывала определение и снята вместе с тремя утверждениями (ответ автора 652-А). _(per-mode, bootstrap, self-consistent)_

**Uniqueness - score 1 (exposition).** Гармонические суммы; свёрточная сумма не больше 4; при A ≤ ν/(4C_B) вынуждение не больше затухания.
> _Caveat:_ Стандартные оценки; условная регулярность.

---

## #637 - `src/navier_stokes/ProcessNS.v` - score 1 (new-framing)

**Process NS over Q: the Galerkin process**

- **Topic.** The Galerkin process, energy bounded/monotone at each stage, smooth per stage, 2D regular, 3D conditional, well-formed energy/dissipation.
- **Role.** NS (process view). By the code on 2026-12-26: imports analysis.FiniteDifference, analysis.GridFunction, EnergyEstimate and GalerkinSystem.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: analysis.FiniteDifference; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate
- **E/R/R.** _Elements:_ галёркинский процесс {a_K}. _Roles:_ NS как процесс {a_K}. _Rules:_ process_smooth_per_stage; regularity_2d_full. _P4:_ NS как галёркинский процесс: каждая стадия гладкая/ограниченная (Element).
- **Classical counterpart.** The Galerkin process {a_K} with bounded energy/enstrophy, 2D regular, 3D conditional, as a P4 process is the project framing; NEW: only the process reading.
- **Tags.** navier-stokes, process, galerkin, new-framing

**Lemmas (27):**

| name | kind | role |
|---|---|---|
| `galerkin_process process_energy_bounded process_smooth_per_stage regularity_2d_full process_conditionally_regular process_wellformed process_navier_stokes` | Definition/Lemma | галёркинский процесс, 2D-регулярность, условное 3D |
| `process_initial` | Definition |  |
| `process_energy_bounded_at` | Definition |  |
| `process_energy` | Definition |  |
| `process_initial_energy` | Definition |  |
| `process_energy_le_initial` | Theorem |  |
| `process_energy_nonneg` | Lemma |  |
| `process_energy_range` | Theorem |  |
| `process_energy_monotone` | Theorem |  |
| `process_enstrophy` | Definition |  |
| `process_enstrophy_nonneg` | Lemma |  |
| `process_enstrophy_ge_energy` | Lemma |  |
| `uniform_energy_bound` | Theorem |  |
| `uniform_rate_formula` | Theorem |  |
| `uniform_rate_nonpositive` | Theorem |  |
| `uniform_dissipation` | Theorem |  |
| `process_enstrophy_decreasing_at` | Definition |  |
| `regularity_2d_enstrophy` | Theorem |  |
| `regularity_2d_uniform` | Theorem |  |
| `regularity_2d_monotone` | Theorem |  |
| `process_conditionally_regular_at` | Definition |  |
| `regularity_3d_conditional` | Theorem |  |
| `regularity_3d_full` | Theorem |  |
| `wellformed_energy_bounded` | Theorem |  |
| `wellformed_dissipation` | Theorem |  |
| `wellformed_exponential_decay` | Theorem |  |
| `two_millennium_results` | Theorem |  |

**Key lemmas (deep):**

- **`process_smooth_per_stage`** - NS как галёркинский процесс {a_K}: каждая стадия гладкая, энергия ограничена, 2D регулярна над Q. P4: NS-решение как процесс приближений (Element-стадии); 3D условно. _(process-NS, galerkin, P4)_

**Uniqueness - score 1 (new-framing).** NS как галёркинский процесс над Q (стадии гладкие/ограниченные, 2D регулярно, 3D условно).
> _Caveat:_ P4-обрамление; не решение. 3D условно.

---

## #638 - `src/navier_stokes/ProcessVorticity.v` - score 1 (new-framing)

**Process vorticity over Q**

- **Topic.** Process vorticity norm/palinstrophy, the norm hierarchy, process BKM sum (bounded, 2D), the exponent gap, p4_vorticity_resolution.
- **Role.** NS (process vorticity). By the code on 2026-12-26: imports analysis.GridFunction, BKMCriterion, EnergyEstimate, EnstrophyProduction, GalerkinSystem, GronwallAnalysis, ProcessNS and Vorticity.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.Vorticity; ToS: navier_stokes.BKMCriterion; ToS: navier_stokes.EnstrophyProduction; ToS: navier_stokes.GronwallAnalysis; ToS: navier_stokes.ProcessNS
- **E/R/R.** _Elements:_ процессная завихренность/палинстрофия. _Roles:_ завихренность как процесс. _Rules:_ process_bkm_bounded; exponent_gap_summary. _P4:_ завихренность как процесс над Q (Element); 2D BKM ограничен.
- **Classical counterpart.** Process vorticity/palinstrophy with a BKM sum and the exponent gap is the project framing; NEW: only the process reading.
- **Tags.** navier-stokes, process-vorticity, new-framing

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `process_vorticity_norm process_palinstrophy process_norm_hierarchy process_bkm_sum/bounded/2d exponent_gap_summary p4_vorticity_resolution` | Definition/Theorem | процессная завихренность, BKM, exponent gap |
| `process_vorticity_nonneg` | Lemma |  |
| `process_palinstrophy_nonneg` | Lemma |  |
| `process_vorticity_equals_enstrophy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `process_vorticity_bounded` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `process_max_vorticity` | Definition |  |
| `process_max_vorticity_nonneg` | Lemma |  |
| `process_bkm_nonneg` | Lemma |  |
| `two_millennium_enhanced` | Theorem |  |
| `ns_phase2_complete` | Theorem |  |

**Key lemmas (deep):**

- **`p4_vorticity_resolution`** - Завихренность как процесс: 2D BKM-сумма ограничена над Q; exponent_gap назван. P4-разрешение завихренности (Element-стадии); 3D = gap. Честно. _(process-vorticity, BKM, exponent-gap)_

**Uniqueness - score 1 (new-framing).** Процессная завихренность над Q (2D BKM ограничен, exponent gap).
> _Caveat:_ P4-обрамление; 3D gap.

---

## #639 - `src/navier_stokes/RegularitySynthesis.v` - score 1 (exposition)

**Regularity synthesis over Q**

- **Topic.** The per-mode chain (energy, forcing, self-consistent, iterated, enstrophy, monotone), balance point, cascade damping, BKM at level, Gronwall applies.
- **Role.** NS (regularity synthesis). By the code on 2026-12-26: imports 13 files, among them analysis.GridFunction, BKMCriterion, ConcentrationBound, EnergyEstimate, EnstrophyConvergence, EnstrophyProduction.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.Vorticity; ToS: navier_stokes.BKMCriterion; ToS: navier_stokes.EnstrophyProduction; ToS: navier_stokes.GronwallAnalysis; ToS: navier_stokes.ProcessNS; ToS: navier_stokes.ProcessVorticity; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound; ToS: navier_stokes.EnstrophyConvergence; ToS: navier_stokes.ConcentrationBound
- **E/R/R.** _Elements:_ per-mode цепь регулярности. _Roles:_ синтез регулярности как роль. _Rules:_ cascade_damping; balance_point; per_mode_chain. _P4:_ per-mode цепь регулярности собрана над Q (Element).
- **Classical counterpart.** Assembling the per-mode regularity chain (balance point, cascade damping, Gronwall) is the standard regularity synthesis; NEW: nothing — the assembled per-mode chain.
- **Tags.** navier-stokes, regularity, synthesis, exposition

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `chain_step1..7 per_mode_chain balance_point cascade_damping bkm_at_level gronwall_applies ns_final_assessment` | Theorem/Definition/Lemma | per-mode цепь, баланс, каскад-затухание |
| `balance_point_nonneg` | Lemma |  |
| `damping_quadratic` | Lemma |  |
| `high_mode_damped` | Lemma |  |
| `norm_hierarchy_preserved` | Theorem |  |
| `enstrophy_2d_dissipation` | Theorem |  |
| `per_mode_advantage` | Theorem |  |
| `ns_phase4_complete` | Theorem |  |

**Key lemmas (deep):**

- **`cascade_damping`** - Каскадное затухание (высокие моды демпфированы) + точка баланса собирают per-mode цепь регулярности над Q. Element-сторона условной регулярности NS. _(regularity, cascade, per-mode)_

**Uniqueness - score 1 (exposition).** Синтез регулярности над Q (per-mode цепь, каскад-затухание, баланс).
> _Caveat:_ Стандартная сборка; условная регулярность.

---

## #640 - `src/navier_stokes/ResolutionRegularity.v` - score 1 (exposition)

**Explicit Euler scheme with the viscous term over Q**

- **Topic.** The explicit Euler scheme with the viscous term alone: definitions of the step and of the evolution; the step leaves the high modes untouched (step_preserves_high), refinement energy is nonnegative, energy is at most the initial one under the premise of bounded energy. The file carries no result of its own. Fifteen statements that repeated a premise, stated the positivity of one number or held by type were removed on 2026-12-24.
- **Role.** NS (resolution/DNS). June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, FatouRegularity, GalerkinSystem, ProcessNS and TriadicInteraction.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.ProcessNS; ToS: navier_stokes.FatouRegularity
- **E/R/R.** _Elements:_ Эйлер-эволюция; разрешение DNS. _Roles:_ разрешение как процесс (точное рациональное решение). _Rules:_ step_preserves_high; p4_energy_bounded; resolution_regularity_main. _P4:_ значение схемы на каждом шаге — рациональное число по типу; сходимость при уточнении в файле не доказана.
- **Classical counterpart.** Resolution-by-Euler-method with rational arithmetic (physicist's DNS criterion, refinement convergence) is standard numerics; NEW: only the constructive 'exact rational solution at each resolution' framing.
- **Tags.** navier-stokes, resolution, DNS, P4, new-framing

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `euler_step/evolve refinement_energy resolution_regularity_main` | Definition/Fixpoint/Theorem | Эйлер-эволюция, точное рациональное решение, DNS June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities. |
| `evolve_zero` | Theorem |  |
| `evolve_succ` | Theorem |  |
| `evolve_zero_initial` | Theorem |  |
| `step_preserves_high` | Theorem |  |
| `refinement_nonneg` | Theorem |  |
| `refinement_sum_bounded` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `physicists_criterion` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `energy_monotone_refinement` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `p4_energy_bounded` | Theorem |  |
| `p4_resolution_regularity` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `process_energy_decreasing` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `dns_error` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `dns_convergence` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `constructive_nature` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `process_classical_agreement` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `resolution_convergence` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `p4_global_existence` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `p4_smoothness` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `p4_exact_solution` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `dns_validation` | (deleted) | December 2026: a statement that repeated its premise or the positivity of one number, DELETED from src (author's answer 633-A); qed updated |
| `solution_is_rational` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`step_preserves_high`** - Явная схема Эйлера с одним вязким членом: определение шага и развёртки; шаг не трогает моды выше порога. Своего результата файл не несёт. 24.12.2026: solution_is_rational (верно для любого числа типа ℚ) и constructive_nature сняты (ответ автора 652-А); прежняя ключевая теорема p4_exact_solution снята раньше (ответ 633-А). _(resolution, DNS, exact-rational, P4)_

**Uniqueness - score 1 (exposition).** Явная схема Эйлера с одним вязким членом: определение шага и развёртки. Своего результата файл не несёт.
> _Caveat:_ Схема Эйлера стандартна; сходимость при уточнении в файле не доказана.

---

## #641 - `src/navier_stokes/SmoothInitialData.v` - score 1 (exposition)

**Smooth initial data over Q**

- **Topic.** Smooth/very-smooth initial data, finite energy/enstrophy, smooth in the region (high modes), rescaling puts in region, smooth stays smooth.
- **Role.** NS (smooth initial data). June 2026 wave-4 vacuity rollback: smooth_stays_smooth carried a vacuous True-conjunct standing for unproven all-time regularity -> dropped; conclusion = entry into invariant region; all-time chain honestly deferred to ResolutionRegularity/NSComplete (conditional on NS-wall axioms). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, GalerkinSystem, InvariantRegion and TriadicInteraction.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.InvariantRegion
- **E/R/R.** _Elements:_ гладкие начальные данные; область. _Roles:_ гладкие данные как роль (вход в область). _Rules:_ rescaling_puts_in_region; smooth_stays_smooth. _P4:_ гладкие данные конечно-энергичны, входят в область над Q (Element).
- **Classical counterpart.** Smooth (Fourier-decaying) initial data entering the invariant region (after rescaling) is standard; NEW: nothing — exact Q smooth-data conditions.
- **Tags.** navier-stokes, smooth-data, exposition

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `smooth_initial very_smooth_implies_smooth rescaling_puts_in_region smooth_stays_smooth smooth_initial_data_main` | Definition/Lemma/Theorem | гладкие данные, вход в область, рескейлинг June 2026 wave-4 vacuity rollback: smooth_stays_smooth carried a vacuous True-conjunct standing for unproven all-time regularity -> dropped; conclusion = entry into invariant region; all-time chain honestly deferred to ResolutionRegularity/NSComplete (conditional on NS-wall axioms). |
| `very_smooth_initial` | Definition |  |
| `zero_is_smooth` | Lemma |  |
| `smooth_in_region` | Theorem |  |
| `smooth_scale` | Lemma |  |
| `critical_mode_index` | Definition |  |
| `smooth_in_region_high_modes` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `high_mode_in_region` | Theorem |  |
| `low_modes_nonneg_energy` | Lemma |  |
| `mode_sq_nonneg` | Lemma |  |
| `rescale_factor` | Definition |  |
| `rescale_factor_positive` | Lemma |  |
| `rescaled_amplitude` | Lemma |  |
| `rescaled_is_smooth` | Lemma |  |
| `rescaled_in_region` | Theorem |  |
| `smooth_data_in_region` | Theorem |  |
| `general_smooth_argument` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `smooth_has_finite_energy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `smooth_has_finite_enstrophy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`rescaling_puts_in_region`** - Гладкие начальные данные (после рескейлинга) входят в инвариантную область над Q; остаются гладкими. Element-сторона условной регулярности (вход в область). _(smooth-data, region, rescaling)_

**Uniqueness - score 1 (exposition).** Данные с убыванием C₀/k при C₀ ≤ ν/C_B лежат в области; масштабирование переводит данные в область.
> _Caveat:_ Стандартно; условная регулярность.

---

## #642 - `src/navier_stokes/TransientClosure.v` - score 1 (exposition)

**Transient closure over Q (the conditional chain)**

- **Topic.** Smooth data enter the region (step1_smooth_enters_region), step3_per_mode_bound, step4_bootstrap, the collection regularity_chain, the number enstrophy_bound_in_region and its positivity. That a trajectory stays in the region is not proved here. Twelve statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (transient closure, conditional). June 2026 wave-4 vacuity rollback: smooth_stays_smooth carried a vacuous True-conjunct standing for unproven all-time regularity -> dropped; conclusion = entry into invariant region; all-time chain honestly deferred to ResolutionRegularity/NSComplete (conditional on NS-wall axioms). By the code on 2026-12-26: imports analysis.GridFunction, EnergyEstimate, EnstrophyConvergence, GalerkinSystem, InvariantRegion, PerModeBound, SmoothInitialData and TriadicInteraction.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound; ToS: navier_stokes.EnstrophyConvergence; ToS: navier_stokes.InvariantRegion; ToS: navier_stokes.SmoothInitialData
- **E/R/R.** _Elements:_ 7-шаговая цепь регулярности. _Roles:_ замыкание переходного процесса как роль. _Rules:_ step1_smooth_enters_region; regularity_chain. _P4:_ 7-шаговая цепь даёт гладкость на все времена над Q (УСЛОВНО).
- **Classical counterpart.** The full conditional-regularity chain (smooth enters region, invariant, per-mode, bootstrap, enstrophy converges, higher regularity, smooth for all time) is the assembled argument; NEW: only the assembled transient-closure chain.
- **Tags.** navier-stokes, transient-closure, conditional, methods

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `step1_smooth_enters_region step3_per_mode_bound step4_bootstrap regularity_chain transient_closure_main` | Theorem | 7-шаговая цепь, гладкость на все времена |
| `enstrophy_bound_in_region` | Definition |  |
| `enstrophy_bound_positive` | Lemma |  |
| `enstrophy_uniform_in_K` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `enstrophy_term_in_region` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `palinstrophy_bounded_in_R` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `iterated_improvement` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `galerkin_convergence` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `partial_enstrophy_monotone` | Theorem |  |
| `step2_region_invariant` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `step5_enstrophy_converges` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `step6_higher_regularity` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `step7_smooth_for_all_time` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `enstrophy_bounded_in_R` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `all_sobolev_bounded` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `energy_controls_enstrophy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`regularity_chain`** - Свод фактов об области: гладкие начальные данные с C₀ ≤ ν/C_B лежат в области, на её границе вынуждение не больше затухания, амплитуда положительна. Пребывание траектории в области здесь не доказано (шапка файла говорит об этом). 24.12.2026: прежняя ключевая теорема step7_smooth_for_all_time повторяла step1_smooth_enters_region с лишними посылками и снята вместе с одиннадцатью утверждениями (ответ автора 652-А). _(transient-closure, regularity-chain, conditional)_

**Uniqueness - score 1 (exposition).** Свод фактов об области и положительности чисел; пребывание траектории в области здесь не доказано.
> _Caveat:_ Оценка снижена 25.12.2026 по чтению приёмки (ответ автора 656-А): своего результата сверх названного файл не несёт.

---

## #643 - `src/navier_stokes/TriadicInteraction.v` - score 2 (methods)

**Triadic interaction over Q (3 assumptions incl. the LOAD-BEARING coupling bound)**

- **Topic.** Triad count/bound, coupling for sum-triad, the nonlinear term bounded, mode forcing, clean forcing bound, damping rate, steady-state bound, damping exceeds forcing — resting on B_coeff_bounded (load-bearing), C_B_positive, C_B.
- **Role.** NS (triadic coupling). CARRIES the LOAD-BEARING axiom B_coeff_bounded + C_B_positive axiom + C_B parameter (3). The conditional-regularity linchpin.
- **Counts.** Qed 35 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate
- **E/R/R.** _Elements:_ триады; коэффициент связи B; форсинг. _Roles:_ триадная связь как роль; коэффициентная оценка (НЕСУЩАЯ). _Rules:_ coupling_bound; damping_exceeds_forcing; steady_state_bound. _P4:_ ★ вся условная регулярность NS ПОКОИТСЯ на B_coeff_bounded (\|B\|≤C_B·max(k,l,m)) — ПОСТУЛИРОВАНО (load-bearing axiom) + C_B_positive + C_B param; 3 допущения.
- **Classical counterpart.** Triad counting, the coupling bound and the damping-exceeds-forcing steady state are standard NS spectral analysis; CRITICALLY the coupling bound \|B(k,l,m)\| <= C_B*max(k,l,m) is the LOAD-BEARING AXIOM (B_coeff_bounded) on which the whole conditional regularity rests, plus C_B_positive (harmless) and C_B (parameter) — 3 assumptions.
- **Tags.** navier-stokes, triadic, load-bearing-axiom, conditional, methods
- **Notes.** Declares B_coeff_bounded (LOAD-BEARING axiom — NS regularity is CONDITIONAL on it) + C_B_positive axiom + C_B parameter. axioms=3 per CLAUDE.md.

**Lemmas (38):**

| name | kind | role |
|---|---|---|
| `Qmult_le_l` | Lemma |  |
| `sum_ns_const` | Lemma |  |
| `qabs_sq` | Lemma |  |
| `is_triad` | Definition |  |
| `triad_count coupling_for_sum_triad nonlinear_term_bounded mode_forcing clean_forcing_bound damping_rate steady_state_bound damping_exceeds_forcing triadic_interaction_main` | Definition/Lemma/Theorem | ★ триадная связь, демпфирование > форсинг (на B_coeff_bounded) |
| `triad_count_bound` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `sum_triad_count` | Definition |  |
| `sum_triad_count_le_k` | Lemma |  |
| `triad_count_tight` | Definition |  |
| `triad_count_tight_bound` | Lemma |  |
| `triad_count_by_k` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `triad_sym` | Lemma |  |
| `sum_triad_parts_smaller` | Lemma |  |
| `max_of_sum_triad` | Lemma |  |
| `triad_zero_degenerate` | Lemma |  |
| `sum_triad_nonempty` | Lemma |  |
| `triad_count_monotone` | Lemma |  |
| `B_coeff_bounded` | Lemma |  |
| `coupling_bound_nonneg` | Lemma |  |
| `coupling_monotone` | Lemma |  |
| `coupling_at_zero` | Lemma |  |
| `coupling_positive` | Lemma |  |
| `qabs_product_bound` | Lemma |  |
| `mode_forcing_nonneg` | Lemma |  |
| `energy_as_sum` | Lemma |  |
| `mode_amplitude_by_energy` | Lemma |  |
| `qabs_amgm` | Lemma |  |
| `product_sum_bound` | Lemma |  |
| `forcing_bound` | Theorem |  |
| `clean_forcing_nonneg` | Lemma |  |
| `clean_forcing_linear` | Lemma |  |
| `damping_rate_nonneg` | Lemma |  |
| `damping_rate_positive` | Lemma |  |
| `damping_grows_quadratic` | Lemma |  |
| `steady_state_bound_positive` | Lemma |  |
| `critical_mode` | Definition |  |
| `critical_mode_positive` | Lemma |  |
| `steady_state_decreasing` | Lemma |  |

**Key lemmas (deep):**

- **`damping_exceeds_forcing`** - ★ Демпфирование превосходит форсинг (steady state ограничен) над Q — НО это ПОКОИТСЯ на B_coeff_bounded (\|B(k,l,m)\|≤C_B·max(k,l,m)), ПОСТУЛИРОВАННОМ load-bearing axiom'е. CLAUDE.md: вся NS-регулярность УСЛОВНА на этой оценке. Самый load-bearing файл NS. _(triadic, coupling-bound, load-bearing-axiom)_

**Uniqueness - score 2 (methods).** Триадная связь над Q (демпфирование > форсинг, steady state) — но на ПОСТУЛИРОВАННОЙ load-bearing оценке B_coeff_bounded.
> _Caveat:_ ★ Несёт 3 допущения: B_coeff_bounded (LOAD-BEARING — вся NS-регулярность conditional на ней), C_B_positive (harmless), C_B (parameter). axioms=3. Это линчпин условности NS.

---

## #644 - `src/navier_stokes/TwoMillennium.v` - score 2 (synthesis+observation)

**Two Millennium over Q: YM + NS unified**

- **Topic.** The YM key (gap positive, integer minimum), the NS key (amplitude positive, induction step), both elementary, the unified framework, both number theory.
- **Role.** NS+YM (two-Millennium unification). By the code on 2026-12-26: imports 14 files, among them analysis.GridFunction, gauge.Continuum3DSynthesis, gauge.DimensionLadder, gauge.StripSpectrum, gauge.StripSynthesis, EnergyEstimate.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound; ToS: navier_stokes.EnstrophyConvergence; ToS: navier_stokes.InvariantRegion; ToS: navier_stokes.SmoothInitialData; ToS: navier_stokes.TransientClosure; ToS: navier_stokes.FullRegularity; ToS: gauge.StripSpectrum; ToS: gauge.StripSynthesis; ToS: gauge.DimensionLadder; ToS: gauge.Continuum3DSynthesis
- **E/R/R.** _Elements:_ два ключевых неравенства (YM gap, NS amplitude). _Roles:_ объединение двух Millennium как роль. _Rules:_ yang_mills_key; navier_stokes_key; both_number_theory. _P4:_ YM и NS сведены к двум элементарным неравенствам над Q (Element); оба УСЛОВНЫ.
- **Classical counterpart.** Unifying YM (gap) and NS (regularity) under two key inequalities (both 'number theory', both elementary) is the project's framing; NEW: only the unified two-inequality view.
- **Tags.** navier-stokes, two-millennium, unification, synthesis

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `yang_mills_key yang_mills_gap_positive navier_stokes_key both_elementary unified_framework both_number_theory two_millennium_main` | Theorem | два ключевых неравенства, объединение |
| `navier_stokes_amplitude_positive` | Theorem |  |
| `ym_integer_minimum` | Theorem |  |
| `ns_induction_step` | Theorem |  |
| `ym_dimension_ladder` | Theorem |  |
| `ns_regularity_chain` | Theorem |  |
| `process_view` | Theorem |  |
| `the_final_numbers` | Theorem |  |
| `ym_gap_hierarchy` | Theorem |  |
| `ns_enstrophy_convergence` | Theorem |  |
| `ns_bootstrap` | Theorem |  |
| `ns_enstrophy_bound` | Theorem |  |
| `gap_and_bound` | Theorem |  |

**Key lemmas (deep):**

- **`unified_framework`** - YM (gap) и NS (regularity) сведены к ДВУМ элементарным неравенствам (оба 'теория чисел') над Q. Объединяющая рамка проекта; оба результата УСЛОВНЫ (YM gap для конкретной решётки, NS на B_coeff_bounded). _(two-millennium, YM, NS, unification)_

**Uniqueness - score 2 (synthesis+observation).** YM+NS объединены под двумя элементарными неравенствами над Q ('оба теория чисел').
> _Caveat:_ Объединяющая рамка; оба результата условны/над-брендированы (YM gap, NS на B_coeff_bounded).

---

## #645 - `src/navier_stokes/UniformBounds.v` - score 1 (exposition)

**Uniform bounds over Q (Galerkin compactness)**

- **Topic.** Bounds in the energy ball (uniform_energy, uniform_per_mode_low, per_mode_sum_bounded) and monotonicity of defined numbers in the exponent (sobolev_bound_monotone, compactness_const_monotone, enstrophy_bound_monotone_k0); positivity of the defined numbers. That these numbers bound norms is not proved in the file. Fifteen statements that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement were removed on 2026-12-24.
- **Role.** NS (uniform bounds for compactness). By the code on 2026-12-26: imports 10 files, among them analysis.GridFunction, EnergyEstimate, EnstrophyConvergence, GalerkinSystem, InvariantRegion, LowModeControl.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound; ToS: navier_stokes.EnstrophyConvergence; ToS: navier_stokes.InvariantRegion; ToS: navier_stokes.SmoothInitialData; ToS: navier_stokes.TransientClosure; ToS: navier_stokes.LowModeControl
- **E/R/R.** _Elements:_ равномерные оценки (energy/enstrophy/Sobolev). _Roles:_ равномерность по K как роль (компактность). _Rules:_ uniform_energy; uniform_per_mode_low; sobolev_bound_monotone. _P4:_ оценки равномерны по K над Q (Element) ⟹ компактность.
- **Classical counterpart.** Uniform-in-K bounds (energy, per-mode, enstrophy, palinstrophy, Sobolev, time-derivative, equicontinuity, compactness) for Galerkin compactness are standard; NEW: nothing — exact Q uniform bounds.
- **Tags.** navier-stokes, uniform-bounds, compactness, exposition

**Lemmas (41):**

| name | kind | role |
|---|---|---|
| `uniform_energy uniform_per_mode uniform_palinstrophy uniform_sobolev uniform_bounds_main` | Definition/Lemma | равномерные оценки, равностепенная непрерывность, компактность |
| `uniform_energy_nonneg` | Theorem |  |
| `uniform_per_mode_low` | Theorem |  |
| `uniform_per_mode_high` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `combined_mode_bound` | Definition |  |
| `combined_mode_bound_positive` | Theorem |  |
| `uniform_enstrophy_independent` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `palinstrophy_bound` | Definition |  |
| `sobolev_bound` | Definition |  |
| `sobolev_uniform_in_K` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `time_deriv_bound` | Definition |  |
| `time_deriv_bound_nonneg` | Theorem |  |
| `uniform_time_derivative` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `second_time_deriv_bound` | Definition |  |
| `second_time_deriv_positive` | Theorem |  |
| `time_lipschitz_const` | Definition |  |
| `time_lipschitz_positive` | Theorem |  |
| `equicontinuity_uniform` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `compactness_const` | Definition |  |
| `compactness_const_positive` | Theorem |  |
| `strong_convergence_key` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `sobolev_bound_monotone` | Theorem |  |
| `compactness_const_monotone` | Theorem |  |
| `energy_ball_all_modes` | Theorem |  |
| `sobolev_at_zero` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `sobolev_at_one` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `lipschitz_dominates` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `second_deriv_dominates` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `palinstrophy_dominates_enstrophy` | Theorem |  |
| `combined_dominates` | Theorem |  |
| `uniform_bootstrap` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `uniform_ainv` | Theorem |  |
| `sobolev_hierarchy` | Theorem |  |
| `lipschitz_always_positive` | Theorem |  |
| `energy_ball_nesting` | Theorem |  |
| `per_mode_sum_bounded` | Theorem |  |
| `enstrophy_bound_monotone_k0` | Theorem |  |
| `uniform_enstrophy` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `equicontinuity` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `compactness` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |
| `all_bounds_uniform` | (deleted) | December 2026: a statement that repeated a premise, stated the sign of a number, unfolded a definition or repeated another statement, DELETED from src (author's answer 652-A); qed updated |

**Key lemmas (deep):**

- **`uniform_per_mode_low`** - Оценки в энергетическом шаре: энергия не больше E₀ (uniform_energy), квадрат каждой моды и сумма квадратов не больше 2·E₀ (uniform_per_mode_low, per_mode_sum_bounded); монотонность определённых чисел по показателю. Того, что эти числа оценивают нормы, в файле нет; равностепенная непрерывность и компактность не формулируются. 24.12.2026: прежняя ключевая теорема all_bounds_uniform собирала положительность определённых чисел и снята вместе с четырнадцатью утверждениями того же рода (ответ автора 652-А). _(uniform-bounds, compactness, equicontinuity)_

**Uniqueness - score 1 (exposition).** Оценки в энергетическом шаре, равномерные по числу мод, и монотонность чисел-границ. Компактность в файле не доказана.
> _Caveat:_ Стандартные оценки компактности; ценность — Q-точность.

---

## #646 - `src/navier_stokes/Vorticity.v` - score 1 (exposition)

**Vorticity over Q: 2D stretching vanishes**

- **Topic.** Vorticity = enstrophy, palinstrophy, the norm hierarchy, 2D stretching vanishing, enstrophy production rate (2D dissipative), max vorticity bound, BKM sum.
- **Role.** NS (vorticity). By the code on 2026-12-26: imports analysis.FiniteDifference, analysis.GridFunction and GalerkinSystem.
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction; ToS: analysis.FiniteDifference; ToS: navier_stokes.GalerkinSystem
- **E/R/R.** _Elements:_ завихренность/палинстрофия. _Roles:_ завихренность как роль; 2D-растяжение исчезает. _Rules:_ stretching_vanishes_2d; enstrophy_dissipation_2d. _P4:_ 2D-растяжение исчезает ⟹ 2D-диссипация над Q (Element).
- **Classical counterpart.** Vorticity/palinstrophy, the norm hierarchy, 2D stretching vanishing, the enstrophy production rate, max-vorticity/BKM are standard; NEW: nothing — exact Q vorticity analysis (2D stretching vanishes).
- **Tags.** navier-stokes, vorticity, 2D, exposition

**Lemmas (28):**

| name | kind | role |
|---|---|---|
| `vorticity_norm_sq` | Definition |  |
| `vorticity_equals_enstrophy palinstrophy norm_hierarchy stretching_vanishes_2d enstrophy_dissipation_2d max_vorticity_bound bkm_sum vorticity_main` | Theorem/Definition | завихренность, 2D-растяжение исчезает, BKM |
| `vorticity_norm_sq_nonneg` | Lemma |  |
| `vorticity_norm_sq_zero` | Lemma |  |
| `vorticity_ge_energy` | Lemma |  |
| `palinstrophy_nonneg` | Lemma |  |
| `palinstrophy_zero` | Lemma |  |
| `k4_ge_k2` | Lemma |  |
| `palinstrophy_ge_enstrophy` | Theorem |  |
| `palinstrophy_scale` | Lemma |  |
| `stretching_2d` | Definition |  |
| `stretching_enstrophy_bound` | Definition |  |
| `stretching_bound_nonneg` | Lemma |  |
| `stretching_bound_zero` | Lemma |  |
| `stretching_bound_monotone` | Lemma |  |
| `stretching_bound_linf` | Definition |  |
| `stretching_linf_nonneg` | Lemma |  |
| `stretching_young` | Definition |  |
| `stretching_young_nonneg` | Lemma |  |
| `enstrophy_production_rate` | Definition |  |
| `enstrophy_rate_2d` | Lemma |  |
| `enstrophy_rate_quadratic` | Theorem |  |
| `max_vorticity_bound_nonneg` | Lemma |  |
| `max_vorticity_bound_zero` | Lemma |  |
| `max_vorticity_finite` | Theorem |  |
| `bkm_sum_nonneg` | Lemma |  |
| `bkm_sum_bounded` | Theorem |  |
| `poincare_chain` | Theorem |  |

**Key lemmas (deep):**

- **`stretching_vanishes_2d`** - В 2D растяжение вихря ИСЧЕЗАЕТ (нет vortex stretching) ⟹ энстрофия диссипативна ⟹ 2D-регулярность над Q. Element-сторона: структурная причина, почему 2D NS регулярна, а 3D нет. _(vorticity, 2D-stretching, enstrophy)_

**Uniqueness - score 1 (exposition).** Завихренность над Q (2D-растяжение исчезает ⟹ 2D-диссипация, иерархия норм, BKM).
> _Caveat:_ Структура завихренности классична; ценность — Q-точность (2D vs 3D).

---

## #1914 - `src/navier_stokes/GalerkinFiniteRegularity.v` - score 3 (new-framing)

**Конечные усечения Галёркина регулярны; NS-стена = роль-предел K->oo (Вид II)**

- **Topic.** Каждое конечное усечение K безусловно регулярно (энергия и энстрофия ограничены по времени); взрыв — только роль-предел K->oo. NS-глобальная регулярность = RegularLimit энстрофийной refinement-последовательности.
- **Role.** Парный капстоун к foundation/RoleLimitSpecies.v (#1913). Переиспользует energy_bounded_by_initial (EnergyEstimate), modal_energy/modal_enstrophy + sum_ns_le/sum_ns_scale (GalerkinSystem/GridFunction), RegularLimit/SingularLimit/ns_is_classified (RoleLimitSpecies).
- **Counts.** Qed 4 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, Lia, ZArith, Lqa; ToS: foundation.RoleLimitSpecies; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate
- **E/R/R.** _Elements:_ Конечно-ступенные размер-последовательности n\|->energy_at/enstrophy_at K u n — актуальные рациональные. _Roles:_ Энергия — всегда Вид I (равномерно по времени); энстрофия — Вид I при фиксированном K (потолок K^2*E0), но K-равномерность = Вид II = NS-регулярность. _Rules:_ triple_sum=0 (сохранение энергии нелинейностью) даёт energy_decreasing; вязкость диссипирует; вес K^2 = зазор на одну степень критичности. _P4:_ Конечное K регулярно (доказано: \|a_k\| и Omega_K ограничены); взрыв — роль-предел K->oo ТОЛЬКО. NS-стена = инстанс границы финитизации H1, Вид II.
- **Classical counterpart.** Galerkin a priori energy bound E(t)<=E(0); finite-dim norm equivalence Sum (k+1)^2 a^2 <= K^2 Sum a^2 (K-dependent constant); 3D NS supercriticality. Ново: только мост к RoleLimitSpecies — конечно-K регулярность как Вид I, NS-стена = роль-предел Вида II.
- **Tags.** navier-stokes, galerkin, role-limit, H1, P4, finite-regularity, millennium, no-overclaim

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `finite_galerkin_energy_regular` | Theorem | энергия при фикс. K — Вид I (из energy_bounded_by_initial) |
| `enstrophy_le_Ksq_energy` | Lemma | Omega <= K^2 * E (потолок, растёт с K) через sum_ns_le |
| `finite_galerkin_enstrophy_regular` | Theorem | энстрофия при фикс. K — Вид I (потолок K^2*E0): нет конечно-K взрыва |
| `galerkin_finite_regularity_capstone` | Theorem | капстоун: конечно-K регулярно (энергия+энстрофия) + NS = роль-предел Вида II (L3) |

**Key lemmas (deep):**

- **`enstrophy_le_Ksq_energy`** - Omega=1/2 Sum (k+1)^2 a^2 <= 1/2 Sum K^2 a^2 = K^2*E, т.к. (k+1)^2<=K^2 для k<K (sum_ns_le). КОНСТАНТА K^2 РАСТЁТ с K — вот почему конечная граница ЕСТЬ, но не равномерна; неравномерность = открытый Вид II = Millennium. _(K-ceiling, supercritical, one-power-gap)_
- **`galerkin_finite_regularity_capstone`** - Энергия безусловно Вид I; энстрофия Вид I при каждом K но с растущим потолком; NS-глобальная регулярность = RegularLimit refinement-посл., классифицирована L3 (ns_is_classified из RoleLimitSpecies). Тезис 'взрыв = чисто роль-предел K->oo' стал теоремой на реальных Галёркин-объектах. _(capstone, role-limit, P4, bridge)_

**Uniqueness - score 3 (new-framing).** Конечно-K регулярность (энергия+энстрофия Вид I) и NS-стена = роль-предел Вида II — машинно на реальных Галёркин-объектах проекта; потолок K^2 делает явной неравномерность как точку обрыва.
> _Caveat:_ Факты КЛАССИЧЕСКИЕ (a priori энерг. граница Галёркина; норм-эквивалентность с K-зависимой константой; суперкритичность 3D). Ново — только мост к RoleLimitSpecies (#1913) и P4-формулировка 'взрыв = роль-предел'. NS не решена. 0 аксиом сверх classic=L3.

---

## #1927 - `src/navier_stokes/GeometricGalerkinCayleyNS.v` - score 4 (synthesis+observation)

**Geometric 2D & 3D Leray-Helmholtz Projectors, Derivation of Zero 2D Vortex Stretching for All K, Triad-Selected 3D Small-Data Trap, and Unconditional Crank-Nicolson-Cayley Integrator over Q**

- **Topic.** Exact rational 2D and 3D Leray-Helmholtz projectors on Z^2 \ {0} and Z^3 \ {0} eliminating pressure gradients with 1D streamfunction parametrization in 2D vs 2 orthogonal polarizations in 3D; geometric derivation of both energy conservation and zero vortex stretching for arbitrary K on Z^2 \ {0} (in Kraichnan velocity form B_geo2d and Biot-Savart vorticity form B_vort2d), 3-4-5 Pythagorean 5-mode bridge into no_stretching_traj_apriori, and explicit 3D divergence-free triad generating positive stretching; exact partial-fraction convolution identity sum_{l=1}^{k-1} 1/(l(k-l)) == 2 H_{k-1}/k closing the 3D small-data trap |a_k| <= nu/(C_B k) under forward-triad selection l + m = k; and pivotless coercive Schur-Gauss Q-solver powering the semi-implicit Crank-Nicolson-Cayley integrator with exact discrete Leray-Hopf energy equality for all dt >= 0 and all K, uniform discrete Markov bad-time bound, and unconditional 2D vorticity enstrophy balance.
- **Role.** Flagship P1.5 synthesis for Part IX Chapter 5 (Navier-Stokes and Synthesis), bridging wavevector geometry, triad selection, and defect-free semi-implicit time integration while preserving strict Millennium-Problem honesty.
- **Counts.** Qed 69 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, Lqa, PeanoNat, Bool; ToS: analysis.GridFunction; ToS: navier_stokes.GalerkinSystem; ToS: navier_stokes.EnergyEstimate; ToS: navier_stokes.TriadicInteraction; ToS: navier_stokes.PerModeBound; ToS: navier_stokes.InvariantRegion; ToS: navier_stokes.FatouRegularity; ToS: navier_stokes.GalerkinAdvection; ToS: navier_stokes.GalerkinEnergyEstimate; ToS: navier_stokes.GalerkinEnstrophyRegion; ToS: navier_stokes.Vorticity
- **E/R/R.** _Elements:_ целочисленные волновые векторы Z^2 \ {0} и Z^3 \ {0}, рациональные модальные состояния скорости и завихренности и строго коэрцитивные K x K матрицы M = I + (dt/2)(nu D - L). _Roles:_ leray2 / leray3 как алгебраические проекторы несжимаемости (исключение давления); 1 функция тока в 2D против 2 ортогональных поляризаций в 3D как геометрический источник вытяжения вихрей; nl_triad_sel как правило отбора резонансных триад l + m = k; cn_cayley_step как бездефектный полунеявный шаг по времени. _Rules:_ ортогональное расщепление Гельмгольца \|\|v\|\|^2 = \|\|P(k)v\|\|^2 + \|k\|^2 p_k^2; циклическая симметрия k_l x k_m на k_i + k_l + k_m = 0 даёт E-сохранение и stretch_2D == 0 при всех K; разложение 1/(l(k-l)) = (1/k)(1/l + 1/(k-l)) и 2 H_{k-1} <= k замыкают 3D-ловушку малых данных; сохранение строгой коэрцитивности дополнением Шура даёт точное равенство E^{n+1} + 2 nu dt Omega = E^n при всех dt >= 0. _P4:_ вся динамика разворачивается над Q на конечном числе мод K и конечном числе шагов n за 0 аксиом; непрерывный предел K -> infty, dt -> 0 в пространствах Соболева и проблема тысячелетия при больших данных в 3D остаются честным роль-пределом и открытой границей.
- **Classical counterpart.** Leray (1934) Helmholtz projection and Galerkin energy inequality, Kraichnan (1967) 2D energy-enstrophy dual cascade invariants, Ladyzhenskaya (1959) 2D global regularity, Fujita-Kato (1964) 3D small-data regularity, and semi-implicit Crank-Nicolson-Leray energy-conserving schemes. Classical ZFC uses Sobolev completions, Brouwer fixed-point / Aubin-Lions compactness (losing energy equality to an inequality in 3D); HERE proved constructively over Q for all finite K and dt >= 0 with 0 axioms.
- **Tags.** navier-stokes, leray-projector, kraichnan-triads, enstrophy, small-data-trap, schur-complement, cayley-integrator, P4, 0-axioms
- **Notes.** Карточка Carbon (сдача 04.12.2026), принята при сверке 04.12.2026: файл собран вне дерева, все объявления Closed under the global context (Print Assumptions).

**Lemmas (140):**

| name | kind | role |
|---|---|---|
| `ZVec2` | Definition | Definition ZVec2 |
| `QVec2` | Definition | Definition QVec2 |
| `qvec2_eq` | Definition | Definition qvec2_eq |
| `qvec2_add` | Definition | Definition qvec2_add |
| `qvec2_sub` | Definition | Definition qvec2_sub |
| `qvec2_scale` | Definition | Definition qvec2_scale |
| `qdot2` | Definition | Definition qdot2 |
| `qnorm2_sq` | Definition | Definition qnorm2_sq |
| `zvec2_to_Q` | Definition | Definition zvec2_to_Q |
| `zvec2_norm2` | Definition | Definition zvec2_norm2 |
| `zvec2_nonzero` | Definition | Definition zvec2_nonzero |
| `z_pos_to_Q` | Lemma | Lemma z_pos_to_Q |
| `z_nonneg_to_Q` | Lemma | Lemma z_nonneg_to_Q |
| `zvec2_norm2_eq_Z` | Lemma | Lemma zvec2_norm2_eq_Z |
| `zvec2_norm2_nonneg` | Lemma | Lemma zvec2_norm2_nonneg |
| `zvec2_norm2_pos` | Lemma | Lemma zvec2_norm2_pos |
| `pressure_mode2` | Definition | Definition pressure_mode2 |
| `leray2` | Definition | Definition leray2 |
| `leray2_properties` | Theorem | Theorem leray2_properties |
| `stream_perp2` | Definition | Definition stream_perp2 |
| `incomp2_iff_streamfunction` | Theorem | Theorem incomp2_iff_streamfunction |
| `ZVec3` | Definition | Definition ZVec3 |
| `QVec3` | Definition | Definition QVec3 |
| `q3_x` | Definition | Definition q3_x |
| `q3_y` | Definition | Definition q3_y |
| `q3_z` | Definition | Definition q3_z |
| `z3_x` | Definition | Definition z3_x |
| `z3_y` | Definition | Definition z3_y |
| `z3_z` | Definition | Definition z3_z |
| `qvec3_eq` | Definition | Definition qvec3_eq |
| `qvec3_sub` | Definition | Definition qvec3_sub |
| `qvec3_scale` | Definition | Definition qvec3_scale |
| `qdot3` | Definition | Definition qdot3 |
| `qnorm3_sq` | Definition | Definition qnorm3_sq |
| `zvec3_to_Q` | Definition | Definition zvec3_to_Q |
| `zvec3_norm2` | Definition | Definition zvec3_norm2 |
| `zvec3_nonzero` | Definition | Definition zvec3_nonzero |
| `zvec3_norm2_pos` | Lemma | Lemma zvec3_norm2_pos |
| `pressure_mode3` | Definition | Definition pressure_mode3 |
| `leray3` | Definition | Definition leray3 |
| `leray3_properties` | Theorem | Theorem leray3_properties |
| `pol3_e1` | Definition | Definition pol3_e1 |
| `pol3_e2` | Definition | Definition pol3_e2 |
| `incomp3_two_orthogonal_polarizations` | Theorem | Theorem incomp3_two_orthogonal_polarizations |
| `zvec2_sum_zero` | Definition | Definition zvec2_sum_zero |
| `zcross2` | Definition | Definition zcross2 |
| `zcross2_antisym` | Lemma | Lemma zcross2_antisym |
| `zvec2_sum_zero_sym_ml` | Lemma | Lemma zvec2_sum_zero_sym_ml |
| `zvec2_sum_zero_sym_lm` | Lemma | Lemma zvec2_sum_zero_sym_lm |
| `zvec2_sum_zero_cyc` | Lemma | Lemma zvec2_sum_zero_cyc |
| `zcross2_resonant_cyc` | Lemma | Lemma zcross2_resonant_cyc |
| `B_geo2d` | Definition | Definition B_geo2d |
| `B_vort2d` | Definition | Definition B_vort2d |
| `sum3_cyc` | Lemma | Lemma sum3_cyc |
| `sum3_add` | Lemma | Lemma sum3_add |
| `sum3_cyc_zero` | Lemma | Lemma sum3_cyc_zero |
| `b2d_energy_conserving` | Theorem | Theorem b2d_energy_conserving |
| `b2d_stretch_vanishes_general` | Theorem | Theorem b2d_stretch_vanishes_general |
| `bvort2d_enstrophy_and_energy_conserving` | Theorem | Theorem bvort2d_enstrophy_and_energy_conserving |
| `pyth5_modes` | Definition | Definition pyth5_modes |
| `pyth5_nonzero` | Lemma | Lemma pyth5_nonzero |
| `pyth5_norm2_eq_wgt` | Lemma | Lemma pyth5_norm2_eq_wgt |
| `pyth5_stretch_zero` | Theorem | Theorem pyth5_stretch_zero |
| `a_pyth` | Definition | Definition a_pyth |
| `pyth5_cascade_nonzero` | Lemma | Lemma pyth5_cascade_nonzero |
| `pyth5_bound_5` | Lemma | Lemma pyth5_bound_5 |
| `pyth5_2d_traj_regular` | Theorem | Theorem pyth5_2d_traj_regular |
| `zvec3_sum_zero` | Definition | Definition zvec3_sum_zero |
| `T_geo3d` | Definition | Definition T_geo3d |
| `modes3_stretch` | Definition | Definition modes3_stretch |
| `pols3_stretch` | Definition | Definition pols3_stretch |
| `geo3d_conserves_energy_but_stretches_enstrophy` | Theorem | Theorem geo3d_conserves_energy_but_stretches_enstrophy |
| `sum_1_to` | Fixpoint | Fixpoint sum_1_to |
| `sum_1_to_ext` | Lemma | Lemma sum_1_to_ext |
| `sum_1_to_add` | Lemma | Lemma sum_1_to_add |
| `sum_1_to_scale` | Lemma | Lemma sum_1_to_scale |
| `sum_1_to_le` | Lemma | Lemma sum_1_to_le |
| `sum_1_to_abs_le` | Lemma | Lemma sum_1_to_abs_le |
| `sum_1_to_zero` | Lemma | Lemma sum_1_to_zero |
| `sum_1_to_single` | Lemma | Lemma sum_1_to_single |
| `sum_1_to_shift` | Lemma | Lemma sum_1_to_shift |
| `sum_1_to_rev` | Lemma | Lemma sum_1_to_rev |
| `sum_1_to_harmonic` | Lemma | Lemma sum_1_to_harmonic |
| `partial_fraction_convolution_exact` | Theorem | Theorem partial_fraction_convolution_exact |
| `nl_triad_sel` | Definition | Definition nl_triad_sel |
| `nl_triad_sel_eq_double_sum` | Lemma | Lemma nl_triad_sel_eq_double_sum |
| `triad_selected_le_forcing_in_region` | Theorem | Theorem triad_selected_le_forcing_in_region |
| `small_data_forward_triad_trap_invariant` | Theorem | Theorem small_data_forward_triad_trap_invariant |
| `B_fwd3d` | Definition | Definition B_fwd3d |
| `a_small_witness` | Definition | Definition a_small_witness |
| `fwd3d_nontrivial_trapped_trajectory` | Theorem | Theorem fwd3d_nontrivial_trapped_trajectory |
| `qvec` | Definition | Definition qvec |
| `qmat` | Definition | Definition qmat |
| `qdot` | Definition | Definition qdot |
| `qmat_vec` | Definition | Definition qmat_vec |
| `strictly_coercive` | Definition | Definition strictly_coercive |
| `unit_vec` | Definition | Definition unit_vec |
| `sum_ns_unit_r` | Lemma | Lemma sum_ns_unit_r |
| `sum_ns_unit_l` | Lemma | Lemma sum_ns_unit_l |
| `coercive_diag_ge_1` | Lemma | Lemma coercive_diag_ge_1 |
| `schur_last` | Definition | Definition schur_last |
| `lift_last` | Definition | Definition lift_last |
| `schur_last_coercive` | Lemma | Lemma schur_last_coercive |
| `coercive_solve` | Fixpoint | Fixpoint coercive_solve |
| `coercive_solve_correct` | Theorem | Theorem coercive_solve_correct |
| `sum_ns_sq_zero` | Lemma | Lemma sum_ns_sq_zero |
| `coercive_solve_unique` | Theorem | Theorem coercive_solve_unique |
| `skew_mat` | Definition | Definition skew_mat |
| `skew_mat_quad_zero` | Lemma | Lemma skew_mat_quad_zero |
| `weighted_norm` | Definition | Definition weighted_norm |
| `weighted_norm_nonneg` | Lemma | Lemma weighted_norm_nonneg |
| `cn_gen_matrix` | Definition | Definition cn_gen_matrix |
| `cn_gen_matrix_coercive` | Lemma | Lemma cn_gen_matrix_coercive |
| `cn_gen_mid` | Definition | Definition cn_gen_mid |
| `cn_gen_step` | Definition | Definition cn_gen_step |
| `cn_gen_traj` | Fixpoint | Fixpoint cn_gen_traj |
| `cn_gen_midpoint_ode_spec` | Theorem | Theorem cn_gen_midpoint_ode_spec |
| `cn_gen_energy_equality` | Theorem | Theorem cn_gen_energy_equality |
| `L_adv` | Definition | Definition L_adv |
| `L_adv_skew` | Lemma | Lemma L_adv_skew |
| `L_adv_consistency` | Lemma | Lemma L_adv_consistency |
| `cn_cayley_mid` | Definition | Definition cn_cayley_mid |
| `cn_cayley_step` | Definition | Definition cn_cayley_step |
| `cn_cayley_traj` | Definition | Definition cn_cayley_traj |
| `cn_cayley_traj_S` | Lemma | Lemma cn_cayley_traj_S |
| `weighted_norm_wgt_eq_enstrophy` | Lemma | Lemma weighted_norm_wgt_eq_enstrophy |
| `cn_cayley_energy_equality` | Theorem | Theorem cn_cayley_energy_equality |
| `cn_cayley_unconditional_apriori` | Theorem | Theorem cn_cayley_unconditional_apriori |
| `cn_cayley_beats_euler_instability` | Theorem | Theorem cn_cayley_beats_euler_instability |
| `cn_cayley_telescope` | Lemma | Lemma cn_cayley_telescope |
| `cn_cayley_integrated_enstrophy_and_markov` | Theorem | Theorem cn_cayley_integrated_enstrophy_and_markov |
| `L_vort2d` | Definition | Definition L_vort2d |
| `L_vort2d_skew` | Lemma | Lemma L_vort2d_skew |
| `L_vort2d_consistency` | Lemma | Lemma L_vort2d_consistency |
| `cn_vort2d_mid` | Definition | Definition cn_vort2d_mid |
| `cn_vort2d_step` | Definition | Definition cn_vort2d_step |
| `cn_vort2d_traj` | Definition | Definition cn_vort2d_traj |
| `cn_vort2d_traj_S` | Lemma | Lemma cn_vort2d_traj_S |
| `cn_vort2d_unconditional_enstrophy` | Theorem | Theorem cn_vort2d_unconditional_enstrophy |
| `geometric_galerkin_cayley_ns_synthesis` | Theorem | Theorem geometric_galerkin_cayley_ns_synthesis |

**Key lemmas (deep):**

- **`incomp3_two_orthogonal_polarizations`** - В паре с leray2_properties, leray3_properties и incomp2_iff_streamfunction устанавливает над Q точную размерностную развилку несжимаемости: 1 скалярная степень свободы (функция тока) на волновой вектор в 2D против 2 взаимно ортогональных рациональных поляризаций pol3_e1, pol3_e2 в 3D. _(leray-projector, helmholtz-decomposition, polarizations, navier-stokes, 0-axioms)_
- **`b2d_stretch_vanishes_general`** - Геометрически выводит тождественное равенство нулю производства энстрофии при произвольном числе мод K и любом списке волновых векторов в Z^2 \ {0} (в паре с bvort2d_enstrophy_and_energy_conserving, мостом pyth5_2d_traj_regular и 3D-контрастом geo3d_conserves_energy_but_stretches_enstrophy). _(2d-navier-stokes, kraichnan-triads, enstrophy, vortex-stretching, 0-axioms)_
- **`small_data_forward_triad_trap_invariant`** - Через точное тождество простых дробей partial_fraction_convolution_exact доказывает triad_selected_le_forcing_in_region при отборе прямых триад l + m = k и замыкает глобальную инвариантность 3D-области малых данных \|a_k\| <= nu/(C_B k) без внешних гипотез на нелинейный член. _(3d-small-data, triad-selection, invariant-region, harmonic-numbers, 0-axioms)_
- **`coercive_solve_correct`** - Доказывает через сохранение строгой коэрцитивности дополнением Шура (schur_last_coercive) точность и единственность (coercive_solve_unique) всюду определённого беспивотного рационального решателя K x K линейных систем. _(schur-complement, coercive-matrices, linear-solver, constructive-Q, 0-axioms)_
- **`cn_cayley_energy_equality`** - Доказывает точное дискретное равенство энергии Лере–Хопфа E(a^{n+1}) + 2 nu dt Omega(mid) == E(a^n) для всех dt >= 0 и всех K без дефекта явного Эйлера (cn_cayley_beats_euler_instability), выводя равномерную меру Маркова cn_cayley_integrated_enstrophy_and_markov и 2D-вихревой баланс cn_vort2d_unconditional_enstrophy. _(crank-nicolson, cayley-transform, leray-hopf-energy, markov-inequality, 0-axioms)_

**Uniqueness - score 4 (synthesis+observation).** Бескорневая рациональная геометризация 2D/3D проекторов Лере, вывод stretch_2D == 0 при любом K, замыкание триадного отбора l+m=k в 3D-ловушке малых данных и беспивотный коэрцитивный интегратор Кранка–Николсона–Кэли с точным равенством энергии при всех dt >= 0 за 0 аксиом.
> _Caveat:_ Открытая проблема тысячелетия (безусловная 3D-регулярность при больших начальных данных и полных обратных триадах), континуальный предел K -> infty, dt -> 0 в пространствах Соболева и пустота сингулярного множества строго и явно отделены от доказанного конечного ядра. [Сверка 04.12.2026: в утверждении small_data_forward_triad_trap_invariant размерности нет (скалярные амплитуды, номер моды из nat, прямые триады); прежнее имя small_data_3d_triad_global_regularity обещало больше утверждения; теорема переименована по слову автора 04.12.2026.] [Сверка с литературой 04.12.2026, список 27: Л17 — исход Б (найдена близкая машинная запись, отличие названо в списке).]

---

## #2139 - `src/navier_stokes/GalerkinAdvection.v` - score 2 (methods)

**Galerkin Modal Advection over Q: Skew-Symmetry Diagnosis, Energy Rate, and Euler Step**

- **Topic.** Shows that couplings antisymmetric in (l, m) — including B_coeff of GalerkinSystem.v — make every mode's nonlinear term identically zero (nl_mode_zero, grhs_formal_is_viscous). Introduces (k, m)-antisymmetrization adv T, proves exact cubic energy cancellation sum_k a_k nl_k = 0 alongside nonzero two-mode transfer, and derives the algebraic energy rate -2 nu Omega and exact one-step Euler energy identity.
- **Role.** Diagnoses the degenerate coupling symmetry of GalerkinSystem.v and supplies explicit-Euler trajectory definitions and step-energy identities for GalerkinEnergyEstimate.v and GalerkinEnstrophyRegion.v.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction, navier_stokes.GalerkinSystem
- **E/R/R.** _Elements:_ Rational modal amplitudes a : nat -> Q for modes k < K, raw couplings T, viscosity nu, and step dt. _Roles:_ Modal nonlinearity nl, transporting coupling adv T, right-hand side grhs, Euler step gstep, and trajectory gtraj. _Rules:_ Antisymmetry in (l, m) zeroes every mode; antisymmetry in (k, m) preserves inter-mode transport while cancelling cubic energy work. _P4:_ Evolution is the state gtraj after n finite steps over Q, and energy rate is a finite sum rather than a derivative.
- **Classical counterpart.** Galerkin ODE da_k/dt = -nu k^2 a_k + B_k(a,a) with skew-symmetric advection; here discrete explicit Euler over Q without continuum derivatives.
- **Tags.** navier-stokes, galerkin, advection, energy-conservation, 0-axioms
- **Notes.** Фактический счёт: 23 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 31 объявлений Closed under the global context. Явно фиксирует вырождение B_coeff из GalerkinSystem.v: из-за антисимметрии по (l, m) сумма inner_double_sum тождественно равна нулю в каждой моде. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (31):**

| name | kind | role |
|---|---|---|
| `nl` | Definition | квадратичный нелинейный член моды k по двойной сумме с тензором B |
| `nl_zero_coupling` | Lemma | зануление нелинейного члена при нулевом тензоре связи |
| `antisym_quadratic_form_zero` | Lemma | равенство нулю конечной квадратичной формы с кососимметричной матрицей |
| `lm_antisym_nl_zero` | Lemma | зануление nl каждой моды при антисимметризации по (l, m) |
| `nl_Bcoeff_is_inner` | Lemma | совпадение nl B_coeff с суммой inner_double_sum из GalerkinSystem.v |
| `nl_mode_zero` | Lemma | тождественное равенство нулю inner_double_sum в каждой моде для NSCoupling |
| `adv` | Definition | антисимметризация сырого тензора связи по индексам (k, m) |
| `adv_antisym` | Lemma | кососимметричность adv T по первому и третьему индексам |
| `sum_ns_sub` | Lemma | линейность конечной суммы sum_Q_ns относительно вычитания |
| `sum3_rev` | Lemma | перестановка внешних индексов k и m в тройной сумме |
| `sum3_sub` | Lemma | разбиение тройной суммы разности на разность тройных сумм |
| `adv_energy_zero` | Theorem | равенство нулю кубической суммы энергии с adv T для любого сырого тензора |
| `raw_coupling_adv_energy_zero` | Corollary | сохранение энергии нелинейным членом adv B_raw для любой NSCoupling |
| `T_pair` | Definition | двухмодовый сырой тензор с единственной компонентой T 0 0 1 = 1 |
| `adv_pair_nl` | Lemma | явный вид двухмодового переноса da_0 = a_0 a_1 и da_1 = -a_0^2 |
| `a_unit` | Definition | единичное модальное состояние на всех модах |
| `adv_nl_nonzero` | Lemma | ненулевые компоненты переноса adv T_pair на единичном состоянии |
| `wgt` | Definition | диссипативный вес моды (k + 1)^2 в Q |
| `wgt_pos` | Lemma | строгая положительность веса wgt k |
| `grhs` | Definition | правая часть Галёркина моды k из вязкости и нелинейности |
| `gstep` | Definition | один шаг явной схемы Эйлера для амплитуд Галёркина |
| `gtraj` | Fixpoint | состояние системы Галёркина после n шагов Эйлера |
| `gtraj_S` | Lemma | раскрытие шага S n траектории gtraj через gstep |
| `grhs_formal_is_viscous` | Lemma | вырождение правой части с B_coeff в чисто вязкий член |
| `gstep_zero_coupling` | Lemma | умножение моды на 1 - dt * nu * wgt k без нелинейной связи |
| `galerkin_energy_rate` | Theorem | вывод скорости энергии -2 * nu * modal_enstrophy вдоль grhs с adv T |
| `galerkin_energy_rate_nonpos` | Corollary | неположительность скорости энергии при nu >= 0 |
| `galerkin_inviscid_energy_rate` | Corollary | нулевая скорость энергии при нулевой вязкости nu = 0 |
| `energy_step_identity` | Lemma | точное квадратичное разложение модальной энергии при сдвиге a + dt * F |
| `galerkin_step_energy` | Theorem | точное энергетическое тождество одного явного шага Эйлера с adv T |
| `galerkin_transfer_example` | Lemma | расчёт невязкого шага на двух модах с ростом энергии с 1 до 5/4 из-за O(dt^2) |

**Key lemmas (deep):**

- **`grhs_formal_is_viscous`** - Для любых nsc : NSCoupling, nu, K, a, k доказывает grhs nu B_coeff K a k == - nu * wgt k * a k, вскрывая полное зануление нелинейности в GalerkinSystem.v из-за антисимметрии B_coeff по (l, m). _(audit-diagnosis, galerkin-coupling, 0-axioms)_
- **`adv_energy_zero`** - Для произвольного сырого тензора T (без оценок роста), числа мод K и вектора a доказывает sum_Q_ns (fun k => a k * nl (adv T) K a k) K == 0 перестановкой внешних индексов тройной суммы. _(energy-conservation, skew-symmetry, 0-axioms)_
- **`galerkin_step_energy`** - Для любых nu, T, K, dt и a выводит точное тождество шага modal_energy K (gstep nu (adv T) K dt a) == modal_energy K a - 2 * nu * dt * modal_enstrophy K a + (1#2) * dt^2 * sum_k (grhs_k)^2. _(explicit-euler, step-identity, 0-axioms)_

**Uniqueness - score 2 (methods).** Конструктивный разбор различия между антисимметрией по (l, m) и по (k, m) в конечных суммах Галёркина над Q с выводом точного энергетического баланса явного шага Эйлера.
> _Caveat:_ Модель чисто алгебраическая на конечных рациональных векторах: реальная проекция конвективного члена (u · ∇)u на бездивергентный базис, давление и непрерывное время не формализованы.

---

## #2140 - `src/navier_stokes/GalerkinEnergyEstimate.v` - score 3 (new-framing)

**A Priori Energy Stability for Explicit-Euler Galerkin Trajectories over Q**

- **Topic.** Proves that energy_decreasing fails on arbitrary sequences and unconstrained Euler steps (galerkin_euler_energy_can_grow), then establishes l2 bounds on grhs and an inductive a priori energy bound E(n) <= E(0) under 2 dt nu K^2 <= 1 and 4 dt M^2 K^3 E(a0) <= nu. Also discharges energy_decreasing for formal B_coeff trajectories and ResolutionRegularity.euler_evolve.
- **Role.** Connects GalerkinAdvection.v with EnergyEstimate.v and ResolutionRegularity.v by proving explicit step-size regimes guaranteeing energy_decreasing.
- **Counts.** Qed 30 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction, navier_stokes.GalerkinSystem, navier_stokes.EnergyEstimate, navier_stokes.GalerkinAdvection, navier_stokes.ResolutionRegularity
- **E/R/R.** _Elements:_ Modal states a0 over K modes, coupling bound M, viscosity nu, step dt, and step index n. _Roles:_ Predicate energy_conserving as zero nonlinear work, O(dt^2) term as scheme cost, and upfront dt bounds as stability regime. _Rules:_ While E(a) <= E0, linear CFL and quadratic step bounds make viscous dissipation dominate O(dt^2) error, preserving E <= E0 by induction. _P4:_ Energy boundedness holds at every finite step n over Q without continuum time or K-uniform limits.
- **Classical counterpart.** Leray/Galerkin a priori energy bound E(t) <= E(0); here proved for explicit-Euler trajectories over Q under K-dependent linear and quadratic step bounds.
- **Tags.** navier-stokes, galerkin, energy-estimate, cfl-condition, 0-axioms
- **Notes.** Фактический счёт: 30 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 32 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (32):**

| name | kind | role |
|---|---|---|
| `u_grow` | Definition | линейно растущий временной ряд для опровержения безусловной оценки энергии |
| `energy_bound_needs_premise` | Lemma | опровержение оценки E(n) <= E(0) на произвольных рядах без посылок |
| `u_grow_not_decreasing` | Lemma | нарушение предиката energy_decreasing на ряде u_grow |
| `energy_conserving` | Definition | равенство нулю кубической работы нелинейного члена на всех состояниях |
| `adv_energy_conserving` | Lemma | выполнение energy_conserving для антисимметризованной связи adv T |
| `formal_energy_conserving` | Lemma | тривиальное выполнение energy_conserving для вырожденного B_coeff |
| `conserving_energy_rate` | Theorem | скорость энергии -2 * nu * modal_enstrophy для энергосохраняющей связи |
| `conserving_step_energy` | Theorem | энергетическое тождество шага Эйлера для энергосохраняющей связи |
| `conserving_step_energy_le` | Corollary | локальное условие на шаг dt для невозрастания энергии за один шаг |
| `galerkin_euler_energy_can_grow` | Lemma | строгий рост энергии за шаг Эйлера при нарушении малости dt |
| `galerkin_traj_energy_bounded` | Theorem | убывание энергии вдоль траектории при поточечном условии на орбите |
| `qmul_le_l` | Lemma | умножение рационального неравенства слева на неотрицательный множитель |
| `inject_nat_S_ns` | Lemma | разложение inject_Z (Z.of_nat (S n)) в сумму с единицей |
| `inject_nat_nonneg_ns` | Lemma | неотрицательность рационального вложения натурального числа |
| `sum_ns_constant` | Lemma | сумма константы c длины n как произведение n * c |
| `sum_ns_abs_le` | Lemma | неравенство треугольника для модуля суммы sum_Q_ns |
| `Qabs_mult_le_half_squares` | Lemma | оценка модуля произведения полусуммой квадратов сомножителей |
| `sq_le_of_abs_le` | Lemma | оценка квадрата числа квадратом мажоранты его модуля |
| `sq_add_bound` | Lemma | оценка квадрата суммы удвоенной суммой квадратов |
| `double_sum_sq_eval` | Lemma | свёртывание двойной суммы c * (a_l^2 + a_m^2) к однократной сумме квадратов |
| `nl_bound` | Lemma | оценка модуля nl_k через границу связи M, число мод K и сумму квадратов |
| `wgt_ge_1` | Lemma | нижняя оценка единицей веса моды wgt k |
| `wgt_le_K2` | Lemma | верхняя оценка веса wgt k величиной K^2 при k < K |
| `rhs_sq_sum_bound` | Lemma | оценка суммы квадратов правых частей через энстрофию и квадрат энергии |
| `small_step_energy_le` | Lemma | невозрастание энергии за один шаг при E(a) <= E0 и двух условиях на dt |
| `galerkin_traj_energy_apriori` | Theorem | априорное убывание и оценка E(n) <= E(0) на всей траектории Галёркина |
| `adv_traj_energy_apriori` | Corollary | априорная оценка E(n) <= E(0) для траектории со связью adv T |
| `sq_contract` | Lemma | сжатие квадрата числа при умножении на 1 - c при c из [0, 1] |
| `formal_traj_energy_decreasing` | Theorem | убывание энергии формальной системы с B_coeff при линейном условии CFL |
| `visc_factor` | Lemma | принадлежность отрезку [0, 1] вязкого множителя при nu * K^2 <= N |
| `viscous_euler_energy_decreasing` | Theorem | доказательство energy_decreasing для ломаной euler_evolve из ResolutionRegularity.v |
| `viscous_euler_energy_bounded` | Corollary | оценка энергии ломаной euler_evolve начальной энергией на любом шаге |

**Key lemmas (deep):**

- **`galerkin_euler_energy_can_grow`** - Без внешних посылок предъявляет режим (nu = 1#100, dt = 1, K = 2, adv T_pair, a_unit), где modal_energy 2 a_unit < modal_energy 2 (gstep ...), опровергая безусловную устойчивость явной схемы. _(counterexample, cfl-necessity, 0-axioms)_
- **`galerkin_traj_energy_apriori`** - При посылках energy_conserving B K, 0 <= nu, 0 <= dt, \|B k l m\| <= M на модах < K, 2 * dt * nu * K^2 <= 1 и 4 * dt * M^2 * K^3 * modal_energy K a0 <= nu индукцией доказывает energy_decreasing и E(n) <= E(0) для всех n. _(apriori-estimate, nonlinear-stability, 0-axioms)_
- **`viscous_euler_energy_decreasing`** - При условиях 0 <= nu, 0 < N и nu * K^2 <= N закрывает посылку energy_decreasing K для траектории ResolutionRegularity.euler_evolve nu K N. _(cross-module-bridge, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Замыкает условные энергетические теоремы из EnergyEstimate.v и ResolutionRegularity.v явным нелинейным априорным режимом устойчивости шага Эйлера над Q и контрпримерами на необходимость условий малости шага.
> _Caveat:_ Ограничение 4 * dt * M^2 * K^3 * E(a0) <= nu зависит от числа мод K и начальной энергии (при росте K допустимый шаг dt стремится к нулю), поэтому равномерной по K оценки Лере–Хопфа здесь нет.

---

## #2141 - `src/navier_stokes/GalerkinEnstrophyRegion.v` - score 3 (new-framing)

**Galerkin Enstrophy Balance, Zero-Stretching Triad Regularity, and Invariant Region Step**

- **Topic.** Defines nonlinear enstrophy production stretch, proves the step enstrophy identity, constructs a 3-mode energy- and enstrophy-conserving triad Btri (-5, 8, -3), and proves simultaneous a priori energy and enstrophy bounds (discharging full_regularity_2d) when stretch == 0. Also proves step/trajectory invariance of |a_k| <= A_inv(nu)/k under conditional damping bounds and constructs ex_coupling showing InvariantRegion.forcing_in_region fails to bound mode_forcing.
- **Role.** Synthesizes and audits GalerkinAdvection.v, GalerkinEnergyEstimate.v, EnergyEstimate.v, Vorticity.v, TriadicInteraction.v, and InvariantRegion.v.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, QArith.Qabs, Lia, ZArith, Lqa; ToS: analysis.GridFunction, GalerkinSystem, EnergyEstimate, TriadicInteraction, InvariantRegion, GalerkinAdvection, GalerkinEnergyEstimate, Vorticity
- **E/R/R.** _Elements:_ Modal states over K modes, weights w_k = (k+1)^2, triad tensor Btri, and counterexample NSCoupling ex_coupling. _Roles:_ Quantity stretch as enstrophy production, palinstrophy as dissipation, in_region as invariant cone, and Btri / ex_coupling as witnesses. _Rules:_ Zero stretching lets palinstrophy absorb O(dt^2) step error; boundary damping \|Nl_k\| <= nu k A_inv(nu) with CFL preserves \|a_k\| <= A_inv(nu)/k. _P4:_ Regularity means bounded energy/enstrophy or region membership at every finite step n without spatial dimension or PDE limits.
- **Classical counterpart.** 2D Navier-Stokes enstrophy dissipation (zero vortex stretching) and invariant modal cones \|a_k\| <= A/k; here discrete Euler trajectory theorems over Q plus an audit counterexample for InvariantRegion.v.
- **Tags.** navier-stokes, enstrophy, vortex-stretching, invariant-region, 0-axioms
- **Notes.** Фактический счёт: 22 Qed + 1 Defined (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 30 объявлений Closed under the global context. 22 Qed и 1 Defined (ex_coupling для вычисления vm_compute в forcing_in_region_not_a_bound). Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (30):**

| name | kind | role |
|---|---|---|
| `stretching_2d_is_literal_zero` | Lemma | равенство буквальному нулю константы Vorticity.stretching_2d по определению |
| `stretch` | Definition | нелинейное производство энстрофии вдоль модального состояния |
| `galerkin_enstrophy_rate` | Theorem | скорость энстрофии вдоль grhs как -2 * nu * palinstrophy + stretch |
| `no_stretching_enstrophy_rate` | Corollary | чисто диссипативная скорость энстрофии при нулевом вытяжении |
| `enstrophy_step_identity` | Lemma | квадратичное тождество модальной энстрофии на сдвиге a + dt * F |
| `galerkin_step_enstrophy` | Theorem | точное тождество изменения энстрофии за один шаг Эйлера |
| `no_stretching_step_enstrophy_le` | Corollary | локальное условие невозрастания энстрофии за шаг без вытяжения |
| `a_pm` | Definition | знакопеременное двухмодовое состояние (1, -1) |
| `pair_stretching_values` | Lemma | значения вытяжения -3 и +3 для связи adv T_pair |
| `Btri` | Definition | трёхмодовая триада с коэффициентами (-5, 8, -3) по разностям весов (1, 4, 9) |
| `Btri_nl` | Lemma | квадратичные формулы компонент нелинейности для триады Btri |
| `Btri_energy_conserving` | Lemma | сохранение энергии трёхмодовой триадой Btri |
| `Btri_no_stretching` | Lemma | нулевое производство энстрофии на любом состоянии для триады Btri |
| `Btri_bound` | Lemma | равномерная оценка модуля коэффициентов Btri числом 8 |
| `rhs_wsq_sum_bound` | Lemma | оценка взвешенной суммы квадратов grhs через палинстрофию и квадрат энергии |
| `small_step_enstrophy_le` | Lemma | невозрастание энстрофии за шаг при stretch == 0 и малом dt |
| `no_stretching_traj_apriori` | Theorem | априорное убывание энергии и энстрофии на всей траектории без вытяжения |
| `triad_traj_regular` | Corollary | дискретная регулярность энергии и энстрофии для триады Btri при малом шаге |
| `gstep_gen` | Definition | шаг Эйлера с произвольным нелинейным членом Nl в нумерации InvariantRegion.v |
| `giter` | Fixpoint | траектория обобщённого шага gstep_gen за n итераций |
| `region_invariant_step` | Theorem | сохранение области \|a_k\| <= A_inv(nu)/k за шаг при оценке Nl граничным затуханием |
| `region_invariant_iter` | Theorem | условное удержание всей траектории giter в инвариантной области |
| `region_iter_mode_enstrophy` | Corollary | оценка A_inv(nu)^2 вклада каждой моды в энстрофию вдоль траектории в области |
| `formal_region_invariant` | Corollary | сохранение инвариантной области для формальной системы с нулевым B_coeff |
| `B_ex` | Definition | сырой тензор без отбора триад для построения контрпримера |
| `B_ex_bound` | Lemma | линейная оценка антисимметризованного B_ex для аксиом NSCoupling |
| `ex_coupling` | Definition | экземпляр NSCoupling на основе B_ex в прозрачном режиме Defined |
| `a_ex` | Definition | модальное состояние с амплитудами 1 и 1/2 на первых двух модах |
| `a_ex_in_region` | Lemma | принадлежность состояния a_ex инвариантной области при nu = 1, K = 3 |
| `forcing_in_region_not_a_bound` | Lemma | расхождение между forcing_in_region = 0 и реальной мажорантой mode_forcing = 1 |

**Key lemmas (deep):**

- **`no_stretching_traj_apriori`** - При посылках energy_conserving B K, (forall a, stretch B K a == 0), 0 <= nu, 0 <= dt, \|B k l m\| <= M, 2 * dt * nu * K^2 <= 1 и 4 * dt * M^2 * K^3 * K^2 * E(a0) <= nu доказывает убывание энергии и энстрофии, закрывая посылки full_regularity_2d. _(enstrophy-estimate, zero-stretching, 0-axioms)_
- **`Btri_no_stretching`** - Для трёхмодовой триады Btri (-5, 8, -3) без дополнительных посылок доказывает forall a, stretch Btri 3 a == 0 при одновременном сохранении энергии. _(triad-interaction, enstrophy-conservation, 0-axioms)_
- **`region_invariant_iter`** - При 0 < nu, 0 <= dt, dt * nu * K^2 <= 1, in_region nu K a0 и условной оценке \|Nl b k\| <= boundary_damping nu k внутри области доказывает in_region nu K (giter nu dt Nl a0 n) для всех n. _(invariant-region, conditional-regularity, 0-axioms)_
- **`forcing_in_region_not_a_bound`** - Строит запись ex_coupling : NSCoupling и состояние a_ex в области, где @forcing_in_region ex_coupling 1 1 == 0 при @mode_forcing ex_coupling 1 3 a_ex == 1, опровергая достаточность аксиом NSCoupling без отбора триад. _(audit-counterexample, triad-selection, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Соединяет дискретный баланс энстрофии без вытяжения (со свидетелем Btri) и условную инвариантность области с точным внутренним аудитом Vorticity.v и InvariantRegion.v.
> _Caveat:_ Размерность пространства и отбор волновых векторов k = l + m не формализованы; шаг зависит от K, а инвариантность области условна по оценке нелинейности.

