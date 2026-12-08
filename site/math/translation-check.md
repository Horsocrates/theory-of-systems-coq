# Сверка перевода раздела /math/

Собирает `node tools/math/translation-check.cjs` в копии сайта (последний прогон — 2026-12-08, хранилище на `4dae6f5`); руками
не править. Слово автора 08.12.2026: «проверяй по переводу». Строй английских страниц — тот же, что у русских
(основа — русский текст); здесь сверено, совпадает ли и содержание по именам.

## Строй

- Страниц ветки (без базы /math/db/): русских 206, английских 206, в паре 206. Русских без пары нет.
- Строки интерфейса генератора (render.cjs): русских 106, английских 106 — совпадают.
- Меню раздела (content/math/menu.json): пунктов 209 — у всех английская подпись и адрес.

## Имена в обратных кавычках

Различаются 130 пар из 206: глав тома 87 (только в русском — 2280 имён, только в
английском — 159), страниц направлений и тем 43 (только в русском — 2049, только в английском —
126). Страницы направлений и тем собраны из глав тома и повторяют их расхождения:
править нужно главы, страницы тем подхватят правку при сборке (`topics.cjs build`).

«Только в русском» — английский текст неполон: глава переведена с более раннего русского текста. «Только в
английском» — имени нет в русском тексте: прежнее имя, которое формализация с тех пор переименовала, или место,
которое русский текст после вычитки называет иначе; такие места проверять первыми.

### По частям тома

| Часть | глав с расхождением | только в русском | только в английском |
|---|---:|---:|---:|
| 01 Перво-различие и законы логики | 7 | 154 | 13 |
| 02 Натуральные числа | 5 | 125 | 8 |
| 03 От натуральных к рациональным | 4 | 78 | 0 |
| 04 Процессные действительные числа | 6 | 85 | 4 |
| 05 Топология и анализ процессов | 7 | 108 | 17 |
| 06 Меры и интегрирование | 6 | 212 | 17 |
| 07 Гармонический анализ | 5 | 227 | 23 |
| 08 Обыкновенные дифференциальные уравнения | 5 | 203 | 5 |
| 09 Уравнения в частных производных | 5 | 188 | 3 |
| 10 Теория множеств без аксиомы выбора | 6 | 195 | 20 |
| 11 Алгебра, поля, Галуа | 6 | 215 | 6 |
| 12 Геометрия, многообразия, группы Ли | 6 | 181 | 5 |
| 13 Дзета-функция и теория чисел | 7 | 155 | 17 |
| 14 Категория систем | 6 | 139 | 18 |
| 18 Процессная иерархия | 3 | 7 | 0 |
| 20 Заключительный синтез | 3 | 8 | 3 |

### Главы тома

#### 01 Перво-различие и законы логики/01 Первоначало A = ∃

Английская глава: `math/Volume/01 First Distinction and Laws of Logic/01 First Principle A Equals Exists.md`.

- только в английском (5): `Coq.Logic.Inhabited`, `Inhabited`, `embed`, `forget`, `inhabits`
- только в русском (6): `EmbedToForgettable`, `ForgetFunctor`, `Init.Logic`, `LevelAdj`, `every_prop_distinguishes_iff_EM`, `inhabited`

#### 01 Перво-различие и законы логики/02 Акт различия запись Distinction

Английская глава: `math/Volume/01 First Distinction and Laws of Logic/02 Act of Distinction and Its Record.md`.

- только в английском (1): `CauchyProcess`
- только в русском (12): `Axiom`, `BinarityVsTotality.v`, `CauchySeq`, `Classical_Prop`, `Distinction.v`, `DistinctionCoDefinition.v`, `L2_constructive`, `ToS_Axioms.v`, `TotalityNow.v`, `distinction_determined_by_sides`, `distinction_of_by_steps_eq`, `negative_iff_not_positive`

#### 01 Перво-различие и законы логики/03 Вывод законов логики из Distinction

Английская глава: `math/Volume/01 First Distinction and Laws of Logic/03 Deriving the Laws of Logic from Distinction.md`.

- только в английском (1): `level_depth`
- только в русском (17): `Classical_Prop`, `DistinctionCoDefinition.v`, `GroundedOrderedStructure.v`, `L4_for_sides_is_exclusivity`, `L5_as_Theorem.v`, `MetaPairStrength.v`, `ToS_Axioms.v`, `True`, `every_prop_distinguishes_iff_EM`, `exhaustive_not_from_exclusive`, `kruskal_full`, `l4_statement_gives_functional_choice`, `laws_by_own_content`, `no_infinite_level_regress`, `order_does_not_give_anti_regress`, `sides_codetermined`, `third_way_without_exhaustive`

#### 01 Перво-различие и законы логики/04 ERR онтология системы

Английская глава: `math/Volume/01 First Distinction and Laws of Logic/04 ERR Ontology of a System.md`.

- только в английском (2): `Distinction.v`, `self_application_not_self_membership`
- только в русском (57): `DistinctionCoDefinition.v`, `ERRActualization.v`, `ERRBeingAndStatus.v`, `ERRGrandTour.v`, `ERRStratification.v`, `ERRSubobjectClassifier.v`, `HasType_iff_ctx`, `IntensionalIdentity.v`, `Judgments.v`, `LevelledCriterion`, `P1_from_L1_L5`, `P1_from_L1_and_L5`, `P1_needs_L1`, `P1_needs_L5`, `PrinciplesFromLawsDerived.v`, `TransfiniteInductionLevel.v`, `complete_foundation_with_sides`, `criterion_label_never_own_level`, `err_self_application_stratified`, `err_subobject_classifier`, `every_ERRSystem_unmixed`, `exclusive_not_from_exhaustive`, `exhaustive_not_from_exclusive`, `ext_equiv`, `foundation_core_closed`, `fs_lift`, `intensional_iff_eq`, `is_well_formed_spec`, `level_label_is_free`, `level_lt_wf`, `levelled_collector_is_harmless`, `levelled_membership_no_self`, `nat_system_refs_stratified`, `no_infinite_level_regress`, `no_references_well_formed`, `no_russell_collector`, `one_position_insufficient`, `paradox_tables_not_stratified`, `paradox_tables_self_referential`, `paradox_violation`, `roles_saturated`, `rule_refers_other_rule_ill_formed`, `russell_blocked_every_level`, `russell_condition_holds_everywhere`, `russell_mixed_is_mixed`, `self_application_vs_self_membership`, `side_of_injective`, `sides_distinct`, `stratified_excludes_paradox_tables`, `stratified_no_reference_cycle`, `stratified_well_formed`, `two_cycle_not_stratified`, `two_cycle_well_formed`, `two_distinct_elements`, `two_positions_needed`, `without_exclusive_sides_may_coincide`, `without_exhaustive_sides_may_coincide`

#### 01 Перво-различие и законы логики/05 Со-определение A и ¬ A

Английская глава: `math/Volume/01 First Distinction and Laws of Logic/05 Co Definition of A and Not A.md`.

- только в английском (1): `L2`
- только в русском (17): `DistinctionCoDefinition.v`, `L2_from_codefinition`, `L4_from_codefinition`, `absent_iff_no_potential`, `absent_iff_not_codefined`, `actual_iff_potential_and_assignment`, `binarity_from_codefinition`, `codefinition_needs_exclusive`, `codefinition_needs_exhaustive`, `exclusive_not_from_exhaustive`, `exhaustive_not_from_exclusive`, `fields_iff_codefinition_and_assignment`, `negative_determined_by_positive`, `no_partial_distinction`, `positive_determined_by_negative`, `sides_distinct`, `totality_from_codefinition_iff_EM`

#### 01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса

Английская глава: `math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md`.

- только в английском (2): `P4_dissolves_russell`, `Parameter`
- только в русском (29): `BorelDeterminacy.v`, `Criterion`, `DecTotalOrder`, `GenProcess`, `L3_binarity`, `P1_no_self_membership`, `Powerset`, `RoleLimit`, `StatusMechanism.v`, `actual_on`, `crit_level_witness`, `eternalism_refuted`, `example_sixth_gains_and_loses`, `example_stage_0`, `example_stage_8`, `gen_process_never_completed`, `gen_process_stage_extends`, `l5_resolve_gen_deterministic`, `no_partial_distinction`, `only_powerset_is_role_limit`, `potential_expires`, `potential_on`, `russell_collector_escapes`, `russell_contradiction_without_P1`, `russell_requires_completed_totality`, `status_holder_changes_only_on_strict_excess`, `status_maximum_unique`, `status_reset_on_new_max`, `status_run_inv`

#### 01 Перво-различие и законы логики/07 Онтологическое ядро сквозные мотивы

Английская глава: `math/Volume/01 First Distinction and Laws of Logic/07 Ontological Core Recurring Motifs.md`.

- только в английском (1): `Core_ERR.v`
- только в русском (16): `GraphTransitionN2.v`, `L2`, `ListModes.v`, `TransfiniteInductionLevel.v`, `cayley_2_is_cayley_transform`, `classic`, `criterion_label_never_own_level`, `first_step_forgets_exactly_order`, `graph_transition_unistochastic`, `multiset_mode_cannot_see_order`, `second_step_well_defined`, `set_mode_cannot_see_multiplicity`, `sides_codetermined`, `sides_distinct`, `support_from_mult`, `two_step_transition_indivisible`

#### 02 Натуральные числа/01 Первичность единицы

Английская глава: `math/Volume/02 Natural Numbers/01 Primacy of One.md`.

- только в английском (2): `ProcessCore.v`, `one_precedes_zero_in_distinction`
- только в русском (35): `Binarity.v`, `CountingPresence.v`, `CountingSideSynthesis.v`, `DistinctionCoDefinition.v`, `DistinctionSideRole.v`, `Element`, `IndivisibleDistinction.v`, `NumberIsVolume.v`, `ProcessEquivLimit.v`, `ProcessNinePoint.v`, `Side`, `conceptual_ordering_from_counts`, `count_from_one_iff_positive`, `counts_from_one`, `distinction_count_nat`, `distinction_count_of_every_number`, `distinction_order_from_roles`, `distinction_order_is_conceptual`, `distinction_true_false`, `equiv_iff_same_limit_when_one_converges`, `exactly_one_side_holds`, `first_count_is_one`, `from_one_iff_some_present_list`, `mark_is_marked_value`, `marked_role_gt_unmarked_role`, `nine_equiv_one`, `nine_raw`, `nine_raw_lt_one`, `nines_three_modes`, `orderings_dual_pairs`, `presence_starts_at_one`, `sides_distinct`, `swap_changes_positive_of_any`, `unmark_is_unmarked_value`, `zero_is_not_a_presented_count`

#### 02 Натуральные числа/02 Счёт как длина списка различий

Английская глава: `math/Volume/02 Natural Numbers/02 Counting as Length of a List of Distinctions.md`.

- только в английском (3): `count`, `positive_nat_is_distinction`, `snoc`
- только в русском (18): `CountingPresence.v`, `CountingStages.v`, `ProcessEquivLimit.v`, `add_and_snoc_same_count`, `completed_inf_contradicts_P4_at_any_stage`, `count_induction_along_list`, `distinction_count_any`, `distinction_true_false`, `equiv_is_not_pointwise`, `every_number_but_not_all_at_once`, `from_one_iff_some_present_list`, `length_is_the_count`, `next_stage_adds_exactly_one`, `pointwise_bridge_is_compatible`, `present_at_iff`, `snoc_distinction`, `succ_count_iff_one_more_act`, `zero_is_not_a_presented_count`

#### 02 Натуральные числа/03 Иерархический путь число как уровень

Английская глава: `math/Volume/02 Natural Numbers/03 Hierarchical Path Number as Level.md`.

- только в английском (2): `level_lt`, `level_lt_successor`
- только в русском (24): `LS_is_next_level`, `LevelAscent.v`, `LevelNatIso.v`, `MetaPairStrength.v`, `Ordinal.v`, `OrdinalOrders.v`, `TransfiniteInductionLevel.v`, `UniversePolymorphism.v`, `ascent_has_no_top`, `core_level_is_peano`, `every_hierarchy_is_the_level_series`, `hierarchy_is_finite_from_below`, `level_depth_counts_from_one`, `level_depth_eq`, `level_induction_from_nat_ind`, `level_lt_LS`, `level_lt_succ`, `level_lt_wf`, `nat_induction_from_Level_ind`, `no_infinite_level_regress`, `no_universal_level`, `olt`, `ord_eq`, `zero_is_not_a_depth`

#### 02 Натуральные числа/04 Бинарный путь число как количество двоичного выбора

Английская глава: `math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md`.

- только в русском (24): `BitStringCount.v`, `DistinctionSideRole.v`, `LandauerFromP4.v`, `Level`, `RecordingFromP4.v`, `RecordingVsDeterminacy.v`, `Side_eq_dec`, `add_bit_increments_length`, `add_bit_right_increments_length`, `all_sides_nodup`, `bit_count_iff_positive`, `bitstrings_count_is_forced`, `bitstrings_of_length_count`, `empty_not_positive_count`, `every_list_has_exactly_one_record`, `exactly_one_side_holds`, `forgetting_not_actualization`, `induction_from_one_bit_misses_empty`, `nat_ind_from_one_via_bitstrings`, `nonempty_bitstring_ind_via_nat`, `one_bit_is_least_positive_count`, `positive_nat_is_bit_count`, `side_count_exactly_two`, `side_is_binary`

#### 02 Натуральные числа/05 Структурный путь число как позиция в системе

Английская глава: `math/Volume/02 Natural Numbers/05 Structural Path Number as Position in a System.md`.

- только в английском (1): `pos_number`
- только в русском (24): `FourPathsOneSeries.v`, `StatusFromERR.v`, `StructuralPath.v`, `assign_status`, `candidate_iff_positive_weight`, `find_primary`, `find_primary_spec`, `first_occupied_position_unique`, `first_position_iff_nonempty`, `four_bases_are_one`, `four_paths_one_series`, `four_ranges_coincide`, `four_steps_are_S`, `measured_role_first`, `normalized`, `normalized_first_number_one`, `number_ind_from_one`, `one_more_act_moves_all_four`, `pos_number_injective`, `pos_number_onto_positive`, `pos_number_positive`, `resolve_role_first_candidate`, `resolve_role_opt`, `sparse_first_is_5`

#### 03 От натуральных к рациональным/01 Целые числа координатная разметка

Английская глава: `math/Volume/03 From Naturals to Rationals/01 Integers Coordinate Marking.md`.

- только в русском (14): `BinNums`, `CoordinateIntegersLaws.v`, `FormalDiff_iso_Z`, `anchor_shift`, `fd_mul_rep`, `fd_mul_rep_eq`, `fd_mul_rep_opp_l`, `fd_mul_rep_opp_r`, `fd_sign_rule_from_two_flips`, `nat`, `position_from`, `position_sign`, `same_point_both_signs`, `unique_reduced_in_class`

#### 03 От натуральных к рациональным/02 Рациональные числа

Английская глава: `math/Volume/03 From Naturals to Rationals/02 Rational Numbers.md`.

- только в русском (13): `Commens`, `CommensurationQ.v`, `CountabilityQValues.v`, `Q_bijection_values`, `cm_of_to`, `cm_to_of`, `commensuration_determines_iff`, `library_value_at_zero_is_not_a_solution`, `mediant_between_Q`, `position_is_multiple_of_small_step`, `small_steps_make_unit`, `zero_parts_any_step`, `zero_parts_no_step`

#### 03 От натуральных к рациональным/03 Счётность рациональных чисел

Английская глава: `math/Volume/03 From Naturals to Rationals/03 Countability of the Rationals.md`.

- только в русском (9): `CountabilityQValues.v`, `Q_bijection_values`, `enum_QPos_bijection_coprime`, `enum_QPos_each_value_once`, `index_of_Q_Qeq`, `mediant_bezout`, `mediant_lowest_terms`, `sb_node_never_sqrt2`, `unimodular_preserved`

#### 03 От натуральных к рациональным/04 От позиции к процессу

Английская глава: `math/Volume/03 From Naturals to Rationals/04 From Position to Process.md`.

- только в русском (42): `QPhysicsProcesses.v`, `Sqrt2Processes.v`, `alg_real_proc_zero_or_apart`, `alg_root_auto_Cauchy`, `alg_root_unique_class`, `algebraic_real_subfield_closure`, `bisect_is_Cauchy`, `biv_annihilator_spec`, `cf_Cauchy_SI`, `cf_det_nonzero`, `cf_eq_sx`, `cf_gives_pos_sqrt2`, `gives_alg_root_iff_squarefree`, `gives_pos_sqrt2`, `gives_sqrt2`, `gives_sqrt2_opp`, `is_square_Q_b`, `is_square_Q_reflect`, `liouville_process_is_transcendental`, `newton_Cauchy_SI`, `newton_bisect_equiv`, `newton_cf_equiv`, `newton_gives_pos_sqrt2`, `newton_iter_eq_pell_dyadic`, `newton_quality_bound`, `newton_sqrt2_doubly_exponential`, `newton_step_eq_pell_double`, `newton_strictly_improves`, `pell_double`, `pell_square_trivial`, `pos_sqrt2_Cauchy`, `pos_sqrt2_unique`, `process_liouville_barrier`, `qp_div_diff_diag`, `qp_divides_pow_squarefree`, `qp_eval_diff_factor`, `quality_comparable`, `rational_root_monic_is_integer`, `sqrt2_bisect`, `sqrt2_bisect_Cauchy`, `sqrt2_bisect_gives_pos_sqrt2`, `sturm_theorem_complete`

#### 04 Процессные действительные числа/01 P4 бесконечность как процесс

Английская глава: `math/Volume/04 Process Real Numbers/01 P4 Infinity as Process.md`.

- только в русском (33): `P4_at_every_place`, `SL1_distinct_acts_distinct_elements`, `SL5_level_before_next`, `SequentialOrderP4.v`, `Sqrt2Processes.v`, `completed_level_is_finite`, `completed_reading_strictly_stronger`, `finite_levels_follow_from_sequential_order`, `finite_levels_imply_P4`, `finitely_many_acts_by_every_place`, `first_place_not_next`, `history`, `identity_alone_does_not_give_P4`, `l3_l4_statements_give_epsilon`, `l4_statement_gives_functional_choice`, `next_place_injective`, `no_infinite_family_at_moment`, `no_table_covers_all_functions`, `open_level_has_no_finite_listing`, `open_level_is_potential_infinity`, `pi11_negation`, `place_of_stage_counts`, `places_are_numbers`, `pos_sqrt2_Cauchy`, `pos_sqrt2_unique`, `row_generated`, `row_le_place_of`, `sequential_of_row`, `sequential_order_finite_at_moment`, `sequential_order_implies_P4`, `sequential_order_prohibits_completed_infinity`, `ungenerated_row_has_infinite_past`, `unit_row`

#### 04 Процессные действительные числа/02 RealProcess как тип

Английская глава: `math/Volume/04 Process Real Numbers/02 RealProcess as a Type.md`.

- только в английском (2): `process_fst`, `process_product`
- только в русском (8): `RealPointComplete.v`, `RefinementSqrt.v`, `Sqrt2Processes.v`, `cf_Cauchy_SI`, `newton_Cauchy_SI`, `pos_sqrt2_Cauchy`, `pos_sqrt2_unique`, `sqrt2_bisect_Cauchy`

#### 04 Процессные действительные числа/03 Точка как класс эквивалентности процессов

Английская глава: `math/Volume/04 Process Real Numbers/03 Point as Equivalence Class of Processes.md`.

- только в английском (1): `add_compat`
- только в русском (6): `RealPoint`, `RealPointComplete.v`, `RealPointMetric.v`, `inverse_implies_apart`, `invertible_iff_apart`, `nine_process_equiv_one`

#### 04 Процессные действительные числа/04 Несчётность процессов

Английская глава: `math/Volume/04 Process Real Numbers/04 Uncountability of Processes.md`.

- только в английском (1): `valid_regular`
- только в русском (5): `L4_witness`, `UnitIntervalUncountableGeneral.v`, `unit_interval_uncountable_general`, `unit_interval_uncountable_general_definite`, `unit_interval_uncountable_modulated`

#### 04 Процессные действительные числа/05 Процессный континуум

Английская глава: `math/Volume/04 Process Real Numbers/05 Process Continuum.md`.

- только в русском (9): `L3_informative`, `SDStream`, `ToS_Axioms.v`, `bin_midpoint_double_representation`, `bin_to_real_is_Cauchy_0ax`, `has_dyadic_modulus`, `no_bp_eq_extensional_section`, `real_to_sdigit_roundtrip`, `unit_interval_signed_binary_bridge`

#### 04 Процессные действительные числа/06 P4 как фильтр

Английская глава: `math/Volume/04 Process Real Numbers/06 P4 as a Filter.md`.

- только в русском (24): `CausalHistoryP4.v`, `CountabilityQValues.v`, `P4_stage_bounded`, `PlacesFromDistinction.v`, `ProcessBinReal.v`, `ProcessSignedBinary.v`, `SequentialOrderP4.v`, `Sqrt2Processes.v`, `UnitIntervalUncountableGeneral.v`, `bin_to_real_is_Cauchy_0ax`, `completed_level_is_finite`, `finite_levels_imply_P4`, `finitely_many_acts_by_every_place`, `has_dyadic_modulus`, `no_bp_eq_extensional_section`, `open_level_is_potential_infinity`, `pick_dir`, `places_are_numbers`, `real_to_sdigit_roundtrip`, `sequential_order_finite_at_moment`, `sequential_order_implies_P4`, `sequential_order_prohibits_completed_infinity`, `ungenerated_row_has_infinite_past`, `unit_interval_signed_binary_bridge`

#### 05 Топология и анализ процессов/01 Метрика на процессах

Английская глава: `math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md`.

- только в английском (1): `from`

#### 05 Топология и анализ процессов/02 Топология и компактность

Английская глава: `math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md`.

- только в английском (1): `hb_step`
- только в русском (30): `C_gap`, `C_gap_no_finite_subcover`, `Heine_Borel_lebesgue`, `QIntervalNotCompact.v`, `U_open`, `any_set_path_connected`, `bounded_seq_const_pair`, `bw_rate_is_width_ratio`, `bw_step_is_gen_step`, `cauchy_real_puncture_seals_path`, `classical_Heine_Borel_fails_over_Q`, `continuous_iff_open_preimage`, `cover_frame_bounded`, `discrete_BW_pair`, `gen_step_nested`, `gen_step_width`, `has_lebesgue_number`, `interval_compact`, `interval_gap_blocks_lip_path`, `interval_lip_path_connected`, `pow2_eventually_large`, `process_BW`, `process_path_converges`, `punctured_interval_lip_connected`, `rp_in_open_ball`, `rp_open_ball_is_open`, `three_tier_process_connectedness`, `tunnel_path_sealed_in_cauchy_reals`, `two_points_not_lip_path_connected`, `uniform_cover_has_lebesgue`

#### 05 Топология и анализ процессов/03 Непрерывность

Английская глава: `math/Volume/05 Topology and Analysis of Processes/03 Continuity.md`.

- только в английском (6): `EVT_ERR`, `EVT_idx`, `ToS_Axioms`, `ToS_Axioms.v`, `argmax`, `evt_convergence_rate`
- только в русском (14): `CantorHeineQ.v`, `EVT_ArgmaxNotCauchy.v`, `EVT_idx_majorant`, `argmax_on_grid`, `argmax_process_need_not_be_Cauchy`, `continuous_iff_open_preimage`, `evt_cauchy_compat`, `evt_lipschitz_rate`, `evt_step_halves_on_doubling`, `ivt_rate_is_width_ratio`, `open_preimage_implies_continuous`, `process_EVT`, `sup_process_cauchy`, `x_between_grid_points`

#### 05 Топология и анализ процессов/04 Производная

Английская глава: `math/Volume/05 Topology and Analysis of Processes/04 Derivative.md`.

- только в английском (2): `follows`, `udiff`
- только в русском (14): `TaylorSeries.v`, `Topology.v`, `bounded_deriv_Lipschitz_on`, `bounded_deriv_lipschitz`, `continuous_at_qeq_values`, `deriv_implies_topo_continuous`, `derivative_does_not_give_topo_continuity`, `ibp_taylor1_decomp`, `local_modulus_continuous_at`, `pos_deriv_strictly_increasing`, `taylor_convexity`, `taylor_local_min`, `topo_continuous_implies_punctured`, `zero_deriv_constant`

#### 05 Топология и анализ процессов/05 Интеграл

Английская глава: `math/Volume/05 Topology and Analysis of Processes/05 Integral.md`.

- только в английском (2): `abs_bound`, `global_bound`
- только в русском (16): `ProcessFTC.v`, `ProcessMCT.v`, `Qeq`, `ToS_Axioms.v`, `antiderivative_unique_exact`, `ftc_grid_eventually`, `ftc_integral_process_Cauchy`, `ftc_process_converges`, `ftc_product`, `integral_one_all_levels`, `integral_process_abs_bound`, `integral_process_global_bound`, `lipschitz_riemann_rate`, `process_derivative_agrees`, `riemann_interval_additivity`, `ucont_riemann_integrable`

#### 05 Топология и анализ процессов/06 Основная теорема анализа

Английская глава: `math/Volume/05 Topology and Analysis of Processes/06 Fundamental Theorem of Calculus.md`.

- только в английском (4): `EVT_idx.v`, `Proper`, `riemann_sum_sub`, `udiff_implies_bounded`
- только в русском (16): `antiderivative_unique_exact`, `ftc_error_const_exact`, `ftc_error_process_vanishes`, `ftc_grid_eventually`, `ftc_part1_variable_upper_limit`, `ftc_process_converges`, `ftc_u_substitution_affine_neg`, `nonneg_deriv_nondecreasing`, `process_equiv`, `riemann_interval_additivity`, `riemann_sum_affine_subst`, `riemann_sum_deriv_nonneg_exact`, `udiff_bounded_deriv_lipschitz`, `udiff_bounded_on`, `udiff_walk_endpoint_value`, `zero_deriv_constant`

#### 05 Топология и анализ процессов/07 Теорема Фубини на процессах

Английская глава: `math/Volume/05 Topology and Analysis of Processes/07 Fubini Theorem on Processes.md`.

- только в английском (1): `Fubini.v`
- только в русском (18): `ProcessFubiniGeneral.v`, `ProcessRiemannComplete.v`, `RealPoint`, `continuous_fubini_process_theorem`, `fubini_2d_joint_cauchy`, `fubini_iterated_eq`, `fubini_rectangle_nested`, `integral_2d_perm`, `l1_cauchy_integral_cauchy`, `l1_convergence_alone_is_not_enough`, `l1_convergence_integral`, `mono_bounded_is_cauchy`, `nested_xy_eq_iterated`, `nested_yx_eq_iterated`, `q_sum_swap`, `rect_grid_coarse_vs_fine`, `step_integral`, `ucont_2d_on`

#### 06 Меры и интегрирование/01 Мера как процесс приписывания

Английская глава: `math/Volume/06 Measure and Integration/01 Measure as a Process of Assignment.md`.

- только в английском (1): `measurable_at`
- только в русском (19): `ProcessConvergenceTheorems.v`, `ProcessMeasureIntervals.v`, `ProcessMeasureWeakKonig.v`, `ProcessNullCovers.v`, `cantor_null`, `distinguishable`, `dominated_almost_uniform_convergence`, `finite_cover_length_lower_bound`, `finitely_distinguishable`, `measure_finite_additive_chain`, `measure_process_converges`, `measure_process_rate`, `pointwise_dominated_not_enough`, `prefix_cover_q_sum_lower_bound`, `process_dct_lebesgue`, `q_measure`, `rationals_covering_process`, `segment_rationals_not_finitely_distinguishable`, `segment_rationals_null`

#### 06 Меры и интегрирование/02 Мера Лебега на процессном континууме

Английская глава: `math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum.md`.

- только в английском (2): `ProcessMeasureTheory.v`, `q_measure_additive`
- только в русском (51): `CauchySeq`, `DC`, `L3_statement`, `L4_witness`, `LeftmostPrefix`, `Measure_Fan_Neg`, `MonotoneConvergence.v`, `ProcessMeasureIntervals.v`, `ProcessMeasureWeakKonig.v`, `ProcessNullCovers.v`, `UC_bool`, `WKL`, `WWKL`, `cantor_covering_process`, `cantor_not_enumerable_and_null`, `cantor_null`, `cantor_point_in_cantor`, `cantor_points_distinct`, `cantor_points_not_enumerable`, `cantor_stage_count`, `cantor_stage_total`, `continuum_measure_triad_and_wkl_synthesis`, `countable_null`, `dd_implies_uc_bool`, `em_bin_rep_wwkl_iff_segment_not_null`, `em_uc_bool_proves_wkl`, `em_uc_bool_segment_not_null`, `em_wwkl_iff_coded_segment_not_null`, `finite_cover_length_lower_bound`, `hb_open_implies_segment_not_null`, `in_cantor`, `mct_inc_least`, `mct_inc_upper_bound`, `measure_fan_iff_coded_segment_not_null`, `measure_finite_additive_chain`, `measure_process_additive_equiv`, `measure_process_additive_upto_point`, `measure_scaling_nonneg`, `measure_shift_general`, `null_set`, `rationals_covering_process`, `rationals_null`, `segment_not_null_iff_non_singular_cover`, `segment_rationals_null`, `short_cover_amplifies_to_null_01`, `singular_tree_yields_null_coded_segment`, `stage_nested`, `tree_dead_plus_surviving_eq_1`, `wkl_implies_segment_not_null`, `wkl_implies_wwkl`, `wwkl_implies_segment_not_null`

#### 06 Меры и интегрирование/03 Измеримые функции и интеграл Лебега

Английская глава: `math/Volume/06 Measure and Integration/03 Measurable Functions and the Lebesgue Integral.md`.

- только в английском (6): `ProcessMeasureTheory.v`, `l1_constant_integral`, `l1_equiv`, `l1_integral_approx`, `measurable_at`, `step_to_l1`
- только в русском (41): `L1On`, `Measure.v`, `ProcessL1Integrable.v`, `ProcessLebesgueHaarRadonNikodym.v`, `ProcessMeasureIntervals.v`, `distinguishable`, `dyadic_sf`, `dyadic_sf_norm_minimal`, `id_on_01`, `id_on_01_integral_exact`, `integral_bounds`, `l1_close`, `l1_integral_cauchy_aligned`, `l1_on_add`, `l1_on_add_compat`, `l1_on_equiv`, `l1_on_equiv_equivalence`, `l1_on_equiv_integral`, `l1_on_integral_is_Cauchy`, `l1_on_riesz_fischer_complete`, `l1_on_scale`, `l1_on_scale_compat`, `l1_process_integral_unbounded`, `lebesgue_step_agrees`, `lower_upper_bound`, `on_integral`, `on_integral_add`, `on_integral_scale`, `one_not_equiv_zero`, `point_differs_but_equivalent`, `series_l1`, `staircase`, `staircase_beyond_every_stage`, `step_fun_integral_scale`, `step_integral_depends_on_function`, `step_integral_monotone`, `step_riemann_equiv`, `step_to_l1_on`, `ucont_lattice_closed`, `ucont_lebesgue_eq_riemann`, `ucont_to_l1_on`

#### 06 Меры и интегрирование/04 Теоремы сходимости монотонная и мажорированная

Английская глава: `math/Volume/06 Measure and Integration/04 Convergence Theorems Monotone and Dominated.md`.

- только в русском (26): `ProcessConvergenceTheorems.v`, `ProcessLebesgueHaarRadonNikodym.v`, `almost_uniform_residual`, `beppo_levi_dyadic_iff`, `beppo_levi_nonneg_series_iff`, `beppo_levi_series_limit`, `dct_fails_on_rational_grid`, `dominated_almost_uniform_convergence`, `dominated_integral_bound_g`, `dyadic_monotone_norm_eq_integral_gap`, `enum_Q_l1`, `enum_Q_prefix_l1_zero`, `grid_dct_pointwise`, `grid_fatou`, `grid_pointwise_from_residual`, `grid_residual_from_pointwise`, `lebesgue_engine`, `lebesgue_envelope`, `nonneg_tail_norm_eq_integral_gap`, `pointwise_dominated_not_enough`, `process_dct_lebesgue`, `process_fatou_bounded_g`, `process_fatou_inf`, `process_fatou_tail`, `uniform_convergence_integral`, `uniform_is_almost_uniform`

#### 06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость

Английская глава: `math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility.md`.

- только в английском (8): `energy_split`, `l1_equiv`, `l1_integral_approx`, `parseval_iff_complete`, `parseval_iff_resid_zero`, `proj_ortho`, `step_fun_norm`, `step_to_l1`
- только в русском (34): `Closed`, `L1On`, `ProcessFiniteDim.v`, `ProcessL1Integrable.v`, `ProcessL2Orthonormal.v`, `bessel_b`, `best_approx_b`, `best_approx_one`, `cauchy_schwarz_via_lagrange`, `cs_gap_is_sum_of_squares`, `energy_split_b`, `is_Cauchy`, `l1_close`, `l1_on_add`, `l1_on_equiv_equivalence`, `l1_on_riesz_fischer_complete`, `l1_on_scale`, `l1_sq_le_N_l2_sq`, `l2_limit_coord_is_Cauchy`, `l2_polarization`, `lagrange_identity`, `on_all_indices_unsat`, `on_integral`, `parseval_iff_complete_b`, `parseval_iff_resid_zero_b`, `parseval_rot`, `parseval_std_all`, `proj_ortho_b`, `resid_norm_b`, `resid_ortho_one`, `riesz_fischer_process_form`, `rot_orthonormal`, `std_basis_on`, `step_to_l1_on`

#### 06 Меры и интегрирование/06 Операторы на L^2 самосопряжённость, спектр и мост в квантовую динамику

Английская глава: `math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md`.

- только в русском (41): `Closed`, `ProcessEulerCayleyUnification.v`, `ProcessLadderRational.v`, `ProcessOperatorFA.v`, `ProcessOperatorSpectrumEvolution.v`, `cayley_evolution_conserves_both`, `cayley_half_is_345`, `cayley_schrodinger_conserves_and_converges`, `cayley_schrodinger_quartic_l2_bound`, `cayley_step_equation`, `cayley_step_isometry`, `cayley_vs_t3_local_h6`, `cayley_vs_taylor3_rate_N4`, `commutator_canonical_rational`, `commutator_concrete_entries`, `commutator_concrete_not_scalar`, `commuting_isometric_evolution_conserves_both`, `diag_eigen_is_entry`, `diag_eigenspace_finite`, `diag_eigenvalue`, `diag_finite_rank_approx`, `diag_nonzero_value_finitely_often`, `gcommutator_canonical`, `gham_from_ladder`, `ham_rational_eigen`, `isometry_commuting_preserves_energy`, `isometry_not_energy_preserving`, `isometry_polarization`, `ladder_adjoint_factorial`, `ladder_premise_unsatisfiable`, `ladder_weights_unbounded`, `no_finite_ccr_complex`, `number_operator_rational`, `position_commutator_entry`, `position_commutator_zero_diagonal`, `q2_contraction_pow_diff_norm2`, `symmetric_without_rational_eigenvector`, `t3_rot_contraction`, `trace_commutator_concrete`, `truncated_commutator_below_top`, `truncated_commutator_top`

#### 07 Гармонический анализ/01 Ортонормированные системы и коэффициенты Фурье

Английская глава: `math/Volume/07 Harmonic Analysis/01 Orthonormal Systems and Fourier Coefficients.md`.

- только в английском (9): `bessel_general`, `best_approx_eq`, `best_approx_ge`, `best_approx_unique`, `coef_e_resid`, `energy_split`, `parseval_iff_complete`, `proj_ortho`, `resid_norm`
- только в русском (40): `ProcessL2Orthonormal.v`, `ProcessOrthogonalWalsh.v`, `ProcessOrthonormalFourier.v`, `bessel_b`, `bessel_og`, `best_approx_b`, `best_approx_eq_b`, `best_approx_eq_og`, `best_approx_unique_b`, `best_approx_unique_og`, `coef_e_resid_b`, `energy_split_b`, `full_on_parseval`, `full_on_recovers`, `gen_resid`, `on_all_indices_unsat`, `on_count_le_dim`, `parseval_3_4_from_criterion`, `parseval_iff_complete_b`, `parseval_iff_complete_og`, `parseval_iff_resid_zero_b`, `parseval_std_all`, `proj_coord_b`, `proj_ortho_b`, `resid_norm_b`, `resid_norm_og`, `resid_ortho_b`, `resid_ortho_og`, `rot_orthonormal`, `seq_inner_bilinear_symmetric`, `seq_inner_lin_l`, `seq_inner_lin_r`, `std_basis_on`, `walsh_4j_orthonormal`, `walsh_bessel`, `walsh_best_approx`, `walsh_complete`, `walsh_odd_no_rational_norm`, `walsh_parseval_divided`, `walsh_rational_norm_iff_even`

#### 07 Гармонический анализ/02 Уолш–Адамар преобразование без трансцендентностей

Английская глава: `math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals.md`.

- только в английском (1): `hgate_involution`
- только в русском (48): `CliffordField.v`, `ProcessCyclotomicFFTCompression.v`, `ProcessHadamardGateSqrt2.v`, `ProcessOrthogonalWalsh.v`, `ProcessWalshUncertainty.v`, `WalshOrthogonality.v`, `bessel_og`, `best_approx_og`, `best_approx_unique_og`, `hadamard_conjugates_X_to_Z`, `half_HH_is_identity`, `hgateR_involution`, `hgateR_isometry`, `hgateR_rows`, `hgateR_superposition`, `hgate_never_involution_over_Q`, `hgate_premise_unsat`, `hgate_sq_scale`, `mH_invol`, `parseval_iff_complete_og`, `resid_norm_og`, `resid_ortho_og`, `s2_relation_holds`, `s2_sq_half`, `seq_to_had_bijection`, `seq_to_had_eq_bitrev_gray`, `walsh_4j_orthonormal`, `walsh_bessel`, `walsh_best_approx`, `walsh_coef_is_transform`, `walsh_complete`, `walsh_donoho_stark_uncertainty`, `walsh_flat_born`, `walsh_inverse`, `walsh_linf_l1_bound`, `walsh_normalized_bessel`, `walsh_normalized_complete`, `walsh_normalized_parseval`, `walsh_og`, `walsh_parseval_divided`, `walsh_pointwise_support_bound`, `walsh_rational_norm_iff_even`, `walsh_rows_distinct`, `walsh_sequency_8_showcase`, `walsh_sequency_exact`, `walsh_uncertainty_sharp_dc`, `walsh_uncertainty_sharp_dirac`, `wval`

#### 07 Гармонический анализ/03 Тригонометрия и комплексный DFT где граница

Английская глава: `math/Volume/07 Harmonic Analysis/03 Trigonometry and Complex Dft Where the Boundary Lies.md`.

- только в русском (37): `EisensteinMUB.v`, `FourierBranchSynthesis.v`, `ProcessCyclotomicFFTCompression.v`, `ProcessDiscreteCharacters.v`, `ProcessGaussianQ.v`, `RealProcess`, `chi3_model`, `chi3_nonzero`, `chi4_model`, `chi4_nonzero`, `chi_forced_zero`, `chi_forced_zero_bounded`, `chi_w_model`, `cyclo_conj_compat`, `cyclo_conj_invol`, `cyclo_cyclic_convolution`, `cyclo_dft5_pentagonal_showcase`, `cyclo_dft_hermitian_orthogonality`, `cyclo_dft_inversion`, `cyclo_dft_plancherel`, `cyclo_geom_sum_zero`, `cyclo_instantiates_discrete_char_gen`, `cyclo_scalar_inj`, `cyclotomic_concrete_catalog`, `cyclotomic_master_spec`, `cyclotomic_palindromic`, `cyclotomic_pow2_succ`, `dft3_bilinear`, `dft3_hermitian`, `dft4_bilinear`, `dft4_hermitian`, `discrete_orthogonality_gen`, `fourier_orthogonality`, `omega_is_element`, `qi_i`, `totient_divisor_sum`, `xn_m1_squarefree`

#### 07 Гармонический анализ/04 Сходимость рядов Фурье в L2

Английская глава: `math/Volume/07 Harmonic Analysis/04 Convergence of Fourier Series in L2.md`.

- только в английском (12): `ProcessL2BesselGeneral.v`, `ProcessL2Parseval.v`, `bessel_general`, `best_approx_ge`, `best_approx_unique`, `fourier_error_eq`, `fourier_error_monotone`, `fourier_error_nonneg`, `fourier_error_zero_iff`, `fourier_partial_best`, `parseval_iff_complete`, `resid_norm`
- только в русском (41): `Admitted`, `L1On`, `ProcessFourierConvergenceStd.v`, `ProcessL2Orthonormal.v`, `ProcessOrthonormalFourier.v`, `bessel_b`, `bessel_from_error_b`, `best_approx_b`, `best_approx_unique_b`, `ferr`, `ferr_nonneg`, `finite_support_energy_cauchy`, `fourier_error_eq_b`, `fourier_error_is_tail_b`, `fourier_error_monotone_b`, `fourier_error_step_b`, `fourier_error_zero_iff_b`, `fourier_error_zero_iff_recovers_b`, `fourier_partial_best_b`, `fourier_truncation_ends_exactly`, `full_on_recovers`, `geometric_energy_cauchy`, `geometric_fourier_converges`, `haar_step_fun`, `l2_limit`, `monotone_fails_without_on`, `on_all_indices_unsat`, `on_count_le_dim`, `parseval_iff_complete_b`, `resid_norm_b`, `rf_conclusion_is_hypothesis`, `riesz_fischer_process_form`, `rot_truncation_ends_exactly`, `std_error_is_tail`, `std_error_zero_beyond`, `std_fourier_l2_convergence_iff`, `std_fourier_riesz_fischer`, `std_limit_is_f`, `std_partial_sums_L2CauchySq`, `std_partial_sums_cauchy`, `std_truncation_ends_exactly`

#### 07 Гармонический анализ/05 Сжатие, быстрое преобразование, свёртка

Английская глава: `math/Volume/07 Harmonic Analysis/05 Compression Fast Transform Convolution.md`.

- только в английском (1): `walsh_captured_le_energy`
- только в русском (61): `CompressionPipeline.v`, `ProcessCyclotomicFFTCompression.v`, `ProcessFastWalshCost.v`, `ProcessFourierSynthesis.v`, `ProcessWalshConvolution.v`, `ProcessWalshReconstruction.v`, `ProcessWalshUncertainty.v`, `SpectralCompression.v`, `VerifiedQuantization.v`, `best_K_global_optimality`, `best_K_mask`, `best_K_strictly_beats_first_K`, `chi_forced_zero`, `compress_pipeline`, `convolution_via_fwht`, `cyclic_shift_perm`, `cyclo_cyclic_convolution`, `cyclo_dft`, `cyclo_dft_hermitian_orthogonality`, `cyclo_dft_inversion`, `cyclo_dft_plancherel`, `cyclo_fft_8_showcase`, `cyclo_fft_correct_and_cost`, `cyclo_pow2_twiddle_valid`, `cyclotomic_fft_compression_synthesis`, `cyclotomic_pow2_succ`, `dconv`, `dft3_hermitian`, `dft4_hermitian`, `fft_ct`, `fft_ct_butterflies`, `fft_ct_correct_gen`, `fourier_error_is_tail_b`, `fwht_c`, `fwht_c_8`, `fwht_c_cost_and_value`, `fwht_c_ops`, `pipeline_lossless`, `q_floor_spec`, `quant_error_le_half_step`, `sort_idx_desc`, `stechkin_best_K_bound`, `stechkin_sorted_tail_bound`, `walsh_4j_error_is_tail`, `walsh_bandlimited_lossless`, `walsh_best_K_minimal_error`, `walsh_compression_error`, `walsh_compression_error_mono`, `walsh_convolution_inverse`, `walsh_lossless_iff`, `walsh_mask_error_eq`, `walsh_normalized_error_is_tail`, `walsh_quantized_codec_pythagoras`, `walsh_quantized_codec_rate_distortion`, `walsh_rec`, `walsh_rec_partial_sum`, `walsh_sequency_exact`, `walsh_sparse_incompressibility`, `walsh_stechkin_compression_rate`, `walsh_tail_eq`, `xor_perm_q_sum`

#### 08 Обыкновенные дифференциальные уравнения/01 Задача Коши и решение как процесс

Английская глава: `math/Volume/08 Ordinary Differential Equations/01 Cauchy Problem and Solution as Process.md`.

- только в английском (1): `classic`
- только в русском (42): `CauchyCylinder`, `CauchySeq`, `ProcessCauchyCylinderODE.v`, `ProcessEulerRefinement.v`, `ProcessPicardGridSolution.v`, `ProcessPicardLipschitz.v`, `ProcessPicardStepContraction.v`, `RegularLimit`, `SeriesConvergence.v`, `approximate_fixed_point`, `cauchy_cylinder_ode_synthesis`, `contraction_unique_fixed`, `contraction_without_rational_fixed_point`, `euler_cyl_dyadic_is_Cauchy`, `euler_dyadic_is_Cauchy`, `euler_eq_picard_on_cylinder`, `euler_picard_cauchy_lip`, `euler_picard_contraction_lip`, `euler_picard_fixed_iff`, `euler_picard_iterate_limit`, `lin_exp_cylinder_complete`, `linear_not_bounded_auto`, `lipschitz_riemann_additivity_rate`, `lyapunov_regular`, `not_equilibrium_no_return`, `ode_is_process_err`, `picard_cross_stage_bound`, `picard_diag_ode_quotient_bound`, `picard_diag_solves_ode`, `picard_diag_volterra_residual`, `picard_fixed_is_euler`, `picard_iter_reaches_fix`, `picard_iter_sup_cauchy`, `picard_iter_uniform_t_lipschitz`, `picard_iterate_gap`, `picard_iterate_modulus_stage_free`, `picard_iterate_uniformly_cauchy`, `picard_joint_and_diag_cauchy`, `picard_step_contraction`, `picard_step_cyl_maps_into_band`, `riccati_nonlinear_complete_solution`, `scalar_limit_apart_from_euler_stages`

#### 08 Обыкновенные дифференциальные уравнения/02 Метод Эйлера решение на сетке

Английская глава: `math/Volume/08 Ordinary Differential Equations/02 Euler Method Solution on a Grid.md`.

- только в английском (1): `exp1_climb`
- только в русском (22): `EulerTrajectoryGeneral.v`, `ExpFunctionalEquation.v`, `PowerSeries.v`, `ProcessExp.v`, `ProcessExpLadder.v`, `e_excludes_rational`, `e_is_role_limit`, `euler_exp_ladder_modulus`, `euler_quadratic_error_decreases`, `euler_quadratic_error_general`, `euler_quadratic_underestimates`, `euler_traj_const_exact`, `euler_traj_exp_closed`, `euler_traj_exp_increasing`, `euler_traj_exp_sandwich_all`, `euler_traj_quadratic_closed`, `exp1_increasing`, `exp1_is_Cauchy`, `exp1_is_euler_traj`, `exp1_modulus`, `exp1_upper`, `field`

#### 08 Обыкновенные дифференциальные уравнения/03 Пикар–Линделёф оператор-сжатие на пространстве функций

Английская глава: `math/Volume/08 Ordinary Differential Equations/03 Picard Lindelof Contraction on Function Space.md`.

- только в английском (3): `FixedPoint.v`, `classic`, `iterate_is_cauchy`
- только в русском (38): `CauchyCylinder`, `ProcessCauchyCylinderODE.v`, `ProcessEulerRefinement.v`, `ProcessPicardGridSolution.v`, `SeriesConvergence.v`, `clamp1_dyadic_is_Cauchy`, `euler_cyl_dyadic`, `euler_cyl_dyadic_is_Cauchy`, `euler_cyl_in_band`, `euler_dyadic_is_Cauchy`, `euler_dyadic_modulus_tail`, `euler_picard_lip`, `euler_refine_bound`, `euler_traj`, `euler_traj_dyadic_is_Cauchy`, `exp1_is_Cauchy`, `fix_lin_unique`, `fix_lin_values`, `lin_exp_cylinder_complete`, `picard_fix`, `picard_fix_eq_euler_traj`, `picard_fix_extends`, `picard_fix_is_fixed`, `picard_fixed_eq_euler`, `picard_fixed_exists`, `picard_fixed_is_euler`, `picard_grid_exists_unique`, `picard_iter_eventually_constant`, `picard_iter_gap_sup`, `picard_iter_modulus_grid_free`, `picard_iter_modulus_uniform`, `picard_iter_reaches_fix`, `picard_iter_sup_cauchy`, `picard_op_contraction_sup`, `picard_unique_any_rate`, `rate_attained`, `riccati_computational_checkpoints`, `riccati_nonlinear_complete_solution`

#### 08 Обыкновенные дифференциальные уравнения/04 Устойчивость, единственность, неравенство Гронуолла

Английская глава: `math/Volume/08 Ordinary Differential Equations/04 Stability Uniqueness Gronwall Inequality.md`.

- только в русском (34): `ProcessCauchyCylinderODE.v`, `ProcessExpLadder.v`, `ProcessGronwallInequality.v`, `ProcessPicardGridSolution.v`, `decay_factor_needs_u0_nonneg`, `euler_bound_is_gronwall_iterate`, `euler_continuous_dependence`, `euler_continuous_dependence_uniform`, `euler_diff_bound_sharp`, `euler_divergence_expt`, `euler_divergence_gronwall`, `euler_divergence_uniform`, `euler_same_start`, `expt_at_one`, `expt_bounded`, `expt_modulus`, `expt_monotone`, `expt_process_is_Cauchy`, `gmax`, `gronwall_inequality`, `gronwall_inequality_forced`, `gronwall_inequality_hom`, `gronwall_iterate_abs_decay`, `gronwall_iterate_abs_monotone`, `gronwall_iterate_decay`, `gronwall_iterate_decay_monotone`, `gronwall_iterate_vanishes`, `is_volterra_cyl_process`, `picard_diag`, `picard_diag_is_volterra_cyl_process`, `picard_fixed_stability`, `picard_unique_any_rate`, `picard_unique_as_zero_perturbation`, `volterra_process_unique`

#### 08 Обыкновенные дифференциальные уравнения/05 Экспонента, линейные уравнения, применения

Английская глава: `math/Volume/08 Ordinary Differential Equations/05 Exponential Linear Equations Applications.md`.

- только в русском (67): `FixedPoint.v`, `PriceDynamicsStability.v`, `ProcessEulerCayleyUnification.v`, `ProcessExpLadder.v`, `ProcessODELinearLaws.v`, `ProcessOperatorSpectrumEvolution.v`, `cayley_step_equation`, `cayley_step_isometry`, `cayley_trig_eq_taylor_series`, `cayley_trig_unit_circle`, `cayley_vs_taylor3_rate_N4`, `classic`, `cos_series_is_Cauchy_0ax`, `cos_sin_pythagorean_0ax`, `decay_euler_abs_monotone`, `decay_euler_at_time`, `decay_euler_at_time_is_Cauchy`, `decay_euler_closed`, `decay_euler_monotone`, `decay_euler_vanishes`, `exp1_increasing`, `exp1_is_Cauchy`, `exp1_modulus`, `exp1_upper`, `exp_euler_is_euler_method`, `exp_series_add_0ax`, `exp_series_is_Cauchy_0ax`, `expt_eq_taylor_process`, `expt_group_add_0ax`, `expt_is_euler_method`, `expt_modulus`, `expt_neg_modulus`, `expt_process_is_Cauchy_all`, `linear_euler_at_time`, `linear_euler_at_time_is_Cauchy`, `linear_euler_closed`, `linear_euler_gronwall`, `linear_euler_growth`, `linear_euler_step`, `lipschitz_check`, `lipschitz_check_spec`, `lipschitz_ratio`, `mr_converges_by_signal`, `mr_deviation`, `mr_deviation_is_gronwall`, `mr_lipschitz_ratio`, `mr_map_is_contraction`, `mr_marginal_no_convergence`, `mr_stable_by_check`, `mr_step_lipschitz`, `mr_trajectory`, `mr_unstable_grows`, `order2_second_difference`, `price_history_ex`, `price_step_is_euler_step`, `price_traj_shift`, `price_trajectory_sum`, `sho_energy_at_time_drift`, `sho_energy_closed`, `sho_energy_drift_vanishes`, `sho_energy_step`, `sho_energy_strict`, `sho_euler_converges_to_cos_sin`, `sho_v1`, `sin_series_is_Cauchy_0ax`, `stability_signal`, `stability_signal_spec`

#### 09 Уравнения в частных производных/01 Решение как процесс на пространственно-временной сетке

Английская глава: `math/Volume/09 Partial Differential Equations/01 Solution as Process on a Space Time Grid.md`.

- только в русском (9): `ProcessPeriodicGrid.v`, `gperiodic`, `gperiodic_green`, `gperiodic_lap_bound`, `green_boundary`, `green_zero_boundary`, `lap_bound_not_unconditional`, `lap_bound_sharp`, `lap_norm_bound_boundary`

#### 09 Уравнения в частных производных/02 Уравнение теплопроводности диффузия как сглаживание

Английская глава: `math/Volume/09 Partial Differential Equations/02 Heat Equation Diffusion as Smoothing.md`.

- только в русском (21): `ProcessHeatProcess.v`, `ProcessPeriodicGrid.v`, `energy_two_steps_fails`, `gperiodic`, `heat_alt_energy_conserved_half`, `heat_alt_energy_grows`, `heat_box_iff`, `heat_energy_balance`, `heat_energy_strict`, `heat_impulse_profile`, `heat_iter_energy`, `heat_iter_energy_step`, `heat_iter_mass`, `heat_iter_stable`, `heat_step_dd`, `heat_step_euler_form`, `heat_step_gperiodic`, `pext`, `pext_impulse_profile`, `premise_not_preserved`, `u_imp`

#### 09 Уравнения в частных производных/03 Волновое уравнение распространение

Английская глава: `math/Volume/09 Partial Differential Equations/03 Wave Equation Propagation.md`.

- только в русском (26): `ProcessWaveConservation.v`, `ProcessWaveProcess.v`, `wave_alt_mode_iter`, `wave_cfl_increment_bound`, `wave_const_mode_drift`, `wave_dependence_cone_n`, `wave_energy`, `wave_energy_conserved`, `wave_energy_cross_example`, `wave_energy_lower`, `wave_energy_naive_not_conserved`, `wave_energy_nonneg`, `wave_energy_nonneg_iff_cfl`, `wave_energy_step`, `wave_example_velocity_nonzero`, `wave_finite_speed_n`, `wave_growth_example`, `wave_impulse_profile`, `wave_iter`, `wave_step_dep`, `wave_travelling_n`, `wave_two_steps_reach`, `wave_unstable_beyond_cfl`, `wave_value_depends_on_cone`, `wave_zero_velocity_profile`, `wosc_second_difference`

#### 09 Уравнения в частных производных/04 Перенос и нелинейность

Английская глава: `math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md`.

- только в русском (38): `ProcessBurgersStep.v`, `ProcessTransportProcess.v`, `burgers_mass`, `burgers_steepens_concrete`, `burgers_step`, `burgers_step_box`, `burgers_step_local_courant`, `godunov_cell_monotone`, `godunov_eq_burgers_step_nonneg`, `godunov_flux_rarefaction_min`, `godunov_flux_shock_max`, `godunov_iter_box_grid`, `godunov_iter_kruzhkov_dissipation`, `godunov_iter_l1_contraction`, `godunov_iter_mass`, `godunov_iter_tvd`, `godunov_kruzhkov_cell_entropy`, `kruzhkov_flux_consistent`, `lax_entropy_iff_compressive`, `p_prof_full_cycle`, `p_prof_full_step`, `p_prof_half_step`, `rankine_hugoniot_identity`, `square_wave4_shock_selection`, `transport_full_cycle`, `transport_iter_box_grid`, `transport_iter_mass`, `transport_iter_mono`, `transport_iter_nonneg`, `transport_iter_nonneg_grid`, `transport_iter_shift`, `transport_iter_stable`, `transport_no_steepening`, `transport_nonneg_iff_cfl`, `transport_step_energy`, `transport_step_l1`, `transport_step_zero`, `transport_unstable_outside_cfl`

#### 09 Уравнения в частных производных/05 Навье–Стокс и синтез

Английская глава: `math/Volume/09 Partial Differential Equations/05 Navier Stokes and Synthesis.md`.

- только в английском (3): `B_raw`, `CLAUDE`, `README`
- только в русском (94): `AdvectionEnergyConservation.v`, `B_coeff`, `B_geo2d`, `B_raw_antisym_bounded`, `B_vort2d`, `Btri`, `Depletion.v`, `EnergyConstraint.v`, `FatouRegularity.v`, `GalerkinAdvection.v`, `GalerkinEnergyEstimate.v`, `GalerkinEnstrophyRegion.v`, `GeometricGalerkinCayleyNS.v`, `InvariantRegion.v`, `L_adv_consistency`, `NSCoupling`, `PerModeBound.v`, `ProcessGrowthExponentGap.v`, `T`, `adv_antisym`, `adv_energy_zero`, `adv_pair_nl`, `b2d_energy_conserving`, `b2d_stretch_vanishes_general`, `blowup_measure_zero`, `boundary_flow_all_modes`, `burgers_conserves_energy`, `bvort2d_enstrophy_and_energy_conserving`, `cn_cayley_beats_euler_instability`, `cn_cayley_energy_equality`, `cn_cayley_integrated_enstrophy_and_markov`, `cn_cayley_unconditional_apriori`, `cn_vort2d_unconditional_enstrophy`, `coercive_solve_correct`, `coercive_solve_unique`, `conditionally_regular`, `energy_bound_needs_premise`, `energy_decreasing`, `ep_interpolation`, `forcing_bound`, `forcing_in_region_not_a_bound`, `formal_traj_energy_decreasing`, `fwd3d_nontrivial_trapped_trajectory`, `galerkin_energy_rate`, `galerkin_enstrophy_rate`, `galerkin_euler_energy_can_grow`, `galerkin_finite_regularity_capstone`, `galerkin_step_energy`, `galerkin_traj_energy_apriori`, `geo3d_conserves_energy_but_stretches_enstrophy`, `geometric_galerkin_cayley_ns_synthesis`, `giter`, `grhs`, `grhs_formal_is_viscous`, `gstep`, `gtraj`, `harmonic_linear_bound`, `helicity_energy_bound`, `in_region`, `incomp2_iff_streamfunction`, `incomp3_two_orthogonal_polarizations`, `k_rate_unbounded`, `leray2`, `leray2_properties`, `leray3`, `leray3_properties`, `linear_growth_uniform_in_step`, `markov_count_bound`, `modes3_stretch`, `nl`, `nl_mode_zero`, `nl_triad_sel`, `nl_triad_sel_eq_double_sum`, `no_stretching_traj_apriori`, `pair_stretching_values`, `palinstrophy_lower_bound`, `partial_fraction_convolution_exact`, `pol3_e1`, `pol3_e2`, `pyth5_2d_traj_regular`, `quadratic_growth_not_uniform_in_step`, `quadratic_growth_subcritical`, `region_invariant_iter`, `region_invariant_step`, `region_iter_mode_enstrophy`, `regularity_3d_small_data`, `schur_last_coercive`, `small_data_forward_triad_trap_invariant`, `stretch`, `stretching_2d_is_literal_zero`, `triad_selected_le_forcing_in_region`, `triad_traj_regular`, `zvec2_sum_zero`, `zvec3_sum_zero`

#### 10 Теория множеств без аксиомы выбора/01 Множество как Система, а не объект

Английская глава: `math/Volume/10 Set Theory without the Axiom of Choice/01 Set as a System Not an Object.md`.

- только в русском (16): `DecTotalOrder`, `NoDup`, `P4CompletedInfinity.v`, `Permutation`, `bridge`, `completed_inf_contradicts_P4`, `criterion_label_never_own_level`, `level_foundation_form`, `level_lt_wf`, `multiset_mode_cannot_see_order`, `russell_blocked_every_level`, `russell_collector_escapes`, `russell_needs_incomplete_range`, `russell_requires_completed_totality`, `set_mode_cannot_see_multiplicity`, `staged_russell_collector_exists`

#### 10 Теория множеств без аксиомы выбора/02 Счётность конструктивна; несчётность — правило о процессах

Английская глава: `math/Volume/10 Set Theory without the Axiom of Choice/02 Countability Is Constructive Uncountability Is a Rule About Processes.md`.

- только в русском (5): `UnitIntervalUncountableGeneral.v`, `flip_neq`, `unit_interval_uncountable_general`, `unit_interval_uncountable_general_definite`, `unit_interval_uncountable_modulated`

#### 10 Теория множеств без аксиомы выбора/03 Сравнение мощностей без выбора Шрёдер–Бернштейн и теорема Кантора

Английская глава: `math/Volume/10 Set Theory without the Axiom of Choice/03 Comparing Cardinalities without Choice Schroeder Bernstein and Cantor.md`.

- только в английском (1): `L3_informative`
- только в русском (16): `B_rooted_iff_B_stops`, `Schroeder_Bernstein_definite`, `bijects_both`, `bijects_injects`, `bijects_refl`, `bijects_sym_definite`, `bijects_trans`, `cardinal_antisym_definite`, `chain_trichotomy`, `em_inf`, `l4_statement_gives_functional_choice`, `no_maximal_in_injection_order_definite`, `split_iff_choice`, `surjects_injects_back`, `surjects_refl`, `surjects_trans`

#### 10 Теория множеств без аксиомы выбора/04 Аксиома выбора запрет и переинтерпретация

Английская глава: `math/Volume/10 Set Theory without the Axiom of Choice/04 Axiom of Choice Prohibition and Reinterpretation.md`.

- только в английском (3): `L4_definite`, `potential_compatible_with_P4`, `reinterpretation_weaker`
- только в русском (22): `AC_on_nat_as_rule`, `ChoicePriceMap.v`, `CountableDependentChoiceFree.v`, `CountableSelectionFree.v`, `P4_cuts_completed_keeps_rule`, `P4_preserves_three`, `P4_prohibits_three`, `Schroeder_Bernstein_definite`, `SelectionWithoutChoiceSynthesis.v`, `UniqueWitness`, `ac_completed_graph_contradicts_P4`, `bridge`, `completed_graph_contradicts_P4`, `completed_reading_strictly_stronger`, `dc_chain_step`, `dc_chain_unique`, `dec_family_choice`, `dec_family_choice_canonical`, `finite_zorn_general`, `nat_least`, `potential_process_compatible_with_P4`, `surjects_injects_back`

#### 10 Теория множеств без аксиомы выбора/05 Ординалы как процессы; башня сильных аксиом (ATR_0, ^1_1) и её снятие

Английская глава: `math/Volume/10 Set Theory without the Axiom of Choice/05 Ordinals as Processes the Tower of Strong Axioms and Its Removal.md`.

- только в английском (4): `P4ProhibitsImpredicative`, `Parameter`, `omega_tower_induction`, `transfinite_rec`
- только в русском (53): `CB_iter`, `CB_omega`, `CB_ord`, `CB_ord_nat`, `CB_ord_omega`, `CB_step`, `CB_transfinite_omega`, `CB_transfinite_succ_stage`, `CTree`, `CantorBendixsonFull.v`, `Level`, `OrdinalOrders.v`, `bridge`, `codes_reading_is_weaker`, `completed_inf_contradicts_P4`, `converges_iff_stabilizes`, `converges_unique`, `ctree_bounded_by_epsilon_0_tower`, `ctree_lt_trichotomy`, `ctree_to_ord`, `decreasing_cnf_sequence_terminates`, `goodstein_sequence_terminates`, `induction_below_epsilon_0`, `is_cnf`, `iterate_pred`, `nat`, `no_finite_stage_exhausts_nat`, `no_table_covers_all_functions`, `ole`, `olt`, `olt_omega_epsilon_0`, `olt_trans`, `ord_add_zero_l`, `ord_below`, `ord_eq`, `ord_lt`, `ord_lt_left_numeral`, `ord_mul_one_r`, `ord_rec`, `ord_rec_eq`, `pi11_hierarchy_collapse`, `pi11_negation`, `russell_collector_escapes`, `russell_needs_incomplete_range`, `russell_requires_completed_totality`, `staged_russell_collector_exists`, `structural_transfinite_ind`, `to_hbase_spec`, `tower_induction`, `valid_hbase_unique`, `wf_lt_cnf`, `wf_olt`, `wf_ord_below`

#### 10 Теория множеств без аксиомы выбора/06 Синтез Части X что доказуемо без выбора, и карта границ

Английская глава: `math/Volume/10 Set Theory without the Axiom of Choice/06 Synthesis What Is Provable without Choice and Map of Boundaries.md`.

- только в английском (12): `L5_from_kruskal`, `NotYetBuilt`, `P4_Eliminates`, `Parameter`, `Prohibits`, `chain_wqo`, `eval_program`, `finite_game_determined`, `fork_wqo`, `growing_wqo`, `transfinite_ind`, `wf_ord_lt`
- только в русском (83): `Bar`, `CB_iter`, `CB_ord`, `FTree`, `HigmanGeneralAlphabet`, `HigmanRule`, `HigmanRule.v`, `KruskalTheorem`, `KruskalTheorem.v`, `L3_statement`, `L4_witness`, `MinimalBadRule.v`, `MultiBar`, `PHorizon`, `PL4`, `PartiallyReached`, `ProcessMeasureWeakKonig`, `RBorelDeterminacy`, `RFullKruskal`, `RHigmanGeneralAlphabet`, `RoleLimit`, `RuleSubsequence.v`, `Schroeder_Bernstein_definite`, `SelectionWithoutChoiceSynthesis`, `T_strip`, `TreeEmbedOrder.v`, `UC_bool`, `WKL`, `WWKL`, `WordFixedOrder.v`, `ZFCAxiomLedger.v`, `ZermeloDeterminacy.v`, `bar_good_finite_eq`, `bar_good_higman_dickson`, `bar_good_higman_finite`, `bar_good_option`, `bar_good_prod_nat`, `bar_good_sum`, `dd_implies_uc_bool`, `depth_le1_wqo`, `dickson_general_d`, `dickson_list_d`, `dickson_no_infinite_monomial_antichain`, `em_bin_rep_wwkl_iff_segment_not_null`, `em_uc_bool_proves_wkl`, `em_uc_bool_segment_not_null`, `em_wwkl_iff_coded_segment_not_null`, `finite_game_strategically_determined`, `finite_set_scattered`, `full_kruskal_costs_classic`, `goodstein_sequence_terminates`, `haines_no_infinite_antichain`, `higman_bool_eq`, `higman_bounded_nat_words`, `higman_dickson_hybrid_wqo`, `higman_dickson_words_and_vectors`, `higman_fin_k`, `higman_finite_refl_wqo`, `higman_general_alphabet`, `higman_general_alphabet_costs_nothing`, `higman_horizon_resolved`, `higman_rule`, `higman_two_channel_dickson_wqo`, `higman_two_channel_wqo`, `kruskal_chains`, `kruskal_forks`, `kruskal_full`, `l4_statement_gives_functional_choice`, `list_embed`, `measure_fan_iff_coded_segment_not_null`, `mover_wins`, `partial_active_bar`, `perfect_kernel_in_omega`, `process_continuum_hypothesis`, `stable_stage_is_perfect_kernel`, `structural_transfinite_ind`, `surjects_injects_back`, `tree_embed`, `upward_closure_redundant_step`, `wf_lt_cnf`, `wf_ord_below`, `wqo_nat_pair`, `zermelo_determinacy`

#### 11 Алгебра, поля, Галуа/01 Поле как роль-расширение; степень как ярус

Английская глава: `math/Volume/11 Algebra Fields Galois/01 Field as Role Extension Degree as Tier.md`.

- только в английском (3): `ext_degree`, `galois_order`, `tower_law`
- только в русском (46): `CrystallographicOrders`, `E`, `E_basis_over_Q`, `E_field`, `E_is_field`, `E_is_iterated_quadratic`, `FieldCbrt2`, `FieldQ23`, `FieldQ23.v`, `GaloisCorrespondenceQ23`, `GaloisCorrespondenceQ23.v`, `IrreducibilityQ`, `KronExt`, `KroneckerTowerQuintic`, `NormTowerUnits`, `PermutationGroups`, `PermutationGroups.v`, `PrimeField`, `QD_field`, `QD_formulas`, `QD_invertible`, `Q_field`, `QuadExt`, `QuadraticExtension`, `QuadraticExtension.v`, `QuadraticFieldsQ`, `QuadraticFieldsQ.v`, `QuadraticTower`, `QuinticUnsolvable`, `RadicalTower`, `RadicalTower.v`, `degree_and_galois_order_Q23`, `dimension_invariant`, `galois_correspondence_Q23`, `galois_group_exactly_four`, `general_tower_law`, `kron_adjoins_root`, `kron_field_iff_irreducible`, `kron_power_basis`, `quintic_group_engine`, `radical_tower_no_maximal_rung`, `subextension_degree_divides`, `three_nonsquare_in_Qsqrt2`, `tower2_basis`, `tower_law_Q23`, `tower_product_basis`

#### 11 Алгебра, поля, Галуа/02 Алгебраическое число как роль-предел; минимальный многочлен

Английская глава: `math/Volume/11 Algebra Fields Galois/02 Algebraic Number as Role Limit Minimal Polynomial.md`.

- только в английском (1): `ext_degree_cbrt2_is_3`
- только в русском (43): `FieldCbrt2.v`, `IrreducibilityQ.v`, `Q_nth_root_integer`, `alg_real_proc_zero_or_apart`, `alg_root_auto_Cauchy`, `alg_root_unique_class`, `algebraic_real_subfield_closure`, `bezout_phom_identity`, `biv_annihilator_spec`, `biv_annihilator_sqrt2_plus_sqrt3`, `cbrt2_from_test`, `cbrt2_poly_irreducible`, `cbrt2_rung_three`, `cubic_irreducible_iff_no_root`, `cubic_no_root_in_tower`, `eisenstein_irreducible_Q`, `gives_alg_root_iff_squarefree`, `golden_poly_irreducible`, `liouville_beyond_algebraic`, `liouville_class_transcendental`, `liouville_gap`, `liouville_process_is_transcendental`, `lsum`, `newton_sqrt2_doubly_exponential`, `no_cbrt2_in_quadratic_tower`, `pdiv_lin`, `process_equiv`, `process_liouville_barrier`, `qp_factor_spec`, `qp_find_factor_spec`, `qp_irreducible_dec`, `quadratic_irreducible_iff_no_root`, `quartic_no_root_but_reducible`, `quintic_x5m6x3_irreducible_Q`, `rational_root_criterion`, `rational_root_monic_is_integer`, `sqrt2_from_test`, `sqrt2_poly_irreducible`, `sqrt3_from_test`, `sqrt5_from_test`, `sturm_theorem_complete`, `vm_compute`, `zp_prim_part_spec`

#### 11 Алгебра, поля, Галуа/03 Конструктивность как достижимость степенью 2; греческие невозможности

Английская глава: `math/Volume/11 Algebra Fields Galois/03 Constructibility as Reachability by Degree 2 Greek Impossibilities.md`.

- только в английском (2): `FieldExtension.v`, `ext_degree_cbrt2_is_3`
- только в русском (23): `H1AlgebraicDecider.v`, `H1AlgebraicElement.v`, `MonicRationalRoot.v`, `QuadTower`, `cbrt2_poly_irreducible`, `cbrt2_rung_three`, `cubic_irreducible_iff_no_root`, `cubic_no_root_in_tower`, `golden_trace_order_5`, `greek_cubics_no_root_in_tower`, `integer_matrix_orders_exactly`, `no_cbrt2_in_quadratic_tower`, `no_heptagon_root_in_quadratic_tower`, `no_integer_matrix_of_order_5`, `no_integer_matrix_of_order_ge_7`, `no_trisection_root_in_quadratic_tower`, `odd_degree_irreducible_no_root_in_quad_tower`, `pentagon_root_on_first_floor`, `quad_tower_has_pow2_basis`, `quad_tower_irreducible_root_deg_divides_pow2`, `quintic_x5m6x3_no_root_in_quad_tower`, `sl2z_order_trace`, `tau_is_trace_of_power`

#### 11 Алгебра, поля, Галуа/04 Группы симметрии над Q; норменные формы; конечные поля

Английская глава: `math/Volume/11 Algebra Fields Galois/04 Symmetry Groups over Q Norm Forms Finite Fields.md`.

- только в русском (35): `F5_orders`, `F5_units_cyclic`, `F7_orders`, `F7_units_cyclic`, `Field`, `Fp_exactly_p_classes`, `Fp_field`, `Fp_has_inverses`, `Fp_residues_field`, `Qi_field`, `SO2Q_group`, `SO2Q_iff_unit_of_rung2`, `fermat_little`, `fp_inv_r`, `gap_eig_iff_elementZ`, `gap_matrix_eigenvalue_decidable_Z`, `gap_matrix_gate`, `general_inverse_is_inv5`, `general_inverse_is_inv7`, `gi_not_invol`, `gi_order4`, `no_rational_quaternion_of_order5`, `norm_tower_units_ladder`, `omega_is_element`, `order5_quaternion_forces_golden`, `order_pow_one_iff`, `qhalf_action_formula`, `qhalf_rotation_has_order_3`, `rational_quaternion_pow5_one`, `residue_order_divides`, `rot_mul`, `unit_octonions_moufang_loop`, `unit_one_closed`, `unit_quaternions_form_group`, `zero_no_inverse_general`

#### 11 Алгебра, поля, Галуа/05 Группа Галуа конкретное соответствие и неразрешимость квинтики

Английская глава: `math/Volume/11 Algebra Fields Galois/05 Galois Group Concrete Correspondence and Unsolvability of the Quintic.md`.

- только в русском (42): `A5`, `A5_has_60_elements`, `A5_not_solvable`, `A5_perfect`, `Fix_is_subfield`, `QuinticField`, `S5`, `S5_derived_is_A5`, `S5_has_120_elements`, `S5_not_solvable`, `Stab_Fix`, `V4_table`, `act_mul`, `derived_perfect_not_solvable`, `every_5cycle_transposition_generates_S5`, `every_5cycle_transposition_subgroup_not_solvable`, `galois_correspondence_Q23`, `galois_group_exactly_four`, `galois_group_is_V4`, `galois_inclusion_reversing`, `galois_links_strict`, `gen_report_true`, `intermediate_classification`, `is_5cycle_iff_single_orbit`, `is_transposition_iff_swap`, `no_rational_root`, `perfect_nonabelian_not_solvable_nodec`, `quintic_exact_three_real_roots`, `quintic_field_degree_5_and_root`, `quintic_group_engine`, `quintic_no_four_distinct_real_roots`, `quintic_x5m6x3_complete_closure`, `quintic_x5m6x3_irreducible_Q`, `quintic_x5m6x3_no_root_in_quad_tower`, `s3_arrangements_complete`, `s3_closed`, `s3_order_is_length`, `s3_six_distinct`, `sign_changes`, `v4_group_laws`, `v4_subgroups_exactly_five`, `vm_compute`

#### 11 Алгебра, поля, Галуа/06 Синтез и карта границ

Английская глава: `math/Volume/11 Algebra Fields Galois/06 Synthesis and Map of Boundaries.md`.

- только в русском (26): `H1AlgebraicDecider`, `KroneckerTowerQuintic`, `L4_witness`, `LiouvilleTranscendence`, `Qbar_algebraically_closed_tower`, `Qbar_cemb_is_field_hom`, `Qbar_process_closure_summary`, `Qbar_splits_every_Q_poly`, `Qbar_tower`, `Qred`, `QuinticUnsolvable`, `SturmClosureAlgebraic.v`, `classic`, `encode_QPoly`, `five_nonsquare_in_E`, `nf_adjoin_one_root`, `nf_split_linear`, `no_greek_roots_in_radical_tower`, `page_tower_three_floors`, `qp_factor_spec`, `qp_find_factor_spec`, `qp_irreducible_dec`, `radical_tower`, `radical_tower_no_maximal_rung`, `raise_embedding`, `rung`

#### 12 Геометрия, многообразия, группы Ли/01 Геометрия как рациональная и решёточная структура

Английская глава: `math/Volume/12 Geometry Manifolds Lie Groups/01 Geometry as Rational and Lattice Structure.md`.

- только в английском (2): `ManifoldAsLimit.v`, `no_maximal_stage`
- только в русском (29): `Rq_kernel`, `Rq_mul`, `SO3Q_no_order_5`, `SO3Q_orders_exactly`, `bnode_child_hyp_grows`, `bnode_positive_pyth`, `chord_second_intersection`, `circle_is_a_polygon_process`, `circle_points_enumerated`, `circle_rational_points_exactly`, `eisenstein_lattice_equilateral`, `glen_ge`, `hyperbola_rational_points_exactly`, `integer_matrix_orders_exactly`, `no_integer_matrix_of_order_5`, `no_lattice_equilateral_vertices`, `no_rational_diagonal_sphere`, `no_regular_lattice_hexagon`, `no_regular_lattice_pentagon`, `pentagon_relation`, `pick_formula_rectangle`, `pick_formula_unit_triangle`, `pick_rectangle_counted`, `pick_unimodular_triangle`, `poly_area_never_attains`, `sphere_rational_points_exactly`, `stereographic_Q_complete`, `stereographic_Q_injective`, `stereographic_Q_on_sphere`

#### 12 Геометрия, многообразия, группы Ли/02 Кривизна как угловой дефект; многообразие как процесс

Английская глава: `math/Volume/12 Geometry Manifolds Lie Groups/02 Curvature as Angular Defect Manifold as Process.md`.

- только в английском (3): `manifold_is_a_process`, `no_maximal_stage`, `refinement_grows_area`
- только в русском (44): `all_platonic_defect_is_2chi`, `approx_tends_to_4`, `arc_thread`, `arc_tower`, `boundary_of_boundary_zero`, `chain_boundary_curvature`, `circle_is_a_polygon_process`, `complete_graph_curvature`, `cube_gauss_bonnet`, `descartes_gauss_bonnet`, `dodeca_gauss_bonnet`, `dodeca_is_no_polygon_stage`, `euler_subdivision_invariant`, `flat_finer`, `flat_manifold`, `flat_manifold_is_torus_refinement`, `flat_stage_flat_everywhere`, `frechet_partials_cauchy`, `frechet_tail_modulus`, `gb_predict_is_total_defect`, `icosa_gauss_bonnet`, `inscribed_refinement_grows`, `octa_gauss_bonnet`, `path_boundary_curved`, `path_interior_flat`, `poly_area_archimedes_bounds`, `poly_area_is_cauchy`, `poly_area_never_attains`, `prism_gauss_bonnet`, `pyramid_gauss_bonnet`, `sphere_finer`, `sphere_manifold`, `sphere_manifold_is_icosahedron_refinement`, `sphere_stage_total_defect`, `square_vertices_in_dodeca`, `stage_sides_shrink`, `stellar_defect_new`, `stellar_defect_old`, `stellar_total_defect`, `tetra_gauss_bonnet`, `thread_arcs_nested`, `thread_is_cauchy_point`, `torus_gauss_bonnet`, `total_defect_independent_of_angles`

#### 12 Геометрия, многообразия, группы Ли/03 Группы вращений над Q SO(2), кватернионы, SU(2)

Английская глава: `math/Volume/12 Geometry Manifolds Lie Groups/03 Rotation Groups over Q So2 Quaternions Su2.md`.

- только в русском (33): `Group`, `Hurwitz24_covers_tetra12_twice`, `Rq`, `Rq_SO3Q`, `Rq_fibre`, `Rq_kernel`, `Rq_mul`, `Rq_qhalf_is_cyc`, `Rq_qhalf_order_3`, `SO2Q_Group`, `SO2Q_Group_commutative`, `SO2Q_finite_order_points`, `SO2Q_orders_exactly`, `SO3Q_no_order_5`, `SO3Q_order_is_trace_order`, `SO3Q_orders_exactly`, `SU2_Group`, `SU2_Group_not_commutative`, `cayley_complete`, `cayley_on_circle_Q`, `conjugation_is_matrix`, `cube24_not_covered`, `finite_rotation_subgroups_over_Q`, `integer_matrix_orders_exactly`, `niven_full`, `no_integer_matrix_of_order_5`, `no_order_5_in_rotation_subgroup`, `no_rational_point_at_120`, `no_rational_point_at_45`, `qhalf_fixes_axis`, `quarter_turn_not_covered`, `quaternion_records_agree`, `rot_345_infinite_order`

#### 12 Геометрия, многообразия, группы Ли/04 Алгебра Ли и инфинитезимальная структура

Английская глава: `math/Volume/12 Geometry Manifolds Lie Groups/04 Lie Algebra and Infinitesimal Structure.md`.

- только в русском (19): `Hcomm_lie`, `SO3Q_generated_by_cayley`, `V3_vector_space`, `bracket_compat`, `bracket_from_structure_constants`, `cay_first_order_is_bracket`, `cay_in_SO3`, `cay_is_cayley_transform`, `cay_num_is_numerator`, `cayley2_in_SO2Q`, `cayley_bijection_onto_SO3_without_half_turns`, `cayley_complete`, `cayley_composition_law`, `cayley_image_not_closed`, `cayley_on_circle_Q`, `cover_first_order`, `hat_bracket`, `so3_iso_su2`, `structure_constants_full`

#### 12 Геометрия, многообразия, группы Ли/05 Геодезические и гравитация дискретно

Английская глава: `math/Volume/12 Geometry Manifolds Lie Groups/05 Geodesics and Gravity Discretely.md`.

- только в русском (27): `closed_surface_stationary_iff_euler_zero`, `cone_deviation_linear`, `cone_deviation_rate`, `curvature_shortens_link`, `deviation_zero_iff_no_deficit`, `field_gradient_gives_tide`, `file_potential_every_circular_orbit_stable`, `flat_no_deviation`, `glen_ge`, `isco_M5`, `isco_is_6M`, `kepler_third_law_circular`, `link_length_by_defect`, `negative_curvature_lengthens_link`, `no_redshift_iff_equal_curvature`, `on_segment_between`, `redshift_iff_curvature_differs`, `refinement_by_segment_point`, `regge_deficit_is_gauss_bonnet_defect`, `regge_equation_uniform`, `regge_gauss_bonnet`, `stable_iff_outside_6M`, `staircase_is_shortest`, `stationarity_iff_total_deficit_zero`, `stationary_not_flat`, `time_edge_redshift`, `uniform_field_cancels`

#### 12 Геометрия, многообразия, группы Ли/06 Синтез и карта границ

Английская глава: `math/Volume/12 Geometry Manifolds Lie Groups/06 Synthesis and Map of Boundaries.md`.

- только в русском (29): `CirclePolygonProcess.v`, `CurvatureLinkAndRedshift.v`, `DescartesGaussBonnet.v`, `DiscreteGeodesicsGravity.v`, `FiniteRotationSubgroups.v`, `FormanCurvatureFamilies.v`, `LatticePick.v`, `LatticeRegularPolygons.v`, `LieAlgebraCayleyBridge.v`, `RationalLoci.v`, `ReggeDeficit.v`, `RotationGroupsOverQ.v`, `SO2Q_Group`, `SO2Q_finite_order_points`, `SU2_Group`, `SimplicialBoundary.v`, `TriangulationRefinement.v`, `file_potential_is_Vnewt`, `flat_manifold_is_torus_refinement`, `freq_ratio_is_linear`, `gb_predict_is_total_defect`, `kepler_constant_uses_22_7`, `pick_formula_rectangle`, `pick_unimodular_triangle`, `quaternion_records_agree`, `regge_deficit_is_gauss_bonnet_defect`, `regge_gauss_bonnet`, `sphere_manifold_is_icosahedron_refinement`, `zero_deviation_any_number`

#### 13 Дзета-функция и теория чисел/01 Простые числа в операциональной онтологии

Английская глава: `math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md`.

- только в русском (21): `L4_witness`, `PrimesAsAlgorithm.v`, `ZeroStructure.v`, `different_geometry`, `factorize`, `factorize_canonical`, `factorize_spec`, `is_prime_is_prime_bool`, `ising_Z_1`, `ising_Z_2`, `next_prime`, `next_prime_le_euclid`, `next_prime_least`, `next_prime_spec`, `nth_prime`, `pi_next_prime`, `pi_nth_prime`, `pi_unbounded`, `smallest_factor_divides`, `smallest_factor_least`, `smallest_factor_prime`

#### 13 Дзета-функция и теория чисел/02 Дзета-функция как процесс

Английская глава: `math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md`.

- только в английском (1): `MonotoneConvergence`
- только в русском (11): `bernoulli_plus`, `harmonic_at_dyadic`, `harmonic_index`, `harmonic_unbounded_explicit`, `modulus_bound_integer`, `zeta_integer_norm`, `zeta_modulus`, `zeta_neg_ordinary`, `zeta_process_cauchy_explicit`, `zeta_stage_error`, `zeta_tail_tele`

#### 13 Дзета-функция и теория чисел/03 Произведение Эйлера и связь с простыми

Английская глава: `math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md`.

- только в английском (2): `MonotoneConvergence`, `classic`
- только в русском (11): `Qed`, `defect_euler`, `euler_bridge_instance`, `euler_modulus`, `euler_process_cauchy_explicit`, `sieve_step_ineq`, `sum_times_defect_le_1`, `zeta_det_2x2`, `zeta_eval`, `zeta_partial`, `zeta_partial_le_euler_partial`

#### 13 Дзета-функция и теория чисел/04 Функциональное уравнение

Английская глава: `math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md`.

- только в английском (5): `RH_all_equivalent`, `RH_fixed`, `RH_process`, `RH_zeros`, `ZeroStructure.v`
- только в русском (19): `Qed`, `RH_fixed_of`, `RH_forms_equivalent`, `RH_process_of`, `RH_zeros_of`, `ZetaZeros.v`, `formal_predicate_is_not_RH`, `in_strip_cauchy`, `quadruple_all_nontrivial`, `reflect_conj_commute`, `reflect_fixed_point_unique`, `reflect_line`, `reflect_line_fixed_iff`, `reflect_line_is_conj_reflect`, `reflect_on_line_is_conj`, `reflect_zero`, `strip_on_line_iff_reflect_equiv`, `strip_on_line_quadruple_collapses`, `zero_quadruple`

#### 13 Дзета-функция и теория чисел/05 Нули дзеты и свободная от нулей зона

Английская глава: `math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md`.

- только в английском (1): `classic`
- только в русском (21): `Qed`, `RH_Forms.v`, `RH_ModelStatementsRefuted.v`, `critical_line_fixed`, `crude_zero_count`, `in_strip_cauchy`, `left_wall`, `no_zeros_re_gt_2`, `perturbation_decreasing`, `quarter_in_strip_predicate`, `reflect_sigma`, `reflection_distance`, `rh_phase1_complete`, `right_wall`, `squeeze`, `strip_beta_half_implies_no_deviation`, `strip_beta_is_half`, `strip_beta_is_half_false`, `zeta_in_interval`, `zeta_phase1_complete`, `zeta_strict_interval`

#### 13 Дзета-функция и теория чисел/06 Явная формула фон Мангольдта

Английская глава: `math/Volume/13 Zeta Function and Number Theory/06 Von Mangoldt Explicit Formula.md`.

- только в английском (1): `_CoqProject`
- только в русском (18): `L4_witness`, `Lambda_exp_not_pow`, `Lambda_exp_pow`, `LogZeta.v`, `MangoldtIdentity.v`, `Qed`, `VonMangoldt.v`, `ZeroStructure.v`, `lcm_upto_step`, `log_approx`, `mangoldt_identity`, `mangoldt_prod_prime_step`, `new_prime_power_unique`, `psi_exp_at_other`, `psi_exp_at_prime_power`, `psi_exp_divisible`, `psi_exp_is_lcm`, `psi_exp_least`

#### 13 Дзета-функция и теория чисел/07 Гипотеза Римана три формы и карта границ

Английская глава: `math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md`.

- только в английском (7): `Qabs_Qmult`, `RH_Statement.v`, `RH_deviation_bound`, `RH_fixed_implies_process`, `RH_process_implies_fixed`, `RH_zeros_iff_process`, `reflect_fixed_iff`
- только в русском (54): `L4_witness`, `LineReflection.v`, `RH_Forms.v`, `RH_ModelStatementsRefuted.v`, `RH_fixed_of`, `RH_fixed_of_implies_process_of`, `RH_forms_equivalent`, `RH_four_forms_equivalent`, `RH_process_of`, `RH_process_of_implies_fixed_of`, `RH_zeros_of`, `RH_zeros_of_iff_process_of`, `ZeroStructure.v`, `constant_on_line_iff`, `form_alone_decides_nothing`, `formal_predicate_is_not_RH`, `in_strip_cauchy`, `is_nontrivial_zero`, `isometry_is_not_contraction`, `li_modulus_sq_eq_1_iff`, `li_modulus_sq_reflect`, `li_nonneg_on_line`, `li_nonneg_on_line_proved`, `li_pair_contribution_nonpos`, `li_pair_contribution_zero_iff`, `li_pair_off_line_negative`, `li_sym_criterion`, `model_gap_to_zero`, `model_gap_to_zero_false`, `on_line_iff_line_reflection_fixes`, `process_continuum_hypothesis`, `psd_diagonal`, `psd_diagonal_sym_iff`, `reflect_dist_zero_iff`, `reflect_fixed_point_unique`, `reflect_line_dist_zero_iff`, `reflect_line_fixed_iff`, `reflect_line_isometry`, `reflect_line_not_contraction_euclidean`, `strip_constant_in_predicate`, `strip_forms_equivalent`, `strip_processes_on_line`, `strip_processes_on_line_false`, `strip_processes_re_self_reflect`, `strip_processes_re_to_half`, `strip_rational_is_half`, `strip_rational_is_half_false`, `tos_zeta_err_verified`, `zero_classification`, `zero_dichotomy`, `zero_structure`, `zeta_grand_summary`, `zeta_phase1_complete`, `zeta_phase2_complete`

#### 14 Категория систем/01 Категории как метасистемы

Английская глава: `math/Volume/14 Category of Systems/01 Categories as Metasystems.md`.

- только в английском (1): `classic`
- только в русском (1): `ProcessArithmetic.v`

#### 14 Категория систем/02 Функторы, естественные преобразования, лемма Йонеды

Английская глава: `math/Volume/14 Category of Systems/02 Functors Natural Transformations Yoneda Lemma.md`.

- только в английском (1): `main`
- только в русском (42): `Category.u1`, `Fail`, `FunctorCategory.v`, `Setoid.u0`, `UCat`, `UFunCat`, `UFunctor`, `UNat`, `USetCat`, `USetoid`, `YonedaEmbedding.v`, `YonedaEmbeddingLevels.v`, `YonedaLemma.v`, `copresheaf_cat`, `corpus_yoneda`, `corpus_yoneda_fully_faithful`, `correction_level`, `derived_1_at_0`, `derived_1_at_1`, `derived_1_at_2`, `derived_1_at_3`, `derived_sum_bound`, `hom_wide_setoid`, `lyoneda`, `lyoneda_two_levels`, `of_Category`, `reflexivity`, `systems_yoneda`, `systems_yoneda_fully_faithful`, `urep`, `uy_comp`, `uy_compat`, `uy_id`, `uy_natural`, `uyl_from_to`, `uyl_to_from`, `uyl_unique`, `uyoneda`, `uyoneda_faithful`, `uyoneda_full`, `uyoneda_fully_faithful`, `uyoneda_two_levels`

#### 14 Категория систем/04 Функторы между уровнями и сопряжение

Английская глава: `math/Volume/14 Category of Systems/04 Functors Between Levels and Adjunction.md`.

- только в английском (3): `classic`, `complementarity_not_equivalence`, `push`
- только в русском (20): `P1_obstruction_is_identity_level`, `RewitnessFunctor`, `complementarity_forget_partial`, `embed_ess_surjective_above_bottom`, `embed_faithful_functor`, `embed_forget_obj_eq`, `embed_full`, `embed_image_is_forgettable_part`, `embed_misses_witness_system`, `embed_never_equals_unforgettable`, `embed_not_ess_surjective_at_bottom`, `embed_rewitness_iso`, `forgettable_not_iso_invariant`, `level_embedding_synthesis`, `level_equiv_above_bottom`, `level_lt_proof_unique`, `no_equivalence_at_bottom`, `no_system_at_bottom`, `rewitness_embed_iso`, `rewitness_obj`

#### 14 Категория систем/05 Сопряжения как универсальный язык двойственностей

Английская глава: `math/Volume/14 Category of Systems/05 Adjunctions as a Universal Language of Dualities.md`.

- только в английском (5): `GaloisCorrespondence.v`, `adjunction_unique_up_to_iso`, `classic`, `klein_four_subgroups`, `push`
- только в русском (10): `Fix_is_subfield`, `Stab_Fix`, `forget`, `galois_correspondence_Q23`, `galois_group_is_V4`, `galois_inclusion_reversing`, `id_adjunction_is_adjunction`, `intermediate_closed`, `level_equiv_above_bottom`, `v4_subgroups_exactly_five`

#### 14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос

Английская глава: `math/Volume/14 Category of Systems/06 Processes as Universal Constructions Setoid as Topos.md`.

- только в английском (5): `classic`, `colimit_diagonal`, `directed_colimit`, `product_universal`, `push`
- только в русском (31): `ProcessArithmetic.v`, `chain_diagonal`, `chain_diagonal_unfold`, `chain_limit_respects_equiv`, `chain_limit_unique`, `chain_tends_to`, `coherence_sufficient_not_necessary`, `coherent_chain`, `coherent_chain_tends_to_diagonal`, `coherent_diagonal_cauchy`, `coherent_limit_is_cauchy`, `coherent_members_near_diagonal`, `decreasing_bounded_Cauchy`, `diagonal_is_the_limit`, `diagonal_not_limit_without_coherence`, `monotone_bounded_Cauchy`, `pair_process_eq`, `pairing_respects_equiv`, `pairing_unique`, `pairing_unique_leibniz`, `process_chain_limit_synthesis`, `product_projections`, `product_universal_property`, `spike_chain`, `spike_chain_tends_to_zero`, `spike_diagonal_not_zero`, `stage_chain`, `stage_chain_coherent_iff_cauchy`, `stages_tend_to_process_iff_cauchy`, `step_chain`, `two_pairings_agree`

#### 14 Категория систем/07 Синтез вся ToS как категория; мост к теории типов; карта границ

Английская глава: `math/Volume/14 Category of Systems/07 Synthesis All of Tos as a Category Bridge to Type Theory Map of Boundaries.md`.

- только в английском (3): `ProcessArithmetic`, `ProcessCore`, `push`
- только в русском (35): `Distinction.v`, `ERRArrow`, `ERRCat`, `ERRCategoryRecord.v`, `ERRGaugeFunctorSynthesis.v`, `Fail`, `ProcessArithmetic.v`, `UCat`, `UFunCat`, `UFunctor`, `UNat`, `UniverseWall.v`, `YonedaEmbeddingLevels.v`, `arrow_comp`, `arrow_eq`, `aut_generator_count`, `automorphism_is_iso`, `automorphisms_of_objects_from_distinction_trivial`, `copresheaf_cat`, `corpus_yoneda`, `decreasing_bounded_Cauchy`, `distinct_roles_rigid`, `endo_compose_agrees`, `hom_wide_setoid`, `iso_gives_automorphism`, `lyoneda_two_levels`, `monotone_bounded_Cauchy`, `seed_automorphisms_trivial`, `seeds_ordered_by_arrows`, `shared_role_gives_symmetry`, `systems_yoneda`, `u1_not_from_automorphism`, `unbounded_morphisms_do_not_compose`, `uyoneda`, `uyoneda_fully_faithful`

#### 18 Процессная иерархия/01 Восходящая башня роль-типов

Английская глава: `math/Volume/18 Process Hierarchy/01 Ascending Tower of Role Types.md`.

- только в русском (1): `kruskal_full`

#### 18 Процессная иерархия/04 Вполне-упорядоченность как процесс над разрешимым

Английская глава: `math/Volume/18 Process Hierarchy/04 Well Ordering as Process over the Decidable.md`.

- только в русском (2): `higman_rule`, `kruskal_full`

#### 18 Процессная иерархия/05 Синтез иерархия есть процесс

Английская глава: `math/Volume/18 Process Hierarchy/05 Synthesis the Hierarchy Is a Process.md`.

- только в русском (4): `PartiallyReached`, `ReachedFreely`, `classic`, `kruskal_full`

#### 20 Заключительный синтез/04 Построить или назвать

Английская глава: `math/Volume/20 Final Synthesis/04 Construct or Name.md`.

- только в английском (2): `RH_critical_strip_symmetric`, `reflect_zero_nontrivial`
- только в русском (5): `RH_forms_equivalent`, `in_strip_cauchy`, `reflect_line_fixed_iff`, `reflect_line_isometry`, `reflect_line_not_contraction_euclidean`

#### 20 Заключительный синтез/05 Карта Тома II всё — процесс

Английская глава: `math/Volume/20 Final Synthesis/05 Map of Volume II Everything Is a Process.md`.

- только в английском (1): `RH_critical_strip_symmetric`
- только в русском (1): `RH_forms_equivalent`

#### 20 Заключительный синтез/06 Что доказано, что наблюдение, что горизонт

Английская глава: `math/Volume/20 Final Synthesis/06 What Is Proven What Is Observation What Is Horizon.md`.

- только в русском (2): `B_raw_antisym_bounded`, `NSCoupling`

### Страницы направлений, тем и другие

| страница | только в русском | только в английском |
|---|---:|---:|
| math/algebra/field-theory.md | 101 | 4 |
| math/algebra/galois-theory.md | 50 | 0 |
| math/algebra/groups-symmetry.md | 25 | 0 |
| math/analysis/continuity.md | 14 | 6 |
| math/analysis/differential-calculus.md | 10 | 2 |
| math/analysis/functional-analysis.md | 49 | 8 |
| math/analysis/functions-as-processes.md | 16 | 1 |
| math/analysis/harmonic-analysis.md | 171 | 16 |
| math/analysis/integral-calculus.md | 40 | 3 |
| math/analysis/measure-theory.md | 119 | 5 |
| math/category-theory/adjunctions-monads.md | 10 | 4 |
| math/category-theory/categories.md | 1 | 1 |
| math/category-theory/category-of-systems.md | 20 | 4 |
| math/category-theory/functors-yoneda.md | 42 | 0 |
| math/category-theory/limits-topoi.md | 31 | 6 |
| math/category-theory/tos-as-category.md | 35 | 3 |
| math/differential-equations/mathematical-physics.md | 58 | 2 |
| math/differential-equations/ode.md | 149 | 0 |
| math/differential-equations/pde.md | 173 | 1 |
| math/discrete/combinatorics.md | 49 | 4 |
| math/foundations/constructive-hierarchies.md | 51 | 4 |
| math/foundations/finite-actuality.md | 56 | 2 |
| math/foundations/formalization.md | 15 | 2 |
| math/foundations/logic.md | 76 | 7 |
| math/foundations/math-ontology.md | 50 | 3 |
| math/foundations/set-theory.md | 138 | 11 |
| math/geometry/constructions.md | 16 | 2 |
| math/geometry/differential-geometry.md | 71 | 3 |
| math/geometry/geometry-continuum.md | 29 | 0 |
| math/geometry/lie-theory.md | 39 | 0 |
| math/geometry/rational-geometry.md | 20 | 0 |
| math/number-theory/primes.md | 16 | 0 |
| math/number-theory/riemann-hypothesis.md | 73 | 8 |
| math/number-theory/zeta-function.md | 20 | 2 |
| math/numbers/integers.md | 12 | 0 |
| math/numbers/irrational-numbers.md | 29 | 0 |
| math/numbers/natural-numbers.md | 92 | 7 |
| math/numbers/rational-numbers.md | 15 | 0 |
| math/numbers/real-numbers.md | 27 | 3 |
| math/probability-information/information-theory.md | 8 | 0 |
| math/topology/compactness.md | 16 | 1 |
| math/topology/general-topology.md | 17 | 0 |
| math/topology/metric-spaces.md | 0 | 1 |
