# Database - cluster `zeta`

_Generated from `zeta.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**40 files / 1035 Qed.** Score distribution: s5=0 / s4=0 / s3=3 / s2=19 / s1=17 / s0=1

---

## #1800 - `src/zeta/ApproximateZeros.v` - score 3 (new-framing)

**Approximate zeros over Q: three equivalent forms of a statement about strip processes**

- **Topic.** is_approx_zero of partial zeta, an approx-zero tree (decidable, monotone, thin), margins decreasing, and strip_three_forms_equiv (zeros <-> process <-> fixed-point).
- **Role.** Zeta/RH (epsilon framing). Self-contained. Book Part XIII.
- **Counts.** Qed 34 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, Bool, Qround, List, Classical_Pred_Type; ToS: CauchyReal; ToS: ProcessTypes; ToS: ProcessContinuumHypothesis; ToS: SeriesConvergence; ToS: MonotoneConvergence; ToS: zeta.ZetaProcess; ToS: zeta.ZetaExplicitModulus; ToS: zeta.ZetaZeros; ToS: zeta.RH_Statement; ToS: zeta.ZeroStructure; ToS: stdlib.TComplex
- **E/R/R.** _Elements:_ частичные суммы дзеты; приближённые нули. _Roles:_ Три эквивалентные формы утверждения о процессах полосы (нули/процесс/неподвижная точка). _Rules:_ approx_zero_tree decidable/monotone; strip_three_forms_equiv. _P4:_ Разрешимое дерево приближённых нулей частичных сумм + три эквивалентные формы утверждения о процессах полосы; margins убывают как процесс.
- **Classical counterpart.** Approximate zeros of partial zeta sums and an epsilon-RH are an analytic-number-theory device; NEW is only the P4 framing: a decidable tree of approximate zeros and three equivalent forms (zeros / process / fixed-point) of a statement about strip processes, strip_three_forms_equiv, axiom-free.
- **Tags.** zeta, RH, three-equivalence, fixed-point, new-framing

**Lemmas (34):**

| name | kind | role |
|---|---|---|
| `inject_Z_pos` | Lemma |  |
| `inject_Z_le` | Lemma |  |
| `Qpow_pos` | Lemma |  |
| `is_approx_zero approx_zero_tree_decidable approx_zeros_enumerable strip_three_forms_equiv margin_decreasing/vanishes zeta_partial_positive integer_zeta_not_zero` | Definition/Lemma/Theorem | приближённые нули, дерево, RH-эквивалентность |
| `approx_zero_tree` | Definition |  |
| `Qpow_1_l` | Lemma |  |
| `zeta_partial_at_0` | Lemma |  |
| `approx_zero_tree_root` | Lemma |  |
| `approx_zero_collection` | Definition |  |
| `approx_zero_weaken` | Lemma |  |
| `zeta_k2_not_approx_zero` | Lemma |  |
| `zeta_1_unbounded` | Lemma |  |
| `zeta_1_no_approx_zero` | Lemma |  |
| `approx_tree_root_alive` | Lemma |  |
| `approx_collection_well_defined` | Lemma |  |
| `approx_tree_monotone` | Lemma |  |
| `approx_collection_monotone` | Lemma |  |
| `approx_zeros_enumerable_structural` | Lemma |  |
| `approx_collection_thin` | Lemma |  |
| `zeta_partial_0` | Lemma |  |
| `zeta_lower_bound` | Lemma |  |
| `margin_positive` | Lemma |  |
| `zeta_k_at_0_in_tree` | Lemma |  |
| `is_critical_epsilon` | Definition |  |
| `zeta_partial_stage0_is_one` | Lemma |  |
| `eps_midpoint_exists` | Lemma |  |
| `zero_vs_approx` | Lemma |  |
| `strip_on_line_implies_re_to_half` | Lemma |  |
| `strip_re_to_half_implies_self_reflect` | Lemma |  |
| `strip_self_reflect_implies_on_line` | Lemma |  |
| `tree_depth` | Definition |  |
| `margin_at_depth` | Definition |  |
| `margin_at_depth_pos` | Lemma |  |
| `zeta_partial_k0_grows` | Lemma |  |

**Key lemmas (deep):**

- **`strip_three_forms_equiv`** - RH переформулирована как ТРОЙНАЯ эквивалентность: нули-на-линии ⟺ процесс ⟺ неподвижная точка отражения. Не доказательство RH, а её переобрамление как разрешимого/процессного вопроса (вена C/E). Margins убывают как процесс. _(RH, three-equivalence, fixed-point, P4)_

**Uniqueness - score 3 (new-framing).** Разрешимое дерево приближённых нулей + три эквивалентные формы утверждения о процессах полосы, без аксиом.
> _Caveat:_ НЕ доказательство RH; переобрамление как процессный/неподвижно-точечный вопрос. RH остаётся open. [04.12.2026, Часть XIII, решение автора 38-а: имена переименованы по смыслу — RH_three_equiv → strip_three_forms_equiv. Посылка этих утверждений — утверждение о процессах полосы или модельное утверждение (оба опровергнуты, см. RH_Forms.v и RH_ModelStatementsRefuted.v), гипотезой Римана она не является. Слова карточки и оценка оставлены прежними до слова автора.] [05.12.2026, Часть XIII, шаг 3, решение автора 52-а: доказательство zeta_1_unbounded заменено — стадия выписана (harmonic_index B, harmonic_unbounded_explicit из ZetaExplicitModulus.v), закон исключённого третьего не используется. По Print Assumptions все 41 объявление файла без допущений (прежде zeta_1_unbounded и zeta_1_no_approx_zero стояли на classic). Имя и формулировка прежние.] [05.12.2026, Часть XIII, шаг 8, решение автора 78-а: заголовок, роли, P4, заявка и классический аналог названы по смыслу — три эквивалентные формы утверждения о процессах полосы, а не «RH как тройная эквивалентность». Оценка прежняя.] [05.12.2026, после закрытия Части XIII, решение автора 77-а: имена переименованы по смыслу — RH_epsilon → approx_zeros_enumerable, RH_epsilon_structural → approx_zeros_enumerable_structural. Утверждения и доказательства прежние; прежние имена читались как утверждение о самой гипотезе, утверждения говорят о модели и о процессах.]

---

## #1801 - `src/zeta/ArithmeticCommutator.v` - score 2 (methods)

**Arithmetic commutator over Q: derived from the real operators + general nonpositivity (June 2026)**

- **Topic.** Finite matrix calculus on K-node truncations (sum_nodes/mat_mul_at), the commutator of mult_adj and add_adj, symmetry of both adjacencies, commutator antisymmetry, the general law Tr([M,A]^2) <= 0 for every K, and the concrete values -128/-268/-476 now DERIVED by vm_compute.
- **Role.** Zeta (arithmetic commutator, derived). Imports DivisibilityGraph (the real operators). June 2026 forward-fix: the hardcoded value table replaced by the actual matrix computation — values matched; + general theorem tr_comm_sq_nonpos.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lia, Arith, Bool, Qabs, Lqa; ToS: zeta.DivisibilityGraph
- **E/R/R.** _Elements:_ арифметический коммутатор. _Roles:_ некоммутативность как аналогия Гейзенберга. _Rules:_ comm_grows; noncomm; comm_monotone. _P4:_ след коммутатора ВЫЧИСЛЕН из настоящих операторов на конечном обрезе (P4); негативность — ОБЩАЯ теорема из антисимметрии; Гейзенберг-фрейминг остаётся аналогией (без неравенства неопределённости).
- **Classical counterpart.** Tr([M,A]^2) <= 0 for symmetric real matrices is standard linear algebra; NEW: nothing mathematically — but since June 2026 the file is honest machinery: the trace is COMPUTED from the actual divisibility/successor adjacency operators (was a hardcoded lookup; values verified to match: -128/-268/-476), with the general nonpositivity law derived from commutator antisymmetry.
- **Tags.** zeta, commutator, derived, methods

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `sum_nodes` | Fixpoint |  |
| `mat_mul_at` | Definition |  |
| `comm_at` | Definition |  |
| `tr_comm_sq_arith comm_12/20/30 comm_grows noncomm comm_negative comm_monotone` | Definition/Lemma | коммутатор, рост, некоммутативность |
| `sum_nodes_ext` | Lemma |  |
| `mult_adj_symmetric` | Lemma |  |
| `add_adj_symmetric` | Lemma |  |
| `mat_mul_swap` | Lemma |  |
| `comm_antisymmetric` | Lemma |  |
| `sum_nodes_nonpos` | Lemma |  |
| `tr_comm_sq_nonpos` | Theorem |  |
| `comm_grows_20_30` | Lemma |  |
| `comm_grows_12_20` | Lemma |  |
| `arithmetic_larger_20` | Lemma |  |
| `arithmetic_larger_12` | Lemma |  |
| `noncomm_12` | Lemma |  |
| `noncomm_20` | Lemma |  |
| `comm_negative_12` | Lemma |  |
| `comm_negative_20` | Lemma |  |
| `comm_trivial` | Lemma |  |

**Key lemmas (deep):**

- **`tr_comm_sq_nonpos`** - Tr([M,A]^2) <= 0 на КАЖДОМ обрезе K — выведено из антисимметрии коммутатора симметричных операторов (делимость и соседство), а конкретные -128/-268/-476 — vm_compute из настоящих матриц (June 2026: была захардкоженная таблица; значения совпали). Некоммутативность мультипликативной и аддитивной структур N — теперь теорема с инстансами. _(commutator, antisymmetry, derived, nonpositivity)_

**Uniqueness - score 2 (methods).** Коммутатор делимость×соседство ВЫЧИСЛЕН из операторов на Q-обрезах + общий закон Tr([M,A]^2)<=0 из антисимметрии; значения -128/-268/-476 выведены, не заявлены.
> _Caveat:_ Линейная алгебра стандартна; Гейзенберг-имя остаётся ФРЕЙМИНГОМ (нет неравенства неопределённости и связи с нулями) — честно помечено в шапке.

---

## #1802 - `src/zeta/ArithmeticHeisenbergSynthesis.v` - score 1 (exposition)

**Arithmetic Heisenberg synthesis**

- **Topic.** A synthesis tying noncommutative arithmetic, commutator growth, Mobius spin types, the critical hierarchy, Ising structure, and Mertens oscillation.
- **Role.** Zeta synthesis (Heisenberg analogies). Self-contained. June 2026 honest layering: commutator core DERIVED (real operators + general nonpositivity law, +commutator_trace_nonpositive), Mobius/Mertens real computations; Lee-Yang loci and critical exponents remain ANALOGY-DATA (enum labels + literature constants).
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, Arith, Qabs; ToS: zeta.DivisibilityGraph; ToS: zeta.ArithmeticCommutator; ToS: zeta.MobiusSpin; ToS: zeta.LeeYangAnalogy; ToS: zeta.PrimeCountingCritical
- **E/R/R.** _Elements:_ арифметические аналогии Гейзенберга. _Roles:_ синтез как роль сборки аналогий. _Rules:_ commutator_growth; mobius_spin; mertens_oscillation. _P4:_ сборка аналогий (Element); эвристика.
- **Classical counterpart.** Bundling the arithmetic-Heisenberg analogies (Mobius spin, commutator growth, Mertens) is exposition; NEW: nothing — a synthesis of the zeta toy-analogies.
- **Tags.** zeta, synthesis, heisenberg, exposition

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `arithmetic_heisenberg_synthesis noncommutative_arithmetic commutator_growth mobius_spin_types critical_hierarchy ising_structure mertens_oscillation` | Theorem | синтез Гейзенберг-аналогий |
| `commutator_trace_nonpositive` | Theorem |  |
| `zero_locus_labels_distinct` | Theorem |  |
| `pnt_accuracy` | Theorem |  |
| `hub_structure` | Theorem |  |

**Key lemmas (deep):**

- **`arithmetic_heisenberg_synthesis`** - Сборка дзета-аналогий (некоммутативность, спин Мёбиуса, иерархия, Изинг, осцилляция Мертенса) в одну картину над Q. Эвристический синтез, не теорема. _(synthesis, heisenberg, zeta)_

**Uniqueness - score 1 (exposition).** Синтез арифметических Гейзенберг-аналогий дзеты.
> _Caveat:_ Эвристическая сборка; ценность — связная картина.

---

## #1803 - `src/zeta/ComplexZeta.v` - score 2 (new-framing)

**Complex zeta over Q: integer values, pole at 1**

- **Topic.** TComplex, harmonic = zeta(1) (divergent), zeta at integers (real, bounded, in [1,2]), pole strength unbounded, the zeta dichotomy (bounded process vs divergent at 1).
- **Role.** Zeta (complex values/pole). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 29 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, ZArith.ZArith, Arith.PeanoNat; ToS: CauchyReal; ToS: SeriesConvergence; ToS: stdlib.TComplex; ToS: zeta.ZetaProcess; ToS: zeta.ZetaExplicitModulus
- **E/R/R.** _Elements:_ комплексная дзета TComplex; гармонический ряд. _Roles:_ дзета как процесс; полюс в 1 как role-limit. _Rules:_ harmonic_diverges; zeta_integer bounded; zeta_dichotomy. _P4:_ дзета — процесс частичных сумм; полюс в s=1 (harmonic_diverges) = role-limit; иначе ограничен (Element).
- **Classical counterpart.** Zeta at integer points (harmonic divergence at 1, convergence and bounds elsewhere) is classical; NEW: nothing — exact Q complex-zeta values with a pole-strength dichotomy.
- **Tags.** zeta, complex, pole, process, new-framing

**Lemmas (23):**

| name | kind | role |
|---|---|---|
| `harmonic_sum` | Fixpoint |  |
| `TComplex harmonic_eq_zeta_1 harmonic_diverges zeta_complex_at_integer zeta_integer_real/bounded zeta_dichotomy zeta_process_bounded zeta_1_unbounded pole_strength complex_zeta_summary` | Definition/Lemma | комплексная дзета, полюс, дихотомия June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `harmonic_sum_0` | Lemma |  |
| `harmonic_sum_1` | Lemma |  |
| `harmonic_sum_pos` | Lemma |  |
| `harmonic_sum_nonneg` | Lemma |  |
| `harmonic_sum_increasing` | Lemma |  |
| `zeta_integer_re` | Lemma |  |
| `zeta_integer_norm` | Lemma |  |
| `zeta_partial_ge_1` | Theorem |  |
| `zeta_partial_le_2` | Theorem |  |
| `zeta_partial_positive` | Theorem |  |
| `zeta_at_1_is_harmonic` | Lemma |  |
| `harmonic_ge_1` | Lemma |  |
| `harmonic_sum_2` | Lemma |  |
| `harmonic_sum_4_ge_2` | Lemma |  |
| `harmonic_monotone` | Lemma |  |
| `pole_unbounded` | Theorem |  |
| `zeta_computable` | Lemma |  |
| `pole_gap_nonneg` | Lemma |  |
| `pole_gap_grows` | Lemma |  |
| `zeta_2_in_interval` | Theorem |  |
| `modulus_bound_integer` | Theorem |  |

**Key lemmas (deep):**

- **`zeta_dichotomy`** - Дзета-дихотомия: при s≠1 процесс частичных сумм ограничен (Element), при s=1 расходится (полюс, role-limit). Дзета как процесс над Q, полюс = role-limit. Вена C в теории чисел. _(zeta, pole, dichotomy, process)_

**Uniqueness - score 2 (new-framing).** Комплексная дзета над Q как процесс с дихотомией ограничен/полюс-в-1 (harmonic_diverges).
> _Caveat:_ Значения дзеты и полюс классичны; ново — процессная дихотомия. [05.12.2026, Часть XIII, шаг 3, решение автора 47-а: доказательство harmonic_diverges заменено — стадия выписана (harmonic_index M и harmonic_unbounded_explicit из ZetaExplicitModulus.v), закон исключённого третьего не используется. По Print Assumptions все объявления файла без допущений (прежде пять — harmonic_diverges, pole_unbounded, zeta_dichotomy, zeta_1_unbounded, complex_zeta_summary — стояли на classic). Имя и формулировка теоремы прежние.] [10.12.2026, приёмка сдачи Carbon по Части XIII, решение автора 293-а: местная копия записи TComplex и определения tc_norm_sq удалена, файл импортирует stdlib.TComplex — запись комплексного числа одна на весь слой src/zeta. Объявлений 31 (было 33), 29 Qed, все без допущений; зависимые файлы (86) собраны, их допущения прежние. Импорт ToS_Axioms убран (решение 292-а).]

---

## #1804 - `src/zeta/ContractionZeros.v` - score 3 (synthesis+observation)

**Contraction & zeros: reflection is an isometry, NOT a contraction (the sharp RH obstruction)**

- **Topic.** A Euclidean critical metric, reflect_isometry and reflect_not_contraction_euclidean, a weighted distance, a corrected reflect-iterate moving toward Re=1/2, and the critical line minimizing reflect-distance.
- **Role.** Zeta/RH FLAGSHIP (vein C/E sharp observation). Book Part XIII flagship. Self-contained. June 2026: with the upstream FE axiom eliminated, reflect_zero_nontrivial / strip_on_line_symmetric are Closed under the global context (verified).
- **Counts.** Qed 43 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith; ToS: CauchyReal; ToS: stdlib.TComplex; ToS: zeta.ZetaZeros; ToS: zeta.ZetaProcess; ToS: zeta.FunctionalEquation; ToS: zeta.RH_Statement; ToS: FixedPoint
- **E/R/R.** _Elements:_ критическая метрика; отражение reflect (s↦1−s). _Roles:_ отражение как ИЗОМЕТРИЯ (не сжатие); критическая линия как ось симметрии. _Rules:_ reflect_isometry; reflect_not_contraction_euclidean; critical_line_minimizes_reflect_dist. _P4:_ ★ отражение — ИЗОМЕТРИЯ, НЕ сжатие ⟹ RH НЕ наивная задача неподвижной точки/Банаха; критическая линия минимизирует reflect-расстояние.
- **Classical counterpart.** The functional-equation reflection s -> 1-s pairing zeros, and the critical line as the symmetry axis, are classical; NEW is the sharp observation: the reflection is an ISOMETRY (not a contraction) in the Euclidean metric, so RH is NOT a naive fixed-point/Banach problem — reflect_not_contraction_euclidean, with a corrected metric where the critical line minimizes reflect-distance.
- **Tags.** zeta, RH, isometry, fixed-point, sharp-observation, flagship

**Lemmas (46):**

| name | kind | role |
|---|---|---|
| `euclidean_dist` | Definition |  |
| `euclidean_dist_nonneg` | Lemma |  |
| `Qabs_minus_sym` | Lemma |  |
| `euclidean_dist_sym` | Lemma |  |
| `euclidean_dist_self` | Lemma |  |
| `Qabs_triangle` | Lemma |  |
| `euclidean_dist_triangle reflect_isometry reflect_not_contraction_euclidean weighted_dist no_L1_contraction critical_line_minimizes_reflect_dist re_fixed_point_half reflect_critical_line corrected_re_moves_toward_half` | Lemma/Theorem/Definition | ★ отражение изометрия не сжатие; критическая линия минимизирует |
| `CriticalMetric` | Record |  |
| `euclidean_metric` | Definition |  |
| `euclidean_dist_pos_witness` | Lemma |  |
| `reflect_not_contractive_isometric` | Theorem |  |
| `tc_re_nat` | Definition |  |
| `zeta_weight` | Definition |  |
| `zeta_weight_nonneg` | Lemma |  |
| `weighted_denom_pos` | Lemma |  |
| `weighted_dist_nonneg` | Lemma |  |
| `weighted_dist_sym` | Lemma |  |
| `weighted_dist_le_euclidean` | Lemma |  |
| `contraction_ratio` | Definition |  |
| `ratio_at_known_zero_14` | Lemma |  |
| `ratio_functional_eq` | Lemma |  |
| `corrected_reflect` | Definition |  |
| `corrected_iterate` | Fixpoint |  |
| `re_corrected` | Definition |  |
| `corrected_im_unchanged` | Lemma |  |
| `corrected_re_bounded_change` | Lemma |  |
| `re_corrected_contraction_test` | Lemma |  |
| `corrected_double_differs_re` | Lemma |  |
| `corrected_iterate_0` | Lemma |  |
| `corrected_iterate_S` | Lemma |  |
| `reflect_preserves_strip_width` | Lemma |  |
| `reflect_re_formula` | Lemma |  |
| `reflect_im_formula` | Lemma |  |
| `dist_to_reflect` | Lemma |  |
| `re_corrected_fn` | Definition |  |
| `re_corrected_at_half_sym` | Lemma |  |
| `contraction_approx_fixed` | Lemma |  |
| `strip_on_line_pointwise` | Lemma |  |
| `reflect_zero_nontrivial` | Lemma |  |
| `strip_on_line_near_reflect` | Lemma |  |
| `strip_on_line_symmetric` | Lemma |  |
| `critical_line_dist_im_only` | Lemma |  |
| `dist_to_conj` | Lemma |  |
| `weighted_dist_self` | Lemma |  |
| `tc_re_nat_ge_2` | Lemma |  |
| `zeta_weight_positive` | Lemma |  |

**Key lemmas (deep):**

- **`reflect_not_contraction_euclidean`** - ★ Резкое наблюдение: отражение s↦1−s — ИЗОМЕТРИЯ (сохраняет расстояние), а НЕ сжатие. Значит RH НЕЛЬЗЯ свести к наивной банаховой неподвижной точке (как могла бы подсказать вена C). Критическая линия минимизирует reflect-расстояние, но без сжатия нет автоматической сходимости. Флагман Части XIII — честная граница процессного подхода к RH. _(RH, isometry-not-contraction, fixed-point, sharp-obstruction)_
- **`critical_line_minimizes_reflect_dist`** - Критическая линия Re=1/2 минимизирует расстояние до отражения (ось симметрии функционального уравнения) над Q. Объясняет, ПОЧЕМУ Re=1/2 особая — но изометрия (не сжатие) не даёт доказательства RH. _(critical-line, reflection, minimum)_

**Uniqueness - score 3 (synthesis+observation).** Резкое наблюдение: отражение функц. уравнения — ИЗОМЕТРИЯ, НЕ сжатие ⟹ RH не наивная банахова задача неподвижной точки; критическая линия минимизирует reflect-расстояние. Честная граница процессного подхода.
> _Caveat:_ НЕ доказательство RH; ценность — точное наблюдение, почему процессный/неподвижно-точечный подход НЕ замыкает RH (изометрия). Флагман Части XIII. [04.12.2026, Часть XIII, решение автора 38-а: имена переименованы по смыслу — RH_critical_strip_symmetric → strip_on_line_symmetric. Посылка этих утверждений — утверждение о процессах полосы или модельное утверждение (оба опровергнуты, см. RH_Forms.v и RH_ModelStatementsRefuted.v), гипотезой Римана она не является. Слова карточки и оценка оставлены прежними до слова автора.]

---

## #1805 - `src/zeta/DivisibilityGraph.v` - score 1 (exposition)

**Divisibility graph over the integers**

- **Topic.** Multiplication/addition adjacency, 1 as a hub, prime divisibility, chains, symmetry, degrees.
- **Role.** Zeta (arithmetic graph). Self-contained.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lia, Lra, Arith
- **E/R/R.** _Elements:_ граф делимости/умножения; узел 1 как хаб. _Roles:_ делимость как роль рёбер. _Rules:_ one_hub; prime_div; chain. _P4:_ граф делимости конечно-проверяем (Element).
- **Classical counterpart.** A divisibility/multiplication graph on integers (1 as a hub, prime edges) is elementary; NEW: nothing — exact Q/nat divisibility-graph adjacency.
- **Tags.** zeta, divisibility, graph, exposition

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `divides mult_adj add_adj one_hub prime_div chain degree mult_symmetric coprime` | Definition/Lemma | граф делимости, хаб, цепи |
| `one_hub_1` | Lemma |  |
| `one_hub_4` | Lemma |  |
| `one_hub_9` | Lemma |  |
| `no_div` | Lemma |  |
| `chain_01` | Lemma |  |
| `chain_12` | Lemma |  |
| `chain_not` | Lemma |  |
| `mult_symmetric_2_4` | Lemma |  |
| `degree_one_5` | Lemma |  |
| `degree_two_6` | Lemma |  |
| `one_hub_2` | Lemma |  |
| `one_hub_3` | Lemma |  |
| `three_divides_six` | Lemma |  |
| `coprime_5_7` | Lemma |  |
| `chain_23` | Lemma |  |
| `chain_34` | Lemma |  |
| `mult_no_self` | Lemma |  |
| `add_no_self` | Lemma |  |

**Key lemmas (deep):**

- **`one_hub_1`** - 1 — хаб графа делимости (делит всё) над Q/nat. Element-сторона: арифметическая структура как граф (мост к дзета-аналогиям). _(divisibility, graph, hub)_

**Uniqueness - score 1 (exposition).** Граф делимости целых (1=хаб, простые рёбра, цепи).
> _Caveat:_ Элементарная теория чисел; ценность — графовая структура.

---

## #1806 - `src/zeta/EulerExtension.v` - score 2 (methods)

**Euler product extension over Q: process, no real zeros**

- **Topic.** Euler factor process, partial products (monotone, bounded, < 2), no real zeros, oscillation vanishing, the generalized Euler process Cauchy.
- **Role.** Zeta (Euler product process). Self-contained.
- **Counts.** Qed 46 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, PeanoNat, List; ToS: CauchyReal; ToS: MonotoneConvergence; ToS: SeriesConvergence; ToS: ProcessGeneral; ToS: stdlib.Primes; ToS: zeta.ZetaProcess; ToS: zeta.EulerProduct
- **E/R/R.** _Elements:_ эйлеровы множители; частичные произведения. _Roles:_ эйлеров продукт как процесс; нет вещественных нулей. _Rules:_ euler_partial monotone/bounded; no_real_zeros; euler_gen_cauchy. _P4:_ эйлеров продукт — процесс частичных произведений (Element); сходится (Cauchy), нет вещественных нулей.
- **Classical counterpart.** The Euler product partial sums (factor monotonicity, bounded deviation, no real zeros, oscillation) are classical analytic number theory; NEW: nothing — exact Q Euler-product process with Cauchy generation.
- **Tags.** zeta, euler-product, process, methods

**Lemmas (48):**

| name | kind | role |
|---|---|---|
| `euler_process_at` | Definition |  |
| `euler_factor_1` | Lemma |  |
| `euler_partial_1_lower` | Lemma |  |
| `inject_Z_S` | Lemma |  |
| `full_factor_product` | Fixpoint |  |
| `seq_snoc` | Lemma |  |
| `sieve_step` | Lemma |  |
| `Qprod_app_singleton` | Lemma |  |
| `Qprod_app_nil` | Lemma |  |
| `euler_partial_step` | Lemma |  |
| `euler_process euler_partial_mono/lt_2 no_real_zeros euler_oscillation/vanishes euler_gen_cauchy full_factor_formula` | Definition/Lemma | эйлеров продукт-процесс, нет нулей, Cauchy |
| `euler_factor_2_val` | Lemma |  |
| `full_factor_formula_cross` | Lemma |  |
| `full_factor_lt_2` | Lemma |  |
| `euler_partial_le_full` | Lemma |  |
| `full_factor_pos` | Lemma |  |
| `full_factor_step` | Lemma |  |
| `cross_step` | Lemma |  |
| `euler_ratio_le_full` | Lemma |  |
| `euler_partial_nondecreasing` | Lemma |  |
| `stage_gap_algebra` | Lemma |  |
| `euler_stage_error` | Theorem |  |
| `euler_modulus` | Definition |  |
| `euler_modulus_spec` | Lemma |  |
| `euler_gap_lt` | Lemma |  |
| `euler_process_cauchy_explicit` | Theorem |  |
| `euler_convergent_k2` | Theorem |  |
| `euler_partial_1_at_2` | Lemma |  |
| `euler_partial_1_at_3` | Lemma |  |
| `euler_1_exceeds_k2_bound` | Lemma |  |
| `euler_1_at_least_3` | Lemma |  |
| `euler_process_type_transition` | Theorem |  |
| `euler_growth` | Definition |  |
| `euler_growth_pos` | Lemma |  |
| `euler_growth_at_prime` | Lemma |  |
| `euler_growth_at_composite` | Lemma |  |
| `euler_growth_bounded` | Lemma |  |
| `euler_lower_bound` | Definition |  |
| `lower_bound_positive` | Lemma |  |
| `lower_bound_increasing` | Lemma |  |
| `oscillation_nonneg` | Lemma |  |
| `oscillation_vanishes` | Theorem |  |
| `oscillation_convergent_k2` | Lemma |  |
| `euler_k2_bounded_deviation` | Lemma |  |
| `full_product_value_2` | Lemma |  |
| `full_product_value_3` | Lemma |  |
| `full_product_lt_2_tight` | Lemma |  |
| `euler_gen_extension` | Definition |  |

**Key lemmas (deep):**

- **`no_real_zeros`** - Эйлеров продукт не имеет вещественных нулей (множители > 1) над Q — частичные произведения сходятся как процесс (Cauchy). Element-сторона: дзета через эйлеров продукт как процесс. _(euler-product, no-zeros, process)_

**Uniqueness - score 2 (methods).** Эйлеров продукт над Q как Cauchy-процесс (множители>1, нет вещественных нулей, ограничен).
> _Caveat:_ Эйлеров продукт классичен; вклад — процессная Q-формализация. [05.12.2026, Часть XIII, шаг 5, решение автора 57-а: доказательство euler_convergent_k2 заменено — стадия выписана (euler_modulus eps — удвоенный знаменатель eps; euler_stage_error, euler_process_cauchy_explicit; блок написан при вычитке и перенесён из EulerSumProduct.v), закон исключённого третьего не используется. По Print Assumptions все 53 объявления файла без допущений (прежде шесть стояли на classic: euler_convergent_k2, euler_process_type_transition, oscillation_vanishes, oscillation_convergent_k2, euler_k2_bounded_deviation, euler_gen_cauchy). Имя и формулировка прежние.]

---

## #1807 - `src/zeta/EulerProduct.v` - score 1 (exposition)

**Euler product over Q: zero-free factors**

- **Topic.** Qprod machinery, Euler factors (>1, <=2, monotone), partial products zero-free, the Euler process.
- **Role.** Zeta (Euler product core). Self-contained.
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, PeanoNat, List; ToS: CauchyReal; ToS: SeriesConvergence; ToS: ProcessGeneral; ToS: stdlib.Primes; ToS: zeta.ZetaProcess
- **E/R/R.** _Elements:_ эйлеровы множители; Qprod. _Roles:_ эйлеров продукт как роль (бесконечное произведение). _Rules:_ euler_factor_gt_1; zero_free_partial. _P4:_ эйлеровы множители > 1, частичные продукты zero-free (Element).
- **Classical counterpart.** The Euler product factors (>1, bounded, monotone in prime/exponent) are classical; NEW: nothing — exact Q Euler factors with zero-free partial products.
- **Tags.** zeta, euler-product, exposition

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `Qprod euler_factor euler_factor_gt_1/le_2 euler_partial zero_free_partial euler_factor_p/k_monotone euler_gen_process` | Definition/Lemma | эйлеровы множители, zero-free продукты |
| `Qprod_nil` | Lemma |  |
| `fold_left_Qmult_pos` | Lemma |  |
| `Qprod_pos` | Lemma |  |
| `fold_left_Qmult_ge_1` | Lemma |  |
| `Qprod_ge_1` | Lemma |  |
| `Qprod_singleton` | Lemma |  |
| `fold_left_Qmult_app` | Lemma |  |
| `nat_power_ge_2` | Lemma |  |
| `euler_factor_denom_pos` | Lemma |  |
| `euler_factor_pos` | Lemma |  |
| `euler_factor_ge_1` | Lemma |  |
| `euler_process` | Definition |  |
| `sieve_all_ge_2` | Lemma |  |
| `euler_partial_pos` | Lemma |  |
| `euler_partial_ge_1` | Lemma |  |
| `euler_partial_0` | Lemma |  |
| `euler_partial_1` | Lemma |  |
| `euler_partial_nonzero` | Theorem |  |
| `euler_factor_2_2` | Lemma |  |
| `euler_factor_3_2` | Lemma |  |
| `euler_factor_5_2` | Lemma |  |
| `euler_factor_p_monotone` | Lemma |  |
| `euler_partial_bound_monotone` | Lemma |  |

**Key lemmas (deep):**

- **`zero_free_partial`** - Частичные эйлеровы продукты zero-free (каждый множитель > 1) над Q точно. Element-сторона: основа дзета-через-эйлеров-продукт. _(euler-product, zero-free)_

**Uniqueness - score 1 (exposition).** Эйлеровы множители над Q (>1, zero-free частичные продукты).
> _Caveat:_ Классика; ценность — Q-точность.

---

## #1808 - `src/zeta/ExplicitFormula.v` - score 2 (new-framing)

**Explicit formula over Q: RH = optimal PNT error**

- **Topic.** Zero contributions, RH vs de la Vallee-Poussin error (RH strictly better), pole correction, RH implies PNT-optimal implies half-line, zeros toward 1/2, and an axiom check.
- **Role.** Zeta/RH (explicit formula). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 28 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, ZArith.ZArith, Arith.PeanoNat; ToS: CauchyReal; ToS: SeriesConvergence; ToS: zeta.ZetaProcess; ToS: zeta.ComplexZeta; ToS: zeta.PartialSumZeros; ToS: zeta.ZeroFreeRegion
- **E/R/R.** _Elements:_ вклады нулей; ошибка ТРПЧ. _Roles:_ RH как критическая-линия-оптимальность. _Rules:_ rh_better_than_dvp; strip_sigma_half_implies_pnt_optimal; critical_line_optimal. _P4:_ RH ⟺ оптимальная ошибка ТРПЧ (критическая линия); explicit_formula_axiom_check — честный статус.
- **Classical counterpart.** The explicit formula linking zeros to the PNT error, and that RH gives the optimal (sqrt) error, is classical; NEW is only the framing: RH = critical-line-optimal, with an axiom_check showing the formula's status.
- **Tags.** zeta, explicit-formula, RH, PNT, new-framing

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `zero_contribution rh_contribution pnt_rh_error dvp_pnt_error rh_better_than_dvp strip_sigma_half_implies_pnt_optimal critical_line_optimal explicit_formula_axiom_check` | Definition/Lemma/Theorem | вклады нулей, RH=оптимальная ошибка June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `zero_contribution_nonneg` | Lemma |  |
| `zero_contribution_at_0` | Lemma |  |
| `zero_contribution_half` | Lemma |  |
| `zero_contribution_one` | Lemma |  |
| `zero_contribution_monotone_beta` | Lemma |  |
| `rh_contribution_nonneg` | Lemma |  |
| `rh_contribution_eq` | Lemma |  |
| `pnt_rh_error_nonneg` | Lemma |  |
| `dvp_pnt_error_nonneg` | Lemma |  |
| `rh_strictly_better` | Lemma |  |
| `dvp_error_at_0` | Lemma |  |
| `rh_error_at_0` | Lemma |  |
| `dvp_error_uses_boundary` | Lemma |  |
| `explicit_formula_level` | Definition |  |
| `explicit_formula_computable` | Lemma |  |
| `pole_correction` | Definition |  |
| `pole_correction_positive` | Lemma |  |
| `pole_correction_grows` | Lemma |  |
| `pole_correction_unbounded` | Lemma |  |
| `truncated_zero_count` | Lemma |  |
| `explicit_formula_step` | Lemma |  |
| `explicit_formula_step_bound` | Lemma |  |
| `strip_sigma_is_half` | Definition |  |
| `pnt_optimal` | Definition |  |
| `pnt_optimal_implies_half_line` | Theorem |  |
| `zero_symmetry` | Lemma |  |
| `zeros_toward_half` | Lemma |  |
| `explicit_formula_summary` | Theorem |  |

**Key lemmas (deep):**

- **`strip_sigma_half_implies_pnt_optimal`** - RH ⟹ оптимальная (√x) ошибка ТРПЧ, и оптимальность ⟹ нули на половинной линии — переобрамление RH как критической-линии-оптимальности над Q. Не доказательство, а эквивалентная формулировка. _(explicit-formula, RH, PNT-optimal)_

**Uniqueness - score 2 (new-framing).** Явная формула над Q: RH ⟺ оптимальная ошибка ТРПЧ (критическая линия), RH лучше de-la-Vallee-Poussin.
> _Caveat:_ Связь нули↔ошибка ТРПЧ классична; ново — Q-формулировка эквивалентности, не доказательство RH. [04.12.2026, Часть XIII, решение автора 38-а: имена переименованы по смыслу — rh_implies_pnt_optimal → strip_sigma_half_implies_pnt_optimal. Посылка этих утверждений — утверждение о процессах полосы или модельное утверждение (оба опровергнуты, см. RH_Forms.v и RH_ModelStatementsRefuted.v), гипотезой Римана она не является. Слова карточки и оценка оставлены прежними до слова автора.]

---

## #1809 - `src/zeta/FunctionalEquation.v` - score 2 (new-framing)

**Functional equation over Q: reflection involution, zero quadruple (axiom eliminated 06.2026)**

- **Topic.** The reflection s -> 1-s (involutive), reflect on zeros, RH iff reflect-equiv, the zero quadruple {rho, 1-rho, conj} collapsing on the critical line — FE structure a 2-line Lemma since June 2026 (was the branch's one axiom).
- **Role.** Zeta/RH (functional equation). 0 axioms since June 2026: functional_equation_structure is a 2-line Lemma (in_strip_cauchy = Cauchy + strip, both reflection-stable); the analytic FE stays in prose. Self-contained otherwise.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith; ToS: CauchyReal; ToS: stdlib.TComplex; ToS: zeta.ZetaZeros; ToS: zeta.RH_Statement
- **E/R/R.** _Elements:_ отражение reflect (s↦1−s); нули. _Roles:_ функциональное уравнение как роль симметрии; четвёрка нулей. _Rules:_ reflect_involutive; strip_on_line_iff_reflect_equiv; strip_on_line_quadruple_collapses. _P4:_ ★ functional_equation_structure — ЛЕММА с June 2026 (in_strip_cauchy = Коши∧полоса, оба отражательно-устойчивы; аналитическое ФУ о занулении — в прозе); четвёрка нулей коллапсирует на критической линии.
- **Classical counterpart.** The Riemann functional equation pairing a nontrivial zero rho with 1-rho (and the reflection involution) is classical; the structure WAS an axiom until June 2026; now a 2-line LEMMA — in_strip_cauchy is formally Cauchy + critical strip (no vanishing condition), both conjuncts reflection-stable; the ANALYTIC FE (about actual zeta vanishing) stays unformalized in prose; NEW: only the P4 reading (zero quadruple collapses on the critical line).
- **Tags.** zeta, functional-equation, reflection, axiom, new-framing
- **Notes.** June 2026: axiom ELIMINATED — functional_equation_structure is a 2-line Lemma (Cauchy+strip both reflection-stable; the NAME promised the analytic FE, the statement was free). Print Assumptions of the reflection layer: Closed under the global context. axioms=0.

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `reflect reflect_involutive reflect_re/im on_critical_line_reflect_re strip_on_line_iff_reflect_equiv zero_quadruple quadruple_all_nontrivial strip_on_line_quadruple_collapses reflect_conj_commute` | Definition/Lemma/Theorem | ★ отражение, RH⟺reflect-equiv, четвёрка нулей |
| `reflect_zero` | Definition |  |
| `reflect_zero_involutive` | Lemma |  |
| `reflect_fixed_re` | Lemma |  |
| `reflect_fixed_iff` | Lemma |  |
| `reflect_zero_cauchy` | Lemma |  |
| `reflect_zero_critical_strip` | Lemma |  |
| `functional_equation_structure` | Lemma |  |

**Key lemmas (deep):**

- **`strip_on_line_quadruple_collapses`** - Нетривиальный ноль порождает четвёрку {ρ, 1−ρ, conj ρ, ...}, коллапсирующую в пару на критической линии (RH) над Q. Структура FE ДОКАЗАНА (June 2026, 2 строки): формальное определение нуля не содержит зануления, оба конъюнкта отражательно-устойчивы — имя аксиомы обещало больше, чем говорило утверждение; аналитическое ФУ честно в прозе. _(functional-equation, reflection, quadruple, axiom)_

**Uniqueness - score 2 (new-framing).** Функциональное уравнение над Q: отражение-инволюция, RH⟺reflect-equiv, коллапс четвёрки нулей на критической линии.
> _Caveat:_ ★ 0 аксиом с 2026-06-10: бывшая аксиома = 2-строчная лемма (over-branding имени вскрыт: in_strip_cauchy формально без зануления); аналитическое ФУ Римана неформализовано — в прозе. НЕ доказательство RH. [04.12.2026, Часть XIII, решение автора 38-а: имена переименованы по смыслу — is_nontrivial_zero → in_strip_cauchy; RH_iff_reflect_equiv → strip_on_line_iff_reflect_equiv; RH_quadruple_collapses → strip_on_line_quadruple_collapses. Посылка этих утверждений — утверждение о процессах полосы или модельное утверждение (оба опровергнуты, см. RH_Forms.v и RH_ModelStatementsRefuted.v), гипотезой Римана она не является. Слова карточки и оценка оставлены прежними до слова автора.]

---

## #1810 - `src/zeta/LeeYangAnalogy.v` - score 2 (new-framing)

**Lee-Yang analogy over Q: zeros-on-a-locus, RH vs Ising**

- **Topic.** Lee-Yang locus vs RH locus, product types (finite Ising vs infinite zeta), both codimension-1, Lee-Yang proven but RH open, different geometry.
- **Role.** Zeta/RH (Lee-Yang analogy). Self-contained.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lia, Arith
- **E/R/R.** _Elements:_ Lee-Yang locus; RH locus; Изинг. _Roles:_ аналогия RH↔Lee-Yang как роль. _Rules:_ both_codim_1; ly_proven; rh_open; different_geometry. _P4:_ аналогия точна над Q; Lee-Yang доказан, RH open — честно разделено.
- **Classical counterpart.** The Lee-Yang theorem (Ising partition zeros on the unit circle) as an analogy for RH (zeros on a line) is a known heuristic; NEW: nothing — exact Q Lee-Yang vs RH comparison (different geometry, finite vs infinite product).
- **Tags.** zeta, lee-yang, RH, analogy, new-framing

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `ZeroLocus lee_yang_locus rh_locus ly_product rh_product both_codim_1 ly_proven rh_open different_geometry ising_Z lee_yang_theorem riemann_zero_statement analogy_structure` | Inductive/Definition/Lemma | Lee-Yang vs RH, геометрия, статус |
| `random_locus` | Definition |  |
| `ProductType` | Inductive |  |
| `Positivity` | Inductive |  |
| `ly_positivity` | Definition |  |
| `rh_positivity` | Definition |  |
| `both_restricted` | Lemma |  |
| `ly_finite_product` | Lemma |  |
| `rh_infinite_product` | Lemma |  |
| `product_type_differs` | Lemma |  |
| `ising_lambda_plus` | Definition |  |
| `ising_lambda_minus` | Definition |  |
| `ising_Z_2` | Definition |  |
| `ising_Z_1_positive` | Lemma |  |
| `ising_Z_2_positive` | Lemma |  |
| `transfer_ratio_less_1` | Lemma |  |
| `ZeroTheorem` | Record |  |

**Key lemmas (deep):**

- **`different_geometry`** - Lee-Yang (нули Изинга на окружности, конечное произведение, ДОКАЗАН) vs RH (нули на линии, бесконечное произведение, OPEN) — аналогия точна, но геометрия и статус РАЗНЫЕ над Q. Честное разделение: аналогия не доказательство. _(lee-yang, RH, analogy, honest)_

**Uniqueness - score 2 (new-framing).** Аналогия Lee-Yang↔RH над Q (оба codim-1), с ЧЕСТНЫМ различием (Lee-Yang доказан/конечен, RH open/бесконечен).
> _Caveat:_ Lee-Yang↔RH аналогия известна (эвристика); ново — формальное Q-сравнение с честным различием статуса. [05.12.2026, после закрытия Части XIII, решение автора 77-а: имена переименованы по смыслу — rh_theorem → riemann_zero_statement. Утверждения и доказательства прежние; прежние имена читались как утверждение о самой гипотезе, утверждения говорят о модели и о процессах.]

---

## #1811 - `src/zeta/LiCoefficients.v` - score 2 (new-framing)

**Li coefficients over Q: RH-equivalent criterion (computable)**

- **Topic.** Binomials, Li modulus bounds, Li nonneg on the critical line, lambda lower bounds growing, the Li criterion (holds, computable), Li as a P4 process.
- **Role.** Zeta/RH (Li criterion). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 35 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia; ToS: CauchyReal; ToS: SeriesConvergence; ToS: zeta.ZetaProcess; ToS: zeta.ComplexZeta; ToS: zeta.ExplicitFormula
- **E/R/R.** _Elements:_ коэффициенты Ли; биномы. _Roles:_ критерий Ли как RH-эквивалент. _Rules:_ li_on_line_nonneg; li_linear_model_nonneg_holds/computable. _P4:_ критерий Ли РАЗРЕШИМ (li_linear_model_is_fraction) над Q; Li-коэффициенты неотрицательны на линии (Element).
- **Classical counterpart.** Li's criterion (RH iff all Li coefficients nonnegative) is a classical equivalent of RH; NEW: nothing — exact Q Li-coefficient bounds, nonneg on the line, computable, structural.
- **Tags.** zeta, li-criterion, RH, computable, new-framing

**Lemmas (36):**

| name | kind | role |
|---|---|---|
| `binom li_modulus_sq li_contribution_bound li_bound_on_line lambda_lower li_growth_rate li_linear_model_nonneg_all li_linear_model_nonneg_holds/li_linear_model_is_fraction li_on_line_nonneg zeta_partial_and_linear_model_facts` | Definition/Lemma | ★ коэффициенты Ли, RH-критерий, разрешимость June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `binom_0_r` | Lemma |  |
| `binom_gt` | Lemma |  |
| `binom_n_n` | Lemma |  |
| `binom_0_l` | Lemma |  |
| `pascal` | Lemma |  |
| `binom_1_r` | Lemma |  |
| `binom_pos_nat` | Lemma |  |
| `binom_Q` | Definition |  |
| `binom_Q_nonneg` | Lemma |  |
| `binom_Q_pos` | Lemma |  |
| `binom_Q_0_r` | Lemma |  |
| `rho_norm_sq` | Definition |  |
| `Qsq_nonneg` | Lemma |  |
| `rho_norm_sq_nonneg` | Lemma |  |
| `li_modulus_sq_at_half` | Lemma |  |
| `li_modulus_sq_at_origin` | Lemma |  |
| `li_bound_at_0` | Lemma |  |
| `li_bound_at_1` | Lemma |  |
| `Qpow_modulus_half` | Lemma |  |
| `Qpow_1` | Lemma |  |
| `Qpow_nonneg_local` | Lemma |  |
| `li_bound_modulus_1` | Lemma |  |
| `li_bound_step` | Lemma |  |
| `li_bound_recursive` | Lemma |  |
| `lambda_1_lower` | Definition |  |
| `lambda_2_lower` | Definition |  |
| `lambda_1_lower_pos` | Lemma |  |
| `lambda_2_lower_pos` | Lemma |  |
| `lambda_growth_first` | Lemma |  |
| `li_growth_rate_pos` | Lemma |  |
| `li_linear_model` | Definition |  |
| `li_lower_bound_nonneg` | Lemma |  |
| `li_lower_bound_increasing` | Lemma |  |
| `modulus_half_and_linear_model_facts` | Theorem |  |
| `li_coefficients_summary` | Theorem |  |

**Key lemmas (deep):**

- **`li_linear_model_is_fraction`** - Критерий Ли (RH ⟺ все λ_n ≥ 0) РАЗРЕШИМ над Q: Li-коэффициенты неотрицательны на критической линии, вычислимы как P4-процесс. Переобрамление RH как разрешимого критерия (вена A/C); не доказательство (нули не на линии не исключены). _(li-criterion, RH, computable, P4)_

**Uniqueness - score 2 (new-framing).** Критерий Ли над Q: RH⟺λ_n≥0, Li-коэффициенты неотрицательны на линии, ВЫЧИСЛИМЫ как P4-процесс.
> _Caveat:_ Критерий Ли — классический RH-эквивалент; ново — разрешимая Q-формулировка, не доказательство RH.

---

## #1812 - `src/zeta/LiProcess.v` - score 2 (new-framing)

**Li process over Q: decidable RH/YM checks**

- **Topic.** li_process (rational, nonneg on the line), YM/RH checks decidable, the process Cauchy, P4 Li computable/verified.
- **Role.** Zeta/RH (Li as process). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, Lists.List; ToS: CauchyReal; ToS: SeriesConvergence; ToS: zeta.ZetaProcess; ToS: zeta.ComplexZeta; ToS: zeta.ExplicitFormula; ToS: zeta.LiCoefficients; ToS: zeta.ZeroCountingProcess; ToS: zeta.PartialSumZeros
- **E/R/R.** _Elements:_ li_process; RH/YM проверки. _Roles:_ Li как процесс; разрешимые проверки. _Rules:_ li_process_value_rational; zeta2_partial_positive_direct; process_cauchy. _P4:_ Li как Cauchy-процесс с РАЗРЕШИМЫМИ RH/YM проверками (Element).
- **Classical counterpart.** Li coefficients as a process (nonneg on the line, decidable RH/YM checks) is the P4 view; NEW: only the framing: li_process as a Cauchy process with decidable RH/YM checks.
- **Tags.** zeta, li-process, RH, decidable, new-framing

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `li_process li_nonneg_if_on_line zeta2_partial_positive li_process_nonneg ym/li_process_value_rational process_cauchy zeta_partial_is_fraction/li_process_nonneg_on_line_holds li_process_summary` | Definition/Lemma | Li-процесс, разрешимые проверки, Cauchy June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `li_process_nil` | Lemma |  |
| `li_process_single` | Lemma |  |
| `li_process_rational` | Lemma |  |
| `li_process_at_0` | Lemma |  |
| `li_process_add_on_line` | Lemma |  |
| `fold_left_on_line_nonneg` | Lemma |  |
| `small_K_li_nonneg_1` | Theorem |  |
| `zeta2_partial_positive_holds` | Lemma |  |
| `rh_check_on_line` | Lemma |  |
| `zeta2_partial_positive_direct` | Lemma |  |
| `process_zeta_grows` | Lemma |  |
| `process_bounded` | Lemma |  |
| `crude_zero_count_le_self` | Lemma |  |
| `process_step_size` | Lemma |  |
| `process_step_decreases` | Lemma |  |
| `li_process_nonneg_on_line` | Definition |  |
| `p4_deterministic` | Theorem |  |

**Key lemmas (deep):**

- **`li_process_value_rational`** - RH-проверка на конечной стадии РАЗРЕШИМА (li_process нонотрицателен на линии), процесс Cauchy над Q. P4: RH как разрешимый процессный вопрос на каждой стадии (не доказательство полной RH). _(li-process, RH, decidable, P4)_

**Uniqueness - score 2 (new-framing).** Li как Cauchy-процесс над Q с разрешимыми RH/YM проверками на стадиях.
> _Caveat:_ Переобрамление; RH-проверка стадийна, не полное доказательство. [05.12.2026, после закрытия Части XIII, решение автора 77-а: имена переименованы по смыслу — rh_decidable → li_process_value_rational. Утверждения и доказательства прежние; прежние имена читались как утверждение о самой гипотезе, утверждения говорят о модели и о процессах.]

---

## #1813 - `src/zeta/LogZeta.v` - score 1 (exposition)

**Log zeta over Q: prime-power sum, Mertens**

- **Topic.** Harmonic/log approximation, the log series, sum over primes / prime-power sum, the Euler-log leading term, the Mertens combination, log-zeta process.
- **Role.** Zeta (log zeta). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 30 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, Lists.List; ToS: SeriesConvergence; ToS: stdlib.Primes; ToS: zeta.EulerProduct; ToS: zeta.ZetaProcess
- **E/R/R.** _Elements:_ log zeta; сумма по простым. _Roles:_ log zeta как процесс; Мертенс. _Rules:_ euler_log_leading; mertens_via_primes; log_zeta_process. _P4:_ log zeta как процесс (Element); сумма по простым, тождество Мертенса.
- **Classical counterpart.** log zeta via the prime-power sum (Mertens identity, harmonic/log approximation) is classical; NEW: nothing — exact Q log-zeta process (nonneg, increasing).
- **Tags.** zeta, log-zeta, mertens, exposition

**Lemmas (32):**

| name | kind | role |
|---|---|---|
| `harmonic log_approx log_series_partial sum_over_primes prime_power_sum euler_log_leading log_zeta_process mertens_via_primes prime_sum_mertens_identity` | Fixpoint/Definition/Theorem | log zeta, сумма по простым, Мертенс |
| `harmonic_0` | Lemma |  |
| `harmonic_1` | Lemma |  |
| `harmonic_step` | Lemma |  |
| `harmonic_nonneg` | Lemma |  |
| `harmonic_increasing` | Lemma |  |
| `harmonic_positive` | Lemma |  |
| `log_approx_nonneg` | Lemma |  |
| `log_approx_positive` | Lemma |  |
| `log_approx_increasing` | Lemma |  |
| `log_series_term` | Definition |  |
| `log_series_term_0` | Lemma |  |
| `log_series_term_nonneg` | Lemma |  |
| `log_series_partial_step` | Lemma |  |
| `log_series_partial_nonneg` | Lemma |  |
| `log_series_partial_increasing` | Lemma |  |
| `log_series_term_le_power` | Lemma |  |
| `fold_left_add_nonneg` | Lemma |  |
| `sum_over_primes_nonneg` | Lemma |  |
| `inv_nat_power_nonneg` | Lemma |  |
| `prime_power_sum_nonneg` | Lemma |  |
| `euler_log_leading_pos` | Lemma |  |
| `log_zeta_approx` | Definition |  |
| `log_zeta_approx_nonneg` | Lemma |  |
| `log_zeta_approx_mono_M` | Lemma |  |
| `log_series_partial_0` | Lemma |  |
| `mertens_log_combination` | Definition |  |
| `mertens_log_nonneg` | Lemma |  |
| `mertens_log_factor` | Lemma |  |
| `log_zeta_process_nonneg` | Lemma |  |
| `log_zeta_process_increasing` | Lemma |  |
| `log_zeta_summary` | Theorem |  |

**Key lemmas (deep):**

- **`prime_sum_mertens_identity`** - Тождество Мертенса связывает log zeta с суммой по простым над Q; log-zeta — неубывающий процесс. Element-сторона аналитической теории чисел. _(log-zeta, mertens, prime-sum)_

**Uniqueness - score 1 (exposition).** Log zeta над Q (сумма по простым, тождество Мертенса, процесс).
> _Caveat:_ Классика; ценность — Q-процесс.

---

## #1814 - `src/zeta/MobiusSpin.v` - score 1 (exposition)

**Mobius spin over Q: Mertens and sign changes**

- **Topic.** Mobius values, Mertens at 10/20/30, bounded |mu|, up/down/zero counts (spin partition), Mertens sign change.
- **Role.** Zeta (Mobius/Mertens). Self-contained.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, Arith
- **E/R/R.** _Elements:_ Мёбиус mu (спин ±1/0); Мертенс. _Roles:_ Мёбиус как спин; Мертенс как роль. _Rules:_ mobius_bounded; mertens_sign_change; spin_partition. _P4:_ Мёбиус/Мертенс точны над Q (Element); спин-аналогия.
- **Classical counterpart.** The Mobius function as a +-1/0 'spin', Mertens function and its sign changes, are classical; NEW: nothing — exact Q Mobius/Mertens values with a spin-partition analogy.
- **Tags.** zeta, mobius, mertens, exposition

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `mobius_val mertens mobius_1/2/4/6/30 mertens_10/20/30 mobius_bounded count_up/down/zero spin_partition_10 mertens_sign_change` | Definition/Fixpoint/Lemma | Мёбиус-спин, Мертенс, смена знака |
| `mertens_abs_10` | Lemma |  |
| `mertens_abs_20` | Lemma |  |
| `mertens_abs_30` | Lemma |  |
| `mobius_bounded_1` | Lemma |  |
| `mobius_bounded_4` | Lemma |  |
| `mobius_bounded_2` | Lemma |  |
| `count_up_10` | Lemma |  |
| `count_down_10` | Lemma |  |
| `count_zero_10` | Lemma |  |

**Key lemmas (deep):**

- **`mertens_sign_change`** - Функция Мертенса меняет знак (осцилляция) над Q точно; Мёбиус как ±1/0 спин с разбиением. Element-сторона; связь с RH (рост Мертенса). _(mobius, mertens, sign-change, spin)_

**Uniqueness - score 1 (exposition).** Мёбиус-спин и Мертенс над Q (смена знака, спин-разбиение).
> _Caveat:_ Классика; ценность — Q-точность + спин-аналогия.

---

## #1815 - `src/zeta/PartialSumZeros.v` - score 1 (exposition)

**Partial-sum zeros over Q: no zeros for Re>2, reflection**

- **Topic.** Lower bound on zeta for Re>=2 (no zeros), zeta monotone/strict interval, crude/refined zero counts, the reflection involution, zero squeeze.
- **Role.** Zeta/RH (partial-sum zeros). Self-contained.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, Arith.PeanoNat, Lists.List; ToS: SeriesConvergence; ToS: zeta.ComplexZeta; ToS: zeta.ZetaProcess
- **E/R/R.** _Elements:_ частичные суммы дзеты; нули. _Roles:_ нули частичных сумм; отражение. _Rules:_ no_zeros_re_gt_2; reflect_involution; zero_squeeze. _P4:_ нет нулей при Re>2 (Element); отражение-инволюция, зажатие нулей.
- **Classical counterpart.** Bounding zeros of partial zeta sums (no zeros for Re>2, reflection symmetry) is an analytic device; NEW: nothing — exact Q partial-sum zero bounds with reflection involution.
- **Tags.** zeta, zero-free, reflection, exposition

**Lemmas (23):**

| name | kind | role |
|---|---|---|
| `zeta_lower_at_2 no_zeros_re_gt_2 zeta_in_interval crude/refined_zero_count reflect_involution critical_line_fixed zero_squeeze` | Definition/Lemma | нет нулей Re>2, отражение, зажатие |
| `zeta_partial_2_strict` | Lemma |  |
| `zeta_lower_decreasing` | Lemma |  |
| `zeta_lower_bounded` | Lemma |  |
| `zeta_k_monotone` | Lemma |  |
| `nat_power_1` | Lemma |  |
| `zeta_first_term` | Lemma |  |
| `zeta_partial_monotone_N` | Lemma |  |
| `zeta_strict_interval` | Theorem |  |
| `crude_zero_count` | Definition |  |
| `zero_count_monotone` | Lemma |  |
| `zero_count_nonneg` | Lemma |  |
| `refined_count_nonneg` | Lemma |  |
| `refined_count_grows` | Lemma |  |
| `new_term` | Definition |  |
| `new_term_positive` | Lemma |  |
| `new_term_nonneg` | Lemma |  |
| `perturbation_decreasing` | Lemma |  |
| `zero_process_computable` | Theorem |  |
| `critical_line` | Definition |  |
| `reflect_sigma` | Definition |  |
| `reflection_distance` | Lemma |  |
| `partial_sum_zeros_summary` | Theorem |  |

**Key lemmas (deep):**

- **`no_zeros_re_gt_2`** - Нет нулей дзеты при Re≥2 (нижняя оценка > 0) над Q точно. Element-сторона: zero-free регион справа, отражение даёт симметрию к зажатию нулей. _(zero-free, partial-sum, reflection)_

**Uniqueness - score 1 (exposition).** Нули частичных сумм над Q (нет нулей Re>2, отражение, зажатие).
> _Caveat:_ Стандартные оценки; ценность — Q-точность.

---

## #1816 - `src/zeta/PrimeCountingCritical.v` - score 1 (exposition)

**Prime counting critical exponents over Q**

- **Topic.** Box/hydrogen/walk/prime exponents (prime slowest, all positive), pi values, the PNT (li approximation) error small at 100/1000.
- **Role.** Zeta (prime counting). Self-contained.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lia, Arith
- **E/R/R.** _Elements:_ показатели роста; pi(x); ошибка ТРПЧ. _Roles:_ критические показатели как роли. _Rules:_ prime_sublinear; pnt_error_small. _P4:_ показатели и pi точны над Q (Element).
- **Classical counterpart.** Comparing growth exponents (prime counting sublinear, PNT error small) is classical; NEW: nothing — exact Q exponent comparison (primes slowest) and pi/PNT values.
- **Tags.** zeta, prime-counting, PNT, exposition

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `box_exponent` | Definition |  |
| `hydrogen_exponent` | Definition |  |
| `walk_exponent` | Definition |  |
| `prime_exponent assumed_exponents_order prime_sublinear pi_10/100/1000 li_approx pnt_error error_small_100/1000` | Definition/Lemma | показатели, pi, ошибка ТРПЧ |
| `all_critical_positive` | Lemma |  |
| `walk_superlinear` | Lemma |  |
| `pi_val` | Definition |  |
| `pi_growth` | Lemma |  |
| `pnt_error_10` | Lemma |  |
| `pnt_error_100` | Lemma |  |
| `pnt_error_1000` | Lemma |  |

**Key lemmas (deep):**

- **`assumed_exponents_order`** - Простые растут медленнее всех сравниваемых процессов (prime_sublinear), ошибка ТРПЧ мала над Q. Element-сторона распределения простых. _(prime-counting, exponent, PNT)_

**Uniqueness - score 1 (exposition).** Критические показатели простых над Q (простые медленнее всех, ошибка ТРПЧ мала).
> _Caveat:_ Стандартно; ценность — Q-сравнение.

---

## #1817 - `src/zeta/PrimeSumBounds.v` - score 1 (exposition)

**Prime sum bounds over Q: prime reciprocals, Chebyshev theta**

- **Topic.** Prime count <= N, prime reciprocal sum <= harmonic, Chebyshev theta bounds, PNT deviation, prime-zero duality.
- **Role.** Zeta (prime sums). Self-contained.
- **Counts.** Qed 27 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, Lists.List, Arith.PeanoNat; ToS: SeriesConvergence; ToS: stdlib.Primes; ToS: zeta.ZetaProcess; ToS: zeta.EulerProduct; ToS: zeta.LogZeta; ToS: zeta.ComplexZeta
- **E/R/R.** _Elements:_ счёт простых; обратные простых; Чебышёв theta. _Roles:_ простые суммы как роли; prime-zero дуальность. _Rules:_ prime_recip_le_harmonic; chebyshev_theta; prime_zero_duality. _P4:_ простые суммы и theta точны над Q (Element).
- **Classical counterpart.** Prime-counting and prime-reciprocal/Chebyshev-theta bounds, and a prime-zero duality, are classical; NEW: nothing — exact Q prime-sum bounds.
- **Tags.** zeta, prime-sum, chebyshev, exposition

**Lemmas (27):**

| name | kind | role |
|---|---|---|
| `prime_count prime_recip prime_recip_le_harmonic chebyshev_theta pnt_deviation prime_zero_duality prime_zero_duality_holds` | Definition/Lemma/Theorem | счёт простых, обратные, theta, дуальность |
| `prime_count_nonneg` | Lemma |  |
| `sieve_length_le` | Lemma |  |
| `prime_count_le_N` | Lemma |  |
| `prime_count_0` | Lemma |  |
| `prime_count_1` | Lemma |  |
| `prime_count_3` | Lemma |  |
| `prime_count_6` | Lemma |  |
| `primes_ge_2` | Lemma |  |
| `prime_recip_nonneg` | Lemma |  |
| `fold_left_add_le` | Lemma |  |
| `fold_left_add_init_le` | Lemma |  |
| `fold_left_recip_le_length` | Lemma |  |
| `prime_recip_le_N` | Lemma |  |
| `prime_recip_0` | Lemma |  |
| `prime_recip_1` | Lemma |  |
| `prime_recip_3` | Lemma |  |
| `chebyshev_theta_nonneg` | Lemma |  |
| `chebyshev_theta_0` | Lemma |  |
| `chebyshev_theta_1` | Lemma |  |
| `pnt_deviation_nonneg` | Lemma |  |
| `chebyshev_theta_upper` | Lemma |  |
| `chebyshev_theta_3` | Lemma |  |
| `pnt_rh_error` | Definition |  |
| `pnt_rh_error_nonneg` | Lemma |  |
| `chebyshev_le_rh_error` | Lemma |  |
| `prime_sum_bounds_summary` | Theorem |  |

**Key lemmas (deep):**

- **`prime_zero_duality`** - Дуальность простые↔нули: оценки простых сумм (Чебышёв theta) связаны с zero-free регионом над Q. Element-сторона аналитической теории чисел. _(prime-sum, chebyshev, duality)_

**Uniqueness - score 1 (exposition).** Оценки простых сумм над Q (обратные ≤ гармонический, Чебышёв theta, prime-zero дуальность).
> _Caveat:_ Классика; ценность — Q-точность.

---

## #1818 - `src/zeta/RH_FinalAssessment.v` - score 3 (synthesis+observation)

**RH final assessment over Q: honest ledger of proved vs gap**

- **Topic.** Proved items (Li computable/nonneg on line, Weil-Li equiv, variance bounded, zeta converges, Mertens nonneg), the conditional RH, strip_rational_is_half, and the three-problems-one-framework view.
- **Role.** Zeta/RH (honest meta-assessment). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, Lists.List; ToS: CauchyReal; ToS: SeriesConvergence; ToS: zeta.ZetaProcess; ToS: zeta.ComplexZeta; ToS: zeta.ExplicitFormula; ToS: zeta.LiCoefficients; ToS: zeta.LiProcess; ToS: zeta.WeilPositivity; ToS: zeta.ZeroMigration; ToS: zeta.ZeroCountingProcess; ToS: zeta.PartialSumZeros; ToS: zeta.TrigInequality; ToS: zeta.RH_Phase1_Synthesis; ToS: zeta.RH_Phase2_Synthesis
- **E/R/R.** _Elements:_ доказанные пункты к RH; честный пробел. _Roles:_ оценка как честная роль (что доказано/не доказано). _Rules:_ li_nonneg_on_line_proved; strip_rational_is_half. _P4:_ ★ честный реестр: доказано (Li-вычислимость, неотрицательность на линии), conditional RH, strip_rational_is_half явно назван.
- **Classical counterpart.** An honest assessment of what is and isn't proven toward RH (with YM/NS as siblings) is meta-commentary; NEW is only the explicit honest ledger: what is proved (Li computable, nonneg on line, ...), the conditional RH, and strip_rational_is_half.
- **Tags.** zeta, RH, honest-gap, assessment, synthesis

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `proved_li_computable/nonneg_on_line proved_weil_li_equiv proved_variance_bounded li_nonneg_on_line strip_rational_is_half three_problems_one_framework zeta_grand_summary` | Theorem/Definition | ★ честный реестр доказанного и пробела June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `proved_unbiased` | Theorem |  |
| `proved_zeta_converges` | Theorem |  |
| `proved_mertens_nonneg` | Theorem |  |
| `li_nonneg_on_line_proved` | Theorem |  |
| `p4_each_check_passes` | Theorem |  |
| `ym_gap` | Definition |  |
| `ym_gap_positive` | Lemma |  |
| `ns_energy_bound` | Definition |  |
| `ns_bound_positive` | Lemma |  |
| `rh_li_bound` | Definition |  |
| `rh_li_bound_nonneg` | Lemma |  |
| `millennium_check` | Definition |  |
| `all_millennium_checks_pass` | Theorem |  |
| `tos_rh_elements` | Definition |  |
| `tos_rh_roles` | Definition |  |
| `tos_rh_rules` | Definition |  |
| `tos_zeta_err_verified` | Theorem |  |

**Key lemmas (deep):**

- **`strip_rational_is_half`** - ★ Явно назван ЧЕСТНЫЙ ПРОБЕЛ: доказаны Li-вычислимость, неотрицательность на линии, ограниченность дисперсии, но НЕ полная RH (conditional только). Образец честности проекта — RH остаётся open, что доказано перечислено точно. _(RH, honest-gap, conditional)_

**Uniqueness - score 3 (synthesis+observation).** Честный реестр к RH над Q: что ДОКАЗАНО (Li-вычислимость/неотрицательность/Weil-Li-эквив./дисперсия) vs strip_rational_is_half (полная RH не доказана, conditional).
> _Caveat:_ НЕ доказательство RH; ценность — машинно-точная честная самооценка + единая рамка с YM/NS. [04.12.2026, Часть XIII, шаг 1: определение переименовано по смыслу (решение автора 36-б): the_honest_gap → strip_rational_is_half. Оно читается «всякое рациональное число между 0 и 1 равно 1/2», о нулях дзеты не говорит и опровергнуто без допущений (strip_rational_is_half_false, zeta/RH_ModelStatementsRefuted.v). Слова карточки о формулировке гипотезы и оценка оставлены прежними до слова автора.] [05.12.2026, после закрытия Части XIII, решение автора 77-а: имена переименованы по смыслу — conditional_rh → li_nonneg_on_line, conditional_rh_proved → li_nonneg_on_line_proved, tos_rh_verified → tos_zeta_err_verified, rh_grand_summary → zeta_grand_summary. Утверждения и доказательства прежние; прежние имена читались как утверждение о самой гипотезе, утверждения говорят о модели и о процессах.]

---

## #1819 - `src/zeta/RH_Phase1_Synthesis.v` - score 2 (new-framing)

**RH phase-1 synthesis over Q: the squeeze toward 1/2**

- **Topic.** Left/right walls, the squeeze, rh_gap approaching 1/2, model_gap_to_zero, P4 computability, three-millennium link.
- **Role.** Zeta/RH (phase-1 squeeze). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia; ToS: zeta.ZeroFreeRegion; ToS: zeta.PartialSumZeros; ToS: zeta.TrigInequality; ToS: zeta.ComplexZeta; ToS: zeta.ZetaProcess; ToS: CauchyReal
- **E/R/R.** _Elements:_ левая/правая стены; зазор к 1/2. _Roles:_ зажатие к критической линии как роль. _Rules:_ squeeze; model_gap_to_zero. _P4:_ зажатие как процесс; model_gap_to_zero честно — нужен предел зазора 0.
- **Classical counterpart.** A squeeze toward the critical line (left/right walls, gap to 1/2) is a heuristic; NEW: nothing — exact Q phase-1 squeeze with honest 'requires gap to zero'.
- **Tags.** zeta, RH, squeeze, honest, new-framing

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `left_wall right_wall squeeze rh_gap rh_gap_approaches_half model_gap_to_zero p4_computability three_millennium zeta_phase1_complete` | Theorem/Definition/Lemma | зажатие, зазор, честное требование June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `rh_gap_positive` | Lemma |  |
| `p4_deterministic` | Theorem |  |
| `p4_monotone` | Theorem |  |
| `ym_elementary_inequality` | Theorem |  |
| `ns_uses_mertens` | Theorem |  |
| `rh_uses_mertens` | Theorem |  |

**Key lemmas (deep):**

- **`model_gap_to_zero`** - Зажатие к Re=1/2 (стены) приближает зазор, но RH ТРЕБУЕТ зазор→0 — честно помечено, что зажатие не замыкает. Образец честности: процесс приближается, но не достигает. _(RH, squeeze, honest)_

**Uniqueness - score 2 (new-framing).** Фаза-1 зажатие к критической линии над Q (стены, зазор) с честным model_gap_to_zero.
> _Caveat:_ Не доказательство RH; зажатие не замыкает (честно). [04.12.2026, Часть XIII, шаг 1: определение переименовано по смыслу (решение автора 36-б): rh_requires_gap_to_zero → model_gap_to_zero. Оно говорит о модельной ширине c/(1+|t|), а не о нулях дзеты, и опровергнуто без допущений (model_gap_to_zero_false, zeta/RH_ModelStatementsRefuted.v). Слова карточки о формулировке гипотезы и оценка оставлены прежними до слова автора.] [05.12.2026, после закрытия Части XIII, решение автора 77-а: имена переименованы по смыслу — rh_phase1_complete → zeta_phase1_complete. Утверждения и доказательства прежние; прежние имена читались как утверждение о самой гипотезе, утверждения говорят о модели и о процессах.]

---

## #1820 - `src/zeta/RH_Phase2_Synthesis.v` - score 2 (new-framing)

**RH phase-2 synthesis over Q: unconditional results + the wall**

- **Topic.** Three faces of RH (PNT error, critical value, reflection symmetry), unconditional results (zero-free Re=1, squeeze, Mertens, log-zeta nonneg), and the_wall / wall_holds.
- **Role.** Zeta/RH (phase-2 unconditional + wall). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia; ToS: CauchyReal; ToS: SeriesConvergence; ToS: zeta.ZetaProcess; ToS: zeta.TrigInequality; ToS: zeta.ComplexZeta; ToS: zeta.ZeroFreeRegion; ToS: zeta.PartialSumZeros; ToS: zeta.RH_Phase1_Synthesis; ToS: zeta.LogZeta; ToS: zeta.PrimeSumBounds; ToS: zeta.ZeroCountingProcess; ToS: zeta.ExplicitFormula
- **E/R/R.** _Elements:_ безусловные результаты; стена. _Roles:_ три грани RH; безусловное vs стена. _Rules:_ unconditional_*; the_wall; wall_holds. _P4:_ ★ безусловные результаты (zero-free Re=1, Мертенс) отделены от the_wall (RH-остаток) — честно.
- **Classical counterpart.** Listing unconditional results (zero-free Re=1, Mertens, log-zeta nonneg) and the remaining 'wall' is meta; NEW: only the explicit unconditional/wall ledger (three faces of RH).
- **Tags.** zeta, RH, unconditional, wall, new-framing

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `face2_axis_is_half` | Definition |  |
| `face3_axis_is_half` | Definition |  |
| `face2_critical_value` | Lemma |  |
| `face3_reflection_symmetry` | Lemma |  |
| `face2_consistent` | Lemma |  |
| `three_faces_combined unconditional_zero_free_re1 unconditional_squeeze unconditional_mertens unconditional_log_zeta_nonneg the_wall wall_holds wall_breaker zeta_phase2_complete` | Theorem/Lemma/Definition | ★ три грани, безусловное, стена June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `unconditional_mertens_via_primes` | Lemma |  |
| `unconditional_prime_sum_nonneg` | Lemma |  |
| `unconditional_zeta_positive` | Lemma |  |
| `zeta_phase2_unconditional` | Theorem |  |
| `gap_what_we_proved` | Lemma |  |
| `gap_current_limit` | Lemma |  |
| `wall_vs_breaker` | Lemma |  |
| `p4_zeros_computable` | Lemma |  |
| `p4_zeta_deterministic` | Lemma |  |
| `p4_zeta_monotone` | Lemma |  |
| `p4_log_zeta_monotone` | Lemma |  |

**Key lemmas (deep):**

- **`the_wall`** - ★ Явно назван the_wall — остаток RH за безусловными результатами (zero-free Re=1, Мертенс, log-zeta нонотр.). Честное разделение: что доказано безусловно vs где стена. Три грани RH (ошибка ТРПЧ/критич. значение/симметрия). _(RH, unconditional, wall, honest)_

**Uniqueness - score 2 (new-framing).** Фаза-2 над Q: безусловные результаты (zero-free Re=1, Мертенс, log-zeta≥0) отделены от the_wall (RH-остаток); три грани RH.
> _Caveat:_ Не доказательство RH; честное разделение безусловное/стена. [04.12.2026, Часть XIII, решение автора 38-а: имена переименованы по смыслу — rh_three_faces → three_faces_combined; rh_phase2_complete → zeta_phase2_complete. Посылка этих утверждений — утверждение о процессах полосы или модельное утверждение (оба опровергнуты, см. RH_Forms.v и RH_ModelStatementsRefuted.v), гипотезой Римана она не является. Слова карточки и оценка оставлены прежними до слова автора.] [05.12.2026, после закрытия Части XIII, решение автора 77-а: имена переименованы по смыслу — rh_phase2_unconditional → zeta_phase2_unconditional. Утверждения и доказательства прежние; прежние имена читались как утверждение о самой гипотезе, утверждения говорят о модели и о процессах.] [10.12.2026, приёмка сдачи Carbon по Части XIII, решение автора 291-а: два определения переименованы по содержанию — rh_face2_pnt_error → face2_axis_is_half, rh_face3_prime_uniformity → face3_axis_is_half (оба утверждают одно: критическая прямая равна 1/2 при любом eps > 0; ни pi(x), ни L-функций в файле нет — это классическое чтение, оно названо в комментариях). Лемма face1_is_strip_sigma_half вида «A <-> A» удалена, её член убран из three_faces_combined и zeta_phase2_complete. Счёт: 21 Qed, 25 объявлений, все без допущений. Слова карточки и оценка оставлены прежними до слова автора.]

---

## #1821 - `src/zeta/RH_Statement.v` - score 1 (exposition)

**Line statement for the strip predicate in three equivalent forms (not a statement of RH; the forms for any predicate of zero are in RH_Forms.v and LineReflection.v)**

- **Topic.** strip_processes_on_line / strip_processes_re_to_half / strip_processes_re_self_reflect, their equivalences (strip_forms_equivalent), conjugate on the line, Re-Cauchy, the deviation bound, critical strip width.
- **Role.** Zeta/RH (the statement, P4 form). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith; ToS: CauchyReal; ToS: stdlib.TComplex; ToS: zeta.ZetaZeros
- **E/R/R.** _Elements:_ формулировки RH (нули/процесс/неподвижная точка). _Roles:_ RH как тройная эквивалентность. _Rules:_ strip_on_line_iff_re_to_half; strip_re_to_half_implies_self_reflect; strip_forms_equivalent. _P4:_ ★ RH переформулирована как нули⟺процесс⟺неподвижная точка (strip_forms_equivalent), аксиомо-свободно — вена C/E.
- **Classical counterpart.** The Riemann Hypothesis statement (all nontrivial zeros on Re=1/2) is classical; NEW is only the P4 reformulation: RH as the equivalence zeros <-> process <-> fixed-point (strip_forms_equivalent), axiom-free.
- **Tags.** zeta, RH, three-equivalence, fixed-point, exposition

**Lemmas (2):**

| name | kind | role |
|---|---|---|
| `strip_processes_on_line strip_processes_re_to_half strip_processes_re_self_reflect strip_on_line_iff_re_to_half strip_re_to_half_implies_self_reflect strip_self_reflect_implies_re_to_half strip_forms_equivalent strip_on_line_conj_on_line strip_on_line_re_cauchy strip_on_line_deviation_bound` | Definition/Lemma/Theorem | три записи утверждения о процессах полосы и их эквивалентность |
| `critical_strip_width` | Lemma |  |

**Key lemmas (deep):**

- **`strip_forms_equivalent`** - Три записи одного утверждения о процессах полосы эквивалентны: все на прямой ⟺ вещественная часть сходится к 1/2 ⟺ вещественная часть сходится к своему отражению; без аксиом над Q. Гипотезой Римана утверждение не является: предикат полосы условия на дзету не содержит, и при нём утверждение ложно (RH_Forms.v). Формы для всякого предиката нуля — RH_forms_equivalent и RH_four_forms_equivalent. _(RH, three-equivalence, fixed-point, strip-predicate)_

**Uniqueness - score 1 (exposition).** Три записи одного утверждения о процессах полосы (на прямой ⟺ вещественная часть сходится к 1/2 ⟺ вещественная часть сходится к своему отражению) эквивалентны (strip_forms_equivalent), без аксиом. Гипотезой Римана это утверждение не является: предикат полосы условия на дзету не содержит, и при нём оно ложно (RH_Forms.v). Флагман Части XIII — формы для всякого предиката нуля: RH_Forms.v (RH_forms_equivalent) и LineReflection.v (RH_four_forms_equivalent; гипотеза читается как «каждый нуль — неподвижная точка отражения s ↦ 1 − s̄»).
> _Caveat:_ Не доказательство и не постановка гипотезы Римана: утверждение о процессах полосы (честная граница — ContractionZeros: отражение есть изометрия, сжатием оно не является). [04.12.2026, Часть XIII, шаг 1: определения переименованы по смыслу (решение автора 36-б): RH_zeros → strip_processes_on_line, RH_process → strip_processes_re_to_half, RH_fixed → strip_processes_re_self_reflect. Постановкой гипотезы Римана они не являются: предикат in_strip_cauchy условия на дзету не содержит, и каждое из трёх утверждений опровергнуто без допущений в zeta/RH_Forms.v (strip_processes_on_line_false и два других); формы для произвольного предиката нуля и их эквивалентность — там же (RH_forms_equivalent). Слова карточки о формулировке гипотезы и оценка оставлены прежними до слова автора.] [04.12.2026, Часть XIII, решение автора 38-а: имена переименованы по смыслу — is_nontrivial_zero → in_strip_cauchy; RH_zeros_iff_process → strip_on_line_iff_re_to_half; RH_process_implies_fixed → strip_re_to_half_implies_self_reflect; RH_fixed_implies_process → strip_self_reflect_implies_re_to_half; RH_all_equivalent → strip_forms_equivalent; RH_conj_on_line → strip_on_line_conj_on_line; RH_re_cauchy → strip_on_line_re_cauchy; RH_deviation_bound → strip_on_line_deviation_bound. Посылка этих утверждений — утверждение о процессах полосы или модельное утверждение (оба опровергнуты, см. RH_Forms.v и RH_ModelStatementsRefuted.v), гипотезой Римана она не является. Слова карточки и оценка оставлены прежними до слова автора.] [05.12.2026, решение автора 46-а: слова карточки (заголовок, заявление, разбор ключевой леммы, роль в перечне) и оценка приведены к формуле флагмана; оценка 3 → 1 (new-framing → exposition).]

---

## #1822 - `src/zeta/TrigInequality.v` - score 2 (methods)

**Trig inequality over Q: the zero-free-region inequality**

- **Topic.** The Mertens function f, its trig form, the algebraic inequality (via a square), double-angle form, weighted Mertens nonneg, the product lower bound, Mertens preventing a zero.
- **Role.** Zeta (zero-free trig inequality). Self-contained.
- **Counts.** Qed 34 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, Lists.List
- **E/R/R.** _Elements:_ триг-неравенство; Мертенс f. _Roles:_ неравенство как роль zero-free региона. _Rules:_ trig_inequality_algebraic (через квадрат); mertens_prevents_zero. _P4:_ триг-неравенство доказано АЛГЕБРАИЧЕСКИ (через квадрат ≥0) над Q (Element); полюс бьёт ноль.
- **Classical counterpart.** The classical 3+4cos+cos2theta>=0 trig inequality behind the zero-free region (and a Mertens form) is classical; NEW: nothing — exact Q algebraic/double-angle proof of the inequality.
- **Tags.** zeta, trig-inequality, zero-free, algebraic, methods

**Lemmas (30):**

| name | kind | role |
|---|---|---|
| `mertens_f trig_form_eq_mertens trig_inequality_algebraic mertens_f_nonneg double_angle_form trig_inequality_double_angle weighted_mertens_nonneg product_lower_bound mertens_prevents_zero pole_beats_zero_order` | Definition/Lemma/Theorem | ★ триг-неравенство (через квадрат), Мертенс ≥0 |
| `mertens_f_expanded` | Lemma |  |
| `Qsquare_nonneg` | Lemma |  |
| `mertens_f_at_0` | Lemma |  |
| `mertens_f_at_1` | Lemma |  |
| `mertens_f_at_neg1` | Lemma |  |
| `Qsquare_zero` | Lemma |  |
| `mertens_f_zero_implies_neg1` | Lemma |  |
| `neg1_implies_mertens_f_zero` | Lemma |  |
| `mertens_f_zero_iff` | Theorem |  |
| `mertens_f_positive` | Theorem |  |
| `in_cos_range` | Definition |  |
| `mertens_f_cos_range_upper` | Lemma |  |
| `mertens_f_cos_min` | Lemma |  |
| `mertens_f_cos_max` | Lemma |  |
| `mertens_f_symmetric` | Lemma |  |
| `double_angle_at_1` | Lemma |  |
| `double_angle_at_0` | Lemma |  |
| `double_angle_at_neg1` | Lemma |  |
| `sum_mertens` | Fixpoint |  |
| `sum_mertens_nonneg` | Lemma |  |
| `weighted_sum_mertens` | Fixpoint |  |
| `weighted_sum_mertens_nonneg` | Lemma |  |
| `Qinv_le_compat_local` | Lemma |  |
| `product_lower_bound_upper` | Lemma |  |
| `mertens_gap` | Theorem |  |
| `three_inequalities` | Theorem |  |
| `mertens_exact` | Theorem |  |
| `mertens_factored` | Theorem |  |
| `mertens_f_monotone_right` | Lemma |  |

**Key lemmas (deep):**

- **`trig_inequality_algebraic`** - Классическое неравенство 3+4cosθ+cos2θ≥0 (за zero-free регионом) доказано АЛГЕБРАИЧЕСКИ над Q — как квадрат (1+cosθ)²·2 ≥0, без вещественной тригонометрии. Element-сторона: ключевое неравенство ТЧ как рациональное тождество. mertens_prevents_zero: полюс бьёт порядок нуля. _(trig-inequality, zero-free, algebraic, mertens)_

**Uniqueness - score 2 (methods).** Триг-неравенство zero-free региона доказано АЛГЕБРАИЧЕСКИ над Q (через квадрат ≥0, без вещественной тригонометрии) + форма Мертенса.
> _Caveat:_ Неравенство 3+4cos+cos2θ≥0 классично; вклад — алгебраическое Q-доказательство (квадрат), не вещественный анализ.

---

## #1823 - `src/zeta/WeilPositivity.v` - score 2 (new-framing)

**Weil positivity over Q: RH-equivalent PSD criterion**

- **Topic.** Weil entries (symmetric, rational), 1x1/diagonal PSD, PSD on the line, Weil = Li, PSD computable, the three-criteria equivalence.
- **Role.** Zeta/RH (Weil positivity = Li). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, Lists.List; ToS: CauchyReal; ToS: SeriesConvergence; ToS: zeta.ZetaProcess; ToS: zeta.ComplexZeta; ToS: zeta.ExplicitFormula; ToS: zeta.LiCoefficients; ToS: zeta.LiProcess; ToS: zeta.ZeroCountingProcess
- **E/R/R.** _Elements:_ Weil-форма; PSD-условие. _Roles:_ Weil-позитивность как RH-эквивалент (=Li). _Rules:_ weil_equals_li; psd_on_line; p4_weil_deterministic. _P4:_ Weil-критерий РАЗРЕШИМ (p4_weil_deterministic) над Q; PSD на линии; Weil=Li (три эквивалентных критерия).
- **Classical counterpart.** Weil's positivity criterion (RH iff a certain quadratic form is positive semidefinite), equivalent to Li, is classical; NEW: nothing — exact Q Weil entries, PSD-on-line, Weil=Li, computable.
- **Tags.** zeta, weil, li, RH, new-framing

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `weil_entry weil_symmetric psd_diagonal psd_on_line weil_equals_li psd_computable three_criteria_equivalence p4_weil_on_line/deterministic weil_positivity_summary` | Definition/Lemma/Theorem | ★ Weil-форма PSD, =Li, разрешимо June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `weil_diagonal` | Lemma |  |
| `weil_entry_rational` | Lemma |  |
| `weil_entry_0_j` | Lemma |  |
| `weil_entry_0_0` | Lemma |  |
| `psd_1x1` | Definition |  |
| `psd_diagonal_implies_1x1` | Lemma |  |
| `psd_trivial_0` | Lemma |  |
| `psd_empty` | Lemma |  |
| `weil_entry_bounded` | Lemma |  |
| `weil_trace` | Definition |  |
| `weil_trace_0` | Lemma |  |
| `weil_trace_rational` | Lemma |  |
| `fold_seq_nonneg` | Lemma |  |
| `psd_trace_nonneg` | Lemma |  |
| `ym_psd_parallel` | Definition |  |
| `ym_psd_parallel_on_line` | Lemma |  |
| `p4_weil_check` | Definition |  |
| `weil_zeta_connection` | Lemma |  |

**Key lemmas (deep):**

- **`three_criteria_equivalence`** - Weil-позитивность = Li-критерий = RH (три эквивалентных критерия) над Q, с PSD на линии и разрешимой проверкой (p4_weil_deterministic). Переобрамление RH как разрешимого PSD-критерия; не доказательство. _(weil, li, RH, PSD, equivalence)_

**Uniqueness - score 2 (new-framing).** Weil-позитивность над Q: RH⟺PSD-форма, Weil=Li (три эквивалентных критерия), PSD на линии, ВЫЧИСЛИМО.
> _Caveat:_ Weil-критерий — классический RH-эквивалент; ново — разрешимая Q-формулировка + явная Weil=Li, не доказательство RH.

---

## #1824 - `src/zeta/ZeroCountingProcess.v` - score 2 (new-framing)

**Zero counting process over Q: RH = zero variance**

- **Topic.** Zero-count bounds (monotone, asymptotic, linear), density exponents, zero pairs averaging to 1/2, pair involution, RH = zero variance (no deviation), zero count computable.
- **Role.** Zeta/RH (zero counting, P4). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, Arith.PeanoNat; ToS: CauchyReal; ToS: SeriesConvergence; ToS: zeta.ZetaProcess; ToS: zeta.ComplexZeta; ToS: zeta.PartialSumZeros; ToS: zeta.LogZeta
- **E/R/R.** _Elements:_ счёт нулей; пары нулей. _Roles:_ счёт нулей как процесс; RH = нулевая дисперсия. _Rules:_ pair_average_half; strip_beta_is_half; zero_count_computable. _P4:_ ★ счёт нулей как процесс; RH ⟺ нулевая дисперсия отклонения пар от 1/2 (strip_beta_is_half) над Q.
- **Classical counterpart.** Riemann-von Mangoldt zero-counting bounds and density, with zero pairs averaging to 1/2 (RH = zero variance), are classical; NEW: only the P4 framing: zero count as a process, RH = zero variance of the pair-deviation.
- **Tags.** zeta, RH, zero-counting, variance, new-framing

**Lemmas (30):**

| name | kind | role |
|---|---|---|
| `zero_count_bound zero_count_asymptotic density_exponent zero_pair_re pair_average_half pair_involution strip_beta_is_half strip_beta_half_implies_no_deviation zero_count_process zero_count_computable` | Definition/Lemma | ★ счёт нулей-процесс, RH=нулевая дисперсия June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `zero_count_bound_nonneg` | Lemma |  |
| `zero_count_bound_0` | Lemma |  |
| `zero_count_bound_pos` | Lemma |  |
| `zero_count_bound_mono_K` | Lemma |  |
| `zero_count_bound_mono_T` | Lemma |  |
| `zero_count_bound_T0` | Lemma |  |
| `zero_count_bound_linear` | Lemma |  |
| `zero_count_asymptotic_nonneg` | Lemma |  |
| `crude_count_le_K` | Lemma |  |
| `crude_count_mono` | Lemma |  |
| `density_exponent_nonneg` | Lemma |  |
| `density_at_half` | Lemma |  |
| `density_at_one` | Lemma |  |
| `density_at_zero` | Lemma |  |
| `density_exponent_mono` | Lemma |  |
| `zero_free_density` | Theorem |  |
| `density_exponent_reflect_sum` | Lemma |  |
| `density_exponent_sum_symmetric` | Lemma |  |
| `pair_sum_one` | Lemma |  |
| `pair_in_strip` | Lemma |  |
| `pair_deviation_symmetric` | Lemma |  |
| `average_deviation_zero` | Lemma |  |
| `zero_count_process_nonneg` | Lemma |  |
| `zero_count_process_le_K` | Lemma |  |
| `zero_count_process_mono` | Lemma |  |
| `reflect_fixed_point` | Lemma |  |
| `zeros_in_strip` | Lemma |  |
| `zero_count_K1` | Lemma |  |
| `zero_counting_summary` | Theorem |  |

**Key lemmas (deep):**

- **`strip_beta_is_half`** - RH переформулирована как НУЛЕВАЯ ДИСПЕРСИЯ: пары нулей {ρ, 1−ρ} усредняются к Re=1/2, и RH ⟺ отклонение каждой пары = 0 (нулевая дисперсия). P4: счёт нулей как процесс, RH как статистическое нулевое-отклонение над Q. Не доказательство. _(RH, zero-variance, zero-counting, P4)_

**Uniqueness - score 2 (new-framing).** Счёт нулей как процесс над Q; RH ⟺ нулевая дисперсия отклонения пар нулей от 1/2 (strip_beta_is_half).
> _Caveat:_ Счёт нулей и пары классичны; ново — RH как нулевая-дисперсия процессная формулировка, не доказательство. [04.12.2026, Часть XIII, шаг 1: определение переименовано по смыслу (решение автора 36-б): rh_zero_variance → strip_beta_is_half. Оно читается «всякое рациональное число между 0 и 1 равно 1/2», о нулях дзеты не говорит и опровергнуто без допущений (strip_beta_is_half_false, zeta/RH_ModelStatementsRefuted.v). Слова карточки о формулировке гипотезы и оценка оставлены прежними до слова автора.] [04.12.2026, Часть XIII, решение автора 38-а: имена переименованы по смыслу — rh_implies_no_deviation → strip_beta_half_implies_no_deviation. Посылка этих утверждений — утверждение о процессах полосы или модельное утверждение (оба опровергнуты, см. RH_Forms.v и RH_ModelStatementsRefuted.v), гипотезой Римана она не является. Слова карточки и оценка оставлены прежними до слова автора.]

---

## #1825 - `src/zeta/ZeroFreeRegion.v` - score 1 (exposition)

**Zero-free region over Q: pole repulsion**

- **Topic.** Pole lower bound (unbounded), Mertens from trig, zeta cube unbounded, DVP width decreasing toward 1, pole drives repulsion, zeta positive on integers.
- **Role.** Zeta/RH (zero-free region). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia, Arith.PeanoNat; ToS: zeta.TrigInequality; ToS: zeta.ComplexZeta; ToS: zeta.ZetaProcess
- **E/R/R.** _Elements:_ полюс; DVP-ширина; отталкивание. _Roles:_ zero-free регион как роль (отталкивание полюсом). _Rules:_ pole_drives_repulsion; dvp_boundary_approaches_1. _P4:_ полюс отталкивает нули (zero-free) над Q (Element); три элементарных неравенства.
- **Classical counterpart.** The de la Vallee-Poussin zero-free region (pole repulsion, three elementary inequalities) is classical; NEW: nothing — exact Q zero-free region via pole repulsion.
- **Tags.** zeta, zero-free, DVP, exposition

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `pole_lower_bound pole_large mertens_from_trig zeta_cube_unbounded dvp_width dvp_boundary_approaches_1 pole_drives_repulsion zeta_positive_all three_elementary_inequalities` | Definition/Theorem/Lemma | полюс отталкивает, DVP-граница |
| `pole_lower_bound_nonneg` | Lemma |  |
| `pole_lower_bound_zero` | Lemma |  |
| `pole_lower_bound_monotone` | Lemma |  |
| `pole_bound_unbounded` | Theorem |  |
| `mertens_combination` | Definition |  |
| `mertens_product_bound` | Lemma |  |
| `zeta_at_2_bounded` | Lemma |  |
| `zeta_at_2_positive` | Lemma |  |
| `dvp_width_positive` | Lemma |  |
| `dvp_width_decreasing` | Lemma |  |
| `dvp_boundary` | Definition |  |
| `dvp_boundary_lt_1` | Lemma |  |
| `gap_unbounded` | Theorem |  |
| `repulsion_strengthens` | Lemma |  |
| `integer_zero_free` | Corollary |  |
| `zero_free_region_summary` | Theorem |  |

**Key lemmas (deep):**

- **`pole_drives_repulsion`** - Полюс дзеты в s=1 ОТТАЛКИВАЕТ нули (zero-free регион де ла Валле-Пуссена) через три элементарных неравенства над Q. Element-сторона: классический zero-free регион рационально. _(zero-free, pole-repulsion, DVP)_

**Uniqueness - score 1 (exposition).** Zero-free регион над Q через отталкивание полюсом (DVP-ширина → 1, три неравенства).
> _Caveat:_ DVP zero-free регион классичен; ценность — Q-формализация.

---

## #1826 - `src/zeta/ZeroMigration.v` - score 2 (new-framing)

**Zero migration over Q: unbiased, centered at 1/2**

- **Topic.** Perturbation bounds (decreasing), cumulative perturbation, pair deviation antisymmetric, paired deviation zero, variance bounded, unbiased migration centered at 1/2.
- **Role.** Zeta/RH (zero migration process). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 28 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, micromega.Lqa, micromega.Lia; ToS: CauchyReal; ToS: SeriesConvergence; ToS: zeta.ZetaProcess; ToS: zeta.ComplexZeta; ToS: zeta.PartialSumZeros; ToS: zeta.ZeroCountingProcess; ToS: zeta.LogZeta
- **E/R/R.** _Elements:_ миграция нулей; отклонение пар. _Roles:_ миграция как процесс; несмещённость к 1/2. _Rules:_ paired_deviation_zero; paired_deviations_cancel; inv_square_partial_sum_bounded. _P4:_ миграция нулей как процесс с НЕСМЕЩЁННЫМ (к 1/2) отклонением и ограниченной дисперсией над Q.
- **Classical counterpart.** Tracking how perturbed zeros migrate (bounded perturbation, pairs centered at 1/2, unbiased migration) is a heuristic; NEW: only the P4 framing: zero migration as a process with unbiased (centered-at-1/2) deviation and bounded cumulative variance.
- **Tags.** zeta, zero-migration, unbiased, new-framing

**Lemmas (26):**

| name | kind | role |
|---|---|---|
| `perturbation_size` | Definition |  |
| `inv_succ_term cumulative_perturbation reflect_involution average_is_half deviation_antisymmetric paired_deviation_zero variance_term inv_square_partial_sum_bounded paired_deviations_cancel/paired_deviations_cancel_holds/unbiased_centered` | Definition/Lemma/Theorem | миграция, несмещённость, ограниченная дисперсия June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |
| `perturbation_bound_pos` | Lemma |  |
| `perturbation_bound_nonneg` | Lemma |  |
| `perturbation_bound_eq` | Lemma |  |
| `perturbation_decreasing` | Lemma |  |
| `cumulative_grows` | Lemma |  |
| `cumulative_positive` | Lemma |  |
| `cumulative_unbounded` | Lemma |  |
| `step_size_decreases` | Lemma |  |
| `inv_succ_term_alias` | Definition |  |
| `migration_step_nonneg` | Lemma |  |
| `reflect_distance_symmetric` | Lemma |  |
| `deviation` | Definition |  |
| `deviation_sq_symmetric` | Lemma |  |
| `deviation_at_half` | Lemma |  |
| `variance_term_nonneg` | Lemma |  |
| `variance_term_eq` | Lemma |  |
| `variance_le_perturbation` | Lemma |  |
| `inv_square_partial_sum` | Definition |  |
| `inv_square_partial_sum_nonneg` | Lemma |  |
| `inv_square_partial_sum_increasing` | Lemma |  |
| `variance_step_nonneg` | Lemma |  |
| `variance_step_bounded` | Lemma |  |
| `reflection_and_series_facts` | Theorem |  |
| `zero_migration_summary` | Theorem |  |

**Key lemmas (deep):**

- **`paired_deviations_cancel`** - Миграция нулей НЕСМЕЩЕНА (центрирована на Re=1/2): отклонения пар антисимметричны, сумма = 0, кумулятивная дисперсия ограничена над Q. P4-процессное переобрамление статистики нулей; согласуется с RH=нулевая-дисперсия, не доказательство. _(zero-migration, unbiased, variance, P4)_

**Uniqueness - score 2 (new-framing).** Миграция нулей как несмещённый (к 1/2) процесс над Q с ограниченной кумулятивной дисперсией.
> _Caveat:_ Эвристика статистики нулей; P4-переобрамление, не доказательство RH.

---

## #1827 - `src/zeta/ZeroStructure.v` - score 2 (new-framing)

**Zero structure over Q: empty / discrete / continuum dichotomy**

- **Topic.** A zero collection, its dichotomy (empty enumerable / singleton discrete / continuum has perfect subset), encoding, conjugate/bp-closed, zero classification.
- **Role.** Zeta/RH (zero structure, vein C/E). Reuses ProcessTypes dichotomy. Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 12 / Admitted 0 / axioms 2
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, Bool, List; ToS: CauchyReal; ToS: ProcessTypes; ToS: ProcessContinuumHypothesis; ToS: stdlib.TComplex; ToS: zeta.ZetaZeros; ToS: zeta.RH_Forms
- **E/R/R.** _Elements:_ коллекция нулей; её тип (пусто/дискретно/континуум). _Roles:_ структура нулей как дихотомия (как PCH). _Rules:_ zero_dichotomy; continuum_has_perfect; discrete_is_enumerable. _P4:_ структура нулей подчиняется ТОЙ ЖЕ дихотомии (счётно/совершенно), что ProcessContinuumHypothesis — связь RH с процессной несчётностью.
- **Classical counterpart.** Classifying a zero collection as empty/discrete/continuum (with a perfect-subset dichotomy) mirrors descriptive set theory; NEW is only the link to the process-uncountability dichotomy (zeros empty/enumerable/perfect).
- **Tags.** zeta, zero-structure, dichotomy, vein-C, new-framing

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `zero_collection zero_dichotomy empty_zeros_enumerable singleton_zero_discrete zero_collection_conj zero_structure discrete_is_enumerable continuum_has_perfect` | Definition/Theorem/Lemma | дихотомия нулей (пусто/дискретно/континуум) |
| `singleton_enumerable` | Lemma |  |
| `zero_collection_encode` | Lemma |  |
| `zero_collection_bp_closed` | Lemma |  |
| `ZC_Empty_prop` | Definition |  |
| `ZC_Discrete_prop` | Definition |  |
| `ZC_Continuum_prop` | Definition |  |
| `zero_classification` | Theorem |  |
| `classify_empty` | Lemma |  |

**Key lemmas (deep):**

- **`zero_dichotomy`** - Коллекция нулей дзеты подчиняется дихотомии пусто/дискретно(счётно)/континуум(совершенное подмножество) — ТА ЖЕ структурная дихотомия, что ProcessContinuumHypothesis. Связывает RH-структуру нулей с процессной несчётностью (вена C/E). _(zero-structure, dichotomy, perfect-subset, vein-C)_

**Uniqueness - score 2 (new-framing).** Структура нулей дзеты как дихотомия пусто/дискретно/континуум (совершенное подмножество) — та же, что PCH; связь RH с процессной несчётностью.
> _Caveat:_ Дескриптивная классификация известна; ново — связь нулей дзеты с процессной дихотомией PCH. [10.12.2026, приёмка сдачи Carbon по Части XIII, решение автора 290-а: шапка и комментарии файла говорят о собрании процессов полосы (предикат in_strip_cauchy о занулении дзеты ничего не спрашивает; слово zero в именах — метка этого собрания). Доказательство zero_classification берёт свидетеля обитаемости полосы явно (half_const, RH_Forms.v) и закон исключённого третьего напрямую не вызывает; импорт ToS_Axioms заменён импортом zeta.RH_Forms. Формулировки, счёт (12 Qed, 16 объявлений) и цена прежние: по Print Assumptions zero_dichotomy, zero_structure и zero_classification стоят на classic и L4_witness — цена идёт от process_continuum_hypothesis. Посылка encode_compat в zero_structure доказательством не используется. Ветвь «собрание пусто» опровергнута без аксиом в ZeroStructureParametric.v (ZC_Empty_prop_false). Слова карточки и оценка оставлены прежними до слова автора.]

---

## #1828 - `src/zeta/ZetaProcess.v` - score 2 (new-framing)

**Zeta as a process over Q: Cauchy for Re>=2, diverges at 1**

- **Topic.** Zeta term/partial/process, terms positive/<=1/monotone, shifted-telescope bound, partial bounded, the process Cauchy, zeta_1 not Cauchy (diverges), the generalized zeta process.
- **Role.** Zeta (zeta as process, vein C). Self-contained.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat, List; ToS: CauchyReal; ToS: MonotoneConvergence; ToS: SeriesConvergence; ToS: ProcessGeneral
- **E/R/R.** _Elements:_ дзета-члены; частичные суммы; процесс. _Roles:_ дзета как Cauchy-процесс; полюс в 1 как role-limit. _Rules:_ zeta_process_cauchy; zeta_diverges_at_1. _P4:_ ★ дзета ЕСТЬ процесс частичных сумм (Element); Cauchy для Re≥2, расходится при s=1 (полюс, role-limit).
- **Classical counterpart.** Zeta(s) as a Cauchy process of partial sums (convergent for s>=2, divergent at 1) is the constructive view; NEW is only the P4 framing: zeta IS a process, monotone, Cauchy for Re>=2, diverging at 1.
- **Tags.** zeta, process, cauchy, vein-C, new-framing

**Lemmas (27):**

| name | kind | role |
|---|---|---|
| `Qinv_le_compat` | Lemma |  |
| `nat_power` | Definition |  |
| `inject_Z_Sn_pos` | Lemma |  |
| `inject_Z_Sn_neq_0` | Lemma |  |
| `nat_power_Sn_pos` | Lemma |  |
| `nat_power_Sn_neq_0` | Lemma |  |
| `nat_power_Sn_ge_1` | Lemma |  |
| `zeta_term zeta_partial zeta_process zeta_term_le_1 zeta_partial_bounded inv_succ zeta_tail_tele zeta_stage_error zeta_modulus zeta_process_cauchy_explicit zeta_process_cauchy zeta_process_monotone_k zeta_1_not_cauchy zeta_diverges_at_1 zeta_gen_cauchy` | Definition/Lemma/Theorem | ★ дзета-процесс Cauchy, расходимость при 1 |
| `zeta_term_pos` | Lemma |  |
| `zeta_term_nonneg` | Lemma |  |
| `zeta_term_k_monotone` | Lemma |  |
| `zeta_term_0_eq_1` | Lemma |  |
| `sq_ge_consec_product` | Lemma |  |
| `shifted_tele` | Lemma |  |
| `zeta_term_2_le_shifted_tele` | Lemma |  |
| `inv_succ_pos` | Lemma |  |
| `inv_succ_antitone` | Lemma |  |
| `zeta_term_tele` | Lemma |  |
| `zeta_tail_nonneg` | Lemma |  |
| `inv_succ_modulus_lt` | Lemma |  |
| `zeta_real` | Definition |  |
| `zeta_ge_1` | Lemma |  |
| `zeta_partial_increasing` | Lemma |  |
| `harmonic_term_eq` | Lemma |  |
| `harmonic_block_lower_bound` | Lemma |  |
| `zeta_gen_process` | Definition |  |
| `zeta_gen_monotone` | Lemma |  |

**Key lemmas (deep):**

- **`zeta_process_cauchy`** - Дзета(s) ЕСТЬ Cauchy-процесс частичных сумм (через сдвинутый телескоп) для Re≥2 над Q, монотонный; при s=1 расходится (zeta_diverges_at_1, полюс). Вена C в теории чисел: дзета как процесс, полюс = role-limit. _(zeta, process, cauchy, vein-C)_

**Uniqueness - score 2 (new-framing).** Дзета как Cauchy-процесс частичных сумм над Q (сходится Re≥2, расходится при 1=полюс) — вена C.
> _Caveat:_ Дзета как ряд классична; ново — явное P4/процесс-обрамление. [05.12.2026, Часть XIII, шаг 3, решение автора 47-а: доказательство zeta_process_cauchy заменено — номер стадии выписан (zeta_modulus ε — знаменатель ε; в файл добавлены zeta_tail_tele, zeta_stage_error, zeta_process_cauchy_explicit), закон исключённого третьего не используется. По Print Assumptions все объявления файла без допущений (прежде три — zeta_process_cauchy, zeta_real, zeta_gen_cauchy — стояли на classic). Имя и формулировка теоремы прежние.]

---

## #1829 - `src/zeta/ZetaZeros.v` - score 1 (exposition)

**Zeta zeros over Q: Cauchy-complex, critical strip/line, conjugates**

- **Topic.** CauchyComplex, is_cauchy_complex, nontrivial/trivial zeros, the critical strip and line, conjugate zeros (involutive), trivial zeros real.
- **Role.** Zeta/RH (zeros as Cauchy-complex). Self-contained.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, PeanoNat; ToS: CauchyReal; ToS: ProcessGeneral; ToS: stdlib.TComplex; ToS: zeta.ZetaProcess
- **E/R/R.** _Elements:_ комплексные Коши-числа; нули. _Roles:_ нули как Cauchy-комплексные; критическая полоса/линия. _Rules:_ in_strip_cauchy; on_critical_line; conj_zero_involutive. _P4:_ нули как Cauchy-комплексные процессы над Q (Element); сопряжённый ноль — инволюция.
- **Classical counterpart.** Nontrivial/trivial zeros, the critical strip/line, and conjugate symmetry over Cauchy-complex numbers are classical; NEW is only the constructive Q form: zeros as Cauchy-complex with decidable critical-strip/line predicates.
- **Tags.** zeta, zeros, cauchy-complex, exposition

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `CauchyComplex is_cauchy_complex in_strip_cauchy on_critical_line trivial_zero conj_zero conj_zero_involutive trivial_zero_real` | Definition/Lemma | Cauchy-комплексные нули, полоса/линия |
| `cc_re` | Definition |  |
| `cc_im` | Definition |  |
| `cc_equiv` | Definition |  |
| `cc_equiv_refl` | Lemma |  |
| `cc_equiv_sym` | Lemma |  |
| `cc_equiv_trans` | Lemma |  |
| `cc_const` | Definition |  |
| `cc_const_cauchy` | Lemma |  |
| `in_critical_strip` | Definition |  |
| `nontrivial_zero_cauchy` | Lemma |  |
| `on_critical_line_re_cauchy` | Lemma |  |
| `trivial_zero_cauchy` | Lemma |  |
| `trivial_zero_not_nontrivial` | Lemma |  |
| `conj_zero_cauchy` | Lemma |  |
| `conj_zero_critical_strip` | Lemma |  |
| `conj_zero_nontrivial` | Lemma |  |
| `conj_zero_critical_line` | Lemma |  |

**Key lemmas (deep):**

- **`conj_zero_involutive`** - Сопряжение нулей дзеты инволютивно над Cauchy-комплексными Q-числами; нетривиальные/тривиальные нули, критическая полоса/линия определены конструктивно. Element-сторона: нули как Cauchy-комплексные процессы. _(zeta-zeros, cauchy-complex, conjugate)_

**Uniqueness - score 1 (exposition).** Нули дзеты как Cauchy-комплексные над Q (критическая полоса/линия, сопряжение инволютивно).
> _Caveat:_ Структура нулей классична; ценность — конструктивная Cauchy-комплексная Q-форма. [04.12.2026, Часть XIII, решение автора 38-а: предикат переименован по смыслу — is_nontrivial_zero → in_strip_cauchy: он описывает процесс Коши полосы и условия на дзету не содержит (см. RH_Forms.v). Слова карточки и оценка оставлены прежними до слова автора.]

---

## #2165 - `src/zeta/RH_Forms.v` - score 1 (exposition)

**Three forms of the Riemann Hypothesis for an arbitrary predicate of zero: equivalent for every predicate; at the strip predicate (Cauchy process inside the strip, no condition on zeta) the form is false, 0 axioms**

- **Topic.** For a predicate is_zero on processes nat -> TComplex: RH_zeros_of (every zero is on the critical line), RH_process_of (re converges to 1/2), RH_fixed_of (re converges to its own reflection 1 - re). RH_forms_equivalent: the three are equivalent for every predicate. The strip predicate in_strip_cauchy holds for every constant of the open strip (strip_constant_in_predicate); a constant is on the line exactly when its real part is 1/2 (constant_on_line_iff); hence the form at the strip predicate is false (formal_predicate_is_not_RH). The definitions of RH_Statement.v, renamed strip_processes_on_line / _re_to_half / _re_self_reflect (before 2026-12-04: RH_zeros, RH_process, RH_fixed), are the instances at the strip predicate and are refuted. form_alone_decides_nothing: among inhabited predicates inside the strip there is one for which the form holds and one for which it fails.
- **Role.** Audit of the tome «Математика», Part XIII, step 1 (2026-12-04). Replaces the reading of RH_Statement.v as "the statement of RH": the forms are kept, the place of the content is named (the predicate of zero), the boundary is proved. The Riemann Hypothesis itself is the line form at the predicate "zeta vanishes at the limit of rho" — a horizon (zeta at complex argument inside the strip is needed).
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lqa Lia ZArith; CauchyReal.v; stdlib/TComplex.v; zeta/ZetaZeros.v; zeta/RH_Statement.v
- **E/R/R.** _Elements:_ Processes rho : nat -> TComplex; a predicate of zero on them; constant processes of the open strip (witnesses 1/4 and 1/2). _Roles:_ is_zero — which processes count as zeros (carries all the content of the hypothesis); the three forms — where the selected processes lie; the strip predicate — a container of candidates, not a predicate of zero. _Rules:_ The forms are equivalent for every predicate; a wider predicate gives a stronger statement; one member off the line refutes it; the strip predicate has such a member. P4: the equivalence is forced, the truth of the statement sits in the predicate; the true predicate of zero is a role-limit and is not available. _P4:_ 
- **Classical counterpart.** The Riemann Hypothesis: every nontrivial zero of zeta has real part 1/2. The file states only the FORM of this statement, for an arbitrary predicate of zero; the predicate "zeta vanishes" is not available in the formalization.
- **Tags.** zeta, RH, forms, predicate-of-zero, boundary, refutation, audit-part-13, 0-axioms
- **Notes.** Написано аудитором при вычитке Части XIII (шаг 1, решения автора 35-а и 36-б, 04.12.2026); все объявления без допущений по Print Assumptions.

**Lemmas (32):**

| name | kind | role |
|---|---|---|
| `RH_zeros_of` | Definition | форма нулей для произвольного предиката нуля: всякий нуль лежит на критической прямой |
| `RH_process_of` | Definition | процессная форма: вещественная часть всякого нуля сходится к 1/2 |
| `RH_fixed_of` | Definition | форма неподвижной точки: вещественная часть всякого нуля сходится к своему отражению 1 − Re |
| `RH_zeros_of_iff_process_of` | Lemma | форма нулей и процессная форма совпадают по определению |
| `RH_process_of_implies_fixed_of` | Lemma | из процессной формы — форма неподвижной точки (множитель 2) |
| `RH_fixed_of_implies_process_of` | Lemma | из формы неподвижной точки — процессная форма |
| `RH_forms_equivalent` | Theorem | ★ три формы эквивалентны при всяком предикате нуля |
| `off_line_zero_refutes` | Theorem | один нуль вне прямой опровергает форму нулей |
| `RH_zeros_of_antitone` | Theorem | более широкий предикат нуля даёт более сильное утверждение |
| `RH_zeros_of_ext` | Theorem | предикаты с одними и теми же членами дают одно утверждение |
| `strip_constant_in_predicate` | Lemma | ★ предикату полосы in_strip_cauchy удовлетворяет всякая постоянная открытой полосы |
| `constant_on_line_iff` | Lemma | постоянная лежит на критической прямой в точности при вещественной части 1/2 |
| `quarter` | Definition | свидетель: постоянный процесс 1/4 |
| `quarter_in_strip_predicate` | Lemma | постоянная 1/4 удовлетворяет предикату полосы |
| `quarter_off_line` | Lemma | постоянная 1/4 не лежит на критической прямой |
| `strip_predicate_wider_than_line` | Theorem | ★ предикат полосы шире прямой: у него есть член вне прямой |
| `formal_predicate_is_not_RH` | Theorem | ★ форма нулей при предикате полосы ложна: предикат полосы гипотезу Римана не выражает |
| `formal_predicate_process_form_false` | Theorem | процессная форма при предикате полосы ложна |
| `formal_predicate_fixed_form_false` | Theorem | форма неподвижной точки при предикате полосы ложна |
| `strip_processes_on_line_is_instance` | Lemma | определение RH_Statement.v (прежде RH_zeros) — форма нулей при предикате полосы |
| `strip_processes_re_to_half_is_instance` | Lemma | определение RH_Statement.v (прежде RH_process) — процессная форма при предикате полосы |
| `strip_processes_re_self_reflect_is_instance` | Lemma | определение RH_Statement.v (прежде RH_fixed) — форма неподвижной точки при предикате полосы |
| `strip_processes_on_line_false` | Theorem | ★ опровержение прежнего RH_zeros |
| `strip_processes_re_to_half_false` | Theorem | ★ опровержение прежнего RH_process |
| `strip_processes_re_self_reflect_false` | Theorem | ★ опровержение прежнего RH_fixed |
| `half_const` | Definition | постоянный процесс 1/2 |
| `half_const_in_strip_predicate` | Lemma | постоянная 1/2 удовлетворяет предикату полосы |
| `half_const_on_line` | Lemma | постоянная 1/2 лежит на критической прямой |
| `strip_and_on_line` | Definition | предикат полосы, суженный на прямую |
| `line_restricted_form_holds` | Lemma | при суженном предикате форма нулей истинна |
| `form_alone_decides_nothing` | Theorem | ★ среди непустых предикатов внутри полосы есть такой, при котором форма истинна, и такой, при котором она ложна |
| `predicate_keeping_quarter_is_not_RH` | Theorem | всякий предикат нуля, которому удовлетворяет постоянная 1/4, даёт ложную форму |

**Key lemmas (deep):**

- **`RH_forms_equivalent`** - Эквивалентность трёх форм доказана один раз для всякого предиката нуля: на предикат она не смотрит. Доказательство — арифметика с ε (\|x − (1 − x)\| = 2\|x − 1/2\|). _(RH, forms, equivalence)_
- **`formal_predicate_is_not_RH`** - Граница: предикат полосы (процесс Коши с вещественной частью между 0 и 1) условия на дзету не содержит, ему удовлетворяет постоянная 1/4, поэтому форма нулей при нём ложна. Три определения RH_Statement.v, читавшиеся как постановка гипотезы, — частный случай при этом предикате и опровергнуты. _(boundary, refutation, strip-predicate)_
- **`form_alone_decides_nothing`** - Истинность формы несёт предикат нуля: среди непустых предикатов внутри полосы есть такой, при котором форма истинна (сужение на прямую), и такой, при котором ложна (вся полоса). _(boundary, predicate-of-zero)_

**Uniqueness - score 1 (exposition).** Три формы гипотезы Римана с местом для предиката нуля, их эквивалентность при всяком предикате и доказанная граница: при предикате полосы форма ложна.
> _Caveat:_ Гипотеза Римана (1859) и равносильность её записей классические. Здесь нет ни гипотезы, ни предиката «дзета обращается в нуль»: записаны формы с местом для предиката и граница — при каком предикате форма ложна. Написано аудитором при вычитке Части XIII (шаг 1, решения автора 35-а и 36-б, 04.12.2026); все объявления без допущений по Print Assumptions. [04.12.2026, Часть XIII, решение автора 38-а: предикат переименован по смыслу — is_nontrivial_zero → in_strip_cauchy: он описывает процесс Коши полосы и условия на дзету не содержит (см. RH_Forms.v). Слова карточки и оценка оставлены прежними до слова автора.]

---

## #2166 - `src/zeta/RH_ModelStatementsRefuted.v` - score 0 (infrastructure)

**Four model statements of the zeta layer, formerly named as statements of RH, are refuted: "every rational of (0,1) equals 1/2" (three definitions) and "the model gap goes to zero", 0 axioms**

- **Topic.** open_unit_not_all_half: the witness 1/4. strip_rational_is_half (RH_FinalAssessment.v; before 2026-12-04 the_honest_gap), strip_beta_is_half (ZeroCountingProcess.v; rh_zero_variance), strip_sigma_is_half (ExplicitFormula.v; rh_holds) are one and the same statement (three_model_statements_same) and are refuted. model_gap_to_zero (RH_Phase1_Synthesis.v; rh_requires_gap_to_zero) is refuted from rh_gap_approaches_half of the same file: the gap of the model width c/(1+|t|) approaches 1/2. pnt_optimal_holds: the conclusion of strip_sigma_half_implies_pnt_optimal holds without its premise.
- **Role.** Audit of the tome «Математика», Part XIII, step 1 (2026-12-04). Companion of RH_Forms.v: the definitions that pages 13.5 and 13.7 called formulations of RH are renamed by meaning and refuted as open theorems.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lqa Lia; CauchyReal.v; zeta/PartialSumZeros.v; zeta/ZeroFreeRegion.v; zeta/ExplicitFormula.v; zeta/ZeroCountingProcess.v; zeta/RH_Phase1_Synthesis.v; zeta/RH_FinalAssessment.v
- **E/R/R.** _Elements:_ The rationals of the open interval (0,1); the model width c/(1+\|t\|) and its gap to 1/2; the witness 1/4. _Roles:_ Four definitions stood in the role "statement of RH"; in fact three speak about all rationals of (0,1) and one about a model width. _Rules:_ Each is refuted by an explicit witness. P4: concrete rational witnesses; no zero of zeta occurs in any of the statements. _P4:_ 
- **Classical counterpart.** None: the four statements are model statements of the layer (about all rationals of (0,1) and about the width c/(1+\|t\|)), not classical statements about zeta.
- **Tags.** zeta, RH, model-statement, refutation, audit-part-13, 0-axioms
- **Notes.** Написано аудитором при вычитке Части XIII (шаг 1, решения автора 35-а и 36-б, 04.12.2026); все объявления без допущений по Print Assumptions.

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `open_unit_not_all_half` | Theorem | ★ не всякое рациональное число между 0 и 1 равно 1/2 (свидетель 1/4) |
| `strip_rational_is_half_false` | Theorem | ★ опровержение определения RH_FinalAssessment.v (прежде the_honest_gap) |
| `strip_beta_is_half_false` | Theorem | ★ опровержение определения ZeroCountingProcess.v (прежде rh_zero_variance) |
| `strip_sigma_is_half_false` | Theorem | ★ опровержение определения ExplicitFormula.v (прежде rh_holds) |
| `three_model_statements_same` | Theorem | три определения — одно и то же утверждение |
| `model_gap_to_zero_false` | Theorem | ★ опровержение определения RH_Phase1_Synthesis.v (прежде rh_requires_gap_to_zero): зазор модели стремится к 1/2 |
| `pnt_optimal_holds` | Theorem | pnt_optimal верно без посылки: в strip_sigma_half_implies_pnt_optimal посылка не используется |
| `model_statements_all_false` | Theorem | сводка: ни одно из четырёх модельных утверждений не выполнено |

**Key lemmas (deep):**

- **`model_statements_all_false`** - Сводка четырёх опровержений. Три определения читаются «всякое рациональное число между 0 и 1 равно 1/2», четвёртое — «зазор модельной ширины c/(1+\|t\|) стремится к 0»; нулей дзеты ни в одном нет. _(refutation, model-statement)_
- **`pnt_optimal_holds`** - Посылка теоремы strip_sigma_half_implies_pnt_optimal в её доказательстве не используется: заключение — сравнение двух модельных оценок — верно само. _(unused-premise)_

**Uniqueness - score 0 (infrastructure).** Опровержения четырёх модельных утверждений; общих результатов нет.
> _Caveat:_ Служебный файл вычитки: фиксирует, что названные определения постановкой гипотезы не являются. Написано аудитором при вычитке Части XIII (шаг 1, решения автора 35-а и 36-б, 04.12.2026); все объявления без допущений по Print Assumptions. [04.12.2026, Часть XIII, решение автора 38-а: имена переименованы по смыслу — rh_implies_pnt_optimal → strip_sigma_half_implies_pnt_optimal. Посылка этих утверждений — утверждение о процессах полосы или модельное утверждение (оба опровергнуты, см. RH_Forms.v и RH_ModelStatementsRefuted.v), гипотезой Римана она не является. Слова карточки и оценка оставлены прежними до слова автора.]

---

## #2167 - `src/zeta/LineReflection.v` - score 1 (exposition)

**Central symmetry s -> 1 - s versus line reflection s -> 1 - conj s: fixed points (the point 1/2 versus the whole critical line), distance to the image, isometry, and the mirror form of the hypothesis for an arbitrary predicate of zero, 0 axioms**

- **Topic.** reflect (FunctionalEquation.v) is s -> 1 - s, the central symmetry about 1/2; reflect_line is s -> 1 - conj s, the mirror about Re = 1/2; mirror = conjugation after central symmetry. reflect_line_fixed_iff: the mirror fixes exactly the line. reflect_fixed_point_unique: the central symmetry fixes exactly 1/2; on the line it acts as conjugation. Distances for the coordinate-sum distance euclidean_dist: |2 re - 1| to the mirror image, |2 re - 1| + |2 im| to the centrally symmetric image; exact conditions of vanishing. reflect_line_isometry and reflect_line_not_contraction_euclidean; isometry_is_not_contraction for an arbitrary map. On processes: on_line_iff_line_reflection_fixes (on the critical line = fixed by the mirror in the limit); central_symmetry_fixes_iff (fixed by the central symmetry in the limit = on the line and height tends to 0); witness (1/2, 1). RH_four_forms_equivalent: the mirror form joins the three forms of RH_Forms.v for every predicate of zero; center_fixed_form_strictly_stronger.
- **Role.** Audit of the tome «Математика», Part XIII, step 2 (2026-12-05). Pages 13.4 and 13.7 called reflect a reflection about the line and the line its set of fixed points; the formalization had only the central symmetry, and reflect_fixed_iff compares real parts only. The file writes down both maps and proves for each what the pages say: the line is the fixed set of the mirror s -> 1 - conj s; the functional equation gives the central symmetry s -> 1 - s.
- **Counts.** Qed 45 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lqa Lia ZArith; CauchyReal.v; stdlib/TComplex.v; zeta/ZetaZeros.v; zeta/FunctionalEquation.v; zeta/RH_Statement.v; zeta/ContractionZeros.v; zeta/RH_Forms.v
- **E/R/R.** _Elements:_ Points s = (re, im) of the rational complex plane; processes rho : nat -> TComplex; the constant process (1/2, 1) as a witness. _Roles:_ reflect — the central symmetry about the point 1/2 (the symmetry of the functional equation); reflect_line — the mirror about the line; the critical line — the fixed set of the mirror and an invariant, not pointwise fixed, set of the central symmetry; the point 1/2 — the only fixed point of the central symmetry. _Rules:_ Mirror = conjugation after central symmetry; both are involutions and isometries, neither is a contraction; the mirror fixes exactly the line, the central symmetry exactly 1/2; a process is on the line exactly when the distance to its mirror image tends to 0. P4: the functional equation forces the central symmetry; the mirror appears only together with conjugation; the line as a fixed set is forced for the mirror and impossible for the central symmetry; "on the line" for a process is a role-limit. _P4:_ 
- **Classical counterpart.** The two symmetries of the completed zeta function: xi(s) = xi(1 - s) (central symmetry about 1/2) and xi(conj s) = conj xi(s); their composition s -> 1 - conj s is the reflection about the critical line, whose fixed set is the line. The file is about the maps of the plane only; no zeta is involved.
- **Tags.** zeta, RH, reflection, central-symmetry, fixed-points, isometry, forms, audit-part-13, 0-axioms
- **Notes.** Написано аудитором при вычитке Части XIII (шаг 2, решение автора 42-а, 05.12.2026); все объявления без допущений по Print Assumptions.

**Lemmas (53):**

| name | kind | role |
|---|---|---|
| `reflect_line` | Definition | зеркало: отражение относительно прямой Re = 1/2, s ↦ 1 − s̄ |
| `reflect_line_re` | Lemma | вещественная часть образа: 1 − Re s |
| `reflect_line_im` | Lemma | мнимая часть образа сохраняется |
| `reflect_line_is_conj_reflect` | Lemma | зеркало — сопряжение после центральной симметрии |
| `reflect_line_is_reflect_conj` | Lemma | зеркало — центральная симметрия после сопряжения (отображения перестановочны) |
| `reflect_is_conj_reflect_line` | Lemma | центральная симметрия — сопряжение после зеркала |
| `reflect_line_involutive` | Lemma | зеркало — инволюция |
| `reflect_line_fixed_iff` | Theorem | ★ неподвижные точки зеркала — в точности критическая прямая |
| `reflect_fixed_point_unique` | Theorem | ★ у центральной симметрии s ↦ 1 − s одна неподвижная точка: 1/2 |
| `reflect_fixes_half` | Lemma | точка 1/2 неподвижна при центральной симметрии |
| `reflect_moves_line_points` | Theorem | точку прямой с ненулевой мнимой частью центральная симметрия сдвигает |
| `reflect_on_line_is_conj` | Lemma | на прямой центральная симметрия действует как сопряжение |
| `reflect_line_preserves_line` | Lemma | зеркало оставляет прямую на месте |
| `line_point_moved_by_central_symmetry` | Theorem | свидетель: точка (1/2, 1) лежит на прямой и сдвигается центральной симметрией |
| `qabs_zero_iff` | Lemma | служебная: модуль равен нулю в точности у нуля |
| `sum_nonneg_zero` | Lemma | служебная: сумма двух неотрицательных равна нулю — оба нули |
| `sum_zero` | Lemma | служебная: сумма двух нулей |
| `sum_lt_parts` | Lemma | служебная: каждое из двух неотрицательных слагаемых меньше границы суммы |
| `sum_of_halves_lt` | Lemma | служебная: два слагаемых меньше половины границы |
| `dist_to_reflect_line` | Lemma | расстояние от точки до зеркального образа равно \|2·Re s − 1\| |
| `reflect_line_dist_zero_iff` | Theorem | ★ расстояние до зеркального образа равно нулю в точности на прямой |
| `reflect_dist_zero_iff` | Theorem | ★ расстояние до центрально-симметричного образа равно нулю только в точке 1/2 |
| `reflect_dist_on_line` | Lemma | на прямой расстояние до центрально-симметричного образа равно 2·\|Im s\| |
| `reflect_line_dist_le_reflect_dist` | Lemma | зеркальный образ не дальше центрально-симметричного |
| `reflect_line_isometry` | Theorem | ★ зеркало сохраняет расстояние |
| `isometry_is_not_contraction` | Theorem | всякая изометрия метрики с двумя различимыми точками сжатием не является (отображение произвольно) |
| `reflect_line_not_contraction_euclidean` | Theorem | ★ зеркало сжатием не является |
| `reflect_not_contraction_any_factor` | Theorem | центральная симметрия сжатием не является (без условия 0 ≤ c) |
| `reflect_line_zero` | Definition | зеркало, применённое к процессу по стадиям |
| `reflect_line_zero_cauchy` | Lemma | зеркало сохраняет процессы Коши |
| `reflect_line_zero_critical_strip` | Lemma | зеркало сохраняет критическую полосу |
| `reflect_line_zero_in_strip_cauchy` | Lemma | зеркало сохраняет предикат полосы in_strip_cauchy |
| `reflect_line_zero_on_line` | Lemma | зеркало сохраняет процессы прямой |
| `line_reflection_fixes` | Definition | процесс неподвижен при зеркале в пределе: расстояние от стадии до её зеркального образа стремится к нулю |
| `central_symmetry_fixes` | Definition | то же для центральной симметрии |
| `height_to_zero` | Definition | мнимая часть процесса стремится к нулю |
| `on_line_iff_line_reflection_fixes` | Theorem | ★ процесс лежит на критической прямой в точности тогда, когда он неподвижен при зеркале в пределе |
| `central_symmetry_fixes_iff` | Theorem | ★ неподвижность при центральной симметрии в пределе — это прямая и мнимая часть, стремящаяся к нулю |
| `central_symmetry_fixes_implies_line_fixes` | Corollary | из неподвижности при центральной симметрии — неподвижность при зеркале |
| `half_plus_i` | Definition | свидетель: постоянный процесс (1/2, 1) |
| `half_plus_i_in_strip_cauchy` | Lemma | свидетель удовлетворяет предикату полосы |
| `half_plus_i_on_line` | Lemma | свидетель лежит на прямой |
| `half_plus_i_line_fixed` | Lemma | свидетель неподвижен при зеркале в пределе |
| `half_plus_i_reflect_dist` | Lemma | расстояние от стадии свидетеля до её центрально-симметричного образа равно 2 |
| `half_plus_i_not_center_fixed` | Theorem | свидетель при центральной симметрии в пределе не неподвижен |
| `mirror_and_central_symmetry_differ` | Theorem | ★ на процессе Коши полосы, лежащем на прямой, два понятия неподвижности расходятся |
| `RH_mirror_fixed_of` | Definition | зеркальная форма для произвольного предиката нуля: всякий нуль неподвижен при зеркале в пределе |
| `center_fixed_of` | Definition | та же запись с центральной симметрией на месте зеркала |
| `RH_zeros_of_iff_mirror_fixed_of` | Theorem | ★ форма нулей и зеркальная форма эквивалентны при всяком предикате нуля |
| `center_fixed_of_implies_zeros_of` | Theorem | из записи с центральной симметрией следует форма нулей |
| `zero_of_height_refutes_center_fixed` | Theorem | один нуль, чья мнимая часть не стремится к нулю, опровергает запись с центральной симметрией |
| `RH_four_forms_equivalent` | Theorem | ★ четыре формы (прямая, сходимость к 1/2, самоотражение вещественной части, неподвижность при зеркале) эквивалентны при всяком предикате нуля |
| `center_fixed_form_strictly_stronger` | Theorem | ★ запись с центральной симметрией строго сильнее формы нулей: при предикате полосы, суженном на прямую, форма нулей верна, а эта запись ложна |

**Key lemmas (deep):**

- **`reflect_line_fixed_iff`** - Неподвижное множество зеркала s ↦ 1 − s̄ — в точности критическая прямая. Рядом доказано, что у центральной симметрии s ↦ 1 − s неподвижная точка одна (reflect_fixed_point_unique), а на прямой она действует как сопряжение. Этим разведены два отображения, которые на страницах назывались одним словом. _(reflection, fixed-points, critical-line)_
- **`on_line_iff_line_reflection_fixes`** - На уровне процесса: «лежит на критической прямой» равносильно «расстояние от стадии до её зеркального образа стремится к нулю». То же с центральной симметрией строго сильнее — требует ещё, чтобы мнимая часть стремилась к нулю (central_symmetry_fixes_iff); свидетель расхождения — постоянный процесс (1/2, 1). _(process, role-limit, critical-line)_
- **`RH_four_forms_equivalent`** - Зеркальная форма (всякий нуль неподвижен при зеркале в пределе) эквивалентна форме нулей при всяком предикате нуля и встаёт четвёртой к трём формам RH_Forms.v. Запись с центральной симметрией на месте зеркала строго сильнее (center_fixed_form_strictly_stronger). _(RH, forms, equivalence, predicate-of-zero)_
- **`reflect_line_isometry`** - Зеркало сохраняет расстояние (сумму модулей разностей координат) и потому сжатием не является (reflect_line_not_contraction_euclidean). Общая лемма isometry_is_not_contraction на отображение не смотрит. _(isometry, contraction)_

**Uniqueness - score 1 (exposition).** Два отображения записаны раздельно: центральная симметрия функционального уравнения и отражение относительно критической прямой; для каждого доказаны неподвижные точки, расстояние до образа, изометрия; форма «нули неподвижны при зеркале в пределе» эквивалентна форме нулей при всяком предикате нуля.
> _Caveat:_ Обе симметрии классические: функциональное уравнение даёт s ↦ 1 − s, вещественность на вещественной оси — сопряжение; их композиция s ↦ 1 − s̄ есть отражение относительно критической прямой. Изометрия сжатием не является — стандартный факт. Условие «дзета обращается в нуль» в файле не используется. Написано аудитором при вычитке Части XIII (шаг 2, решение автора 42-а, 05.12.2026); все объявления без допущений по Print Assumptions.

---

## #2168 - `src/zeta/ZetaExplicitModulus.v` - score 1 (exposition)

**Witnesses of the zeta process: unboundedness of harmonic sums with the stage 2^(2 * numerator) - 1 written out; both witnesses together; no excluded middle, 0 axioms**

- **Topic.** dyadic_index j = 2^j - 1; harmonic_at_dyadic: zeta_partial 1 (2^j - 1) >= 1 + j/2; harmonic_index M; harmonic_unbounded_explicit: M < zeta_partial 1 (harmonic_index M) for every rational M. ComplexZeta.v proves harmonic_diverges and pole_unbounded from it (before 2026-12-05: through excluded middle). The modulus of convergence (zeta_modulus, zeta_process_cauchy_explicit) lives in ZetaProcess.v since 2026-12-05; here: zeta_modulus_example and zeta_process_witnesses (both witnesses together).
- **Role.** Audit of the tome «Математика», Part XIII, step 3 (2026-12-05). Pages 13.2 and 13.5 spoke of an explicit telescoping estimate and an algorithmic statement of divergence; the formalization proved both statements through excluded middle and named no stage. By the decision of the author (47-a) the two root proofs were replaced by proofs with the stage written out; this file holds the witness of unboundedness. The limit itself stays a role-limit.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lqa Lia ZArith PeanoNat; CauchyReal.v; SeriesConvergence.v; zeta/ZetaProcess.v
- **E/R/R.** _Elements:_ Partial sums zeta_partial k N (rational numbers); the stage N; a rational bound M; a rational accuracy eps. _Roles:_ harmonic_index M — the witness of unboundedness (a written-out stage at which the harmonic sum exceeds M, k = 1); zeta_modulus eps (ZetaProcess.v) — the modulus of convergence (k >= 2); the limit of the process — a role-limit, not built. _Rules:_ Every doubled block of the harmonic sum adds at least 1/2; for k >= 2 the tail is bounded by the telescoping difference (ZetaProcess.v). P4: the appeal to excluded middle was not forced by the statements — the telescoping bound and the doubling name the stage; the price belonged to the proof, not to the theorem. _P4:_ 
- **Classical counterpart.** Divergence of the harmonic series (Oresme grouping), with an explicit witness: a stage at which the partial sum exceeds any given rational bound.
- **Tags.** zeta, process, harmonic, witness, modulus-of-convergence, constructive, audit-part-13, 0-axioms
- **Notes.** Написано аудитором при вычитке Части XIII (шаг 3, 05.12.2026); все объявления без допущений по Print Assumptions. По решению автора 47-а (05.12.2026) модуль сходимости и свойство Коши с выписанным номером перенесены в ZetaProcess.v, а доказательства zeta_process_cauchy (ZetaProcess.v) и harmonic_diverges (ComplexZeta.v) заменены на доказательства с выписанным номером стадии.

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `zeta_modulus_example` | Example | пример модуля сходимости (zeta_modulus из ZetaProcess.v): точность 1/1000 достигается со стадии 1000 |
| `dyadic_index` | Fixpoint | стадии 0, 1, 3, 7, …: каждая следующая удваивает число слагаемых |
| `dyadic_index_closed` | Lemma | dyadic_index j = 2^j − 1 |
| `harmonic_block_half` | Lemma | удвоенный блок гармонической суммы прибавляет не меньше 1/2 |
| `harmonic_at_dyadic` | Theorem | ★ на стадии 2^j − 1 гармоническая сумма не меньше 1 + j/2 |
| `Q_lt_succ_num` | Lemma | служебная: всякое рациональное число меньше, чем 1 + его числитель (взятый натуральным) |
| `harmonic_index` | Definition | свидетель неограниченности: стадия, на которой гармоническая сумма превосходит M |
| `harmonic_unbounded_explicit` | Theorem | ★ неограниченность с выписанным номером: M меньше гармонической суммы на стадии harmonic_index M, для всякого рационального M |
| `harmonic_index_example` | Example | пример: для M = 3 свидетель — стадия 63 |
| `harmonic_exceeds_3` | Corollary | пример: гармоническая сумма на стадии 63 больше 3 |
| `zeta_process_witnesses` | Theorem | ★ оба свидетеля вместе: модуль сходимости при k ≥ 2 и стадия неограниченности при k = 1 |

**Key lemmas (deep):**

- **`harmonic_unbounded_explicit`** - Неограниченность гармонических сумм с выписанным номером стадии: на стадии 2^j − 1 сумма не меньше 1 + j/2 (группировка Орема, harmonic_at_dyadic), и для всякого рационального M стадия harmonic_index M даёт сумму больше M. До 05.12.2026 доказательство harmonic_diverges в ComplexZeta.v брало закон исключённого третьего; теперь оно идёт через эту теорему. _(harmonic, unbounded, witness, constructive)_
- **`zeta_process_witnesses`** - Оба свидетеля вместе: при k ≥ 2 все стадии, начиная с zeta_modulus ε, отличаются меньше чем на ε (zeta_process_cauchy_explicit, ZetaProcess.v); при k = 1 гармоническая сумма на стадии harmonic_index M больше M. _(zeta, modulus, witness)_

**Uniqueness - score 1 (exposition).** Неограниченность гармонических сумм с выписанной стадией и сводная теорема о двух свидетелях дзета-процесса (модуль сходимости при k ≥ 2, стадия неограниченности при k = 1) — без закона исключённого третьего.
> _Caveat:_ Рассуждение классическое: группировка Орема для гармонического ряда; явные свидетели — обычный приём конструктивного анализа. Своё здесь — что в формализации неограниченность гармонических сумм стоит без закона исключённого третьего и номер стадии выписан. Написано аудитором при вычитке Части XIII (шаг 3, 05.12.2026); все объявления без допущений по Print Assumptions. По решению автора 47-а (05.12.2026) модуль сходимости и свойство Коши с выписанным номером перенесены в ZetaProcess.v, а доказательства zeta_process_cauchy (ZetaProcess.v) и harmonic_diverges (ComplexZeta.v) заменены на доказательства с выписанным номером стадии.

---

## #2170 - `src/zeta/EulerSumProduct.v` - score 1 (exposition)

**The Euler bridge, one direction: zeta_partial k N <= euler_partial k (S N) for k >= 1, proved by the sieve; no excluded middle, 0 axioms**

- **Topic.** weight k n := / nat_power n k; wsum over lists; sieve_step_ineq: wsum A * (1 - weight k p) <= wsum (strike p A) for a list closed under cofactors; sieve_leaves_one: after striking multiples of all primes up to B only 1 is left (uses smallest_factor_prime); sum_times_defect_le_1; defect_euler: defect * Euler product == 1; zeta_partial_le_euler_partial. The stage of the Euler process (euler_stage_error, euler_modulus, euler_process_cauchy_explicit) was written here and moved to EulerExtension.v on 2026-12-05 (author's decision 57-a); the summary theorem quotes it.
- **Role.** Audit of the tome «Математика», Part XIII, step 5 (2026-12-05). Page 13.3 calls the Euler product the bridge between the sum over all naturals and the product over primes; the formalization had no statement linking the two (zeta_partial did not occur in EulerProduct.v or EulerExtension.v). This file proves the bridge in one direction at every finite stage. The opposite inequality in the limit (where uniqueness of factorization works) and the equality of the limits stay beyond the file.
- **Counts.** Qed 34 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lqa Lia ZArith PeanoNat List; CauchyReal.v; SeriesConvergence.v; stdlib/Primes.v; numbertheory/PrimeCounting.v; numbertheory/PrimesAsAlgorithm.v; zeta/ZetaProcess.v; zeta/EulerProduct.v; zeta/EulerExtension.v
- **E/R/R.** _Elements:_ Rational numbers at a finite stage: the partial sum zeta_partial k N, the partial product euler_partial k B, the finite list seq 1 B and what the sieve leaves of it. _Roles:_ Sum — the additive reading of the zeta process; product — the multiplicative reading (one factor per atom); sieve — the bridge between them. The common limit of the two processes is a role-limit, not built. _Rules:_ One sieve step: S(A) * (1 - 1/p^k) <= S(A without multiples of p) for a list closed under cofactors; after all primes up to B only 1 is left; the product of the defects is the inverse of the Euler product. P4: the inequality sum <= product at a finite stage needs one fact about atoms — every n >= 2 has a prime divisor; uniqueness of factorization is what the opposite inequality in the limit would need. _P4:_ 
- **Classical counterpart.** Euler: the partial sum of the zeta series is bounded by the partial Euler product over the primes up to the same bound (proof by the sieve); convergence of the Euler product for k >= 2 with an explicit rate.
- **Tags.** zeta, euler-product, sieve, bridge, constructive, audit-part-13, 0-axioms
- **Notes.** Написано аудитором при вычитке Части XIII (шаг 5, 05.12.2026); все объявления без допущений по Print Assumptions.

**Lemmas (40):**

| name | kind | role |
|---|---|---|
| `weight` | Definition | вес числа n: 1/n^k |
| `weight_zeta_term` | Lemma | слагаемое дзета-процесса есть вес числа n + 1 |
| `weight_nonneg` | Lemma | вес неотрицателен |
| `weight_1` | Lemma | вес единицы равен 1 |
| `weight_mult` | Lemma | вес мультипликативен: вес произведения есть произведение весов |
| `defect_factor_pos` | Lemma | дефект 1 − 1/p^k положителен при p ≥ 2, k ≥ 1 |
| `euler_factor_defect` | Lemma | дефект обратен множителю Эйлера: (1 − 1/p^k) · p^k/(p^k − 1) = 1 |
| `wsum` | Fixpoint | сумма весов по списку чисел |
| `wsum_nonneg` | Lemma | сумма весов неотрицательна |
| `wsum_app` | Lemma | сумма по склейке списков |
| `wsum_filter_split` | Lemma | сумма расщепляется по булевой проверке |
| `wsum_incl_le` | Lemma | список без повторов внутри другого списка даёт меньшую сумму |
| `wsum_scale_div` | Lemma | сумма по кратным p: вес p выносится |
| `NoDup_map_div` | Lemma | деление на p инъективно на кратных p |
| `div_closed` | Definition | список замкнут относительно сомножителей: вместе с n = d · m содержит m |
| `strike` | Definition | вычеркнуть кратные p |
| `strike_In` | Lemma | состав списка после вычёркивания |
| `strike_NoDup` | Lemma | вычёркивание сохраняет отсутствие повторов |
| `strike_div_closed` | Lemma | вычёркивание сохраняет замкнутость относительно сомножителей |
| `sieve_step_ineq` | Theorem | ★ один шаг решета: сумма, умноженная на дефект p, не превосходит суммы по числам, не кратным p |
| `strike_all` | Fixpoint | вычеркнуть кратные всех членов списка |
| `defect` | Fixpoint | произведение дефектов по списку |
| `defect_nonneg` | Lemma | произведение дефектов неотрицательно |
| `strike_all_In` | Lemma | состав списка после всего решета |
| `strike_all_NoDup` | Lemma | решето сохраняет отсутствие повторов |
| `sieve_ineq` | Theorem | ★ неравенство решета: сумма, умноженная на произведение дефектов, не превосходит суммы по остатку решета |
| `seq_div_closed` | Lemma | числа 1..B замкнуты относительно сомножителей |
| `sieve_leaves_one` | Lemma | ★ после вычёркивания кратных всех простых до B остаётся только 1 (нужен простой делитель у всякого n ≥ 2) |
| `sum_times_defect_le_1` | Theorem | ★ сумма 1 + 1/2^k + … + 1/B^k, умноженная на дефекты простых до B, не больше 1 |
| `fold_left_Qmult_acc` | Lemma | служебная: вынос накопителя из свёртки произведения |
| `Qprod_cons` | Lemma | служебная: Qprod (x :: l) == x * Qprod l |
| `defect_euler` | Lemma | произведение дефектов, умноженное на произведение Эйлера, равно 1 |
| `wsum_le_euler_partial` | Theorem | сумма весов по 1..B не превосходит произведения Эйлера по простым до B |
| `zeta_partial_wsum` | Lemma | частичная сумма дзета-процесса есть сумма весов по 1..N+1 |
| `zeta_partial_le_euler_partial` | Theorem | ★ мост в одну сторону: zeta_partial k N <= euler_partial k (S N) при k ≥ 1 |
| `harmonic_le_euler_partial` | Corollary | мост при k = 1: гармоническая сумма не больше произведения Эйлера |
| `zeta_partial_lt_2_via_euler` | Corollary | при k ≥ 2 граница 2 сумм следует из границы произведения |
| `euler_bridge_instance` | Example | пример: 49/36 ≤ 3/2 (сумма до 1/9, произведение по простым 2 и 3) |
| `euler_modulus_example` | Example | пример модуля: точность 1/1000 достигается со стадии 2000 |
| `euler_bridge_summary` | Theorem | ★ сводная теорема: сумма ≤ произведение при k ≥ 1; при k ≥ 2 обе величины меньше 2 и произведение — процесс Коши с выписанной стадией (стадия — из EulerExtension.v) |

**Key lemmas (deep):**

- **`zeta_partial_le_euler_partial`** - При k ≥ 1 частичная сумма 1 + 1/2^k + … + 1/(N+1)^k не превосходит произведения Эйлера по простым до N + 1. Доказательство решетом: умножение суммы на дефект 1 − 1/p^k оставляет не больше суммы по числам, не кратным p (sieve_step_ineq); после всех простых до границы остаётся одно число 1 (sieve_leaves_one); произведение дефектов обратно произведению Эйлера (defect_euler). Единственность разложения не используется — нужен простой делитель у всякого n ≥ 2. _(euler-product, sieve, bridge)_
- **`sieve_step_ineq`** - Один шаг решета: для списка A без повторов, замкнутого относительно сомножителей, сумма весов по A, умноженная на дефект 1 − 1/p^k, не превосходит суммы весов по числам A, не кратным p. Кратные p в A суть p · m с m из A (замкнутость), их сумма весов есть вес p, умноженный на сумму по частным, а та не больше суммы по всему A. _(sieve, euler-product)_

**Uniqueness - score 1 (exposition).** Мост Эйлера в одну сторону на каждой конечной стадии: частичная сумма дзеты не превосходит частичного произведения по простым до той же границы; доказательство решетом, без закона исключённого третьего.
> _Caveat:_ Рассуждение классическое: неравенство «частичная сумма не превосходит частичного произведения» — Эйлер, доказательство решетом (умножение на 1 − p^(−k) вычёркивает кратные p) — стандартный учебный ход. Своё здесь — что в этой формализации сумма и произведение связаны утверждением (прежде имя zeta_partial не встречалось в файлах о произведении). Блок о выписанной стадии эйлерова процесса, написанный здесь же, 05.12.2026 перенесён в EulerExtension.v (решение автора 57-а). Написано аудитором при вычитке Части XIII (шаг 5, 05.12.2026); все объявления без допущений по Print Assumptions.

---

## #2173 - `src/zeta/LiSymmetricPair.v` - score 1 (exposition)

**The Li model criterion in both directions: for a symmetric list of rational points of the strip the model Li value at n >= 1 is non-negative exactly when all points are on the line; 0 axioms**

- **Topic.** li_modulus_sq_ratio: the modulus is ((1 - b)^2 + g^2) / (b^2 + g^2); li_modulus_sq_reflect: the reflection b |-> 1 - b inverts it; li_modulus_sq_eq_1_iff / _gt_1_iff / _lt_1_iff: the pointer of the side; pair_sum_identity: (1 - x) + (1 - y) = -(x - 1)^2 y for xy = 1; li_pair_contribution_nonpos, li_pair_contribution_zero_iff; li_pair_criterion, li_pair_off_line_negative; sym_pairs; li_sym_criterion; psd_diagonal_sym_iff.
- **Role.** Audit of the tome «Математика», Part XIII, step 7 (2026-12-05). Page 13.7 names a "conditional RH" via Li coefficients; RH_FinalAssessment.v had only the direction "all on the line -> li_process >= 0", where every summand is zero. This file proves the converse for symmetric lists, so the model statement becomes a criterion. It is a statement about the model: no zeros of zeta and no classical Li coefficients occur in it.
- **Counts.** Qed 42 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Lqa Lia List; SeriesConvergence.v; zeta/LiCoefficients.v; zeta/LiProcess.v; zeta/WeilPositivity.v
- **E/R/R.** _Elements:_ Pairs of rationals (beta, gamma) — model points of the strip 0 < beta < 1; finite lists of them; the rational value li_process n zeros. _Roles:_ li_modulus_sq — the pointer of the side (1 on the line, > 1 to the left, < 1 to the right); the reflection beta \|-> 1 - beta — inverts the modulus; the symmetric pair — the unit of the count. _Rules:_ The contribution of a symmetric pair is -(m^n - 1)^2 / m^n: non-positive, zero exactly at beta = 1/2 (n >= 1). Hence 0 <= li_process n (sym_pairs l) iff all points are on the line. P4: the sign is forced by x + 1/x >= 2 for x > 0, with equality only at x = 1. _P4:_ 
- **Classical counterpart.** Li's criterion: RH iff lambda_n >= 0 for all n >= 1, lambda_n = sum over zeros of 1 - (1 - 1/rho)^n; the functional equation pairs rho with 1 - rho. The inequality x + 1/x >= 2 for x > 0.
- **Tags.** zeta, li-criterion, model, symmetric-pair, reflection, audit-part-13, 0-axioms
- **Notes.** Написано аудитором при вычитке Части XIII (шаг 7, 05.12.2026); все объявления без допущений по Print Assumptions.

**Lemmas (47):**

| name | kind | role |
|---|---|---|
| `li_num` | Definition | числитель квадрата модуля: (1 − β)² + γ² |
| `li_den` | Definition | знаменатель квадрата модуля: β² + γ² |
| `li_den_pos` | Lemma | знаменатель положителен при β > 0 |
| `li_num_pos` | Lemma | числитель положителен при β < 1 |
| `li_num_reflect` | Lemma | отражение β ↦ 1 − β переводит числитель в знаменатель |
| `li_den_reflect` | Lemma | отражение переводит знаменатель в числитель |
| `li_modulus_sq_ratio` | Lemma | li_modulus_sq β γ есть отношение числителя к знаменателю |
| `li_modulus_sq_minus_1` | Lemma | li_modulus_sq β γ − 1 = (1 − 2β) / (β² + γ²) |
| `li_modulus_sq_pos` | Lemma | модуль положителен в полосе 0 < β < 1 |
| `li_modulus_sq_reflect` | Theorem | ★ отражение обращает модуль: m(1 − β) · m(β) = 1 |
| `div_pos_sign` | Lemma | знак частного при положительном знаменателе |
| `div_zero_iff` | Lemma | частное с положительным знаменателем равно нулю ровно при нулевом числителе |
| `li_modulus_sq_eq_1_iff` | Theorem | ★ модуль равен 1 в точности на прямой β = 1/2 |
| `li_modulus_sq_gt_1_iff` | Theorem | слева от прямой модуль больше 1 |
| `li_modulus_sq_lt_1_iff` | Theorem | справа от прямой модуль меньше 1 |
| `Qpow_pos_loc` | Lemma | степень положительного числа положительна |
| `Qpow_of_one` | Lemma | степень числа, равного 1, равна 1 |
| `Qpow_inverse_pair` | Lemma | степени взаимно обратных чисел взаимно обратны |
| `Qpow_lt_1` | Lemma | степень числа из (0, 1) с показателем ≥ 1 меньше 1 |
| `Qpow_gt_1` | Lemma | степень числа, большего 1, с показателем ≥ 1 больше 1 |
| `Qpow_eq_1_base` | Lemma | положительное основание, степень которого (показатель ≥ 1) равна 1, само равно 1 |
| `pair_sum_identity` | Lemma | (1 − x) + (1 − y) = −(x − 1)² · y при x · y = 1 |
| `pair_sum_nonpos` | Lemma | сумма по взаимно обратной паре неположительна |
| `pair_sum_zero_iff` | Lemma | она равна нулю в точности при x = 1 |
| `li_pair_powers` | Lemma | степени модулей точки и её отражения взаимно обратны |
| `li_pair_power_pos` | Lemma | степень модуля отражённой точки положительна |
| `li_pair_contribution_nonpos` | Theorem | ★ вклад симметричной пары неположителен |
| `li_pair_contribution_zero_iff` | Theorem | ★ вклад симметричной пары равен нулю в точности при β = 1/2 (показатель ≥ 1) |
| `li_process_pair` | Lemma | li_process на паре есть сумма двух вкладов |
| `li_pair_criterion` | Theorem | ★ критерий для пары: значение неотрицательно в точности при β = 1/2 |
| `li_pair_off_line_negative` | Corollary | ★ пара вне прямой даёт отрицательное значение при всяком n ≥ 1 |
| `li_pair_criterion_all` | Corollary | критерий для пары с квантором по всем n ≥ 1 |
| `sym_pairs` | Definition | симметричный список: каждая точка вместе с отражением |
| `in_strip_pt` | Definition | точка в полосе: 0 < β < 1 |
| `on_line_pt` | Definition | точка на прямой: β = 1/2 |
| `li_fold_shift` | Lemma | свёртка с начальным значением есть начальное значение плюс li_process |
| `li_process_cons` | Lemma | li_process на списке с головой: вклад головы плюс значение на хвосте |
| `li_process_sym_nil` | Lemma | значение на пустом симметричном списке равно 0 |
| `li_process_sym_cons` | Lemma | значение на симметричном списке: вклад пары плюс значение на остатке |
| `li_process_sym_nonpos` | Theorem | ★ значение на симметричном списке неположительно |
| `li_sym_criterion` | Theorem | ★ модельный критерий в обе стороны: значение при n ≥ 1 неотрицательно в точности тогда, когда все точки на прямой |
| `li_sym_off_line_negative` | Corollary | симметричный список с точкой вне прямой даёт отрицательное значение при всяком n ≥ 1 |
| `psd_diagonal_sym_iff` | Theorem | ★ psd_diagonal на симметричном списке выполнено в точности тогда, когда все точки на прямой |
| `li_modulus_quarter` | Example | пример: модуль в точке β = 1/4, γ = 1 равен 25/17 |
| `li_pair_quarter` | Example | пример: значение на паре (1/4, 1), (3/4, 1) при n = 1 равно −64/425 |
| `li_pair_half` | Example | пример: значение на паре на прямой равно 0 |
| `li_symmetric_summary` | Theorem | ★ сводная теорема: обращение модуля, указатель стороны, критерий для пары и для списка |

**Key lemmas (deep):**

- **`li_sym_criterion`** - Для списка точек полосы и n ≥ 1: значение li_process на симметричном списке неотрицательно в точности тогда, когда все точки лежат на прямой β = 1/2. Индукция по списку: значение есть сумма вкладов пар, каждый вклад неположителен (li_pair_contribution_nonpos), сумма неположительных чисел неотрицательна ровно тогда, когда все они нули, а вклад пары — нуль ровно при β = 1/2 (li_pair_contribution_zero_iff). _(li-criterion, model, both-directions)_
- **`li_pair_contribution_zero_iff`** - Пусть x = mⁿ, y = m′ⁿ — степени модулей точки и её отражения; x · y = 1 (li_modulus_sq_reflect, Qpow_inverse_pair). Тогда (1 − x) + (1 − y) = −(x − 1)² · y (pair_sum_identity): сумма равна нулю ровно при x = 1, то есть при m = 1 (Qpow_eq_1_base, показатель ≥ 1), то есть при β = 1/2 (li_modulus_sq_eq_1_iff). _(symmetric-pair, am-gm)_

**Uniqueness - score 1 (exposition).** Модельный критерий Ли в обе стороны для симметричных списков рациональных точек полосы; без аксиом.
> _Caveat:_ Классический фон: критерий Ли (гипотеза Римана равносильна неотрицательности коэффициентов λ_n) и неравенство x + 1/x ≥ 2. Здесь — утверждение о МОДЕЛИ: список есть произвольный конечный список рациональных пар, а не нули дзеты; модельный коэффициент есть 1 − |1 − 1/ρ|^(2n), а не вещественная часть 1 − (1 − 1/ρ)^n. В модели пара вне прямой обнаруживается при всяком n ≥ 1. Своё — что в этой формализации модельный критерий получил обратное направление (прежде было только «все на прямой → значение ≥ 0», где каждое слагаемое равно нулю). Написано аудитором при вычитке Части XIII (шаг 7, 05.12.2026); все объявления без допущений по Print Assumptions.

---

## #2188 - `src/zeta/EulerProductConvergence.v` - score 2 (methods)

**Two-Sided Euler Sum-Product Gap and Constructive Equality of Zeta and Euler Product Limits**

- **Topic.** Defines finite lists of ps-smooth numbers smooth_numbers ps D, proves NoDup via Euclid lemma, establishes exact expansion wsum_smooth_eq_prod_geom of finite geometric products, applies rational Bernoulli inequality to bound truncation defects, proves the explicit two-sided stage bound 0 <= euler_partial k (N+1) - zeta_partial k N < 2/(N+1) for all k >= 2, derives direct unshifted Cauchy convergence euler_unshifted_cauchy, and proves cauchy_equiv (zeta_real k Hk) (euler_real k Hk).
- **Role.** Closes the central formalization horizon of Chapter 13.3 for integer exponents k >= 2: joins EulerSumProduct.v (one-sided sieve inequality) with PrimeFactorization.v (uniqueness) to prove equality of the Cauchy-real limits of the zeta sum and the Euler product with 0 axioms.
- **Counts.** Qed 34 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, PeanoNat, Arith, List; ToS: CauchyReal; ToS: SeriesConvergence; ToS: stdlib.Primes; ToS: numbertheory.PrimeFactorization; ToS: numbertheory.PrimeCounting; ToS: numbertheory.PrimesAsAlgorithm; ToS: numbertheory.MangoldtIdentity; ToS: zeta.ZetaProcess; ToS: zeta.EulerProduct; ToS: zeta.EulerExtension; ToS: zeta.EulerSumProduct
- **E/R/R.** _Elements:_ Конечные списки гладких натуральных чисел smooth_numbers (sieve B) D, рациональные частичные суммы zeta_partial k N и частичные произведения euler_partial k (N+1). _Roles:_ zeta_real k как аддитивный роль-процесс суммирования по всем числам; euler_real k как мультипликативный роль-процесс произведения по простым атомам; 2/(N+1) как явная мера дефекта перекодировки на стадии N. _Rules:_ Однозначность разложения на простые исключает повторы в раскрытии произведения (smooth_numbers_NoDup); решето даёт нижнюю границу, гладкие числа и неравенство Бернулли — верхнюю; cauchy_equiv отождествляет оба процесса при k >= 2. _P4:_ Бесконечное тождество Эйлера при целых k >= 2 выражено строго в онтологии P4: не как равенство актуально завершённых бесконечных объектов, а как эквивалентность Коши двух вычислимых рациональных процессов с явной скоростью сближения 2/(N+1) (38/38 Closed).
- **Classical counterpart.** Euler product formula sum_{n>=1} n^(-k) = prod_p (1 - p^(-k))^(-1) for integer exponents k >= 2, proved via finite expansion over P-smooth numbers, uniqueness of prime factorization, and explicit tail bounds.
- **Tags.** euler-product, zeta-function, cauchy-equivalence, smooth-numbers, explicit-modulus, constructive
- **Notes.** Карточка Carbon (сдача «часть-13-второй-проход», 08.12.2026), принята при сверке 09.12.2026 (слово автора «Все А - делай»: 281-а): перечень объявлений и счёт Qed сверены с файлом, все объявления без допущений по Print Assumptions (сборка вне хранилища). Оценка при приёмке — 2 (сдана 4): по шкале базы новое здесь — способ записи известного; в слое оценки 0–3.

**Lemmas (38):**

| name | kind | role |
|---|---|---|
| `NoDup_app_disjoint` | Lemma | отсутствие повторов при конкатенации двух непересекающихся списков |
| `NoDup_flat_map_disjoint` | Lemma | отсутствие повторов в flat_map при попарно непересекающихся образах различных элементов |
| `NoDup_map_mul_pos` | Lemma | сохранение NoDup при умножении натурального списка на положительный множитель c >= 1 |
| `smooth_numbers` | Fixpoint | конечный список ps-гладких натуральных чисел с показателями простых <= D |
| `smooth_numbers_pos` | Lemma | положительность всех элементов списка smooth_numbers ps D при положительных образующих |
| `smooth_numbers_upper` | Lemma | верхняя оценка m <= (B^D)^(\|ps\|) для чисел из smooth_numbers ps D |
| `smooth_numbers_not_div` | Lemma | неделимость элементов smooth_numbers ps D на простое q, не входящее в список простых ps |
| `smooth_numbers_NoDup` | Theorem | ★ отсутствие повторов в smooth_numbers ps D как следствие однозначности разложения (леммы Евклида) |
| `geom_factor` | Definition | конечный геометрический множитель 1 + p^(-k) + ... + p^(-Dk) для простого p |
| `wsum_map_mul` | Lemma | вынесение мультипликативного веса weight k c при масштабировании списка на c |
| `wsum_flat_map_mul` | Lemma | мультипликативность взвешенной суммы wsum k на произведениях элементов двух списков |
| `flat_map_map` | Lemma | композиционное тождество для flat_map по образу map |
| `wsum_smooth_eq_prod_geom` | Theorem | ★ точное конечное тождество раскрытия произведения конечных геометрических рядов по гладким числам |
| `weight_pow` | Lemma | степенное тождество weight k (p^j) == (weight k p)^j |
| `geom_factor_closed` | Lemma | замкнутая формула конечной геометрической суммы geom_factor * (1 - p^(-k)) == 1 - p^(-(D+1)k) |
| `geom_factor_euler_identity` | Lemma | связь усечённого геометрического множителя с полным множителем Эйлера через дефект 1 - p^(-(D+1)k) |
| `weight_le_half` | Lemma | оценка p^(-k) <= 1/2 при p >= 2 и k >= 1 |
| `Qpow_monotone_nonneg` | Lemma | монотонность рациональной степени Qpow на неотрицательных основаниях |
| `Qpow_half_pos` | Lemma | строгая положительность степени (1/2)^m в Q |
| `Qpow_half_le_half` | Lemma | оценка (1/2)^(D+1) <= 1/2 для всех D |
| `geom_factor_lower` | Lemma | равномерная нижняя оценка geom_factor k p D >= euler_factor p k * (1 - 2^(-(D+1))) |
| `Qprod_map_mul_const` | Lemma | вынесение постоянного множителя c из произведения списка длины L в виде c^L |
| `Qprod_le_map_nonneg` | Lemma | монотонность конечного рационального произведения Qprod на неотрицательных сомножителях |
| `bernoulli_Q` | Lemma | неравенство Бернулли над Q: 1 - L*d <= (1 - d)^L при 0 <= d <= 1 |
| `sq_le_pow2_succ` | Lemma | экспоненциальная оценка B^2 <= 2^(B+1) при всех B >= 1 |
| `Qpow_half_inv_pow2` | Lemma | представление степени (1/2)^m как обратной величины 1 / 2^m |
| `defect_tail_le_inv_succ` | Lemma | оценка дефекта усечения 2*(N+1)*(1/2)^(N+3) <= 1/(N+1) |
| `wsum_smooth_lt_zeta_plus_tail` | Lemma | ★ верхняя оценка суммы по гладким числам через частичную сумму дзеты плюс телескопический хвост 1/(N+1) |
| `euler_zeta_gap_explicit` | Theorem | ★ явная двусторонняя оценка зазора 0 <= euler_partial k (N+1) - zeta_partial k N < 2/(N+1) при k >= 2 |
| `euler_unshifted_cauchy_explicit` | Theorem | свойство Коши для несдвинутого процесса euler_process k с выписанным модулем euler_modulus |
| `euler_unshifted_cauchy` | Theorem | ★ сходимость по Коши несдвинутого процесса частичных произведений Эйлера при всех целых k >= 2 |
| `euler_real` | Definition | вещественное число Коши, заданное несдвинутым эйлеровым процессом при k >= 2 |
| `euler_at_real` | Definition | вещественное число Коши, заданное сдвинутым процессом euler_process_at при k >= 2 |
| `two_inv_succ_lt_of_euler_modulus` | Lemma | оценка 2/(n+1) < eps при выходе стадии n за порог euler_modulus eps |
| `zeta_euler_stage_diff_lt` | Theorem | пошаговая близость \|zeta_partial k n - euler_partial k n\| < eps после порога euler_modulus (eps/2) |
| `zeta_euler_cauchy_equiv` | Theorem | ★ равенство в смысле cauchy_equiv вещественного процесса дзеты и произведения Эйлера при всех целых k >= 2 |
| `zeta_euler_at_cauchy_equiv` | Theorem | эквивалентность Коши процесса дзеты со сдвинутым процессом euler_at_real из EulerExtension |
| `euler_product_convergence_summary` | Theorem | сводная теорема модуля о биекции гладких чисел, зазоре 2/(N+1) и равенстве пределов дзеты и произведения Эйлера |

**Key lemmas (deep):**

- **`smooth_numbers_NoDup`** - Доказывает отсутствие повторов в списке всех ps-гладких чисел со степенями <= D для любого списка попарно различных простых ps, напрямую используя лемму Евклида из PrimeFactorization.v — то место, где в тождестве Эйлера работает единственность факторизации. _(smooth-numbers, unique-factorization, euclid-lemma)_
- **`wsum_smooth_eq_prod_geom`** - Точное конечное алгебраическое тождество над Q: взвешенная сумма n^(-k) по списку гладких чисел smooth_numbers ps D равна произведению конечных геометрических сумм geom_factor k p D по простым p in ps. _(euler-product, geometric-series, finite-identity)_
- **`euler_zeta_gap_explicit`** - Явная двусторонняя оценка на каждой конечной стадии N для любого целого k >= 2: 0 <= euler_partial k (N+1) - zeta_partial k N < 2 / (N+1), объединяющая оценку решета снизу и оценку Бернулли дефекта усечения геометрических рядов сверху. _(explicit-bound, convergence-rate, sum-product-gap)_
- **`euler_unshifted_cauchy`** - Прямая сходимость по Коши несдвинутого процесса euler_process k (без сдвига индекса bound + 2 из EulerExtension.euler_process_at) с тем же выписанным модулем euler_modulus при всех k >= 2. _(cauchy-process, explicit-modulus, euler-product)_
- **`zeta_euler_cauchy_equiv`** - Главное предельное тождество для целых k >= 2: вещественное число Коши zeta_real k Hk эквивалентно (cauchy_equiv) вещественному числу Коши euler_real k Hk (а также сдвинутому euler_at_real k Hk в zeta_euler_at_cauchy_equiv), 0 аксиом. _(euler-product-theorem, cauchy-equivalence, constructive-analysis)_

**Uniqueness - score 2 (methods).** Новое в корпусе: доказано полное предельное равенство Коши между процессом частичных сумм дзеты и процессом частичных произведений Эйлера при всех целых k >= 2 (0 аксиом), с равномерной по k явной оценкой зазора 0 <= E_{N+1}(k) - zeta_N(k) < 2/(N+1).
> _Caveat:_ Классическое тождество произведения Эйлера (1737) известно для всех комплексных s с Re s > 1 и формализовано над R/C в Isabelle/HOL, Coq (Coquelicot) и Lean/Mathlib; в настоящем модуле показатель k целый (k >= 2), а комплексное и нецелое тождество остаётся классическим горизонтом. Приёмка 09.12.2026: В лемме geom_factor_closed посылки 2 <= p и 1 <= k названы и не использованы.

---

## #2189 - `src/zeta/DirichletEtaCriticalStrip.v` - score 2 (methods)

**Dirichlet Eta Process in the Critical Strip, Negativity of Continued Real Zeta on (0,1) cap Q, and Evaluator Zero Predicate**

- **Topic.** Builds monotone dyadic rational q-th root brackets root_lo/root_hi via exact integer roots int_qroot, proves finite Leibniz alternating bounds, constructs the diagonal Dirichlet eta Cauchy process eta_real_process p q with explicit modulus eta_modulus for all rational p/q > 0, proves the exact bridge eta(k) == (1 - 2^(1-k)) zeta(k) for integers k >= 2, establishes strict positivity eta(p/q) > 0 and strict negativity of continued real zeta_strip_real on (0, 1) cap Q (no zero at a rational point), and defines StripEvaluator + is_zero_of_eval excluding all rational constants p/q in (0, 1) including quarter = 1/4.
- **Role.** Provides the first actual 0-axiom analytic continuation of zeta inside the critical strip (on the real rational axis (0,1) cap Q) in the repository, and supplies an honest non-degenerate zero predicate interface for Chapters 13.2, 13.5, and 13.7.
- **Counts.** Qed 62 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, PeanoNat, Arith, List, Morphisms; ToS: CauchyReal; ToS: SeriesConvergence; ToS: stdlib.TComplex; ToS: numbertheory.MangoldtIdentity; ToS: zeta.ZetaProcess; ToS: zeta.ZetaZeros; ToS: zeta.RH_Statement; ToS: zeta.RH_Forms
- **E/R/R.** _Elements:_ Целые корни int_qroot q M, двоично-рациональные вилки root_lo/root_hi ширины 2^(-m), конечные знакочередующиеся суммы eta_real_process p q N и постоянные комплексные процессы rat_strip_const p q. _Roles:_ eta_real p q как сходящийся знакочередующийся процесс при всех sigma = p/q > 0; zeta_strip_real p q как роль согласованного аналитического продолжения дзеты внутрь интервала (0, 1); StripEvaluator как интерфейс комплексного продолжения в полосе. _Rules:_ Признак Лейбница leibniz_alt_block_bounds с диагональным расписанием точности m(N) = 2N+4, тождество связи eta(k) = (1 - 2^(1-k)) zeta(k) при k >= 2, строгая отрицательность zeta_strip_real < 0 на (0, 1) cap Q и запрет вещественных рациональных нулей. _P4:_ Дробные степени n^(-p/q) не требуют готового континуума R: на стадии N вычисляются точные целочисленные корни q-й степени на сетке 2^(-(2N+4)), сохраняющие монотонность членов по n и дающие явный модуль Коши ((2*(den(eps)+1))^q) без аксиом (83/83 Closed).
- **Classical counterpart.** Dirichlet alternating eta series eta(s) = sum_{n>=1} (-1)^(n-1) n^(-s) converging for Re s > 0, analytic continuation formula eta(s) = (1 - 2^(1-s)) zeta(s), strict negativity zeta(sigma) < 0 on (0, 1), and absence of real zeros in (0, 1); formalized constructively over Q for all rational sigma = p/q > 0 with 0 axioms.
- **Tags.** dirichlet-eta, analytic-continuation, critical-strip, leibniz-series, qth-root, real-zeros
- **Notes.** Карточка Carbon (сдача «часть-13-второй-проход», 08.12.2026), принята при сверке 09.12.2026 (слово автора «Все А - делай»: 281-а): перечень объявлений и счёт Qed сверены с файлом, все объявления без допущений по Print Assumptions (сборка вне хранилища). Оценка при приёмке — 2 (сдана 4): по шкале базы новое здесь — способ записи известного; в слое оценки 0–3.

**Lemmas (83):**

| name | kind | role |
|---|---|---|
| `Qabs_Qeq_proper` | Instance | морфизм совместимости модуля Qabs с рациональным равенством Qeq |
| `bsearch_qroot` | Fixpoint | двоичный поиск целой части корня q-й степени на целочисленном отрезке [lo, hi) |
| `int_qroot` | Definition | точная целая часть корня q-й степени floor(M^(1/q)) для натурального M |
| `bsearch_qroot_spec` | Lemma | инвариант двоичного поиска корня q-й степени: r^q <= M < (r+1)^q |
| `nat_le_pow_pos` | Lemma | неравенство a <= a^q при показателе q >= 1 |
| `int_qroot_spec` | Theorem | ★ спецификация целого корня q-й степени: (int_qroot q M)^q <= M < (int_qroot q M + 1)^q |
| `nat_pow_strict_mono_l` | Lemma | строгая монотонность натуральной степени a^q по основанию при q >= 1 |
| `int_qroot_monotone` | Theorem | монотонность целого корня int_qroot q M по подкоренному числу M |
| `int_qroot_exact_pow` | Lemma | точное извлечение целого корня на полных степенях: int_qroot q (k^q) = k |
| `int_qroot_q1` | Lemma | тождество int_qroot 1 M = M при единичном показателе корня |
| `root_num` | Definition | числитель двоично-рационального приближения к n^(p/q) с шагом 2^(-m) |
| `dyadic_denom` | Definition | двоичный знаменатель 2^m в виде положительного рационального числа |
| `dyadic_denom_pos` | Lemma | строгая положительность двоичного знаменателя 2^m > 0 |
| `root_lo` | Definition | нижняя двоично-рациональная вилка для дробной степени n^(p/q) на сетке 2^(-m) |
| `root_hi` | Definition | верхняя двоично-рациональная вилка для дробной степени n^(p/q) на сетке 2^(-m) |
| `Qpow_inject_Z_nat` | Lemma | совместимость рациональной степени Qpow с вложением натуральной степени a^q |
| `Qpow_div_pos` | Lemma | мультипликативность степени Qpow относительно деления на положительный знаменатель |
| `root_bracket_spec` | Theorem | ★ спецификация рациональной вилки ширины 2^(-m): (root_lo)^q <= n^p < (root_hi)^q |
| `root_num_ge_2pow` | Lemma | нижняя граница root_num p q n m >= 2^m при n >= 1 |
| `root_lo_ge_1` | Lemma | нижняя оценка root_lo p q n m >= 1 для всех n >= 1 |
| `root_lo_at_1` | Lemma | точное значение нижней вилки в единице: root_lo p q 1 m == 1 |
| `root_lo_q1_exact` | Lemma | точное совпадение root_lo k 1 n m == n^k при целом показателе (q = 1) |
| `root_lo_monotone_n` | Lemma | ★ монотонность приближения root_lo p q n m по номеру слагаемого n при фиксированной точности m |
| `nat_mul_pow_distr` | Lemma | дистрибутивность натуральной степени относительно умножения: (a*b)^q = a^q * b^q |
| `root_lo_refine_bounds` | Lemma | согласованность уточнения сетки: при m1 <= m2 значение root_lo(m2) лежит в [root_lo(m1), root_hi(m1)] |
| `eta_weight` | Definition | монотонный рациональный вес слагаемого n^(-p/q) := 1 / root_lo p q n m для эта-ряда Дирихле |
| `eta_weight_at_1` | Lemma | нормировка первого слагаемого эта-ряда: eta_weight p q m 1 == 1 |
| `eta_weight_pos` | Lemma | строгая положительность рациональных весов eta_weight при n >= 1 |
| `eta_weight_antitone_n` | Lemma | невозрастание весов eta_weight p q m n по номеру члена n >= 1 |
| `eta_weight_precision_diff` | Lemma | оценка погрешности уточнения веса 0 <= eta_weight(m1) - eta_weight(m2) <= 2^(-m1) |
| `alt_sign` | Definition | знакочередующийся множитель (-1)^j над Q |
| `alt_sign_abs` | Lemma | единичный модуль знакочередующегося множителя \|(-1)^j\| == 1 |
| `alt_sign_succ` | Lemma | смена знака при переходе к следующему индексу: alt_sign (S j) == - alt_sign j |
| `alt_partial` | Fixpoint | конечная частичная сумма произвольного знакочередующегося ряда a(0) - a(1) + ... + (-1)^N a(N) |
| `alt_block` | Fixpoint | знакочередующийся хвостовой блок длины d+1 для признака Лейбница |
| `alt_block_shift` | Lemma | рекуррентное выделение первого члена знакочередующегося блока: b(0) - alt_block(S b) |
| `leibniz_alt_block_bounds` | Theorem | ★ двусторонняя оценка Лейбница: знакочередующийся блок невозрастающей последовательности лежит в [0, b(0)] |
| `alt_partial_tail_eq` | Lemma | выражение разности двух частичных сумм знакочередующегося ряда через хвостовой блок alt_block |
| `alt_partial_tail_bound` | Lemma | оценка остатка Лейбница \|S(N+d) - S(N)\| <= a(N+1) для конечных частичных сумм |
| `alt_partial_first_pair_lower` | Lemma | нижняя оценка Лейбница S(N) >= a(0) - a(1) при N >= 1 для невозрастающих неотрицательных членов |
| `alt_partial_pointwise_diff` | Lemma | оценка возмущения частичной суммы длины N+1 при поточечной погрешности членов <= err |
| `eta_stage_prec` | Definition | диагональный график двоичной точности корней m(N) = 2N + 4 на стадии суммирования N |
| `eta_approx` | Definition | частичная сумма эта-функции Дирихле до номера N при фиксированной точности корней m |
| `eta_real_process` | Definition | диагональный рациональный процесс эта-функции Дирихле при рациональном показателе sigma = p/q > 0 |
| `sq_le_2pow_2N4` | Lemma | оценка (N+1)^2 <= 2^(2N+4), гасящая накопление погрешности N+1 слагаемых до 1/(N+1) |
| `prec_jump_le_inv_succ` | Lemma | оценка сдвига частичной суммы при любом повышении точности корней выше 2N+4 величиной 1/(N+1) |
| `root_lo_ge_of_pow_bound` | Lemma | нижняя оценка root_lo p q n m >= K при K^q <= n и p >= 1 |
| `eta_modulus` | Definition | явный модуль сходимости Коши ((2 * (den(eps) + 1))^q) для диагонального эта-процесса |
| `eta_real_process_cauchy_explicit` | Theorem | ★ явная сходимость по Коши процесса эта-функции Дирихле с выписанным модулем при всех sigma = p/q > 0 |
| `eta_real_process_cauchy` | Theorem | свойство is_cauchy для эта-процесса Дирихле во всей правой полуплоскости sigma = p/q > 0 (включая полосу 0 < sigma < 1) |
| `eta_real` | Definition | вещественное число Коши eta(p/q) для произвольного положительного рационального аргумента p/q |
| `Qdiv_pos` | Lemma | положительность частного двух положительных рациональных чисел |
| `cauchy_scale_is_cauchy` | Lemma | сохранение свойства Коши при умножении последовательности на рациональную константу |
| `cauchy_scale` | Definition | масштабирование вещественного процесса Коши на рациональный множитель c |
| `alt_partial_ext` | Lemma | экстенсиональность знакочередующейся частичной суммы относительно поточечного Qeq |
| `eta_integer_stage_exact` | Lemma | точное совпадение диагонального эта-процесса при q = 1 со знакочередующейся суммой членов дзеты |
| `nat_power_even_succ` | Lemma | удвоенное чётное слагаемое 2 / (2(i+1))^k равно 2^(1-k) / (i+1)^k |
| `alt_zeta_odd_identity` | Lemma | тождество нечётной частичной суммы эта-ряда: eta_{2M+1}(k) == zeta_{2M+1}(k) - 2^(1-k)*zeta_M(k) |
| `eta_integer_eq_factor_zeta` | Theorem | ★ мост аналитического продолжения при целых k >= 2: eta(k) эквивалентна по Коши (1 - 2^(1-k)) * zeta(k) |
| `one_plus_x_pow_le` | Lemma | верхняя оценка (1 + x)^q <= 1 + (2^q - 1)*x для 0 <= x <= 1 |
| `root_lo_2_ge_one_plus_2pow` | Lemma | строгий отрыв второго знаменателя от единицы: root_lo p q 2 m >= 1 + 2^(-q) при m >= q |
| `eta_stage_lower_bound` | Theorem | равномерная положительная нижняя граница стадий эта-процесса: eta_real_process p q N >= 1 / (2^q + 1) при N >= q |
| `eta_strip_strictly_positive` | Theorem | ★ строгая положительность (cauchy_pos) эта-функции Дирихле при всех рациональных sigma = p/q > 0 |
| `eta_never_zero` | Corollary | отсутствие вещественных рациональных нулей у эта-функции Дирихле при p/q > 0 |
| `strip_inv_factor_seq` | Definition | рациональная последовательность приближений к отрицательному множителю 1 / (1 - 2^(1 - p/q)) при 0 < p/q < 1 |
| `Qpow_le_mono_pos` | Lemma | монотонность степени Qpow на неотрицательных рациональных аргументах |
| `strip_inv_factor_neg_bounds` | Lemma | равномерная локализация множителя продолжения в интервале [-2^q, -1/2] внутри полосы 0 < p/q < 1 |
| `strip_inv_factor_cauchy` | Lemma | сходимость по Коши последовательности множителя продолжения 1 / (1 - 2^(1 - p/q)) при 0 < p < q |
| `cauchy_mul_bounded_is_cauchy` | Lemma | сходимость по Коши поточечного произведения двух ограниченных последовательностей Коши |
| `eta_real_abs_le_1` | Lemma | равномерная ограниченность \|eta_real_process p q N\| <= 1 на всех стадиях N |
| `zeta_strip_real_cauchy` | Lemma | сходимость по Коши продолженного вещественного процесса дзеты внутри критической полосы 0 < p/q < 1 |
| `zeta_strip_real` | Definition | аналитически продолженное через эта-ряд вещественное значение zeta(p/q) как процесс Коши при 0 < p/q < 1 |
| `zeta_strip_strictly_negative` | Theorem | ★ строгая отрицательность продолженной дзеты zeta(p/q) < 0 во всех рациональных точках интервала (0, 1) |
| `zeta_strip_real_never_zero` | Theorem | ★ безаксиомное отсутствие вещественных рациональных («зигелевых») нулей дзеты на интервале (0, 1) cap Q |
| `rat_strip_const` | Definition | постоянный комплексный процесс Коши со значением p/q + 0*i на вещественной оси полосы |
| `rat_strip_const_in_strip` | Lemma | принадлежность всякой постоянной p/q при 0 < p < q формальному предикату полосы in_strip_cauchy |
| `StripEvaluator` | Record | запись экстенсионального вычислителя комплексной дзеты в полосе, согласованного с zeta_strip_real на (0, 1) cap Q |
| `is_zero_of_eval` | Definition | содержательный предикат нетривиального нуля дзеты относительно вычислителя StripEvaluator |
| `rh_forms_equiv_for_evaluator` | Theorem | эквивалентность трёх форм гипотезы Римана для предиката нуля is_zero_of_eval E |
| `rational_strip_constant_not_zero` | Theorem | ★ исключение всех вещественных рациональных констант p/q in (0, 1) из нулей любого согласованного вычислителя дзеты |
| `quarter_not_evaluator_zero` | Theorem | ★ исключение контрпримера quarter = 1/4 из нулей is_zero_of_eval E (снятие вырождения голого предиката полосы) |
| `half_const_not_evaluator_zero` | Corollary | отсутствие нуля у продолженной дзеты в вещественной центральной точке s = 1/2 (zeta(1/2) < 0) |
| `dirichlet_eta_critical_strip_summary` | Theorem | сводная теорема модуля об эта-процессе Дирихле, мосте к дзете, строгой отрицательности на (0,1) cap Q и исключении quarter |

**Key lemmas (deep):**

- **`eta_real_process_cauchy_explicit`** - Доказывает сходимость по Коши диагонального рационального процесса эта-функции Дирихле при всяком положительном рациональном показателе sigma = p/q > 0 (в том числе во всей критической полосе 0 < p/q < 1) с выписанным модулем eta_modulus q eps. _(dirichlet-eta, critical-strip, explicit-modulus)_
- **`eta_integer_eq_factor_zeta`** - Доказывает эквивалентность Коши eta_real k 1 и (1 - 2^(1-k)) * zeta_real k при всех целых k >= 2, удостоверяя, что построенный эта-процесс действительно продолжает процесс дзеты из области сходимости. _(analytic-continuation, eta-zeta-bridge, cauchy-equivalence)_
- **`zeta_strip_strictly_negative`** - Из строгой нижней оценки eta_stage_lower_bound (>= 1/(2^q + 1)) и отрицательности множителя 1/(1 - 2^(1 - p/q)) выводит cauchy_pos (cauchy_neg (zeta_strip_real p q Hp Hpq)) — строгую отрицательность продолженной дзеты во всех рациональных точках интервала (0, 1). _(critical-strip, negativity, real-axis)_
- **`zeta_strip_real_never_zero`** - Безаксиомно доказывает, что аналитически продолженная вещественная дзета zeta_strip_real не обращается в нуль (не эквивалентна cauchy_const 0) ни в одной рациональной точке p/q интервала (0, 1). _(zero-free, real-zeros)_
- **`quarter_not_evaluator_zero`** - Для всякого экстенсионального вычислителя полосы StripEvaluator, согласованного с zeta_strip_real на вещественных рациональных точках (0, 1) cap Q, константа quarter = 1/4 (и любая rat_strip_const p q, включая half_const = 1/2) не является нулём предиката is_zero_of_eval E. _(RH-predicate, evaluator, honest-boundary)_

**Uniqueness - score 2 (methods).** Новое в корпусе: построено полностью конструктивное (0 аксиом, над Q без библиотеки Reals) значение вещественной дзеты по формуле продолжения eta(s)/(1 - 2^(1-s)) в рациональных точках интервала (0, 1) через диагональный эта-процесс Дирихле на монотонной сетке целых корней q-й степени, доказана строгая отрицательность zeta(p/q) < 0 и оформлена запись вычислителя полосы StripEvaluator (посылка), при которой предикат нуля отсекает рациональные константы полосы.
> _Caveat:_ Классическая формула продолжения через ряд Дирихле eta(s) = (1 - 2^(1-s)) zeta(s) при Re s > 0 и отрицательность zeta(sigma) < 0 при 0 < sigma < 1 хорошо известны в аналитической теории чисел; здесь продолжение построено на вещественной рациональной оси sigma = p/q in (0, 1), тогда как продолжение при ненулевой мнимой части t != 0 внутри полосы остаётся горизонтом (выраженным типом записи StripEvaluator). Приёмка 09.12.2026: Построено значение по формуле продолжения eta(s)/(1 - 2^(1-s)) в рациональных точках интервала (0, 1) и доказано согласие с суммой при целых k >= 2 (eta_integer_eq_factor_zeta); понятия аналитичности в файле нет — то, что формула задаёт аналитическое продолжение, остаётся классическим чтением. StripEvaluator — посылка: экземпляр не построен. Теорема no_rational_siegel_zero_in_strip при приёмке переименована в zeta_strip_real_never_zero (282-а): «нуль Зигеля» к дзете в полосе не относится. В лемме alt_partial_pointwise_diff посылка 0 <= err не использована; rh_forms_equiv_for_evaluator — частный случай RH_forms_equivalent (RH_Forms.v).

---

## #2190 - `src/zeta/MertensDirichletSynthesis.v` - score 2 (methods)

**Cayley Unit-Phase Synthesis of Complex Log-Euler Series and Mertens 3-4-1 Zero-Repulsion Barrier**

- **Topic.** Parametrizes exact rational points on the unit circle in TComplex via Cayley transform cayley_unit, proves De Moivre double-angle identity Re(w^2) == 2(Re w)^2 - 1 and harmonic power identity Re((z^2)^m) == double_angle_form(Re(z^m)), defines truncated complex prime-harmonic series re_log_euler matching LogZeta.log_zeta_approx at t = 0, proves the exact Mertens 3-4-1 identity and nonnegativity for arbitrary unit phases (specialized to integer sigma = k and rational sigma = p_s/q_s), and derives the quantitative deep-dip repulsion barrier mertens_repels_deep_dip.
- **Role.** Connects the previously disconnected building blocks of Chapter 13.5 and 13.6 (TrigInequality.v, LogZeta.v, ZeroFreeRegion.v, and DirichletEtaCriticalStrip.v) into one 0-axiom complex-phase Dirichlet-Euler assembly over TComplex.
- **Counts.** Qed 41 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, PeanoNat, List; ToS: SeriesConvergence; ToS: stdlib.Primes; ToS: stdlib.TComplex; ToS: zeta.ZetaProcess; ToS: zeta.EulerProduct; ToS: zeta.TrigInequality; ToS: zeta.LogZeta; ToS: zeta.DirichletEtaCriticalStrip; ToS: zeta.ZeroFreeRegion
- **E/R/R.** _Elements:_ Точки единичной окружности Кэли cayley_unit tau в TComplex, степени комплексных фаз tc_pow (u p) j и усечённые двойные суммы re_log_euler w u M B по простым p <= B и гармоникам j <= M+1. _Roles:_ cayley_phase tau как точный рациональный носитель осциллирующей фазы p^(-it) без трансцендентных sin/cos; trivial_phase как вещественная ось (полюсный член); double_phase u как гармоника удвоенной мнимой частоты 2t. _Rules:_ Формула удвоенного угла на единичной окружности unit_circle_double_angle, почленное и суммарное тождество Мертенса 3–4–1 mertens_dirichlet_log_identity и правило барьера отталкивания mertens_repels_deep_dip. _P4:_ Комплексная фаза на единичной окружности задана точными рациональными дробями Кэли над Q, поэтому неравенство 3*L(sigma) + 4*L(sigma, u) + L(sigma, u^2) >= 0 выполняется точно на каждой конечной ступени усечения (M, B) без предельного перехода и без аксиом (53/53 Closed).
- **Classical counterpart.** Mertens (1898) and de la Vallée-Poussin (1899) complex Euler-logarithm inequality 3 log\|zeta(sigma)\| + 4 log\|zeta(sigma+it)\| + log\|zeta(sigma+2it)\| >= 0 and quantitative zero-repulsion bound from the pole at s = 1; formalized algebraically over TComplex via rational Cayley unit phases with 0 axioms.
- **Tags.** mertens-3-4-1, cayley-unit-circle, log-zeta, zero-free-region, TComplex, constructive
- **Notes.** Карточка Carbon (сдача «часть-13-второй-проход», 08.12.2026), принята при сверке 09.12.2026 (слово автора «Все А - делай»: 281-а): перечень объявлений и счёт Qed сверены с файлом, все объявления без допущений по Print Assumptions (сборка вне хранилища). Оценка при приёмке — 2 (сдана 4): по шкале базы новое здесь — способ записи известного; в слое оценки 0–3.

**Lemmas (53):**

| name | kind | role |
|---|---|---|
| `cayley_denom_pos` | Lemma | строгая положительность знаменателя Кэли 1 + tau^2 > 0 для любого рационального tau |
| `cayley_unit` | Definition | рациональная параметризация Кэли единичной окружности ((1 - tau^2)/(1 + tau^2), 2*tau/(1 + tau^2)) в TComplex |
| `cayley_unit_norm_sq` | Theorem | ★ точное равенство единице квадрата модуля точки Кэли \|cayley_unit tau\|^2 == 1 над Q |
| `cayley_unit_at_0` | Lemma | значение параметризации Кэли при tau = 0 равно комплексной единице 1 + 0*i |
| `cayley_unit_at_1` | Lemma | значение параметризации Кэли при tau = 1 равно мнимой единице i |
| `tc_scale` | Definition | умножение рационального комплексного числа TComplex на вещественный рациональный скаляр |
| `tc_pow` | Fixpoint | натуральная степень комплексного числа z^m в TComplex |
| `tc_eq_trans` | Lemma | транзитивность покоординатного равенства tc_eq на TComplex |
| `tc_mul_compat` | Lemma | совместимость комплексного умножения tc_mul с отношением tc_eq |
| `tc_mul_assoc_eq` | Lemma | ассоциативность комплексного умножения в TComplex относительно tc_eq |
| `tc_mul_comm_eq` | Lemma | коммутативность комплексного умножения в TComplex относительно tc_eq |
| `tc_norm_sq_mul` | Lemma | мультипликативность квадрата нормы Брахмагупты–Фибоначчи \|z1 * z2\|^2 == \|z1\|^2 * \|z2\|^2 |
| `tc_pow_norm_sq` | Lemma | квадрат нормы степени комплексного числа: \|z^m\|^2 == (\|z\|^2)^m |
| `tc_pow_unit_norm` | Lemma | сохранение единичной нормы \|z^m\|^2 == 1 при возведении точки единичной окружности в любую степень m |
| `tc_pow_one` | Lemma | единичность всех степеней комплексной единицы: 1^m == 1 |
| `unit_circle_in_cos_range` | Lemma | принадлежность вещественной части точки с \|z\|^2 == 1 косинусному отрезку [-1, 1] |
| `unit_circle_double_angle` | Theorem | ★ формула удвоенного угла де Муавра на единичной окружности: Re(w^2) == 2*(Re w)^2 - 1 |
| `tc_pow_mul_comm` | Lemma | распределение степени (a*b)^m == a^m * b^m для коммутирующих комплексных чисел |
| `tc_pow_square_double_angle` | Theorem | гармоническое тождество удвоенной фазы Re((z^2)^m) == double_angle_form(Re(z^m)) при \|z\|^2 == 1 |
| `trivial_phase` | Definition | нулевая мнимая частота (t = 0), сопоставляющая каждому простому p фазу 1 + 0*i |
| `cayley_phase` | Definition | система рациональных фаз Кэли u(p) = cayley_unit(tau(p)) на простых числах |
| `double_phase` | Definition | удвоение мнимой частоты s = sigma + 2it как покомпонентное возведение фазы в квадрат u(p)^2 |
| `is_unit_phase_on` | Definition | предикат принадлежности фазовых множителей u(p) единичной окружности на всех простых решета sieve B |
| `trivial_phase_is_unit` | Lemma | единичность нормы тривиальной фазы trivial_phase на любом решете |
| `cayley_phase_is_unit` | Lemma | автоматическая единичность нормы любой рациональной фазы Кэли cayley_phase tau на любом решете |
| `double_phase_is_unit` | Lemma | сохранение свойства единичной фазы при переходе к удвоенной частоте double_phase u |
| `complex_log_prime` | Fixpoint | конечный комплексный логарифмический ряд Эйлера sum_{j=1}^{M+1} (r^j / j) * z^j для одного простого |
| `re_log_prime` | Definition | вещественная часть комплексного логарифмического вклада отдельного простого числа |
| `re_log_prime_partial_sum` | Lemma | представление re_log_prime в виде частичной суммы членов (r^j / j) * Re(z^j) |
| `partial_sum_Qeq_ext` | Lemma | экстенсиональность конечной суммы partial_sum относительно поточечного Qeq |
| `partial_sum_linear_comb` | Lemma | линейность partial_sum для трёхчленной линейной комбинации с коэффициентами c1, c2, c3 |
| `partial_sum_nonneg_in` | Lemma | неотрицательность partial_sum при неотрицательности слагаемых на отрезке индексов 0..M |
| `partial_sum_le_in` | Lemma | монотонность partial_sum при поточечном неравенстве на отрезке индексов 0..M |
| `re_log_prime_at_one` | Lemma | совпадение re_log_prime при тривиальной фазе z = 1 с вещественным рядом log_series_partial из LogZeta |
| `fold_left_Qplus_init` | Lemma | выделение начального аккумулятора из левой рациональной суммы fold_left |
| `sum_over_primes_ext_in` | Lemma | экстенсиональность суммы по простым sum_over_primes на элементах решета sieve B |
| `sum_over_primes_linear_comb` | Lemma | линейность суммы по простым sum_over_primes для трёхчленной линейной комбинации (3, 4, 1) |
| `sum_over_primes_nonneg_in` | Lemma | неотрицательность суммы по простым при неотрицательности вкладов на sieve B |
| `sum_over_primes_le_in` | Lemma | монотонность суммы по простым при поточечном неравенстве на sieve B |
| `re_log_euler` | Definition | усечённая вещественная часть логарифмического ряда Дирихле–Эйлера Re log zeta_{M,B}(sigma + it) |
| `int_prime_weight` | Definition | точный рациональный вес простого числа p^(-k) при целом вещественном показателе sigma = k |
| `rat_prime_weight` | Definition | рациональный вес простого числа eta_weight(p_s, q_s, prec, p) при дробном показателе sigma = p_s / q_s |
| `re_log_euler_at_zero_eq_log_zeta` | Theorem | ★ точное совпадение re_log_euler на вещественной оси (t = 0) с LogZeta.log_zeta_approx k M B |
| `mertens_single_prime_identity` | Lemma | почленное тождество Мертенса 3–4–1 для вклада одного простого через сумму неотрицательных mertens_f |
| `mertens_dirichlet_log_identity` | Theorem | ★ точное структурное тождество Мертенса 3*L(0) + 4*L(u) + L(u^2) == sum_p sum_j (w(p)^j / j) * 2*(1 + Re(u(p)^j))^2 |
| `mertens_dirichlet_log_nonneg` | Theorem | ★ неотрицательность комбинации Мертенса 3–4–1 для усечённого комплексного ряда Re log zeta при любых единичных фазах |
| `mertens_cayley_integer_nonneg` | Corollary | неотрицательность комбинации Мертенса 3–4–1 для всех рациональных фаз Кэли при целом показателе sigma = k |
| `mertens_cayley_rational_sigma_nonneg` | Corollary | неотрицательность комбинации Мертенса 3–4–1 при произвольном рациональном показателе sigma = p_s / q_s > 0 |
| `re_log_euler_negative_yet_mertens_nonneg` | Example | явный пример отрицательного провала Re log zeta_{0,2}(1 + it) < 0, компенсируемого комбинацией Мертенса >= 0 |
| `re_log_euler_le_real_axis` | Theorem | доминирование вещественной оси: Re log zeta_{M,B}(sigma + it) <= log_zeta_{M,B}(sigma) при единичных фазах |
| `mertens_repels_deep_dip` | Theorem | ★ количественный барьер отталкивания де ла Валле-Пуссена: ограничение полюса и удвоенной фазы запрещает глубокий провал Re log zeta < -L |
| `re_log_euler_lower_by_real_axis` | Corollary | безусловная нижняя граница Re log zeta_{M,B}(sigma + it) >= - Re log zeta_{M,B}(sigma) из неравенства Мертенса |
| `mertens_dirichlet_synthesis_summary` | Theorem | сводная теорема синтеза TrigInequality, LogZeta, DirichletEtaCriticalStrip и механизма отталкивания нулей Мертенса |

**Key lemmas (deep):**

- **`cayley_unit_norm_sq`** - Для любого рационального параметра tau точка cayley_unit tau = ((1 - tau^2)/(1 + tau^2), 2*tau/(1 + tau^2)) точно лежит на единичной окружности в TComplex (tc_norm_sq == 1), доставляя бесконечное плотное семейство точных нетривиальных комплексных фаз над Q. _(cayley-transform, unit-circle, TComplex)_
- **`tc_pow_square_double_angle`** - Доказывает, что для всякого z in TComplex с \|z\|^2 == 1 и любой гармоники m выполняется Re((z^2)^m) == double_angle_form (Re(z^m)) = 2*(Re(z^m))^2 - 1, связывая комплексное умножение фаз с алгебраическим ядром TrigInequality.v. _(de-moivre, double-angle, unit-phase)_
- **`re_log_euler_at_zero_eq_log_zeta`** - Точный мост при нулевой частоте (trivial_phase): комплексная сумма re_log_euler с весами p^(-k) побайтно по Qeq совпадает с вещественной логарифмической аппроксимацией дзеты LogZeta.log_zeta_approx k M B. _(log-zeta, real-axis-bridge, euler-product)_
- **`mertens_dirichlet_log_identity`** - Главное структурное тождество Мертенса 3–4–1 для усечённого комплексного ряда Дирихле–Эйлера: комбинация ZeroFreeRegion.mertens_combination (3, 4, 1) на фазах (1, u, u^2) равна двойной сумме неотрицательных слагаемых (w(p)^j / j) * 2*(1 + Re(u(p)^j))^2, откуда следует mertens_dirichlet_log_nonneg. _(mertens-inequality, 3-4-1, dirichlet-series)_
- **`mertens_repels_deep_dip`** - Количественный конечный барьер де ла Валле-Пуссена: если вклад вещественной оси ограничен и вклад удвоенной частоты <= C с 3*L(0) + C < 4*L, то средний член L(u) не может опуститься до -L (строго -L < re_log_euler w u M B), даже когда он сам отрицателен (пример re_log_euler_negative_yet_mertens_nonneg). _(zero-repulsion, de-la-vallee-poussin, barrier)_

**Uniqueness - score 2 (methods).** Новое в корпусе: разрозненные рациональные модули TrigInequality.v, LogZeta.v, ZeroFreeRegion.v и веса дробных степеней из DirichletEtaCriticalStrip.v соединены через рациональную параметризацию Кэли единичной окружности в TComplex в единое 0-аксиомное доказательство комплексного логарифмического неравенства Мертенса 3–4–1 и конечного барьера отталкивания провалов Re log zeta.
> _Caveat:_ Метод Мертенса (1898) и де ла Валле-Пуссена (1899) классичен (формализован для комплексной аналитической дзеты в Isabelle/HOL и проектах PrimeNumberTheoremAnd в Lean); в настоящем модуле фазы u(p) задаются рациональной параметризацией Кэли на конечных усечениях (M, B), тогда как точная трансцендентная связь фаз u(p) = p^(-it) = exp(-it ln p) для всех простых одновременно и вывод границы 1 - c / log|t| остаются классическим горизонтом. Приёмка 09.12.2026: Утверждения верны для любых единичных фаз и неотрицательных весов на конечных усечениях; связь фазы с простым числом не формализована. Параметризация Кэли в корпусе уже есть над парами рациональных (cayley_unit в process/ProcessEulerCayleyUnification.v), здесь она повторена над TComplex. В лемме tc_pow_mul_comm посылка перестановочности не использована.

---

## #2191 - `src/zeta/ZeroStructureParametric.v` - score 1 (exposition)

**Parametric Zero Collections, Refutation of ZC_Empty_prop, and 0-Axiom Constructive Enumerability of Box-Isolated Zeros**

- **Topic.** Refutes ZeroStructure.ZC_Empty_prop (~ ZC_Empty_prop), parametrizes zero_collection_of over any zero predicate is_zero (recovering ZeroStructure.zero_collection at in_strip_cauchy), proves symmetry closures under conjugation, central reflection, and line reflection, isolates local PCH as an explicit premise without global axioms, builds exact Cantor pairing nat_pair/nat_unpair, and proves 0-axiom constructive enumerability box_certified_zeros_enumerable (genuinely using encode_compat) together with equivalence of stage-by-stage box verification with all four forms of RH.
- **Role.** Resolves the structural audit findings on ZeroStructure.v for Chapters 13.1, 13.4, 13.6, and 13.7 without touching existing files: eliminates global classic + L4_witness for isolated/box-certified zeros while preserving compatibility with ZeroStructure.v.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith, PeanoNat, Bool, List; ToS: CauchyReal; ToS: ProcessTypes; ToS: stdlib.TComplex; ToS: zeta.ZetaZeros; ToS: zeta.FunctionalEquation; ToS: zeta.RH_Statement; ToS: zeta.RH_Forms; ToS: zeta.LineReflection; ToS: zeta.DirichletEtaCriticalStrip; ToS: zeta.ZeroStructure
- **E/R/R.** _Elements:_ Двоичные коды процессов BinProcess, пары натуральных индексов (высота коробки T, номер нуля idx), кодируемые функцией Кантора nat_pair, и конечные коробочные списки zeros_in_box T. _Roles:_ zero_collection_of is_zero encode как параметрическое собрание кодов нулей для произвольного предиката нуля; box_enumerator как явный диагональный перечислитель кодов по растущим коробкам критической полосы. _Rules:_ Совместимость кодировки encode_compat с эквивалентностью Коши cc_equiv, биекция распаривания nat_unpair_pair, конструктивная перечислимость box_certified_zeros_enumerable и эквивалентность коробочной проверки на прямой всем четырём формам RH (box_on_line_iff_RH_four_forms). _P4:_ Вместо применения неконструктивной континуум-гипотезы (classic + L4_witness) ко всем процессам полосы разом, аналитическая изолированность нулей выражена конечным коробочным исчерпанием по стадиям высоты T, что даёт перечислимость кодов нулей за 0 аксиом (36/36 Closed).
- **Classical counterpart.** Countability/enumerability of isolated zeros of an analytic function via exhaustion by compact boxes in the critical strip, and parametric descriptive classification of zero sets.
- **Tags.** zero-structure, enumerability, cantor-pairing, parametric-RH, zero-axioms, audit
- **Notes.** Карточка Carbon (сдача «часть-13-второй-проход», 08.12.2026), принята при сверке 09.12.2026 (слово автора «Все А - делай»: 281-а): перечень объявлений и счёт Qed сверены с файлом, все объявления без допущений по Print Assumptions (сборка вне хранилища). Оценка при приёмке — 1 (сдана 3): по шкале базы новое здесь — способ записи известного; в слое оценки 0–3.

**Lemmas (36):**

| name | kind | role |
|---|---|---|
| `ZC_Empty_prop_false` | Theorem | ★ опровержение ветви пустоты ZeroStructure.ZC_Empty_prop (полоса обитаема точкой 1/4 без аксиом) |
| `strip_inhabited_constructively` | Theorem | конструктивная обитаемость критической полосы процессом half_const, лежащим сразу на критической прямой |
| `zero_collection_of` | Definition | параметризованное по произвольному предикату нуля is_zero собрание двоичных кодов нулей |
| `zero_collection_is_strip_instance` | Lemma | представление прежнего ZeroStructure.zero_collection как частного случая zero_collection_of in_strip_cauchy |
| `bp_eq_refl_local` | Lemma | рефлексивность поточечного равенства двоичных процессов bp_eq |
| `bp_eq_sym_local` | Lemma | симметричность поточечного равенства двоичных процессов bp_eq |
| `bp_eq_trans_local` | Lemma | транзитивность поточечного равенства двоичных процессов bp_eq |
| `zero_collection_of_encode` | Lemma | включение кода всякого процесса с предикатом is_zero в собрание zero_collection_of |
| `zero_collection_of_bp_closed` | Lemma | замкнутость собрания кодов zero_collection_of относительно эквивалентности bp_eq |
| `zero_collection_of_monotone` | Lemma | монотонность собрания кодов zero_collection_of по ослаблению предиката нуля P -> Q |
| `zero_collection_of_ext` | Lemma | экстенсиональность собрания кодов zero_collection_of при эквивалентных предикатах нуля P <-> Q |
| `zero_collection_of_conj` | Lemma | замкнутость собрания кодов относительно комплексного сопряжения при сопряжённо-инвариантном предикате нуля |
| `reflect_cc` | Definition | поточечное центральное отражение комплексного процесса Коши rho \|-> 1 - rho |
| `mirror_cc` | Definition | поточечное зеркальное отражение комплексного процесса Коши относительно критической прямой rho \|-> 1 - conj(rho) |
| `zero_collection_of_reflect` | Lemma | замкнутость собрания кодов относительно симметрии функционального уравнения rho \|-> 1 - rho |
| `zero_collection_of_mirror` | Lemma | замкнутость собрания кодов относительно зеркального отражения rho \|-> 1 - conj(rho) |
| `empty_predicate_zeros_enumerable` | Lemma | перечислимость без аксиом собрания кодов для пустого предиката нуля |
| `singleton_predicate_zeros_enumerable` | Lemma | перечислимость без аксиом собрания кодов для одноточечного (с точностью до cc_equiv) предиката нуля с использованием encode_compat |
| `local_pch_for` | Definition | локальная посылка процессной континуум-гипотезы для конкретного собрания двоичных процессов C |
| `zero_dichotomy_of_local_pch` | Theorem | параметрическая дихотомия (перечислимо или содержит совершенное подмножество) без глобальных аксиом при локальной посылке local_pch_for |
| `tri_num` | Fixpoint | треугольное число T(s) = s*(s+1)/2 для биекции спаривания Кантора |
| `nat_pair` | Definition | вычислимая функция спаривания Кантора nat * nat -> nat |
| `unpair_step` | Definition | один диагональный шаг обратного распаривания Кантора |
| `nat_unpair` | Fixpoint | вычислимая функция распаривания Кантора nat -> nat * nat |
| `nat_unpair_tri_offset` | Lemma | формула распаривания на диагонали со смещением b <= s от треугольного числа tri_num s |
| `nat_unpair_pair` | Theorem | ★ точное обращение спаривания Кантора: nat_unpair (nat_pair a b) = (a, b) для всех натуральных a, b |
| `box_exhausts_zeros` | Definition | предикат исчерпания всех нулей с точностью до cc_equiv конечными списками zeros_in_box T по растущим высотам T |
| `box_sound_for_zeros` | Definition | предикат корректности коробочных списков: каждый элемент zeros_in_box T удовлетворяет is_zero |
| `box_enumerator` | Definition | явный диагональный перечислитель двоичных кодов нулей по коробкам высоты T через nat_unpair |
| `In_nth_error_local` | Lemma | существование индекса idx с nth_error l idx = Some x для всякого элемента списка x in l |
| `box_certified_zeros_enumerable` | Theorem | ★ конструктивная перечислимость (0 аксиом) собрания кодов нулей при конечном коробочном исчерпании и совместимости кодировки encode_compat |
| `on_critical_line_compat` | Lemma | инвариантность предиката принадлежности критической прямой on_critical_line относительно эквивалентности Коши cc_equiv |
| `box_on_line_iff_RH_zeros_of` | Theorem | равносильность формы нулей RH_zeros_of пошаговому условию «на каждой высоте T все точки списка zeros_in_box T лежат на прямой» |
| `box_on_line_iff_RH_four_forms` | Theorem | ★ эквивалентность пошаговой коробочной проверки на прямой всем четырём формам гипотезы Римана (zeros, process, fixed, mirror_fixed) |
| `sound_box_excludes_rational_real_axis` | Theorem | исключение всех вещественных рациональных точек p/q in (0, 1) из любого корректного коробочного списка нулей вычислителя StripEvaluator |
| `zero_structure_parametric_summary` | Theorem | сводная теорема модуля об опровержении ZC_Empty_prop, параметризации собрания нулей и 0-аксиомной коробочной перечислимости |

**Key lemmas (deep):**

- **`ZC_Empty_prop_false`** - Безаксиомно опровергает первую ветвь классификации ZeroStructure.ZC_Empty_prop (forall rho, ~ in_strip_cauchy rho), предъявляя процесс quarter = 1/4 (а в strip_inhabited_constructively — процесс half_const = 1/2 прямо на критической прямой). _(audit-refutation, zero-structure, constructive)_
- **`zero_collection_is_strip_instance`** - Показывает, что прежнее собрание ZeroStructure.zero_collection encode есть частный случай параметрического собрания zero_collection_of is_zero encode при подстановке формального предиката полосы in_strip_cauchy (по образцу перехода от RH_Statement.v к RH_Forms.v). _(parametric-specification, zero-collection, RH-forms)_
- **`box_certified_zeros_enumerable`** - Главный конструктивный результат модуля (0 аксиом): если нули предиката is_zero исчерпываются с точностью до cc_equiv конечными списками zeros_in_box T по высотам T и кодировка совместима с cc_equiv (encode_compat — посылка, не использовавшаяся в ZeroStructure.zero_structure), то собрание кодов zero_collection_of is_zero encode перечислимо явным диагональным перечислителем box_enumerator через спаривание Кантора. _(enumerability, cantor-pairing, zero-axioms, encode-compat)_
- **`box_on_line_iff_RH_four_forms`** - При корректности и полноте коробочных списков нулей утверждение «на каждой конечной высоте T все процессы из списка zeros_in_box T лежат на критической прямой» машинно эквивалентно всем четырём формам гипотезы Римана (RH_zeros_of, RH_process_of, RH_fixed_of, RH_mirror_fixed_of). _(riemann-hypothesis, four-forms, stage-verification)_
- **`sound_box_excludes_rational_real_axis`** - Соединяет коробочную модель с DirichletEtaCriticalStrip.StripEvaluator: ни один корректный коробочный список нулей вычислителя дзеты не может содержать вещественную рациональную константу rat_strip_const p q при 0 < p < q. _(strip-evaluator, real-axis-exclusion, synthesis)_

**Uniqueness - score 1 (exposition).** Новое в корпусе: собрание кодов нулей отделено от голого предиката полосы in_strip_cauchy (с опровержением мёртвой ветви ZC_Empty_prop), а перечислимость изолированных нулей и эквивалентность пошаговой коробочной проверки четырём формам RH выведены чисто конструктивно (0 аксиом, без classic и L4_witness) через биекцию Кантора и содержательное использование посылки encode_compat.
> _Caveat:_ Счётность множества изолированных нулей голоморфной ненулевой функции (через компактное исчерпание прямоугольниками полосы |Im s| <= T) — стандартный факт комплексного анализа; в настоящем модуле само коробочное исчерпание box_exhausts_zeros выступает явной посылкой, поскольку полная аналитическая дзета при комплексном аргументе внутри полосы остаётся горизонтом корпуса. Приёмка 09.12.2026: box_certified_zeros_enumerable — перечисление счётного объединения конечных списков при посылке исчерпания box_exhausts_zeros; в лемме singleton_predicate_zeros_enumerable посылка is_zero rho0 не использована.

