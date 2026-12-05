# Database - cluster `zeta`

_Generated from `zeta.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**36 files / 874 Qed.** Score distribution: s5=0 / s4=0 / s3=3 / s2=16 / s1=16 / s0=1

---

## #1800 - `src/zeta/ApproximateZeros.v` - score 3 (new-framing)

**Approximate zeros over Q: three equivalent forms of a statement about strip processes**

- **Topic.** is_approx_zero of partial zeta, an approx-zero tree (decidable, monotone, thin), margins decreasing, and strip_three_forms_equiv (zeros <-> process <-> fixed-point).
- **Role.** Zeta/RH (epsilon framing). Self-contained. Book Part XIII.
- **Counts.** Qed 34 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ частичные суммы дзеты; приближённые нули. _Roles:_ Три эквивалентные формы утверждения о процессах полосы (нули/процесс/неподвижная точка). _Rules:_ approx_zero_tree decidable/monotone; strip_three_forms_equiv. _P4:_ Разрешимое дерево приближённых нулей частичных сумм + три эквивалентные формы утверждения о процессах полосы; margins убывают как процесс.
- **Classical counterpart.** Approximate zeros of partial zeta sums and an epsilon-RH are an analytic-number-theory device; NEW is only the P4 framing: a decidable tree of approximate zeros and three equivalent forms (zeros / process / fixed-point) of a statement about strip processes, strip_three_forms_equiv, axiom-free.
- **Tags.** zeta, RH, three-equivalence, fixed-point, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `is_approx_zero approx_zero_tree_decidable approx_zeros_enumerable strip_three_forms_equiv margin_decreasing/vanishes zeta_partial_positive integer_zeta_not_zero` | Definition/Lemma | приближённые нули, дерево, RH-эквивалентность |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ арифметический коммутатор. _Roles:_ некоммутативность как аналогия Гейзенберга. _Rules:_ comm_grows; noncomm; comm_monotone. _P4:_ след коммутатора ВЫЧИСЛЕН из настоящих операторов на конечном обрезе (P4); негативность — ОБЩАЯ теорема из антисимметрии; Гейзенберг-фрейминг остаётся аналогией (без неравенства неопределённости).
- **Classical counterpart.** Tr([M,A]^2) <= 0 for symmetric real matrices is standard linear algebra; NEW: nothing mathematically — but since June 2026 the file is honest machinery: the trace is COMPUTED from the actual divisibility/successor adjacency operators (was a hardcoded lookup; values verified to match: -128/-268/-476), with the general nonpositivity law derived from commutator antisymmetry.
- **Tags.** zeta, commutator, derived, methods

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `tr_comm_sq_arith comm_12/20/30 comm_grows noncomm comm_negative comm_monotone` | Definition/Lemma | коммутатор, рост, некоммутативность |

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
- **Imports.** ToS zeta files
- **E/R/R.** _Elements:_ арифметические аналогии Гейзенберга. _Roles:_ синтез как роль сборки аналогий. _Rules:_ commutator_growth; mobius_spin; mertens_oscillation. _P4:_ сборка аналогий (Element); эвристика.
- **Classical counterpart.** Bundling the arithmetic-Heisenberg analogies (Mobius spin, commutator growth, Mertens) is exposition; NEW: nothing — a synthesis of the zeta toy-analogies.
- **Tags.** zeta, synthesis, heisenberg, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `arithmetic_heisenberg_synthesis noncommutative_arithmetic commutator_growth mobius_spin_types critical_hierarchy ising_structure mertens_oscillation` | Theorem | синтез Гейзенберг-аналогий |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ комплексная дзета TComplex; гармонический ряд. _Roles:_ дзета как процесс; полюс в 1 как role-limit. _Rules:_ harmonic_diverges; zeta_integer bounded; zeta_dichotomy. _P4:_ дзета — процесс частичных сумм; полюс в s=1 (harmonic_diverges) = role-limit; иначе ограничен (Element).
- **Classical counterpart.** Zeta at integer points (harmonic divergence at 1, convergence and bounds elsewhere) is classical; NEW: nothing — exact Q complex-zeta values with a pole-strength dichotomy.
- **Tags.** zeta, complex, pole, process, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `TComplex harmonic_eq_zeta_1 harmonic_diverges zeta_complex_at_integer zeta_integer_real/bounded zeta_dichotomy zeta_process_bounded zeta_1_unbounded pole_strength complex_zeta_summary` | Definition/Lemma | комплексная дзета, полюс, дихотомия June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

**Key lemmas (deep):**

- **`zeta_dichotomy`** - Дзета-дихотомия: при s≠1 процесс частичных сумм ограничен (Element), при s=1 расходится (полюс, role-limit). Дзета как процесс над Q, полюс = role-limit. Вена C в теории чисел. _(zeta, pole, dichotomy, process)_

**Uniqueness - score 2 (new-framing).** Комплексная дзета над Q как процесс с дихотомией ограничен/полюс-в-1 (harmonic_diverges).
> _Caveat:_ Значения дзеты и полюс классичны; ново — процессная дихотомия. [05.12.2026, Часть XIII, шаг 3, решение автора 47-а: доказательство harmonic_diverges заменено — стадия выписана (harmonic_index M и harmonic_unbounded_explicit из ZetaExplicitModulus.v), закон исключённого третьего не используется. По Print Assumptions все объявления файла без допущений (прежде пять — harmonic_diverges, pole_unbounded, zeta_dichotomy, zeta_1_unbounded, complex_zeta_summary — стояли на classic). Имя и формулировка теоремы прежние.]

---

## #1804 - `src/zeta/ContractionZeros.v` - score 3 (synthesis+observation)

**Contraction & zeros: reflection is an isometry, NOT a contraction (the sharp RH obstruction)**

- **Topic.** A Euclidean critical metric, reflect_isometry and reflect_not_contraction_euclidean, a weighted distance, a corrected reflect-iterate moving toward Re=1/2, and the critical line minimizing reflect-distance.
- **Role.** Zeta/RH FLAGSHIP (vein C/E sharp observation). Book Part XIII flagship. Self-contained. June 2026: with the upstream FE axiom eliminated, reflect_zero_nontrivial / strip_on_line_symmetric are Closed under the global context (verified).
- **Counts.** Qed 43 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ критическая метрика; отражение reflect (s↦1−s). _Roles:_ отражение как ИЗОМЕТРИЯ (не сжатие); критическая линия как ось симметрии. _Rules:_ reflect_isometry; reflect_not_contraction_euclidean; critical_line_minimizes_reflect_dist. _P4:_ ★ отражение — ИЗОМЕТРИЯ, НЕ сжатие ⟹ RH НЕ наивная задача неподвижной точки/Банаха; критическая линия минимизирует reflect-расстояние.
- **Classical counterpart.** The functional-equation reflection s -> 1-s pairing zeros, and the critical line as the symmetry axis, are classical; NEW is the sharp observation: the reflection is an ISOMETRY (not a contraction) in the Euclidean metric, so RH is NOT a naive fixed-point/Banach problem — reflect_not_contraction_euclidean, with a corrected metric where the critical line minimizes reflect-distance.
- **Tags.** zeta, RH, isometry, fixed-point, sharp-observation, flagship

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `euclidean_dist_triangle reflect_isometry reflect_not_contraction_euclidean weighted_dist no_L1_contraction critical_line_minimizes_reflect_dist re_fixed_point_half reflect_critical_line corrected_re_moves_toward_half` | Definition/Lemma | ★ отражение изометрия не сжатие; критическая линия минимизирует |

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
- **Imports.** Stdlib: Arith
- **E/R/R.** _Elements:_ граф делимости/умножения; узел 1 как хаб. _Roles:_ делимость как роль рёбер. _Rules:_ one_hub; prime_div; chain. _P4:_ граф делимости конечно-проверяем (Element).
- **Classical counterpart.** A divisibility/multiplication graph on integers (1 as a hub, prime edges) is elementary; NEW: nothing — exact Q/nat divisibility-graph adjacency.
- **Tags.** zeta, divisibility, graph, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `divides mult_adj add_adj one_hub prime_div chain degree mult_symmetric coprime` | Definition/Lemma | граф делимости, хаб, цепи |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ эйлеровы множители; частичные произведения. _Roles:_ эйлеров продукт как процесс; нет вещественных нулей. _Rules:_ euler_partial monotone/bounded; no_real_zeros; euler_gen_cauchy. _P4:_ эйлеров продукт — процесс частичных произведений (Element); сходится (Cauchy), нет вещественных нулей.
- **Classical counterpart.** The Euler product partial sums (factor monotonicity, bounded deviation, no real zeros, oscillation) are classical analytic number theory; NEW: nothing — exact Q Euler-product process with Cauchy generation.
- **Tags.** zeta, euler-product, process, methods

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `euler_process euler_partial_mono/lt_2 no_real_zeros euler_oscillation/vanishes euler_gen_cauchy full_factor_formula` | Definition/Lemma | эйлеров продукт-процесс, нет нулей, Cauchy |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ эйлеровы множители; Qprod. _Roles:_ эйлеров продукт как роль (бесконечное произведение). _Rules:_ euler_factor_gt_1; zero_free_partial. _P4:_ эйлеровы множители > 1, частичные продукты zero-free (Element).
- **Classical counterpart.** The Euler product factors (>1, bounded, monotone in prime/exponent) are classical; NEW: nothing — exact Q Euler factors with zero-free partial products.
- **Tags.** zeta, euler-product, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `Qprod euler_factor euler_factor_gt_1/le_2 euler_partial zero_free_partial euler_factor_p/k_monotone euler_gen_process` | Definition/Lemma | эйлеровы множители, zero-free продукты |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ вклады нулей; ошибка ТРПЧ. _Roles:_ RH как критическая-линия-оптимальность. _Rules:_ rh_better_than_dvp; strip_sigma_half_implies_pnt_optimal; critical_line_optimal. _P4:_ RH ⟺ оптимальная ошибка ТРПЧ (критическая линия); explicit_formula_axiom_check — честный статус.
- **Classical counterpart.** The explicit formula linking zeros to the PNT error, and that RH gives the optimal (sqrt) error, is classical; NEW is only the framing: RH = critical-line-optimal, with an axiom_check showing the formula's status.
- **Tags.** zeta, explicit-formula, RH, PNT, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `zero_contribution rh_contribution pnt_rh_error dvp_pnt_error rh_better_than_dvp strip_sigma_half_implies_pnt_optimal critical_line_optimal explicit_formula_axiom_check` | Definition/Lemma | вклады нулей, RH=оптимальная ошибка June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ отражение reflect (s↦1−s); нули. _Roles:_ функциональное уравнение как роль симметрии; четвёрка нулей. _Rules:_ reflect_involutive; strip_on_line_iff_reflect_equiv; strip_on_line_quadruple_collapses. _P4:_ ★ functional_equation_structure — ЛЕММА с June 2026 (in_strip_cauchy = Коши∧полоса, оба отражательно-устойчивы; аналитическое ФУ о занулении — в прозе); четвёрка нулей коллапсирует на критической линии.
- **Classical counterpart.** The Riemann functional equation pairing a nontrivial zero rho with 1-rho (and the reflection involution) is classical; the structure WAS an axiom until June 2026; now a 2-line LEMMA — in_strip_cauchy is formally Cauchy + critical strip (no vanishing condition), both conjuncts reflection-stable; the ANALYTIC FE (about actual zeta vanishing) stays unformalized in prose; NEW: only the P4 reading (zero quadruple collapses on the critical line).
- **Tags.** zeta, functional-equation, reflection, axiom, new-framing
- **Notes.** June 2026: axiom ELIMINATED — functional_equation_structure is a 2-line Lemma (Cauchy+strip both reflection-stable; the NAME promised the analytic FE, the statement was free). Print Assumptions of the reflection layer: Closed under the global context. axioms=0.

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `reflect reflect_involutive reflect_re/im on_critical_line_reflect_re strip_on_line_iff_reflect_equiv zero_quadruple quadruple_all_nontrivial strip_on_line_quadruple_collapses reflect_conj_commute` | Definition/Lemma | ★ отражение, RH⟺reflect-equiv, четвёрка нулей |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ Lee-Yang locus; RH locus; Изинг. _Roles:_ аналогия RH↔Lee-Yang как роль. _Rules:_ both_codim_1; ly_proven; rh_open; different_geometry. _P4:_ аналогия точна над Q; Lee-Yang доказан, RH open — честно разделено.
- **Classical counterpart.** The Lee-Yang theorem (Ising partition zeros on the unit circle) as an analogy for RH (zeros on a line) is a known heuristic; NEW: nothing — exact Q Lee-Yang vs RH comparison (different geometry, finite vs infinite product).
- **Tags.** zeta, lee-yang, RH, analogy, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `ZeroLocus lee_yang_locus rh_locus ly_product rh_product both_codim_1 ly_proven rh_open different_geometry ising_Z lee_yang_theorem riemann_zero_statement analogy_structure` | Definition/Lemma | Lee-Yang vs RH, геометрия, статус |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ коэффициенты Ли; биномы. _Roles:_ критерий Ли как RH-эквивалент. _Rules:_ li_on_line_nonneg; li_criterion_holds/computable. _P4:_ критерий Ли РАЗРЕШИМ (li_criterion_computable) над Q; Li-коэффициенты неотрицательны на линии (Element).
- **Classical counterpart.** Li's criterion (RH iff all Li coefficients nonnegative) is a classical equivalent of RH; NEW: nothing — exact Q Li-coefficient bounds, nonneg on the line, computable, structural.
- **Tags.** zeta, li-criterion, RH, computable, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `binom li_modulus_sq li_contribution_bound li_bound_on_line lambda_lower li_growth_rate li_criterion li_criterion_holds/computable li_on_line_nonneg li_p4_process` | Definition/Lemma | ★ коэффициенты Ли, RH-критерий, разрешимость June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

**Key lemmas (deep):**

- **`li_criterion_computable`** - Критерий Ли (RH ⟺ все λ_n ≥ 0) РАЗРЕШИМ над Q: Li-коэффициенты неотрицательны на критической линии, вычислимы как P4-процесс. Переобрамление RH как разрешимого критерия (вена A/C); не доказательство (нули не на линии не исключены). _(li-criterion, RH, computable, P4)_

**Uniqueness - score 2 (new-framing).** Критерий Ли над Q: RH⟺λ_n≥0, Li-коэффициенты неотрицательны на линии, ВЫЧИСЛИМЫ как P4-процесс.
> _Caveat:_ Критерий Ли — классический RH-эквивалент; ново — разрешимая Q-формулировка, не доказательство RH.

---

## #1812 - `src/zeta/LiProcess.v` - score 2 (new-framing)

**Li process over Q: decidable RH/YM checks**

- **Topic.** li_process (rational, nonneg on the line), YM/RH checks decidable, the process Cauchy, P4 Li computable/verified.
- **Role.** Zeta/RH (Li as process). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ li_process; RH/YM проверки. _Roles:_ Li как процесс; разрешимые проверки. _Rules:_ li_process_value_rational; ym_decidable; process_cauchy. _P4:_ Li как Cauchy-процесс с РАЗРЕШИМЫМИ RH/YM проверками (Element).
- **Classical counterpart.** Li coefficients as a process (nonneg on the line, decidable RH/YM checks) is the P4 view; NEW: only the framing: li_process as a Cauchy process with decidable RH/YM checks.
- **Tags.** zeta, li-process, RH, decidable, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `li_process li_nonneg_if_on_line ym_check rh_check ym/li_process_value_rational process_cauchy p4_li_computable/verified li_process_summary` | Definition/Lemma | Li-процесс, разрешимые проверки, Cauchy June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ log zeta; сумма по простым. _Roles:_ log zeta как процесс; Мертенс. _Rules:_ euler_log_leading; mertens_via_primes; log_zeta_process. _P4:_ log zeta как процесс (Element); сумма по простым, тождество Мертенса.
- **Classical counterpart.** log zeta via the prime-power sum (Mertens identity, harmonic/log approximation) is classical; NEW: nothing — exact Q log-zeta process (nonneg, increasing).
- **Tags.** zeta, log-zeta, mertens, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `harmonic log_approx log_series_partial sum_over_primes prime_power_sum euler_log_leading log_zeta_process mertens_via_primes prime_sum_mertens_identity` | Definition/Lemma | log zeta, сумма по простым, Мертенс |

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
- **Imports.** Stdlib: ZArith
- **E/R/R.** _Elements:_ Мёбиус mu (спин ±1/0); Мертенс. _Roles:_ Мёбиус как спин; Мертенс как роль. _Rules:_ mobius_bounded; mertens_sign_change; spin_partition. _P4:_ Мёбиус/Мертенс точны над Q (Element); спин-аналогия.
- **Classical counterpart.** The Mobius function as a +-1/0 'spin', Mertens function and its sign changes, are classical; NEW: nothing — exact Q Mobius/Mertens values with a spin-partition analogy.
- **Tags.** zeta, mobius, mertens, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `mobius_val mertens mobius_1/2/4/6/30 mertens_10/20/30 mobius_bounded count_up/down/zero spin_partition_10 mertens_sign_change` | Definition/Lemma | Мёбиус-спин, Мертенс, смена знака |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ частичные суммы дзеты; нули. _Roles:_ нули частичных сумм; отражение. _Rules:_ no_zeros_re_gt_2; reflect_involution; zero_squeeze. _P4:_ нет нулей при Re>2 (Element); отражение-инволюция, зажатие нулей.
- **Classical counterpart.** Bounding zeros of partial zeta sums (no zeros for Re>2, reflection symmetry) is an analytic device; NEW: nothing — exact Q partial-sum zero bounds with reflection involution.
- **Tags.** zeta, zero-free, reflection, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `zeta_lower_at_2 no_zeros_re_gt_2 zeta_in_interval crude/refined_zero_count reflect_involution critical_line_fixed zero_squeeze` | Definition/Lemma | нет нулей Re>2, отражение, зажатие |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ показатели роста; pi(x); ошибка ТРПЧ. _Roles:_ критические показатели как роли. _Rules:_ prime_sublinear; pnt_error_small. _P4:_ показатели и pi точны над Q (Element).
- **Classical counterpart.** Comparing growth exponents (prime counting sublinear, PNT error small) is classical; NEW: nothing — exact Q exponent comparison (primes slowest) and pi/PNT values.
- **Tags.** zeta, prime-counting, PNT, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `prime_exponent primes_slowest prime_sublinear pi_10/100/1000 li_approx pnt_error error_small_100/1000` | Definition/Lemma | показатели, pi, ошибка ТРПЧ |

**Key lemmas (deep):**

- **`primes_slowest`** - Простые растут медленнее всех сравниваемых процессов (prime_sublinear), ошибка ТРПЧ мала над Q. Element-сторона распределения простых. _(prime-counting, exponent, PNT)_

**Uniqueness - score 1 (exposition).** Критические показатели простых над Q (простые медленнее всех, ошибка ТРПЧ мала).
> _Caveat:_ Стандартно; ценность — Q-сравнение.

---

## #1817 - `src/zeta/PrimeSumBounds.v` - score 1 (exposition)

**Prime sum bounds over Q: prime reciprocals, Chebyshev theta**

- **Topic.** Prime count <= N, prime reciprocal sum <= harmonic, Chebyshev theta bounds, PNT deviation, prime-zero duality.
- **Role.** Zeta (prime sums). Self-contained.
- **Counts.** Qed 27 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ счёт простых; обратные простых; Чебышёв theta. _Roles:_ простые суммы как роли; prime-zero дуальность. _Rules:_ prime_recip_le_harmonic; chebyshev_theta; prime_zero_duality. _P4:_ простые суммы и theta точны над Q (Element).
- **Classical counterpart.** Prime-counting and prime-reciprocal/Chebyshev-theta bounds, and a prime-zero duality, are classical; NEW: nothing — exact Q prime-sum bounds.
- **Tags.** zeta, prime-sum, chebyshev, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `prime_count prime_recip prime_recip_le_harmonic chebyshev_theta pnt_deviation prime_zero_duality prime_zero_duality_holds` | Definition/Lemma | счёт простых, обратные, theta, дуальность |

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
- **Imports.** ToS zeta files
- **E/R/R.** _Elements:_ доказанные пункты к RH; честный пробел. _Roles:_ оценка как честная роль (что доказано/не доказано). _Rules:_ li_nonneg_on_line_proved; strip_rational_is_half. _P4:_ ★ честный реестр: доказано (Li-вычислимость, неотрицательность на линии), conditional RH, strip_rational_is_half явно назван.
- **Classical counterpart.** An honest assessment of what is and isn't proven toward RH (with YM/NS as siblings) is meta-commentary; NEW is only the explicit honest ledger: what is proved (Li computable, nonneg on line, ...), the conditional RH, and strip_rational_is_half.
- **Tags.** zeta, RH, honest-gap, assessment, synthesis

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `proved_li_computable/nonneg_on_line proved_weil_li_equiv proved_variance_bounded li_nonneg_on_line strip_rational_is_half three_problems_one_framework zeta_grand_summary` | Definition/Lemma | ★ честный реестр доказанного и пробела June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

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
- **Imports.** ToS zeta files
- **E/R/R.** _Elements:_ левая/правая стены; зазор к 1/2. _Roles:_ зажатие к критической линии как роль. _Rules:_ squeeze; model_gap_to_zero. _P4:_ зажатие как процесс; model_gap_to_zero честно — нужен предел зазора 0.
- **Classical counterpart.** A squeeze toward the critical line (left/right walls, gap to 1/2) is a heuristic; NEW: nothing — exact Q phase-1 squeeze with honest 'requires gap to zero'.
- **Tags.** zeta, RH, squeeze, honest, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `left_wall right_wall squeeze rh_gap rh_gap_approaches_half model_gap_to_zero p4_computability three_millennium zeta_phase1_complete` | Definition/Lemma | зажатие, зазор, честное требование June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

**Key lemmas (deep):**

- **`model_gap_to_zero`** - Зажатие к Re=1/2 (стены) приближает зазор, но RH ТРЕБУЕТ зазор→0 — честно помечено, что зажатие не замыкает. Образец честности: процесс приближается, но не достигает. _(RH, squeeze, honest)_

**Uniqueness - score 2 (new-framing).** Фаза-1 зажатие к критической линии над Q (стены, зазор) с честным model_gap_to_zero.
> _Caveat:_ Не доказательство RH; зажатие не замыкает (честно). [04.12.2026, Часть XIII, шаг 1: определение переименовано по смыслу (решение автора 36-б): rh_requires_gap_to_zero → model_gap_to_zero. Оно говорит о модельной ширине c/(1+|t|), а не о нулях дзеты, и опровергнуто без допущений (model_gap_to_zero_false, zeta/RH_ModelStatementsRefuted.v). Слова карточки о формулировке гипотезы и оценка оставлены прежними до слова автора.] [05.12.2026, после закрытия Части XIII, решение автора 77-а: имена переименованы по смыслу — rh_phase1_complete → zeta_phase1_complete. Утверждения и доказательства прежние; прежние имена читались как утверждение о самой гипотезе, утверждения говорят о модели и о процессах.]

---

## #1820 - `src/zeta/RH_Phase2_Synthesis.v` - score 2 (new-framing)

**RH phase-2 synthesis over Q: unconditional results + the wall**

- **Topic.** Three faces of RH (PNT error, critical value, reflection symmetry), unconditional results (zero-free Re=1, squeeze, Mertens, log-zeta nonneg), and the_wall / wall_holds.
- **Role.** Zeta/RH (phase-2 unconditional + wall). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** ToS zeta files
- **E/R/R.** _Elements:_ безусловные результаты; стена. _Roles:_ три грани RH; безусловное vs стена. _Rules:_ unconditional_*; the_wall; wall_holds. _P4:_ ★ безусловные результаты (zero-free Re=1, Мертенс) отделены от the_wall (RH-остаток) — честно.
- **Classical counterpart.** Listing unconditional results (zero-free Re=1, Mertens, log-zeta nonneg) and the remaining 'wall' is meta; NEW: only the explicit unconditional/wall ledger (three faces of RH).
- **Tags.** zeta, RH, unconditional, wall, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `three_faces_combined unconditional_zero_free_re1 unconditional_squeeze unconditional_mertens unconditional_log_zeta_nonneg the_wall wall_holds wall_breaker zeta_phase2_complete` | Definition/Lemma | ★ три грани, безусловное, стена June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

**Key lemmas (deep):**

- **`the_wall`** - ★ Явно назван the_wall — остаток RH за безусловными результатами (zero-free Re=1, Мертенс, log-zeta нонотр.). Честное разделение: что доказано безусловно vs где стена. Три грани RH (ошибка ТРПЧ/критич. значение/симметрия). _(RH, unconditional, wall, honest)_

**Uniqueness - score 2 (new-framing).** Фаза-2 над Q: безусловные результаты (zero-free Re=1, Мертенс, log-zeta≥0) отделены от the_wall (RH-остаток); три грани RH.
> _Caveat:_ Не доказательство RH; честное разделение безусловное/стена. [04.12.2026, Часть XIII, решение автора 38-а: имена переименованы по смыслу — rh_three_faces → three_faces_combined; rh_phase2_complete → zeta_phase2_complete. Посылка этих утверждений — утверждение о процессах полосы или модельное утверждение (оба опровергнуты, см. RH_Forms.v и RH_ModelStatementsRefuted.v), гипотезой Римана она не является. Слова карточки и оценка оставлены прежними до слова автора.] [05.12.2026, после закрытия Части XIII, решение автора 77-а: имена переименованы по смыслу — rh_phase2_unconditional → zeta_phase2_unconditional. Утверждения и доказательства прежние; прежние имена читались как утверждение о самой гипотезе, утверждения говорят о модели и о процессах.]

---

## #1821 - `src/zeta/RH_Statement.v` - score 1 (exposition)

**Line statement for the strip predicate in three equivalent forms (not a statement of RH; the forms for any predicate of zero are in RH_Forms.v and LineReflection.v)**

- **Topic.** strip_processes_on_line / strip_processes_re_to_half / strip_processes_re_self_reflect, their equivalences (strip_forms_equivalent), conjugate on the line, Re-Cauchy, the deviation bound, critical strip width.
- **Role.** Zeta/RH (the statement, P4 form). Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ формулировки RH (нули/процесс/неподвижная точка). _Roles:_ RH как тройная эквивалентность. _Rules:_ strip_on_line_iff_re_to_half; strip_re_to_half_implies_self_reflect; strip_forms_equivalent. _P4:_ ★ RH переформулирована как нули⟺процесс⟺неподвижная точка (strip_forms_equivalent), аксиомо-свободно — вена C/E.
- **Classical counterpart.** The Riemann Hypothesis statement (all nontrivial zeros on Re=1/2) is classical; NEW is only the P4 reformulation: RH as the equivalence zeros <-> process <-> fixed-point (strip_forms_equivalent), axiom-free.
- **Tags.** zeta, RH, three-equivalence, fixed-point, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `strip_processes_on_line strip_processes_re_to_half strip_processes_re_self_reflect strip_on_line_iff_re_to_half strip_re_to_half_implies_self_reflect strip_self_reflect_implies_re_to_half strip_forms_equivalent strip_on_line_conj_on_line strip_on_line_re_cauchy strip_on_line_deviation_bound` | Definition/Lemma | три записи утверждения о процессах полосы и их эквивалентность |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ триг-неравенство; Мертенс f. _Roles:_ неравенство как роль zero-free региона. _Rules:_ trig_inequality_algebraic (через квадрат); mertens_prevents_zero. _P4:_ триг-неравенство доказано АЛГЕБРАИЧЕСКИ (через квадрат ≥0) над Q (Element); полюс бьёт ноль.
- **Classical counterpart.** The classical 3+4cos+cos2theta>=0 trig inequality behind the zero-free region (and a Mertens form) is classical; NEW: nothing — exact Q algebraic/double-angle proof of the inequality.
- **Tags.** zeta, trig-inequality, zero-free, algebraic, methods

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `mertens_f trig_form_eq_mertens trig_inequality_algebraic mertens_f_nonneg double_angle_form trig_inequality_double_angle weighted_mertens_nonneg product_lower_bound mertens_prevents_zero pole_beats_zero_order` | Definition/Lemma | ★ триг-неравенство (через квадрат), Мертенс ≥0 |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ Weil-форма; PSD-условие. _Roles:_ Weil-позитивность как RH-эквивалент (=Li). _Rules:_ weil_equals_li; psd_on_line; p4_weil_deterministic. _P4:_ Weil-критерий РАЗРЕШИМ (p4_weil_deterministic) над Q; PSD на линии; Weil=Li (три эквивалентных критерия).
- **Classical counterpart.** Weil's positivity criterion (RH iff a certain quadratic form is positive semidefinite), equivalent to Li, is classical; NEW: nothing — exact Q Weil entries, PSD-on-line, Weil=Li, computable.
- **Tags.** zeta, weil, li, RH, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `weil_entry weil_symmetric psd_diagonal psd_on_line weil_equals_li psd_computable three_criteria_equivalence p4_weil_on_line/deterministic weil_positivity_summary` | Definition/Lemma | ★ Weil-форма PSD, =Li, разрешимо June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ счёт нулей; пары нулей. _Roles:_ счёт нулей как процесс; RH = нулевая дисперсия. _Rules:_ pair_average_half; strip_beta_is_half; zero_count_computable. _P4:_ ★ счёт нулей как процесс; RH ⟺ нулевая дисперсия отклонения пар от 1/2 (strip_beta_is_half) над Q.
- **Classical counterpart.** Riemann-von Mangoldt zero-counting bounds and density, with zero pairs averaging to 1/2 (RH = zero variance), are classical; NEW: only the P4 framing: zero count as a process, RH = zero variance of the pair-deviation.
- **Tags.** zeta, RH, zero-counting, variance, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `zero_count_bound zero_count_asymptotic density_exponent zero_pair_re pair_average_half pair_involution strip_beta_is_half strip_beta_half_implies_no_deviation zero_count_process zero_count_computable` | Definition/Lemma | ★ счёт нулей-процесс, RH=нулевая дисперсия June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ полюс; DVP-ширина; отталкивание. _Roles:_ zero-free регион как роль (отталкивание полюсом). _Rules:_ pole_drives_repulsion; dvp_boundary_approaches_1. _P4:_ полюс отталкивает нули (zero-free) над Q (Element); три элементарных неравенства.
- **Classical counterpart.** The de la Vallee-Poussin zero-free region (pole repulsion, three elementary inequalities) is classical; NEW: nothing — exact Q zero-free region via pole repulsion.
- **Tags.** zeta, zero-free, DVP, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `pole_lower_bound pole_large mertens_from_trig zeta_cube_unbounded dvp_width dvp_boundary_approaches_1 pole_drives_repulsion zeta_positive_all three_elementary_inequalities` | Definition/Lemma | полюс отталкивает, DVP-граница |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ миграция нулей; отклонение пар. _Roles:_ миграция как процесс; несмещённость к 1/2. _Rules:_ paired_deviation_zero; unbiased_migration; cumulative_variance_bounded. _P4:_ миграция нулей как процесс с НЕСМЕЩЁННЫМ (к 1/2) отклонением и ограниченной дисперсией над Q.
- **Classical counterpart.** Tracking how perturbed zeros migrate (bounded perturbation, pairs centered at 1/2, unbiased migration) is a heuristic; NEW: only the P4 framing: zero migration as a process with unbiased (centered-at-1/2) deviation and bounded cumulative variance.
- **Tags.** zeta, zero-migration, unbiased, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `perturbation_bound cumulative_perturbation reflect_involution average_is_half deviation_antisymmetric paired_deviation_zero variance_term cumulative_variance_bounded unbiased_migration/holds/centered` | Definition/Lemma | миграция, несмещённость, ограниченная дисперсия June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md. |

**Key lemmas (deep):**

- **`unbiased_migration`** - Миграция нулей НЕСМЕЩЕНА (центрирована на Re=1/2): отклонения пар антисимметричны, сумма = 0, кумулятивная дисперсия ограничена над Q. P4-процессное переобрамление статистики нулей; согласуется с RH=нулевая-дисперсия, не доказательство. _(zero-migration, unbiased, variance, P4)_

**Uniqueness - score 2 (new-framing).** Миграция нулей как несмещённый (к 1/2) процесс над Q с ограниченной кумулятивной дисперсией.
> _Caveat:_ Эвристика статистики нулей; P4-переобрамление, не доказательство RH.

---

## #1827 - `src/zeta/ZeroStructure.v` - score 2 (new-framing)

**Zero structure over Q: empty / discrete / continuum dichotomy**

- **Topic.** A zero collection, its dichotomy (empty enumerable / singleton discrete / continuum has perfect subset), encoding, conjugate/bp-closed, zero classification.
- **Role.** Zeta/RH (zero structure, vein C/E). Reuses ProcessTypes dichotomy. Self-contained. June 2026 wave-4 sweep: vacuous computability-shams (exists q, _ == q) replaced by the by-type finite-ratio form or real identities; see UNIQUENESS.md.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith; ProcessTypes-style dichotomy
- **E/R/R.** _Elements:_ коллекция нулей; её тип (пусто/дискретно/континуум). _Roles:_ структура нулей как дихотомия (как PCH). _Rules:_ zero_dichotomy; continuum_has_perfect; discrete_is_enumerable. _P4:_ структура нулей подчиняется ТОЙ ЖЕ дихотомии (счётно/совершенно), что ProcessContinuumHypothesis — связь RH с процессной несчётностью.
- **Classical counterpart.** Classifying a zero collection as empty/discrete/continuum (with a perfect-subset dichotomy) mirrors descriptive set theory; NEW is only the link to the process-uncountability dichotomy (zeros empty/enumerable/perfect).
- **Tags.** zeta, zero-structure, dichotomy, vein-C, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `zero_collection zero_dichotomy empty_zeros_enumerable singleton_zero_discrete zero_collection_conj zero_structure discrete_is_enumerable continuum_has_perfect` | Definition/Lemma | дихотомия нулей (пусто/дискретно/континуум) |

**Key lemmas (deep):**

- **`zero_dichotomy`** - Коллекция нулей дзеты подчиняется дихотомии пусто/дискретно(счётно)/континуум(совершенное подмножество) — ТА ЖЕ структурная дихотомия, что ProcessContinuumHypothesis. Связывает RH-структуру нулей с процессной несчётностью (вена C/E). _(zero-structure, dichotomy, perfect-subset, vein-C)_

**Uniqueness - score 2 (new-framing).** Структура нулей дзеты как дихотомия пусто/дискретно/континуум (совершенное подмножество) — та же, что PCH; связь RH с процессной несчётностью.
> _Caveat:_ Дескриптивная классификация известна; ново — связь нулей дзеты с процессной дихотомией PCH.

---

## #1828 - `src/zeta/ZetaProcess.v` - score 2 (new-framing)

**Zeta as a process over Q: Cauchy for Re>=2, diverges at 1**

- **Topic.** Zeta term/partial/process, terms positive/<=1/monotone, shifted-telescope bound, partial bounded, the process Cauchy, zeta_1 not Cauchy (diverges), the generalized zeta process.
- **Role.** Zeta (zeta as process, vein C). Self-contained.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ дзета-члены; частичные суммы; процесс. _Roles:_ дзета как Cauchy-процесс; полюс в 1 как role-limit. _Rules:_ zeta_process_cauchy; zeta_diverges_at_1. _P4:_ ★ дзета ЕСТЬ процесс частичных сумм (Element); Cauchy для Re≥2, расходится при s=1 (полюс, role-limit).
- **Classical counterpart.** Zeta(s) as a Cauchy process of partial sums (convergent for s>=2, divergent at 1) is the constructive view; NEW is only the P4 framing: zeta IS a process, monotone, Cauchy for Re>=2, diverging at 1.
- **Tags.** zeta, process, cauchy, vein-C, new-framing

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `zeta_term zeta_partial zeta_process zeta_term_le_1 zeta_partial_bounded inv_succ zeta_tail_tele zeta_stage_error zeta_modulus zeta_process_cauchy_explicit zeta_process_cauchy zeta_process_monotone_k zeta_1_not_cauchy zeta_diverges_at_1 zeta_gen_cauchy` | Definition/Lemma | ★ дзета-процесс Cauchy, расходимость при 1 |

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
- **Imports.** Stdlib: QArith
- **E/R/R.** _Elements:_ комплексные Коши-числа; нули. _Roles:_ нули как Cauchy-комплексные; критическая полоса/линия. _Rules:_ in_strip_cauchy; on_critical_line; conj_zero_involutive. _P4:_ нули как Cauchy-комплексные процессы над Q (Element); сопряжённый ноль — инволюция.
- **Classical counterpart.** Nontrivial/trivial zeros, the critical strip/line, and conjugate symmetry over Cauchy-complex numbers are classical; NEW is only the constructive Q form: zeros as Cauchy-complex with decidable critical-strip/line predicates.
- **Tags.** zeta, zeros, cauchy-complex, exposition

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `CauchyComplex is_cauchy_complex in_strip_cauchy on_critical_line trivial_zero conj_zero conj_zero_involutive trivial_zero_real` | Definition/Lemma | Cauchy-комплексные нули, полоса/линия |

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

