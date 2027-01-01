# Database - cluster `src`

_Generated from `src.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**96 files / 2242 Qed.** Score distribution: s5=0 / s4=7 / s3=21 / s2=56 / s1=11 / s0=1

---

## #17 - `src/AIInterface.v` - score 2 (methods)

**AI interface: verified-safe generation (well-typed => safe result)**

- **Topic.** An AIResult wrapping process/checking, ai_eval (and annotated), proofs that AI-verified outputs are well-typed and progress, errors mean ill-typed, end-to-end ai_generation_safe, and termination.
- **Role.** Type-theory application (safe AI generation). Combines Evaluator. Imports it. June 2026 wave-4 tail: ai_pipeline_terminates was the vacuous exists r -> None-or-Some (T, v) option dichotomy.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List; ToS: Expressions; ToS: Reduction; ToS: Typing_Expr; ToS: Progress; ToS: TypeSafety; ToS: TypeChecker; ToS: Evaluator
- **E/R/R.** _Elements:_ AI-генерация программ; результат AIResult. _Roles:_ интерфейс как роль безопасной генерации (принятое ⟹ type-safe). _Rules:_ ai_verified_well_typed; ai_error_means_ill_typed; ai_generation_safe. _P4:_ ★ всякая ПРИНЯТАЯ AI-программа type-safe end-to-end (Element): ошибка ⟺ ill-typed; безопасность гарантирована проверкой, не доверием.
- **Classical counterpart.** Wrapping a verified type-check-then-eval pipeline as a safe API (ill-typed => error, well-typed => safe result) is the standard 'verified frontend'; NEW is only the ToS framing: an AI-generation interface where every accepted program is type-safe end-to-end.
- **Tags.** AI-interface, verified-safe, type-safety, application, methods

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `AIResult/process_ai_expr/ann/ai_eval/ai_verified_well_typed/ann_well_typed/progress` | Inductive/Definition/Theorem | ★ AI-результат верифицированно well-typed |
| `ai_eval_ann` | Definition |  |
| `ai_error_means_ill_typed/ai_eval_sound/progress/ann_sound/ai_generation_safe/pipeline_terminates` | Theorem | ★ ошибка ⟺ ill-typed; генерация безопасна end-to-end |
| `ai_ann_erasure_safe` | Theorem |  |

**Key lemmas (deep):**

- **`ai_generation_safe`** - End-to-end безопасность AI-генерации: всякая ПРИНЯТАЯ программа type-safe (well-typed ⟹ безопасный результат + progress), ошибка ⟺ ill-typed. Element-сторона: безопасность гарантируется ВЕРИФИЦИРОВАННОЙ проверкой (verified_pipeline), не доверием к генератору. Прикладная вершина type-safety цепочки. _(AI-interface, verified-safe, end-to-end)_

**Uniqueness - score 2 (methods).** Интерфейс безопасной AI-генерации: принятое ⟹ type-safe end-to-end (ошибка ⟺ ill-typed), на верифицированном конвейере.
> _Caveat:_ Verified frontend стандартен; вклад — ToS-применение (безопасная генерация программ), вершина type-safety цепочки.

---

## #66 - `src/Archimedean_ERR.v` - score 1 (exposition)

**Archimedean property over Q: 2^n unbounded, shrinking intervals Cauchy**

- **Topic.** Powers of 2 (monotone, unbounded, exceed any positive bound), the Archimedean width property, and that shrinking intervals are Cauchy -- the rate machinery beneath bisection/uncountability.
- **Role.** Archimedean/rate foundation (uncountability + analysis). Self-contained.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, PeanoNat, PArith.Pnat
- **E/R/R.** _Elements:_ степени 2; ширины интервалов. _Roles:_ архимедовость как роль (нет бесконечно малых); скорость убывания. _Rules:_ pow2 неограничена; width_shrinks; shrinking_interval_Cauchy. _P4:_ архимедовость аксиомо-свободна; 2^n превосходит любую границу — Element-сторона скорости (никаких бесконечно малых).
- **Classical counterpart.** The Archimedean property (no infinitesimals; 2^n exceeds any bound) is classical; NEW: nothing -- the pow2/Archimedean machinery (interval widths shrink, shrinking-interval Cauchy) underlying the uncountability/analysis files.
- **Tags.** archimedean, pow2, rate, foundation, exposition

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `pow2/Qpow2/pow2_mono/pow2_ge_Sn/pow2_exceeds_pos/pow2_unbounded` | Fixpoint/Definition/Lemma | ★ степени 2 монотонны и неограничены |
| `Qpow2_pos` | Lemma |  |
| `Qpow2_nonzero` | Lemma |  |
| `pow2_mono_Z` | Lemma |  |
| `Zmult_ge_1` | Lemma |  |
| `Zmult_ge_r` | Lemma |  |
| `Archimedean/Archimedean_width/width_shrinks/shrinking_interval_Cauchy` | Theorem/Lemma | ★ архимедова ширина; сужающиеся интервалы — Cauchy |
| `RealProcess` | Definition |  |
| `is_Cauchy` | Definition |  |
| `Qlt_minus_pos` | Lemma |  |

**Key lemmas (deep):**

- **`pow2_unbounded`** - 2^n превосходит любую положительную границу над Q (архимедовость) — основа скорости сходимости всех бисекционных процессов (uncountability, IVT, EVT, Banach). Element-сторона: нет бесконечно малых, скорость явная. _(archimedean, pow2, rate)_

**Uniqueness - score 1 (exposition).** Архимедовость над Q (2^n неограничена, сужающиеся интервалы — Cauchy) — скоростной фундамент бисекций/несчётности/анализа.
> _Caveat:_ Архимедово свойство классично; ценность инфраструктурная (скорость для bisection-процессов).

---

## #83 - `src/CauchyProcessBridge.v` - score 1 (exposition)

**Bridge: RealProcess <-> CauchySeq, with multiplication**

- **Topic.** The is_Cauchy/is_cauchy equivalence, conversion to/from CauchySeq, process equivalence matching Cauchy equivalence, and process multiplication preserving Cauchy (commutative, associative).
- **Role.** Bridge between the process and Cauchy presentations of reals. Imports CauchyReal/ProcessCore-style. By the code on 2026-12-26: imports CauchyReal, RealField and process.ProcessCore.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith; ToS: process.ProcessCore; ToS: CauchyReal; ToS: RealField
- **E/R/R.** _Elements:_ RealProcess и CauchySeq представления реала. _Roles:_ мост между двумя презентациями; умножение процессов. _Rules:_ is_Cauchy ⟺ is_cauchy; process_mul сохраняет Cauchy. _P4:_ две презентации реала-процесса эквивалентны; умножение замкнуто (Element).
- **Classical counterpart.** Equivalence of two constructive-real presentations and lifting multiplication across them is routine; NEW: nothing -- a bridge between RealProcess (ProcessCore) and CauchySeq with multiplication preserving Cauchy.
- **Tags.** bridge, real-process, cauchy, multiplication, exposition

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `is_Cauchy_iff_is_cauchy/to_CauchySeq/process_equiv_iff_cauchy_equiv` | Lemma/Definition | ★ эквивалентность презентаций |
| `to_CauchySeq_seq` | Lemma |  |
| `process_mul/mul_preserves_Cauchy/process_mul_comm/assoc` | Definition/Lemma | ★ умножение процессов сохраняет Cauchy |
| `process_mul_compat` | Lemma |  |

**Key lemmas (deep):**

- **`is_Cauchy_iff_is_cauchy`** - Две презентации реала (RealProcess из ProcessCore и CauchySeq) эквивалентны — мост, позволяющий процессной и аналитической веткам говорить об одних реалах. Element-сторона: умножение процессов сохраняет Cauchy, замыкая арифметику. _(bridge, real-process, cauchy)_

**Uniqueness - score 1 (exposition).** Мост RealProcess ↔ CauchySeq + умножение процессов (сохраняет Cauchy) — стыковка процессной и аналитической презентаций реала.
> _Caveat:_ Эквивалентность презентаций рутинна; ценность инфраструктурная (стыковка веток).

---

## #84 - `src/CauchyReal.v` - score 3 (new-framing)

**Real numbers as Cauchy processes: RealProcess := nat -> Q**

- **Topic.** The Cauchy predicate and CauchySeq, equivalence (an equivalence relation), addition/negation/subtraction/constants preserving Cauchy and respecting equivalence, ordering, and rational approximation -- reals as processes, never importing Coq's Reals.
- **Role.** THE definition of reals in ToS (vein C). RealProcess := nat->Q. Bottleneck for 333+ files via ProcessCore. Self-contained (QArith only).
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith
- **E/R/R.** _Elements:_ последовательности nat→Q; их Cauchy-свойство. _Roles:_ реал = Cauchy-ПРОЦЕСС (не завершённый объект); эквивалентность = равенство реалов. _Rules:_ арифметика поточечная, сохраняет Cauchy и уважает эквивалентность. _P4:_ ★ RealProcess := nat→Q ЕСТЬ определение реала; ℝ — процесс потенциальной, не актуальной бесконечности; Coq Reals НИКОГДА не импортируется (вена C).
- **Classical counterpart.** Constructive reals as Cauchy sequences of rationals (Bishop) are classical constructive analysis; NEW is only the ToS commitment: RealProcess := nat -> Q IS the definition of a real (no Coq Reals, ever), with arithmetic preserving the Cauchy property, 0-axiom.
- **Tags.** cauchy-real, real-process, vein-C, P4, foundation

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `is_cauchy/CauchySeq/cauchy_equiv/refl/sym/trans` | Definition/Record/Lemma | Cauchy-предикат и эквивалентность реалов |
| `cauchy_add_is_cauchy` | Lemma |  |
| `cauchy_add/neg/sub/const/add_compat/neg_compat/add_comm/assoc/zero_r/neg_r` | Definition/Lemma | ★ арифметика сохраняет Cauchy, уважает эквивалентность |
| `cauchy_neg_is_cauchy` | Lemma |  |
| `cauchy_const_is_cauchy` | Lemma |  |
| `cauchy_pos/le/le_of_equiv/le_refl/pos_not_zero/rational_approx/complete_self/subsequence` | Definition/Lemma/Theorem | порядок, рациональное приближение, полнота-к-себе |
| `cauchy_const_lt` | Lemma |  |
| `cauchy_complete_self_lower` | Theorem |  |
| `cauchy_complete_self_two_sided` | Theorem |  |

**Key lemmas (deep):**

- **`cauchy_add_is_cauchy`** - Поточечная сумма двух Cauchy-процессов снова Cauchy — показывает, что арифметика реалов = арифметика ПРОЦЕССОВ, замкнутая в nat→Q. Element-сторона вены C: реал не вызывается из Coq.Reals, а ЕСТЬ процесс приближений; вся аналитика репо стоит на этом определении (333+ файлов). _(cauchy, real-process, vein-C, arithmetic)_

**Uniqueness - score 3 (new-framing).** ℝ ОПРЕДЕЛЕНО как Cauchy-процесс RealProcess := nat→Q (никогда Coq.Reals); арифметика сохраняет Cauchy — вена C, реал как потенциальная бесконечность-процесс, бутылочное горло 333+ файлов.
> _Caveat:_ Конструктивные реалы = Cauchy-последовательности ≈ Бишоп (~50 лет); уникальность — в систематической онтологической приверженности (ℝ=процесс, P4, отказ от Coq.Reals), не в конструкции.

---

## #85 - `src/CoinductiveSystems.v` - score 2 (new-framing)

**Coinductive systems: observables, no complete observation (P4)**

- **Topic.** Observable with finite-prefix observation, observational equivalence, observable maps preserving equivalence, no_complete_observation / observation_inexhaustibility (every observation is finite), and observables from functions.
- **Role.** Type-theory/systems (coinductive, vein C). Defines Observable. Imports Core_ERR.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Lia; ToS: ProcessGeneral
- **E/R/R.** _Elements:_ наблюдаемые Observable (потоки); их конечные префиксы. _Roles:_ наблюдение как роль; коиндуктивная неисчерпаемость. _Rules:_ obs_prefix/obs_equiv; no_complete_observation. _P4:_ ★ нет ПОЛНОГО наблюдения потока — каждое наблюдение конечно (observation_inexhaustibility); коиндукция = бесконечность как процесс (вена C).
- **Classical counterpart.** Coinductive/observable streams with finite-prefix observation and bisimulation (observational equivalence) are standard; NEW is only the ToS framing: Observable with no complete observation (observation_inexhaustibility) -- the P4 'infinity is a process' view of streams.
- **Tags.** coinductive, observable, vein-C, P4, new-framing

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `Observable/obs_at/obs_prefix/obs_equiv/refl/sym/trans/obs_map` | Record/Definition/Lemma | наблюдаемые и наблюдательная эквивалентность |
| `obs_at_well_defined` | Lemma |  |
| `obs_prefix_length` | Lemma |  |
| `obs_prefix_nth` | Lemma |  |
| `obs_prefix_snoc` | Lemma |  |
| `no_complete_observation/obs_finite_prefix_exists/observation_inexhaustibility` | Lemma | ★ нет полного наблюдения; каждое наблюдение конечно |
| `obs_from_function/obs_constant/obs_map_preserves_equiv` | Definition/Lemma | наблюдаемые из функций; константы |
| `obs_map_at` | Lemma |  |
| `obs_from_function_at` | Lemma |  |
| `obs_constant_at` | Lemma |  |
| `obs_constant_equiv` | Lemma |  |
| `obs_map_constant` | Lemma |  |

**Key lemmas (deep):**

- **`observation_inexhaustibility`** - Нет ПОЛНОГО наблюдения коиндуктивного потока — всякое наблюдение конечно (префикс). P4 в коиндукции: бесконечный объект (поток) дан как НЕИСЧЕРПАЕМЫЙ ПРОЦЕСС наблюдений, не как завершённое целое. Вена C на стороне коданных. _(coinductive, observation, inexhaustibility, vein-C)_

**Uniqueness - score 2 (new-framing).** Коиндуктивные системы как неисчерпаемо-наблюдаемые потоки (нет полного наблюдения, каждое конечно) — P4/вена C на стороне коданных.
> _Caveat:_ Коиндукция/бисимуляция стандартны; вклад — P4-обрамление неисчерпаемости наблюдения, не новая коиндукция.

---

## #86 - `src/Completeness.v` - score 3 (new-framing)

**Completeness over Q: sup via bisection, nested-interval limit, meta-Cauchy diagonal**

- **Topic.** Monotone endpoints Cauchy, nested-interval limits, a sup-bisection state machine (sup_bisect_iter) building the supremum as a Cauchy process, and a meta-Cauchy diagonal converging when each row is Cauchy.
- **Role.** Calculus chain (completeness). By the code on 2026-12-26: imports Archimedean_ERR, CauchyReal and RealField.
- **Counts.** Qed 24 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat, PArith.Pnat; ToS: Archimedean_ERR; ToS: CauchyReal; ToS: RealField
- **E/R/R.** _Elements:_ вложенные интервалы; sup-бисекционная машина; мета-Cauchy диагональ. _Roles:_ полнота как роль (sup существует как процесс); бисекция строит sup. _Rules:_ sup_bisect_iter сужает к sup; диагональ Cauchy при построчной Cauchy. _P4:_ полнота КОНСТРУКТИВНО: sup ЕСТЬ Cauchy-процесс бисекции (не аксиома полноты ℝ); вена C.
- **Classical counterpart.** The completeness of the reals (monotone-bounded converges; sup via bisection; nested intervals) is classical; NEW is only the constructive form: a sup-bisection state machine producing the supremum as a Cauchy process, plus a meta-Cauchy diagonal -- completeness as a process, no real-line axiom.
- **Tags.** completeness, sup-bisection, nested-intervals, vein-C, new-framing

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `Qeq_Qle` | Lemma |  |
| `Qabs_lt_bound` | Lemma |  |
| `Qabs_le_bound` | Lemma |  |
| `increasing_mono/left_right_endpoints_cauchy/endpoints_equiv/nested_interval_limit` | Lemma | вложенные интервалы сходятся |
| `decreasing_mono` | Lemma |  |
| `left_endpoints_cauchy` | Lemma |  |
| `right_endpoints_cauchy` | Lemma |  |
| `SupBisectState/sup_bisect_step/iter/valid/preserves_P/width_to_zero/cauchy` | Record/Definition/Fixpoint/Lemma/Theorem | ★ sup-бисекция строит супремум как Cauchy-процесс |
| `sup_bisect_step_valid` | Lemma |  |
| `sup_bisect_step_width` | Lemma |  |
| `sup_bisect_left_inc` | Lemma |  |
| `sup_bisect_right_dec` | Lemma |  |
| `sup_bisect_iter_left_inc` | Lemma |  |
| `sup_bisect_iter_right_dec` | Lemma |  |
| `Qpow2_double_local` | Lemma |  |
| `sup_bisect_width_bound` | Lemma |  |
| `cauchy_close` | Definition |  |
| `meta_cauchy/diagonal_is_cauchy/diagonal_limit/diagonal_converges/meta_cauchy_each_cauchy` | Definition/Lemma/Theorem | ★ мета-Cauchy диагональ сходится |

**Key lemmas (deep):**

- **`sup_bisect_cauchy`** - Супремум строится sup-бисекционной машиной как Cauchy-ПРОЦЕСС (а не постулируется аксиомой полноты ℝ). Element-сторона вены C: completeness = конструктивный процесс сужения интервалов, держащий предикат P. ℝ полно ПОТОМУ ЧТО процессы сходятся, не по аксиоме. _(completeness, sup-bisection, vein-C, process)_

**Uniqueness - score 3 (new-framing).** Полнота над Q конструктивно: sup как Cauchy-процесс бисекции + мета-Cauchy диагональ — completeness как процесс, без аксиомы полноты ℝ (вена C).
> _Caveat:_ Полнота через вложенные интервалы/бисекцию стандартна (Бишоп); вклад — процессное Q-исполнение, не новая теорема.

---

## #87 - `src/ConstitutionChecking.v` - score 2 (methods)

**Constitution checking: decidable combinators, L5 resolve on decidable**

- **Topic.** Decidable conjunction/disjunction/negation/implication/iff, nat/Q decidable constitutions, decidable systems being well-formed, L5 resolve on decidable, and sound/complete decidable filtering.
- **Role.** Type-theory/decidability (constitution checking). Imports L5Resolution. By the code on 2026-12-26: imports IntensionalIdentity, L5Resolution and TheoryOfSystems_Core_ERR.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat, micromega.Lia, Bool.Bool, Arith.Compare_dec, QArith.QArith; ToS: TheoryOfSystems_Core_ERR; ToS: IntensionalIdentity; ToS: L5Resolution
- **E/R/R.** _Elements:_ разрешимые конституции (предикаты); комбинаторы. _Roles:_ конституция как разрешимая роль; L5-резолв на разрешимом. _Rules:_ dec_conjunction/disjunction/...; l5_resolve_on_decidable; dec_filter sound/complete. _P4:_ конституция системы РАЗРЕШИМА (Element): комбинаторы сохраняют разрешимость; L5-резолв и фильтр вычислимы.
- **Classical counterpart.** Decidable propositional combinators (conjunction/disjunction/negation/implication) and decidable filtering are standard; NEW: nothing -- the ToS constitution checker (decidable systems, L5 resolve on decidable, decidable filters).
- **Tags.** constitution, decidable, L5, filter, methods

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `DecidableConstitution` | Class |  |
| `BoolConstitution` | Class |  |
| `dec_conjunction/disjunction/negation/implies_bool/dec_true/false_trivial` | Definition/Lemma | разрешимые комбинаторы |
| `bool_implies_dec` | Lemma |  |
| `dec_true_trivial` | Lemma |  |
| `nat_eq_dec_constitution` | Lemma |  |
| `nat_le_dec_constitution` | Lemma |  |
| `Q_le_dec_constitution` | Lemma |  |
| `decidable_system/well_formed/l5_resolve_on_decidable/dec_filter/sound/complete/dec_iff` | Definition/Lemma | ★ разрешимая система well-formed; фильтр sound/complete |
| `dec_implication` | Lemma |  |

**Key lemmas (deep):**

- **`decidable_system_well_formed`** - Разрешимая конституция даёт well-formed систему, и L5-резолв на ней вычислим (dec_filter sound+complete). Element-сторона: когда критерий разрешим, вся E/R/R-структура (резолв ролей, фильтрация) становится алгоритмической — прямая связь с веной A (разрешимость = Element). _(constitution, decidable, L5)_

**Uniqueness - score 2 (methods).** Проверка конституций: разрешимые комбинаторы + L5-резолв на разрешимом + sound/complete фильтр — алгоритмическая E/R/R при разрешимом критерии.
> _Caveat:_ Разрешимые комбинаторы стандартны; вклад — связка с L5/well-formedness (вена A: разрешимость=Element).

---

## #88 - `src/Conversion.v` - score 3 (new-framing)

**Conversion: beta/eta for Pi/Sigma, convertibility, P3 not extensional**

- **Topic.** P3 convertibility (an equivalence), beta/eta laws for Pi and Sigma (surjective pairing), convertible systems share elements, P3 is not extensional, and deterministic L5 resolution preserves convertibility.
- **Role.** Type-theory core (conversion). By the code on 2026-12-26: imports DependentSystems, IntensionalIdentity, L5Resolution, SystemMorphism and TheoryOfSystems_Core_ERR.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat, micromega.Lia; ToS: TheoryOfSystems_Core_ERR; ToS: IntensionalIdentity; ToS: SystemMorphism; ToS: DependentSystems; ToS: L5Resolution
- **E/R/R.** _Elements:_ системы и их преобразования (beta/eta). _Roles:_ конвертируемость как роль-эквивалентность; P3 как интенсиональный критерий. _Rules:_ beta/eta для Pi/Sigma; surjective pairing; L5-резолв детерминирован. _P4:_ конвертируемые системы делят элементы, но P3 НЕ экстенсионален — конвертируемость уважает интенсиональную идентичность.
- **Classical counterpart.** Beta/eta conversion for Pi/Sigma and convertibility as an equivalence are standard type theory; NEW is only the P3 angle: convertible systems share elements yet P3 is NOT extensional, with deterministic L5 resolution.
- **Tags.** conversion, type-theory, beta-eta, P3, new-framing

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `P3_convertible/refl/sym/trans/P3_not_extensional/convertible_same_elements/conversion_chain` | Definition/Lemma/Theorem | ★ конвертируемость = эквивалентность; не экстенсиональна |
| `beta_pi/eta_pi/beta_sigma_fst/snd/sigma_surjective_pairing` | Lemma | beta/eta для Pi/Sigma, surjective pairing |
| `l5_resolve_deterministic/system_eq_criterion/P3_convertible_element_transfer/same_level/beta_eta_pi_coherence` | Theorem/Lemma | L5 детерминирован; перенос элементов; когерентность |

**Key lemmas (deep):**

- **`P3_not_extensional`** - Конвертируемость уважает P3-интенсиональность: конвертируемые системы делят элементы, НО P3 не экстенсионален — два конвертируемых выражения могут иметь разный критерий. Связывает редукцию (beta/eta) с интенсиональной онтологией IntensionalIdentity. _(conversion, P3, intensional, beta-eta)_

**Uniqueness - score 3 (new-framing).** Конвертируемость (beta/eta для Pi/Sigma) совмещена с P3-интенсиональностью: конвертируемые системы делят элементы, но P3 не экстенсионален; L5-резолв детерминирован.
> _Caveat:_ Beta/eta-конверсия — стандартная теория типов; вклад — стыковка с интенсиональной P3-идентичностью, не новая редукция.

---

## #89 - `src/CoordinateIntegers.v` - score 1 (exposition)

**Integers as formal differences of naturals (Grothendieck construction)**

- **Topic.** FormalDiff (pairs of nats), the equivalence a-b=c-d, conversion to/from Z, addition/negation/multiplication matching Z, the sign rule, and basic laws.
- **Role.** Number foundation (Z from N). Self-contained.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith, Lia
- **E/R/R.** _Elements:_ формальные разности FormalDiff (пары nat); их классы. _Roles:_ Z как фактор пар nat (конструкция Гротендика). _Rules:_ fd_equiv = (a−b=c−d); add/opp/mul соответствуют Z. _P4:_ Z построено из N как фактор пар (Element); арифметика уважает классы — Z как процесс/конструкция, не примитив.
- **Classical counterpart.** The Grothendieck/formal-difference construction of Z from N (pairs up to a-b=c-d) with well-defined arithmetic is classical; NEW: nothing -- FormalDiff (Z as N-pairs) with add/opp/mul matching Z and the sign rule.
- **Tags.** integers, grothendieck, formal-difference, exposition

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `FormalDiff/fd_to_Z/fd_equiv/refl/sym/trans/fd_equiv_iff_Z/fd_of_Z` | Record/Definition/Lemma | формальные разности и их классы |
| `fd_to_of_Z` | Lemma |  |
| `fd_add/to_Z/fd_opp/fd_mul/to_Z/fd_sign_rule/add_comm/opp_involutive` | Definition/Lemma/Corollary | ★ арифметика соответствует Z; правило знаков |
| `fd_opp_to_Z` | Lemma |  |
| `fd_zero` | Definition |  |
| `fd_zero_to_Z` | Lemma |  |
| `fd_add_zero_l` | Lemma |  |

**Key lemmas (deep):**

- **`fd_mul_to_Z`** - Умножение формальных разностей соответствует умножению в Z — конструкция Гротендика Z из N как фактор пар (a−b). Element-сторона: целые построены, не примитивны; арифметика уважает классы эквивалентности. _(grothendieck, integers-from-naturals, well-defined)_

**Uniqueness - score 1 (exposition).** Z как формальные разности натуральных (конструкция Гротендика, арифметика соответствует Z, правило знаков).
> _Caveat:_ Конструкция Z из N классична (Гротендик); ценность — конструктивная реализация, не новый результат.

---

## #94 - `src/Countability_Q.v` - score 3 (new-framing)

**Q is countable via the Calkin-Wilf tree (explicit bijection)**

- **Topic.** The Calkin-Wilf tree (left/right children, coprime nodes), an enumeration of Q+ that hits each positive rational exactly once in lowest terms, injectivity/surjectivity, the index_of_Q inverse, and the full Q bijection (interleaving positives/negatives/zero).
- **Role.** Countability flagship (vein E counterpart). Provides Q_countable/Q_bijection. Self-contained.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qcanon, ZArith, PArith.Pnat, PeanoNat, Lia, List
- **E/R/R.** _Elements:_ положительные рациональные QPos; узлы дерева Калкина-Вилфа. _Roles:_ счётность Q как ПРАВИЛО-биекция (дерево попадает в каждое q ровно раз). _Rules:_ cw_node coprime; enum_QPos сюръективно/инъективно; index_of_Q обратно. _P4:_ счётность Q аксиомо-свободно через ЯВНУЮ биекцию (дерево Калкина-Вилфа); счёт = правило-перечисление, каждое q — конечные данные (несократимая пара).
- **Classical counterpart.** The countability of Q is classical; NEW is only the explicit Calkin-Wilf construction: a bijection nat <-> Q+ via the Calkin-Wilf tree (each positive rational appears exactly once in lowest terms), extended to all of Q, axiom-free.
- **Tags.** countability, calkin-wilf, bijection, rationals, new-framing

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `QPos/cw_left/right/root/cw_node/enum_QPos/index_of_QPos` | Definition/Fixpoint | дерево Калкина-Вилфа и перечисление |
| `qpos_to_Q` | Definition |  |
| `qpos_eq_dec` | Definition |  |
| `path_to_node_fuel` | Fixpoint |  |
| `path_to_node` | Definition |  |
| `gcd_cw_left` | Lemma |  |
| `gcd_cw_right` | Lemma |  |
| `cw_node_coprime/cw_left/right_injective/cw_node_injective/enum_injective` | Theorem/Definition/Lemma | ★ узлы несократимы и инъективны |
| `enum_coprime` | Corollary |  |
| `cw_left_injective` | Lemma |  |
| `cw_left_right_disjoint` | Lemma |  |
| `coprime_child_determinable` | Lemma |  |
| `cw_node_pos` | Lemma |  |
| `path_fuel_cw_node` | Lemma |  |
| `path_cw_node_roundtrip` | Lemma |  |
| `path_fuel_coprime_fuel_mono` | Lemma |  |
| `enum_surjective/Q_positive_countable/cw_node_path_roundtrip/index_of_QPos_enum` | Theorem/Lemma | ★ перечисление сюръективно (каждое q+ ровно раз) |
| `even_double` | Lemma |  |
| `odd_double` | Lemma |  |
| `enum_Q/Q_countable/Q_bijection/index_of_Q/enum_Q_index_id/Qred_coprime` | Definition/Theorem/Lemma | ★ полная биекция nat ↔ Q |
| `enum_Q_hit_pos` | Lemma |  |
| `enum_Q_hit_neg` | Lemma |  |
| `enum_QPos_index` | Lemma |  |
| `Qred_id_pos` | Lemma |  |
| `Qred_id_neg` | Lemma |  |
| `index_of_Q_enum_id` | Theorem |  |
| `enum_Q_0` | Example |  |
| `enum_Q_1` | Example |  |
| `enum_Q_2` | Example |  |

**Key lemmas (deep):**

- **`Q_bijection`** - Полная биекция nat ↔ Q через дерево Калкина-Вилфа: каждое положительное рациональное появляется РОВНО РАЗ в несократимом виде (cw_node_coprime + enum_surjective), затем интерливинг с отрицательными/нулём. Аксиомо-свободно, с явной обратной index_of_Q. Element-сторона счётности (контраст с несчётностью ShrinkingIntervals). _(countability, calkin-wilf, bijection, explicit)_

**Uniqueness - score 3 (new-framing).** Q счётно через ЯВНУЮ биекцию nat ↔ Q (дерево Калкина-Вилфа: каждое q+ ровно раз несократимо), аксиомо-свободно, с явной обратной — Element-сторона, парная к несчётности ℝ.
> _Caveat:_ Счётность Q классична; вклад — явная аксиомо-свободная Калкин-Вилф биекция (а не абстрактная), парная к несчётности по той же оси Element/role-limit.

---

## #123 - `src/DependentSystems.v` - score 2 (methods)

**Dependent systems: Pi and Sigma as ToS systems**

- **Topic.** PiSystem with extensionality and application typing, SigmaElem with eta and pair injectivity, non-dependent Pi as a map, level preservation for Pi/Sigma projections, and respect for equivalence.
- **Role.** Type-theory/systems (dependent types). Defines PiSystem/SigmaElem. Imports Core_ERR.
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat, micromega.Lia; ToS: TheoryOfSystems_Core_ERR; ToS: SystemMorphism
- **E/R/R.** _Elements:_ Pi-системы (зависимые функции); Sigma-элементы (зависимые пары). _Roles:_ Pi/Sigma как роли зависимых конструкций; уровень сохраняется. _Rules:_ pi_extensionality; sigma_eta/surjective pairing; level preservation. _P4:_ зависимые системы конечно-структурны; проекции сохраняют уровень — типовая дисциплина.
- **Classical counterpart.** Pi (dependent function) and Sigma (dependent pair) types with eta/surjective-pairing and level preservation are standard dependent type theory; NEW is only the ToS framing: PiSystem/SigmaElem as systems with extensionality and level-preservation, P-graded.
- **Tags.** dependent-types, pi-system, sigma, type-theory, methods

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `PiSystem/pi_eq/pi_app_well_typed/pi_extensionality/pi_compose/pi_const_preserves_level` | Record/Definition/Lemma | ★ Pi-системы (экстенсиональность, уровень) |
| `pi_eq_refl` | Lemma |  |
| `pi_eq_sym` | Lemma |  |
| `pi_eq_trans` | Lemma |  |
| `pi_funext_statement` | Definition |  |
| `pi_extensionality_converse` | Lemma |  |
| `const_fiber` | Definition |  |
| `pi_id` | Definition |  |
| `pi_id_action` | Lemma |  |
| `pi_compose_action` | Lemma |  |
| `sigma_fst_preserves_level` | Lemma |  |
| `sigma_snd_preserves_level` | Lemma |  |
| `SigmaElem/sigma_eq/sigma_eta/pair_injective/fst_snd_preserves_level/sigma_projections_roundtrip` | Definition/Lemma | ★ Sigma-элементы (eta, проекции) |
| `sigma_eq_refl` | Lemma |  |
| `sigma_eq_sym` | Lemma |  |
| `sigma_eq_trans` | Lemma |  |
| `sigma_fst_type` | Lemma |  |
| `sigma_snd_type` | Lemma |  |
| `pi_nondep_gives_map` | Lemma |  |
| `map_gives_pi_nondep` | Lemma |  |
| `fiber_equiv/pi_respects_equiv/sigma_respects_equiv/nat_pi_example/nat_sigma_example` | Definition/Lemma | уважение эквивалентности; примеры nat |
| `fiber_equiv_inv` | Definition |  |
| `nat_system_L2` | Definition |  |
| `nat_pi_succ` | Lemma |  |

**Key lemmas (deep):**

- **`pi_extensionality`** - Pi-системы экстенсиональны (равны при поточечно равных действиях) и сохраняют уровень — формализует зависимые функции как ToS-системы. Element-сторона: Pi/Sigma встроены в уровневую дисциплину, проекции не нарушают иерархию. _(pi-system, dependent-types, extensionality)_

**Uniqueness - score 2 (methods).** Зависимые типы Pi/Sigma как ToS-системы (экстенсиональность, eta, сохранение уровня).
> _Caveat:_ Pi/Sigma — стандартная зависимая теория типов; вклад — встраивание в уровневую E/R/R-дисциплину.

---

## #124 - `src/DiagonalArgument_ERR.v` - score 2 (methods)

**Ternary digit-diagonal uncountability (superseded by ShrinkingIntervals)**

- **Topic.** Ternary expansions over Q, digit extraction, the ternary-flip diagonal differing structurally from each enumerated real, and uncountability -- the original digit approach later replaced by trisection intervals.
- **Role.** Uncountability (digit form, deprecated path). Decision-log 2026-01-18: superseded by ShrinkingIntervals. By the code on 2026-12-26: imports ToS_Axioms.
- **Counts.** Qed 41 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Classical_Pred_Type, PeanoNat, Wf_nat, Lia, ZArith; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ троичные разложения над Q; цифры; диагональ ternary_flip. _Roles:_ несчётность через цифровую диагональ (исторический путь). _Rules:_ ternary_flip отличает диагональ от каждого E_n по цифре. _P4:_ несчётность через цифры; ЗАМЕНЁН трисекцией (ShrinkingIntervals) из-за нестабильности Qfloor над Q.
- **Classical counterpart.** Cantor's diagonal on ternary digit expansions is classical; NEW: nothing -- a digit-based uncountability attempt SUPERSEDED by ShrinkingIntervals (the Qfloor digit instability over Q is why the interval/trisection form was adopted).
- **Tags.** uncountability, diagonal, ternary, superseded, methods
- **Notes.** Superseded by ShrinkingIntervals_ERR (trisection) per Decision Log 2026-01-18 (Qfloor digit instability over Q).

**Lemmas (45):**

| name | kind | role |
|---|---|---|
| `pow3/Qpow3/TernaryExp/digit_bounds/partial_sum/to_Q/tail_bound` | Fixpoint/Definition/Record/Lemma | троичные разложения и хвостовые оценки |
| `Qpow3_pos` | Lemma |  |
| `Qpow3_nonzero` | Lemma |  |
| `Qpow3_S` | Lemma |  |
| `Qinv_pow3_pos` | Lemma |  |
| `pow3_mono_strict` | Lemma |  |
| `inv_pow3_mono` | Lemma |  |
| `inv_pow3_step` | Lemma |  |
| `three_over_pow3_S` | Lemma |  |
| `Qminus_le_0` | Lemma |  |
| `Qle_0_minus` | Lemma |  |
| `digit_nonneg` | Lemma |  |
| `partial_sum_0` | Lemma |  |
| `partial_sum_S` | Lemma |  |
| `partial_sum_nonneg` | Lemma |  |
| `term_bound` | Lemma |  |
| `partial_sum_mono` | Lemma |  |
| `partial_sum_bound` | Lemma |  |
| `partial_sum_in_unit` | Lemma |  |
| `tail_bound_exact` | Lemma |  |
| `Qfloor/extract_digit/ternary_flip/flip_valid/flip_differs/flip_diff_ge_1` | Definition/Lemma | ★ извлечение цифр и flip-диагональ |
| `extract_digit_range` | Lemma |  |
| `ternary_flip_bounds` | Lemma |  |
| `ternary_flip_diff_extreme` | Lemma |  |
| `RealProcess` | Definition |  |
| `is_Cauchy` | Definition |  |
| `in_unit_interval` | Definition |  |
| `equiv` | Definition |  |
| `not_equiv` | Definition |  |
| `Enumeration` | Definition |  |
| `valid_enumeration` | Definition |  |
| `diagonal_digit` | Definition |  |
| `diagonal_digit_valid` | Lemma |  |
| `diagonal_exp` | Definition |  |
| `diagonal/diagonal_in_unit/diagonal_differs_structurally/diagonal_is_Cauchy/archimedean_pow3` | Definition/Theorem | ★ диагональ Cauchy, структурно отличается от E_n |
| `diagonal_diff_ge_1` | Theorem |  |
| `pow3_ge_Sn` | Lemma |  |
| `pow3_ge_n` | Lemma |  |
| `positive_nat_Z` | Lemma |  |
| `pow3_exceeds_pos` | Lemma |  |
| `pow3_unbounded` | Lemma |  |
| `precision_buffer` | Definition |  |
| `digit_contribution_diff` | Lemma |  |
| `diagonal_structural_core` | Theorem |  |
| `digit_contribution_core` | Theorem |  |

**Key lemmas (deep):**

- **`diagonal_differs_structurally`** - Цифровая диагональ отличается от каждого перечисленного реала структурно (по троичной цифре). Работает, но ИСТОРИЧЕСКИ ЗАМЕНЁН трисекционной формой (ShrinkingIntervals) — Qfloor разрывен над Q, что делало digit-стабильность хрупкой. Документирует дизайн-решение проекта (decision-log). _(diagonal, ternary-digits, superseded)_

**Uniqueness - score 2 (methods).** Несчётность через троичную цифровую диагональ над Q — рабочий, но замещённый путь (трисекция надёжнее из-за нестабильности Qfloor).
> _Caveat:_ Диагональ Кантора классична; СУПЕРСЕДЕД ShrinkingIntervals (decision-log 2026-01-18). Ценность — исторический контекст дизайн-решения.

---

## #125 - `src/Differentiation.v` - score 2 (methods)

**Differentiation over Q: rules, diff=>continuous, first-derivative test**

- **Topic.** has_derivative and continuous_at, differentiation rules (const/id/scale/neg/sum/product/power), differentiability implies continuity, derivative uniqueness, the first-derivative test, and the gradient-step connection.
- **Role.** Calculus chain (differentiation). By the code on 2026-12-26: imports CauchyReal, GradientDescent, RealField, SeriesConvergence and stdlib.Topology.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith; ToS: CauchyReal; ToS: RealField; ToS: SeriesConvergence; ToS: GradientDescent; ToS: stdlib.Topology
- **E/R/R.** _Elements:_ функции Q→Q и производные has_derivative. _Roles:_ производная как роль локальной линеаризации; first-derivative test. _Rules:_ правила дифференцирования; diff ⟹ continuous; local_min ⟹ deriv=0. _P4:_ производная определена эпсилон-конструктивно над Q (Element); локальный минимум ⟹ нулевая производная (основа GradientDescent).
- **Classical counterpart.** The derivative, differentiation rules (constant/identity/scale/sum/product/power), differentiability implies continuity, and the first-derivative test (local min => zero derivative) are classical; NEW is only the constructive Q form (has_derivative with explicit bounds).
- **Tags.** differentiation, calculus, first-derivative-test, methods

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `has_derivative/continuous_at/local_min/deriv_const/id/scale/neg/sum/sub` | Definition/Lemma | производная и базовые правила |
| `has_derivative_ext` | Lemma |  |
| `has_derivative_eq` | Lemma |  |
| `deriv_implies_continuous/deriv_square/product/power_succ/deriv_unique/affine` | Lemma | ★ дифференцируемость ⟹ непрерывность; правила произведения/степени |
| `continuous_bounded_near` | Lemma |  |
| `local_min_zero_deriv/quadratic_loss_derivative/gradient_step_uses_derivative` | Lemma | ★ first-derivative test; связь с градиентным шагом |
| `topo_continuous_implies_punctured` | Lemma |  |
| `rep_fn` | Definition |  |
| `rep_fn_shift` | Lemma |  |
| `rep_fn_has_derivative` | Lemma |  |
| `rep_fn_punctured_continuous` | Lemma |  |
| `rep_fn_not_topo_continuous` | Lemma |  |
| `derivative_does_not_give_topo_continuity` | Theorem |  |
| `deriv_implies_topo_continuous` | Theorem |  |

**Key lemmas (deep):**

- **`local_min_zero_deriv`** - Тест первой производной: локальный минимум ⟹ производная = 0, конструктивно над Q. Element-сторона: оптимизация (GradientDescent) опирается на это; производная — эпсилон-локальная линеаризация, не вещественный предел. _(derivative, first-derivative-test, optimization)_

**Uniqueness - score 2 (methods).** Дифференцирование над Q (правила, diff⟹continuous, тест первой производной) эпсилон-конструктивно.
> _Caveat:_ Правила дифференцирования классичны; вклад — конструктивное Q-исполнение, основа оптимизации.

---

## #126 - `src/DomainTypes.v` - score 2 (new-framing)

**Domain types: the D1-D6 reasoning-pipeline schema**

- **Topic.** The E/R/R element/role/rule/status tags (decidable), the D1-D6 domain output records, gates and verdicts, the ASK and REFLECT outputs, the pipeline execution record, and well-formedness predicates.
- **Role.** Reasoning-architecture pipeline schema (data types). Self-contained. Underlies DomainValidation.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Bool.Bool
- **E/R/R.** _Elements:_ типы данных конвейера рассуждения (D1-D6, gates, ASK/REFLECT). _Roles:_ схема конвейера как роль; теги E/R/R разрешимы. _Rules:_ записи D1-D6; gate_well_formed; pipeline_well_formed. _P4:_ схема конвейера рассуждения конечно-структурна (Element); теги E/R/R разрешимы.
- **Classical counterpart.** Data types for a structured reasoning pipeline (domains D1-D6, gates, ASK/REFLECT outputs, decidable tags) are domain modelling; NEW is only the ToS reasoning-pipeline schema (the D1-D6 + gates + ASK/REFLECT record types), 0 axioms.
- **Tags.** reasoning-pipeline, domain-types, schema, well-formedness, new-framing

**Lemmas (54):**

| name | kind | role |
|---|---|---|
| `ElemLevel` | Inductive |  |
| `ERR_Element/Role/Rule/Status/D1..D6_Output/GateVerdict/ASK/REFLECT records` | Definition | типы данных конвейера D1-D6 |
| `RoleTag` | Inductive |  |
| `RuleSource` | Inductive |  |
| `ERR_Dependency` | Record |  |
| `StatusTag` | Inductive |  |
| `D6_ASK_Output` | Record |  |
| `CertaintyDegree` | Inductive |  |
| `QuickGate` | Record |  |
| `ERR_ChainCheck` | Record |  |
| `DomainQuality` | Record |  |
| `ReturnType` | Inductive |  |
| `ReturnAssessment` | Record |  |
| `BoundaryAudit` | Record |  |
| `D6_REFLECT_Full` | Record |  |
| `ConspectusEntry` | Record |  |
| `TeamLeadState` | Record |  |
| `PipelineExecution` | Record |  |
| `elemlevel_eq_dec/roletag_eq_dec/.../gate_well_formed/reflect_well_formed/pipeline_well_formed` | Lemma/Definition | ★ разрешимое равенство тегов; well-formedness конвейера |
| `rulesource_eq_dec` | Lemma |  |
| `statustag_eq_dec` | Lemma |  |
| `certaintydegree_eq_dec` | Lemma |  |
| `gateverdict_eq_dec` | Lemma |  |
| `returntype_eq_dec` | Lemma |  |
| `count_nonzero` | Definition |  |
| `reflect_class_ii_count` | Definition |  |
| `extract_d1` | Definition |  |
| `extract_d2` | Definition |  |
| `extract_d3` | Definition |  |
| `extract_d4` | Definition |  |
| `gate_at_position` | Definition |  |
| `ask_erfragte_specified` | Definition |  |
| `ask_composition_valid` | Definition |  |
| `pipeline_consistent` | Definition |  |
| `forallb_In` | Lemma |  |
| `ask_has_erfragte` | Lemma |  |
| `ask_composition_sound` | Lemma |  |
| `consistent_d5_has_d1` | Lemma |  |
| `consistent_d5_has_d2` | Lemma |  |
| `consistent_d5_has_d3` | Lemma |  |
| `consistent_d5_has_d4` | Lemma |  |
| `gate_pass_requires_all` | Lemma |  |
| `gate_iterate_has_feedback` | Lemma |  |
| `reflect_has_class_i` | Lemma |  |
| `reflect_has_class_ii` | Lemma |  |
| `reflect_return_valid` | Lemma |  |
| `reflect_limitations_specific` | Lemma |  |
| `reflect_confidence_has_reason` | Lemma |  |
| `reflect_expanding_is_paradigm_shift` | Lemma |  |
| `pipeline_has_ask` | Lemma |  |
| `pipeline_has_all_gates` | Lemma |  |
| `pipeline_has_reflect` | Lemma |  |
| `pipeline_control_points` | Lemma |  |
| `pipeline_complete` | Lemma |  |

**Key lemmas (deep):**

- **`pipeline_well_formed`** - Well-formedness конвейера рассуждения (все D1-D6, gates, ASK, REFLECT присутствуют и согласованы) как разрешимый предикат над схемой. Element-сторона ветви Architecture_of_Reasoning: структура рассуждения формализована как проверяемая запись. _(pipeline, well-formedness, reasoning-schema)_

**Uniqueness - score 2 (new-framing).** Схема конвейера рассуждения D1-D6 (gates/ASK/REFLECT) как разрешимые типы данных + well-formedness — формализация структуры рассуждения (Architecture_of_Reasoning).
> _Caveat:_ Моделирование данных стандартно; ново — формализация конкретной D1-D6 методологии рассуждения, не новая теория.

---

## #127 - `src/DomainValidation.v` - score 2 (new-framing)

**Domain validation: the cumulative D1->D6 pipeline checks**

- **Topic.** Boolean validators for D1-D6, the cumulative implications (D2=>D1, ..., D5=>D4), gate passing, ASK/REFLECT validation, pipeline implies ASK/gates/REFLECT, and lemmas catching empty elements / no challenge / no chain.
- **Role.** Reasoning-architecture pipeline validation. Imports DomainTypes. By the code on 2026-12-26: imports DomainTypes.
- **Counts.** Qed 32 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Bool.Bool; ToS: DomainTypes
- **E/R/R.** _Elements:_ валидаторы D1-D6; gates; цепь. _Roles:_ валидация как роль (каждый этап требует предыдущего); ловля ошибок. _Rules:_ validate_d2_implies_d1...d5_implies_d4; pipeline_implies_ask/gates/reflect. _P4:_ валидация конвейера КУМУЛЯТИВНА и разрешима (Element): каждый этап требует предыдущего; ошибки (пустые элементы/нет цепи) ловятся.
- **Classical counterpart.** Validating a staged pipeline (each stage requires the previous; gates; catches missing fields) is domain logic; NEW is only the ToS reasoning-pipeline validation: D2 requires D1, ..., D6 requires D5, gates, and the cumulative pipeline validity, with caught-error lemmas.
- **Tags.** reasoning-pipeline, validation, cumulative, new-framing

**Lemmas (25):**

| name | kind | role |
|---|---|---|
| `reaches` | Fixpoint |  |
| `is_acyclic_bool` | Definition |  |
| `err_well_formed_bool` | Definition |  |
| `validate_d1..d5_bool/gate/ask/reflect/pipeline_bool` | Definition | булевы валидаторы этапов |
| `andb_false_right` | Lemma |  |
| `validate_d1_has_elements` | Lemma |  |
| `validate_d1_has_challenge` | Lemma |  |
| `validate_d1_acyclic` | Lemma |  |
| `validate_d2_implies_d1/d3_implies_d2/d4_implies_d3/d5_implies_d4/gate_pass_all_four/validation_cumulative` | Lemma | ★ кумулятивная валидация (этап требует предыдущего) |
| `validate_d2_equivocation` | Lemma |  |
| `validate_d3_objectivity` | Lemma |  |
| `validate_d3_has_criteria` | Lemma |  |
| `validate_d4_has_comparisons` | Lemma |  |
| `validate_d5_has_chain` | Lemma |  |
| `validate_d5_direction` | Lemma |  |
| `ask_erfragte_valid` | Lemma |  |
| `ask_has_sub_questions` | Lemma |  |
| `reflect_class_i_valid` | Lemma |  |
| `reflect_class_ii_valid` | Lemma |  |
| `reflect_err_chain_valid` | Lemma |  |
| `reflect_limitations_valid` | Lemma |  |
| `pipeline_implies_ask/gates/reflect/controls/catches_empty_elements/no_challenge/no_chain` | Lemma | ★ конвейер ⟹ ASK/gates/REFLECT; ловля ошибок |
| `catches_no_equivocation` | Lemma |  |
| `catches_no_objectivity` | Lemma |  |
| `catches_no_erfragte` | Lemma |  |

**Key lemmas (deep):**

- **`validation_cumulative`** - Валидация конвейера рассуждения КУМУЛЯТИВНА: D5⟹D4⟹...⟹D1, плюс gates/ASK/REFLECT — каждый этап требует корректности предыдущего. catches_* ловят конкретные дефекты (пустые элементы, нет вызова, нет цепи). Element-сторона: методология рассуждения как проверяемый разрешимый протокол. _(validation, cumulative, pipeline)_

**Uniqueness - score 2 (new-framing).** Кумулятивная валидация конвейера рассуждения D1->D6 (каждый этап требует предыдущего, gates, ловля дефектов) — методология рассуждения как разрешимый протокол.
> _Caveat:_ Валидация пайплайна — обычная доменная логика; ново — формализация конкретной D1-D6 методологии (Architecture_of_Reasoning).

---

## #130 - `src/ErasureTheory.v` - score 2 (new-framing)

**Erasure theory: E/R/R relevance (Elements/Rules runtime, Roles compile-only)**

- **Topic.** A relevance annotation (runtime/compile), the default E/R/R relevance (elements/rules runtime, roles compile-only), erase, erasure preserving runtime and removing compile-only, idempotence, and a length bound.
- **Role.** Type-theory (erasure/extraction). Imports Core_ERR.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat, micromega.Lia, Bool.Bool; ToS: TheoryOfSystems_Core_ERR; ToS: Roles
- **E/R/R.** _Elements:_ аннотированные компоненты; релевантность (runtime/compile). _Roles:_ ★ Элементы/Правила = runtime, Роли = compile-only (E/R/R erasure). _Rules:_ erase удаляет compile-only, сохраняет runtime; идемпотентна. _P4:_ стирание сохраняет поведение (runtime), убирает только compile-only Роли — E/R/R-релевантность как дисциплина извлечения.
- **Classical counterpart.** Erasure of compile-time-only (irrelevant) annotations preserving runtime behaviour, idempotent, is standard in dependently-typed/irrelevance settings; NEW is only the E/R/R relevance assignment: Elements/Rules are runtime, Roles compile-only, erasure preserves runtime.
- **Tags.** erasure, relevance, ERR, extraction, new-framing
- **Notes.** PowerShell flagged Adm=1 but it is a comment mention; actual Admitted = 0.

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `Relevance/relevance_dec/AnnotatedComponent/default_relevance/is_runtime/erase` | Inductive/Lemma/Record/Definition | релевантность и стирание |
| `relevance_eqb` | Definition |  |
| `annotated_component_dec` | Lemma |  |
| `erase_empty` | Lemma |  |
| `erase_singleton_runtime` | Lemma |  |
| `erase_singleton_compile` | Lemma |  |
| `is_runtime_iff` | Lemma |  |
| `elements_always_runtime/roles_always_compile/rules_always_runtime/erasure_preserves_runtime` | Lemma | ★ E/R/R-релевантность: Роли стираемы, Элементы/Правила — нет |
| `erasure_removes_compile_only/idempotent/runtime_subset_of_full/default_role_erased` | Lemma | стирание идемпотентно, убирает Роли |
| `erasure_preserves_length_bound` | Lemma |  |
| `annotate_default` | Definition |  |
| `default_element_survives` | Lemma |  |

**Key lemmas (deep):**

- **`erasure_preserves_runtime`** - Стирание сохраняет runtime-поведение, убирая compile-only компоненты — с E/R/R-релевантностью: Элементы и Правила runtime, РОЛИ compile-only (стираемы). Element-сторона извлечения: Роли (WHY) не нужны во время выполнения, в отличие от Элементов (WHAT) и Правил (HOW). Связь с extraction/Regulus. _(erasure, relevance, ERR, extraction)_

**Uniqueness - score 2 (new-framing).** Теория стирания с E/R/R-релевантностью: Элементы/Правила runtime, Роли compile-only (стираемы), стирание идемпотентно сохраняет поведение.
> _Caveat:_ Стирание нерелевантного стандартно; ново — привязка релевантности к триаде E/R/R (Роли стираемы). Слово 'Admitted' в комментарии (0 реальных).

---

## #131 - `src/ERR_Categorical.v` - score 3 (new-framing)

**ERR categorically: the Elements functor, P3 strictly stronger than iso**

- **Topic.** Elements as objects, morphisms as structure-preserving, P3_eq implies iso but iso does NOT imply P3, the faithful ElementsFunctor preserving/reflecting iso, the categorical P3-separation, and the err decomposition.
- **Role.** Category-of-systems core (P3 categorical separation). Imports Core_ERR/SystemCategory.
- **Counts.** Qed 24 / Admitted 0 / axioms 0
- **Imports.** ToS: TheoryOfSystems_Core_ERR; ToS: SystemMorphism; ToS: UniversePolymorphism; ToS: Roles; ToS: IntensionalIdentity; ToS: stdlib.Category; ToS: stdlib.Functor; ToS: SystemCategory; ToS: LevelFunctors
- **E/R/R.** _Elements:_ элементы как объекты; морфизмы, сохраняющие структуру. _Roles:_ ElementsFunctor как роль-вложение; P3-сепарация категориально. _Rules:_ P3_eq ⟹ iso, но iso ⇏ P3 (P3 строго сильнее). _P4:_ P3 строго сильнее изоморфизма — категориальное выражение интенсиональности: одинаковая структура (iso) не делает системы P3-равными.
- **Classical counterpart.** The category of elements / a faithful forgetful functor and iso-implies-equal-up-to-iso are standard category theory; NEW is only the P3 separation as a categorical statement: iso does NOT imply P3-equality (the Elements functor is faithful but P3 is strictly stronger than iso).
- **Tags.** category, P3, elements-functor, separation, new-framing

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `elements_are_objects/morphisms_are_structure_preserving/P3_eq_implies_iso/iso_implies_predicate_equiv/P3_strictly_stronger_than_iso` | Lemma/Theorem | ★ P3 строго сильнее изоморфизма |
| `ElementsFunctor/_obj/_mor/_faithful/_preserves_iso/iso_not_implies_P3/P3_separation_categorical` | Definition/Lemma/Theorem | ★ верный Elements-функтор; категориальная P3-сепарация |
| `iso_preserves_criterion_domain` | Theorem |  |
| `P3_eq_implies_criterion_eq` | Lemma |  |
| `criterion_diff_implies_not_P3` | Lemma |  |
| `embed_preserves_criterion*/embed_preserves_iso_categorical/reflects_iso/preserves_initial/err_decomposition` | Lemma/Theorem | вложение сохраняет/отражает критерий и изо; E/R/R-декомпозиция |
| `well_formed_iso_invariant` | Theorem |  |
| `morphism_respects_predicate` | Theorem |  |
| `position_bound_not_iso_invariant` | Theorem |  |
| `iso_gives_element_bijection` | Theorem |  |

**Key lemmas (deep):**

- **`P3_separation_categorical`** - P3-сепарация как категориальное утверждение: изоморфизм систем НЕ влечёт P3-равенства (P3 строго сильнее iso), хотя ElementsFunctor верен. Категориальная форма интенсиональности IntensionalIdentity — одинаковая структура не есть тождество критерия. _(P3, categorical, faithful-functor, separation)_

**Uniqueness - score 3 (new-framing).** Категориальная P3-сепарация: P3 строго сильнее изоморфизма (iso ⇏ P3), верный ElementsFunctor — интенсиональность ToS на языке теории категорий.
> _Caveat:_ Категория элементов и верные функторы стандартны; вклад — постановка P3-интенсиональности как категориальной сепарации, не новая категорная теорема.

---

## #134 - `src/Evaluator.v` - score 2 (methods)

**Safe evaluator: type-check then evaluate, verified end-to-end**

- **Topic.** safe_eval (typecheck then eval), result classification (value/partial/error), soundness, safety, determinism, the verified_pipeline (typecheck => preservation + progress), and the annotated safe_eval_ann.
- **Role.** Type-theory (verified evaluation pipeline). Combines TypeChecker + Reduction. Imports both. June 2026 wave-4 tail: safe_eval_terminates -> None-or-Some dichotomy; verified_pipeline_terminates -> valuehood decidability (both were vacuous exists r, _ = r).
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, Lists.List; ToS: TheoryOfSystems_Core_ERR; ToS: UniversePolymorphism; ToS: Expressions; ToS: Reduction; ToS: Typing_Expr; ToS: SubjectReduction; ToS: Progress; ToS: TypeSafety; ToS: TypeChecker
- **E/R/R.** _Elements:_ safe_eval (проверка+вычисление); классификация результата. _Roles:_ верифицированный конвейер как роль (проверка ⟹ безопасное вычисление). _Rules:_ safe_eval_sound/safe; verified_pipeline; classify (value/partial/error). _P4:_ проверка типа ⟹ безопасное финитное вычисление (Element): verified_pipeline даёт preservation+progress end-to-end.
- **Classical counterpart.** A safe evaluator that type-checks then evaluates, sound and progress-respecting, is the standard 'verified pipeline'; NEW: nothing -- safe_eval combining the ToS checker and fuel evaluator with end-to-end soundness.
- **Tags.** evaluator, verified-pipeline, safe-eval, type-theory, methods

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `safe_eval/typecheck_and_eval/classify_eval/safe_eval_sound/safe/terminates/deterministic` | Definition/Theorem | ★ безопасный вычислитель (sound, финитен) |
| `EvalResult` | Inductive |  |
| `typecheck_and_eval_sound` | Theorem |  |
| `classify_value_correct` | Theorem |  |
| `classify_partial_correct` | Theorem |  |
| `classify_error_correct` | Theorem |  |
| `classify_deterministic` | Theorem |  |
| `verified_pipeline/terminates/deterministic/typecheck_implies_progress/type_safety` | Theorem | ★ верифицированный конвейер (проверка ⟹ progress+preservation) |
| `typecheck_eval_progress` | Theorem |  |
| `safe_eval_ann/sound/safe/multi_step_type_preservation` | Definition/Theorem | аннотированный safe_eval |
| `typecheck_ann_eval_sound` | Theorem |  |
| `eval_value_fixed` | Theorem |  |

**Key lemmas (deep):**

- **`verified_pipeline`** - Верифицированный конвейер: typecheck OK ⟹ eval сохраняет тип и прогрессирует (preservation+progress end-to-end). Element-сторона: проверка типа ГАРАНТИРУЕТ безопасное финитное вычисление; safe_eval классифицирует результат (value/partial/error). Мост к AIInterface (безопасная генерация). _(verified-pipeline, safe-eval, end-to-end)_

**Uniqueness - score 2 (methods).** Безопасный вычислитель ToS-языка (typecheck+eval, sound, верифицированный конвейер с preservation+progress end-to-end).
> _Caveat:_ Verified evaluation pipeline стандартен; вклад — ToS-инстанс, основа безопасной AI-генерации.

---

## #135 - `src/EVT_ERR.v` - score 2 (methods)

**EVT by grid argmax-by-VALUE (superseded by EVT_idx)**

- **Topic.** Grid maximization by max-of-values (max_list/argmax_on_grid), the sup process, and EVT_complete -- the value-based approach later replaced by index-based argmax to avoid Qeq.
- **Role.** EVT (value-based, deprecated path). Decision-log 2026-01-18: superseded by EVT_idx. By the code on 2026-12-26: imports ToS_Axioms.
- **Counts.** Qed 36 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lia, ZArith, PeanoNat, PArith.Pnat, List; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ сетка; максимум по ЗНАЧЕНИЮ (Q). _Roles:_ argmax по значению как роль (исторический путь). _Rules:_ max_list/argmax_on_grid; sup_process. _P4:_ EVT по значению; ЗАМЕНЁН argmax-by-index из-за Qeq-vs-Leibniz (== не рефлексивно для выбора).
- **Classical counterpart.** The extreme value theorem approximated on a grid is classical; NEW: nothing -- a value-based argmax version SUPERSEDED by EVT_idx (the Qeq-vs-Leibniz obstruction is why argmax-by-index was adopted).
- **Tags.** EVT, argmax-by-value, superseded, methods
- **Notes.** Superseded by EVT_idx (argmax-by-index) per Decision Log 2026-01-18 (Qeq vs Leibniz). Dec 2026: the aborted attempt max_list_attained is removed from the file (decision 550-B of 2026-12-23); a note with the reason stands in its place; earlier mentions of Abort in this record describe the state before that.

**Lemmas (43):**

| name | kind | role |
|---|---|---|
| `ContinuousFunction` | Definition |  |
| `RealProcess` | Definition |  |
| `is_Cauchy` | Definition |  |
| `uniformly_continuous_on` | Definition |  |
| `grid_point/grid_list/argmax_list/argmax_on_grid/max_list/max_on_grid/sup_process` | Definition/Fixpoint | сетка и argmax по значению |
| `grid_list_aux` | Fixpoint |  |
| `argmax_process` | Definition |  |
| `grid_point_0` | Lemma |  |
| `grid_point_n` | Lemma |  |
| `grid_point_in_interval` | Lemma |  |
| `grid_spacing_alt` | Lemma |  |
| `grid_spacing` | Lemma |  |
| `grid_point_in_aux` | Lemma |  |
| `grid_point_in_list` | Lemma |  |
| `argmax_in_list` | Lemma |  |
| `argmax_is_max/max_list_attained_classical/max_on_grid_attained/f_bounded_by_grid_max` | Lemma | ★ максимум сетки достигается (по значению) |
| `max_list_elem_le` | Lemma |  |
| `max_list_le_bound` | Lemma |  |
| `f_argmax_eq_max_list` | Lemma |  |
| `grid_list_aux_in_interval` | Lemma |  |
| `grid_list_in_interval` | Lemma |  |
| `argmax_in_interval` | Lemma |  |
| `grid_point_n_is_b` | Lemma |  |
| `grid_point_mono` | Lemma |  |
| `x_between_aux` | Lemma |  |
| `x_between_grid_points` | Lemma |  |
| `near_grid_point` | Lemma |  |
| `pow2` | Fixpoint |  |
| `Qpow2` | Definition |  |
| `pow2_unbounded` | Lemma |  |
| `Archimedean_nat` | Theorem |  |
| `Qlt_minus_pos` | Lemma |  |
| `max_list_upper` | Lemma |  |
| `max_list_in_or_default` | Lemma |  |
| `max_list_in_when_default_in` | Lemma |  |
| `max_list_ge_default` | Lemma |  |
| `grid_value_le_max` | Lemma |  |
| `Qdiv_le_compat_l` | Lemma |  |
| `Qabs_small_eq_zero` | Lemma |  |
| `uc_implies_proper` | Lemma |  |
| `sup_process_is_Cauchy/EVT_complete` | Theorem | ★ EVT по значению (sup Cauchy) |
| `process_le` | Definition |  |
| `apply_f` | Definition |  |

**Key lemmas (deep):**

- **`EVT_complete`** - EVT через argmax по ЗНАЧЕНИЮ — работает, но ИСТОРИЧЕСКИ ЗАМЕНЁН индексной формой (EVT_idx): Qeq (==) не рефлексивно по Leibniz, что затрудняло выбор максимума по значению. Документирует дизайн-решение «ищи позицию, не значение» (decision-log). _(EVT, argmax-by-value, superseded)_

**Uniqueness - score 2 (methods).** EVT через argmax по значению над Q — рабочий, но замещённый путь (индексный надёжнее из-за Qeq-vs-Leibniz).
> _Caveat:_ EVT-аппроксимация стандартна; СУПЕРСЕДЕД EVT_idx (decision-log 2026-01-18). Ценность — контекст дизайн-решения вены B.

---

## #136 - `src/EVT_idx.v` - score 4 (synthesis+observation)

**EVT by argmax-by-INDEX: deterministic max selection dodging Qeq (vein B)**

- **Topic.** A grid over [a,b], find_max_idx (argmax by nat index, not Q value), proven to maximize and within bound, the sup process Cauchy, x_between_grid_points (the grid cell is found by computation), and EVT_strong_process -- the grid maximizer as a process.
- **Role.** Vein B FLAGSHIP (argmax-by-index, 0-axiom core). Defines grid_point/argmax_idx. The Qeq-vs-Leibniz avoidance. The whole chain is axiom-free since November 2026.
- **Counts.** Qed 43 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lia, ZArith, PeanoNat, List; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ сетка grid_point над [a,b]; индексы (nat) максимума. _Roles:_ argmax-по-ИНДЕКСУ как роль селекции (позиция, не значение); sup как процесс. _Rules:_ find_max_idx ищет ПОЗИЦИЮ max (nat) ⟹ выбор по Leibniz-reflexivity, минуя Qeq. _P4:_ ★ выбор максимума ДЕТЕРМИНИРОВАН по индексу (nat), не по значению (Q): «ищи позицию, не значение» обходит Qeq-vs-Leibniz препятствие — селекция правилом без AC (вена B); клетку сетки находит вычисление, вся цепочка без аксиом.
- **Classical counterpart.** The extreme value theorem (a continuous function on a compact attains its max) is classical and over Q must be approximated; NEW is the argmax-BY-INDEX device: seek the POSITION of the grid-max (a nat) not its value (a Q), so the max is selected by Leibniz-equality reflexivity, dodging the Qeq-vs-Leibniz obstruction -- a deterministic no-AC selection (vein B).
- **Tags.** EVT, argmax-by-index, vein-B, deterministic, qeq-avoidance, flagship

**Lemmas (27):**

| name | kind | role |
|---|---|---|
| `ContinuousFunction` | Definition |  |
| `RealProcess` | Definition |  |
| `is_Cauchy` | Definition |  |
| `grid_point/grid_list/uniformly_continuous_on/find_max_idx_acc/argmax_idx/max_on_grid/sup_process` | Definition/Fixpoint | ★ сетка и argmax по индексу |
| `grid_list_aux` | Fixpoint |  |
| `is_max_in_prefix` | Definition |  |
| `find_max_idx_acc_invariant/bound/argmax_idx_bound/maximizes/max_on_grid_attained/grid_value_le_max` | Lemma/Theorem | ★ argmax-индекс достигает максимума сетки |
| `grid_point_0` | Lemma |  |
| `grid_point_in_interval/n_is_b/pow2_unbounded/Archimedean_nat/sup_process_is_Cauchy/argmax_process/max_is_f_of_argmax` | Lemma/Theorem/Definition | сетка в интервале; sup-процесс Cauchy |
| `grid_point_in_aux` | Lemma |  |
| `grid_point_in_list` | Lemma |  |
| `grid_list_aux_in_interval` | Lemma |  |
| `grid_list_in_interval` | Lemma |  |
| `pow2` | Fixpoint |  |
| `grid_spacing_alt` | Lemma |  |
| `grid_spacing` | Lemma |  |
| `x_between_aux` | Lemma |  |
| `argmax_on_grid` | Definition |  |
| `argmax_in_interval` | Lemma |  |
| `EVT_idx_majorant` | Theorem |  |
| `x_between_grid_points/near_grid_point/EVT_strong_process` | Lemma/Theorem | ★ EVT как процесс (без аксиом) |
| `Qdiv_le_compat_l` | Lemma |  |
| `f_bounded_by_grid_max` | Lemma |  |
| `Qlt_minus_pos` | Lemma |  |
| `find_max_idx_acc_first/argmax_idx_first/argmax_idx_is_first_max/argmax_idx_const` | Lemma/Theorem/Corollary | позиция максимума — первая из наибольших: до неё значения строго меньше; при равных значениях возвращается позиция 0 |
| `grid_list_aux_length/grid_list_aux_nth/grid_list_length/grid_list_nth/argmax_idx_grid_bound/argmax_on_grid_is_grid_point/argmax_on_grid_first/argmax_on_grid_const` | Lemma/Theorem/Corollary | сетка хранится от a к b: позиция k списка — узел k; максимум на сетке берётся в первом от a узле с наибольшим значением |
| `argmax_first_of_equal/argmax_first_of_two_peaks/argmax_first_of_plateau` | Example | три вычисленных случая: равные значения, два разнесённых пика, плато |

**Key lemmas (deep):**

- **`argmax_idx_maximizes`** - Максимум на сетке выбран по ИНДЕКСУ (nat-позиция), а не по значению (Q): find_max_idx возвращает первую позицию с максимальным значением, и доказательство закрывается Leibniz-reflexivity по nat — обходя нерефлексивность Qeq (== vs =). Это ядро вены B: детерминированная селекция без AC, «ищи позицию, не значение». Дизайн-решение проекта (decision-log 2026-01-18). _(argmax-by-index, qeq-avoidance, vein-B, deterministic)_
- **`EVT_strong_process`** - EVT как процесс: grid-максимизатор уточняется по сетке, sup_process Cauchy. Клетку сетки, в которой лежит точка, находит вычисление (x_between_grid_points), поэтому и выбор максимума, и переход между узлами сделаны без аксиом. _(EVT, process, honest-cost)_

**Uniqueness - score 4 (synthesis+observation).** EVT через argmax-по-ИНДЕКСУ: выбор максимума по nat-позиции (не Q-значению) закрывается Leibniz-reflexivity, обходя Qeq-vs-Leibniz — детерминированная no-AC селекция (вена B); вся цепочка без аксиом.
> _Caveat:_ Сеточная аппроксимация EVT стандартна; уникальность — в argmax-by-index приёме (позиция, не значение) как чистом образце детерминированной селекции вены B, не в теореме.

---

## #149 - `src/Expressions.v` - score 2 (methods)

**The ToS language: expression syntax, values, shift/subst**

- **Topic.** The Expr syntax (var/lam/app/pair/fst/snd/const/system/elem/observe/resolve), is_value, an expr_size with subterm-smaller lemmas, shift and subst, decidable equality, and size-based induction.
- **Role.** Type-theory core (the language's syntax). Defines Expr/step prerequisites. June 2026 wave-4 tail: expr_finite was the vacuous exists n, expr_size e = n -> successor form expr_size e = S n (via expr_size_positive). By the code on 2026-12-26: imports TheoryOfSystems_Core_ERR and UniversePolymorphism.
- **Counts.** Qed 28 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, micromega.Lia, Lists.List; ToS: TheoryOfSystems_Core_ERR; ToS: UniversePolymorphism
- **E/R/R.** _Elements:_ выражения Expr (var/lam/app/pair/system/elem/observe). _Roles:_ значения is_value; размер как фундированная мера. _Rules:_ shift/subst; expr_size; subterm strictly smaller. _P4:_ термы конечны (expr_finite); размер фундирован ⟹ индукция по подтермам; синтаксис ToS-языка.
- **Classical counterpart.** A lambda-calculus-style expression syntax with values, a size measure, shift/subst and decidable equality is standard PL metatheory; NEW: nothing -- the ToS language term syntax (with system/elem/observe/resolve) and well-founded subterm-size.
- **Tags.** syntax, expressions, type-theory, well-founded, methods

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `Var` | Definition |  |
| `Expr/is_value/expr_size/shift/subst/expr_eq_dec/is_value_dec` | Inductive/Fixpoint/Lemma | синтаксис, значения, shift/subst |
| `value_not_var` | Lemma |  |
| `value_not_app` | Lemma |  |
| `value_not_fst` | Lemma |  |
| `value_not_snd` | Lemma |  |
| `value_not_elem` | Lemma |  |
| `value_not_observe` | Lemma |  |
| `expr_size_positive` | Lemma |  |
| `app_fun_smaller/arg_smaller/lam_body_smaller/pair_fst_smaller/resolve_subterm_smaller` | Lemma | ★ подтермы строго меньше (фундированность) |
| `pair_snd_smaller` | Lemma |  |
| `fst_subterm_smaller` | Lemma |  |
| `snd_subterm_smaller` | Lemma |  |
| `elem_subterm_smaller` | Lemma |  |
| `subst_const/system/pair/app/expr_finite/induction_size/lam_is_value/system_is_value` | Lemma | подстановка; индукция по размеру |
| `value_const_inv` | Lemma |  |
| `shift_zero_var` | Lemma |  |
| `shift_preserves_size` | Lemma |  |

**Key lemmas (deep):**

- **`expr_finite`** - Термы ToS-языка конечны, размер фундирован (подтермы строго меньше) — основа индукции по структуре для всей метатеории (reduction, typing, safety). Element-сторона: синтаксис конечно-актуален (P4), включая системо-специфичные конструкции (system/elem/observe/resolve). _(syntax, well-founded, subterm-size)_

**Uniqueness - score 2 (methods).** Синтаксис ToS-языка (Expr с system/elem/observe/resolve, значения, shift/subst, фундированный размер) — основа верифицированной метатеории.
> _Caveat:_ Синтаксис лямбда-исчисления стандартен; вклад — ToS-специфичные конструкции + основа type-safety цепочки.

---

## #150 - `src/Extraction.v` - score 0 (infrastructure)

**Extraction directives (configuration only)**

- **Topic.** Coq extraction directives configuring OCaml output for the ToS language / certified gap modules. No theorems.
- **Role.** Build/extraction configuration. 0 Qed.
- **Counts.** Qed 0 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, List, PeanoNat, QArith, Qabs, ExtrOcamlBasic, ExtrOcamlNatInt, ExtrOcamlZInt; ToS: TheoryOfSystems_Core_ERR; ToS: Roles; ToS: IntensionalIdentity; ToS: ProcessGeneral
- **E/R/R.** _Elements:_ директивы извлечения. _Roles:_ конфигурация извлечения как роль инфраструктуры. _Rules:_ Extraction Language OCaml; inline-директивы. _P4:_ только конфигурация извлечения; 0 теорем (инфраструктура).
- **Classical counterpart.** Coq extraction directives (Extraction Language / inline directives) producing OCaml are routine tooling; NEW: nothing -- extraction configuration only (0 Qed).
- **Tags.** extraction, build, infrastructure

**Lemmas (1):**

| name | kind | role |
|---|---|---|
| `(extraction directives only)` | Directive | конфигурация вывода OCaml, без теорем |

**Key lemmas (deep):**


**Uniqueness - score 0 (infrastructure).** Директивы извлечения в OCaml (конфигурация, 0 теорем).
> _Caveat:_ Чистая инфраструктура сборки; не содержит результатов.

---

## #159 - `src/FixedPoint.v` - score 3 (synthesis+observation)

**Banach fixed point over Q: contraction iterates Cauchy, unique fixed point**

- **Topic.** is_contraction (rate 0<r<1), iterates staying in interval, the iterate difference geometric bound, iterates Cauchy (Banach), approximate/unique fixed point, fixed-point independence of start, and composition of contractions.
- **Role.** Convergence HUB (vein C). iterate_is_cauchy used by ReasoningConvergence/Regulus. By the code on 2026-12-26: imports CauchyReal, Completeness, MonotoneConvergence and SeriesConvergence.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat; ToS: CauchyReal; ToS: Completeness; ToS: MonotoneConvergence; ToS: SeriesConvergence
- **E/R/R.** _Elements:_ сжимающее отображение (rate 0<r<1); итераты. _Roles:_ неподвижная точка как role-limit процесса итераций; сжатие как роль. _Rules:_ \|f(x)−f(y)\|≤r\|x−y\|; итераты Cauchy с геом. скоростью; точка единственна. _P4:_ неподвижная точка = ПРЕДЕЛ процесса итераций (role-limit); каждая итерация актуальна (Element); скорость явная (геометрическая) — вена C, движок сходимости.
- **Classical counterpart.** The Banach fixed-point theorem (a contraction has a unique fixed point, geometric convergence) is classical; NEW is only the constructive Q form: contraction iterates are Cauchy with an explicit geometric rate, unique fixed point, composition of contractions -- the convergence hub.
- **Tags.** banach, fixed-point, contraction, convergence, vein-C, hub

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `Qmult_le_compat_l` | Lemma |  |
| `is_contraction/iterate/iterate_in_interval/iterate_contraction/step_shrink` | Definition/Fixpoint/Lemma | сжатие и его итераты |
| `iterate_shift` | Lemma |  |
| `qpow_le_mono` | Lemma |  |
| `Qabs_0` | Lemma |  |
| `iterate_diff_bound/iterate_is_cauchy/banach_fixed_point/approximate_fixed_point` | Lemma/Definition | ★ итераты Cauchy (Банах), неподвижная точка |
| `Qabs_minus_sym` | Lemma |  |
| `contraction_unique_fixed/fixed_point_independent/contraction_limit_in_interval/contraction_compose/iterate_is_contraction/geometric_ps_recurrence` | Lemma | ★ единственность, независимость от старта, композиция |
| `iterate_add` | Lemma |  |
| `contraction_monotone_iterate` | Lemma |  |
| `perturbed_iterate_bound` | Lemma |  |

**Key lemmas (deep):**

- **`iterate_is_cauchy`** - Итераты сжатия образуют Cauchy-процесс с ЯВНОЙ геометрической скоростью (Банах) — движок сходимости всего репо (ReasoningConvergence, GradientDescent, Picard, Regulus-мост). Element/role-limit: каждая итерация актуальна, неподвижная точка — предел процесса; скорость вычислима, не постулируется. _(banach, contraction, cauchy, convergence-hub)_
- **`fixed_point_independent`** - Неподвижная точка НЕ зависит от стартовой — единственность (contraction_unique_fixed) + независимость делают предел детерминированным. Перекликается с веной B: сходимость как правило, а не выбор. _(uniqueness, start-independent)_

**Uniqueness - score 3 (synthesis+observation).** Банах над Q: итераты сжатия Cauchy с явной геометрической скоростью, единственная стартонезависимая неподвижная точка, композиция сжатий — движок сходимости репо (вена C).
> _Caveat:_ Банах классичен; уникальность — в роли переиспользуемого 0-аксиомного движка сходимости с явными скоростями (ReasoningConvergence/Regulus/Picard/GD), не в теореме.

---

## #160 - `src/FormationRules.v` - score 2 (new-framing)

**Formation rules: Pi/Sigma/layer formation tied to P1/P4**

- **Topic.** System formation with a P1 check and an L4 role principle, Pi/Sigma formation, application/pairing/projection rules, P4 observe (no collect), layer formation/projection, the L5 resolve rule, weakening and substitution typing.
- **Role.** Type-theory (formation rules). Imports Core_ERR.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat, micromega.Lia; ToS: TheoryOfSystems_Core_ERR; ToS: UniversePolymorphism; ToS: IntensionalIdentity; ToS: Judgments; ToS: DependentSystems; ToS: L5Resolution; ToS: InfoLayer; ToS: CoinductiveSystems
- **E/R/R.** _Elements:_ правила формации конструкторов (Pi/Sigma/layer). _Roles:_ формация как роль построения типов; связана с P1/P4. _Rules:_ sys_form с p1_check; pi/sigma_form; p4_observe/no_collect; l5_res_rule. _P4:_ ★ формация уважает P1 (нет самочленства) и P4 (observe, НЕ collect — нельзя собрать в завершённый объект); L5-резолв как правило.
- **Classical counterpart.** Formation rules for type constructors (Pi/Sigma/application/projection), weakening and substitution typing are standard; NEW: nothing -- the ToS formation rules tying constructor formation to P1/P4 and the L5 resolve rule.
- **Tags.** formation, P1, P4, type-theory, new-framing

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `sys_form/p1_check/l4_role_principle/pi_form/sigma_form/pi_app_rule/sigma_pair_rule` | Lemma | ★ правила формации (Pi/Sigma) с p1_check |
| `wf4_check` | Lemma |  |
| `sigma_proj_fst_rule` | Lemma |  |
| `sigma_proj_snd_rule` | Lemma |  |
| `p4_observe/p4_no_collect/layer_form/l5_res_rule/weakening/substitution_type` | Lemma | ★ P4: observe не collect; L5-резолв |
| `layer_project_rule` | Lemma |  |
| `formation_preserves_equiv` | Lemma |  |

**Key lemmas (deep):**

- **`p4_no_collect`** - Правило формации p4_no_collect: можно НАБЛЮДАТЬ (observe) процесс, но НЕЛЬЗЯ собрать его в завершённый объект (collect) — P4 как синтаксическое правило формации. Element-сторона: типы строятся с уважением к P1/P4, реификация процесса в объект запрещена на уровне формации. _(formation, P4, observe-not-collect)_

**Uniqueness - score 2 (new-framing).** Правила формации, привязанные к P1/P4 (sys_form с p1_check, p4_observe-not-collect, L5-резолв) — типовая дисциплина E/R/R.
> _Caveat:_ Правила формации стандартны; ново — привязка к P1/P4 (observe-not-collect как правило), не новая теория типов.

---

## #547 - `src/GradientDescent.v` - score 2 (methods)

**Gradient descent over Q: contraction convergence, optimal learning rate**

- **Topic.** A valid learning rate making the update a contraction, the error/weight/loss iterates Cauchy and converging (geometrically), the convergence rate, optimal-lr one-step, and cumulative error.
- **Role.** Optimization (convergence, vein C). Imports CauchyReal, RealField, MonotoneConvergence, PowerSeries and SeriesConvergence; FixedPoint is not imported, and Differentiation imports this file.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith; ToS: CauchyReal; ToS: RealField; ToS: MonotoneConvergence; ToS: SeriesConvergence; ToS: PowerSeries
- **E/R/R.** _Elements:_ веса, ошибка, потеря; learning rate. _Roles:_ градиентный шаг как сжатие (rate 1−eta); сходимость как role-limit. _Rules:_ valid_lr ⟹ contraction; gd_error_cauchy; optimal_lr. _P4:_ градиентный спуск = процесс сжатия (Element-итерации); сходимость к минимуму = role-limit с явной геом. скоростью (опирается на FixedPoint).
- **Classical counterpart.** Gradient descent convergence for a strongly-convex/quadratic loss via a contraction with rate 1-eta and a geometric error bound is classical; NEW: nothing -- a constructive Q form (the weight iterates Cauchy, loss vanishes, convergence rate, optimal learning rate).
- **Tags.** gradient-descent, optimization, contraction, convergence, methods

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `valid_lr/contraction/gd_error/weight/loss/contraction_abs_lt_1` | Definition/Fixpoint/Lemma | сжатие при валидном lr |
| `Qpow_square` | Lemma |  |
| `cauchy_scale_const` | Lemma |  |
| `gd_error_pow` | Lemma |  |
| `gd_error_abs` | Lemma |  |
| `gd_error_vanish` | Lemma |  |
| `gd_error_cauchy/weight_cauchy/converges/loss_decreasing/loss_converges_zero/convergence_rate` | Theorem/Lemma | ★ итерации Cauchy, потеря →0 геометрически |
| `gd_weight_eq` | Lemma |  |
| `gd_loss_nonneg` | Lemma |  |
| `gd_loss_as_pow` | Lemma |  |
| `optimal_lr_contraction/one_step/gd_cumulative_error` | Lemma | оптимальный learning rate |

**Key lemmas (deep):**

- **`gd_weight_converges`** - Веса градиентного спуска образуют Cauchy-процесс, сходящийся к минимуму с явной геометрической скоростью (через FixedPoint.iterate_is_cauchy: шаг = сжатие с rate 1−eta). Element/role-limit: оптимизация как процесс сжатия; потеря →0 вычислимо, не постулировано. _(gradient-descent, contraction, convergence)_

**Uniqueness - score 2 (methods).** Сходимость градиентного спуска над Q (шаг=сжатие, веса Cauchy, потеря →0 геометрически, оптимальный lr) через Banach-движок.
> _Caveat:_ Сходимость GD для сильно-выпуклой потери классична; вклад — конструктивное Q-исполнение на FixedPoint-движке.

---

## #550 - `src/HeineBorel_ERR.v` - score 3 (new-framing)

**Heine-Borel over Q by depth + Lebesgue number (honest non-compactness)**

- **Topic.** Open covers and uniform covers over Q, a halving HBState, ball-covers-small-interval, coverability concatenation, and Heine-Borel by depth / uniform given a Lebesgue number -- with the genuine Q-non-compactness acknowledged.
- **Role.** Analysis (Heine-Borel, honest ERR form). Pairs with analysis/HeineBorelComplete. By the code on 2026-12-26: imports ToS_Axioms.
- **Counts.** Qed 28 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, Qabs, Qfield, Lia, ZArith, Setoid, List, Lqa; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ открытые покрытия над Q; HBState; число Лебега. _Roles:_ компактность как role-limit ([0,1]∩Q НЕ компактно); число Лебега = честная гипотеза. _Rules:_ hb_step делит; ball_covers_small_interval; Heine_Borel_by_depth. _P4:_ [0,1]∩Q genuinely НЕ компактно (role-limit); конечное подпокрытие — Element только при числе Лебега; ранее 2 Admitted, закрыты гипотезой (не подделкой).
- **Classical counterpart.** Heine-Borel (finite subcover) is classical and FAILS for [0,1] over Q; NEW is only the honest depth/Lebesgue-number form: a finite subcover extracted by depth given a Lebesgue number, with [0,1] cap Q genuinely non-compact acknowledged (previously 2 Admitted, now closed by the hypothesis).
- **Tags.** heine-borel, compactness, lebesgue-number, honest-limitation, new-framing

**Lemmas (35):**

| name | kind | role |
|---|---|---|
| `RealProcess` | Definition |  |
| `is_Cauchy` | Definition |  |
| `in_interval` | Definition |  |
| `OpenCover/valid_cover/uniform_cover/covered_by/FiniteSubcover/has_lebesgue_number` | Definition | покрытия и число Лебега |
| `is_covered` | Fixpoint |  |
| `covers_interval` | Definition |  |
| `pow2` | Fixpoint |  |
| `Qpow2` | Definition |  |
| `Qpow2_pos` | Lemma |  |
| `Qpow2_nonzero` | Lemma |  |
| `HBState/hb_step/halves/hb_width/ball_covers_small_interval/coverable_concat/not_coverable_half` | Record/Definition/Lemma | ★ делящая машина, покрываемость по ширине |
| `hb_init` | Definition |  |
| `Qpow2_S` | Lemma |  |
| `Qabs_diff_le_width` | Lemma |  |
| `pow2_S_eq` | Lemma |  |
| `pow2_ge_Sn` | Lemma |  |
| `pow2_exceeds_pos` | Lemma |  |
| `pow2_eventually_large` | Lemma |  |
| `coverable` | Definition |  |
| `is_covered_app_l` | Lemma |  |
| `is_covered_app_r` | Lemma |  |
| `cover_concat` | Lemma |  |
| `Qabs_diff_le` | Lemma |  |
| `small_interval_coverable` | Lemma |  |
| `interval_width_pos` | Lemma |  |
| `div_half_pow2` | Lemma |  |
| `Heine_Borel_by_depth/uniform/Heine_Borel/lipschitz_implies_uniform` | Theorem/Lemma | ★ Гейне-Борель по глубине при числе Лебега |
| `ContinuousFunction` | Definition |  |
| `pointwise_continuous` | Definition |  |
| `continuous_on` | Definition |  |
| `uniformly_continuous_on` | Definition |  |
| `Qdiv_lt_0` | Lemma |  |
| `uniform_cover_has_lebesgue` | Lemma |  |
| `HB_lebesgue_by_depth` | Lemma |  |
| `Heine_Borel_lebesgue` | Theorem |  |

**Key lemmas (deep):**

- **`Heine_Borel`** - Гейне-Борель над Q ЧЕСТНО: конечное подпокрытие извлекается по глубине при гипотезе числа Лебега, потому что [0,1]∩Q genuinely НЕ компактно (нет R-полноты). Ранее имел 2 Admitted — закрыты ДОБАВЛЕНИЕМ гипотезы (число Лебега), а не подделкой. Образец честной работы с границей Q (CLAUDE.md invariant). _(heine-borel, lebesgue-number, honest-non-compactness)_

**Uniqueness - score 3 (new-framing).** Гейне-Борель над Q по глубине при гипотезе числа Лебега: [0,1]∩Q НЕ компактно (role-limit); 2 бывших Admitted закрыты честной гипотезой, не подделкой.
> _Caveat:_ Гейне-Борель классичен; вклад — честная локализация недостающей полноты (число Лебега) + закрытие Admitted гипотезой, не полный Гейне-Борель.

---

## #551 - `src/InductiveSystems.v` - score 2 (methods)

**Inductive systems: finitely-generated with a well-founded depth**

- **Topic.** FinitelyGenerated systems (nat/list/BTree) with a depth measure, depth = id/length, no infinite depth (well-founded), structural induction completeness, constructor disjointness, and base/step as elements.
- **Role.** Type-theory/systems (inductive). Defines FinitelyGenerated. Imports Core_ERR. June 2026 wave-4 tail: nat_no_infinite_depth was the vacuous exists k, nat_depth n = k -> zero-or-successor constructor dichotomy (genuine well-foundedness lives in nat_depth_pred_lt + induction completeness).
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat, micromega.Lia; ToS: TheoryOfSystems_Core_ERR
- **E/R/R.** _Elements:_ индуктивные системы (nat/list/BTree); их глубина. _Roles:_ FinitelyGenerated как роль (конечно-порождённость); глубина как мера. _Rules:_ nat_no_infinite_depth (фундированность); induction_complete; constructors_disjoint. _P4:_ индуктивные системы конечно-порождены и фундированы (нет бесконечной глубины) — P4-актуальность; база/шаг = элементы.
- **Classical counterpart.** Inductive types (nat, list, binary trees) with a depth measure, structural induction completeness and constructor disjointness are standard; NEW is only the ToS framing: FinitelyGenerated systems with depth, base=element / step=element, well-founded depth.
- **Tags.** inductive, finitely-generated, well-founded, type-theory, methods
- **Notes.** PowerShell flagged Adm=1 but it is a comment mention; actual Admitted = 0 (verified by ^Admitted. grep returning none).

**Lemmas (21):**

| name | kind | role |
|---|---|---|
| `FinitelyGenerated/nat_depth/nat_fg/nat_no_infinite_depth/nat_induction_complete/constructors_disjoint` | Record/Definition/Lemma | ★ nat: конечно-порождён, фундирован |
| `nat_finitely_generated` | Lemma |  |
| `nat_depth_eq_id` | Lemma |  |
| `nat_zero_depth_zero` | Lemma |  |
| `nat_succ_depth` | Lemma |  |
| `list_depth/fg/induction_complete/btree_depth/fg/induction_complete` | Definition/Lemma/Fixpoint | list/BTree аналогично |
| `list_finitely_generated` | Lemma |  |
| `list_depth_eq_length` | Lemma |  |
| `list_nil_depth_zero` | Lemma |  |
| `list_cons_depth` | Lemma |  |
| `list_constructors_disjoint` | Lemma |  |
| `BTree` | Inductive |  |
| `btree_finitely_generated` | Lemma |  |
| `btree_leaf_depth` | Lemma |  |
| `btree_node_depth` | Lemma |  |
| `base_case_is_element_nat/step_case_is_element_nat/nat_depth_pred_lt/btree_depth_left_lt` | Lemma | база/шаг — элементы; глубина убывает |
| `constructors_are_elements_nat` | Lemma |  |
| `list_depth_tail_lt` | Lemma |  |
| `btree_depth_right_lt` | Lemma |  |
| `nat_depth_zero_is_base` | Lemma |  |
| `btree_depth_zero_is_leaf` | Lemma |  |

**Key lemmas (deep):**

- **`nat_no_infinite_depth`** - Индуктивные системы фундированы: нет бесконечной глубины (nat/list/BTree) — P4-актуальность (конечно-порождённость). Структурная индукция полна, конструкторы дизъюнктны. Element-сторона: индуктивные типы как конечно-порождённые ToS-системы. _(inductive, finitely-generated, well-founded)_

**Uniqueness - score 2 (methods).** Индуктивные системы как конечно-порождённые с фундированной глубиной (nat/list/BTree), полнота индукции, дизъюнктность конструкторов.
> _Caveat:_ Индуктивные типы — стандарт; вклад — встраивание в E/R/R как FinitelyGenerated. Слово 'Admitted' встречается в комментарии (0 реальных Admitted).

---

## #552 - `src/InfoLayer.v` - score 2 (new-framing)

**Information layers: one substrate, many layers, P3-separated**

- **Topic.** InfoLayer with layer equivalence, decidable membership, multi-layer elements, layer composition (commutative/associative/idempotent), and P3 separating same-substrate different-layer objects.
- **Role.** ToS information-layer modelling. Imports Core_ERR/IntensionalIdentity. By the code on 2026-12-26: imports IntensionalIdentity and TheoryOfSystems_Core_ERR.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Lia; ToS: TheoryOfSystems_Core_ERR; ToS: IntensionalIdentity
- **E/R/R.** _Elements:_ информационные слои над субстратом; объекты в слоях. _Roles:_ слой как роль организации информации; P3 разделяет слои. _Rules:_ compose_layers коммут./ассоц./идемпотентна; in_layer разрешим. _P4:_ один субстрат несёт МНОГО слоёв; P3 разделяет одинаковый-субстрат-разный-слой — интенсиональность на уровне информации.
- **Classical counterpart.** An information-layer view where one substrate carries multiple layers (with composition, decidable membership, P3 separation) is a modelling choice; NEW is only the ToS framing: layers over a substrate with P3 separating same-substrate different-layer objects.
- **Tags.** info-layer, P3, substrate, new-framing

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `InfoLayer/layer_equiv/in_layer/decidable/element_multi_layer/compose_layers` | Record/Definition/Theorem | слои, членство разрешимо, композиция |
| `layer_equiv_refl` | Lemma |  |
| `layer_equiv_sym` | Lemma |  |
| `layer_equiv_trans` | Lemma |  |
| `layer_P3_distinct` | Theorem |  |
| `compose_in_layer_iff` | Theorem |  |
| `in_layer_compose_left` | Theorem |  |
| `in_layer_compose_right` | Theorem |  |
| `compose_layers_comm/assoc/idempotent/same_substrate_different_layers/P3_layers_separation` | Theorem | ★ P3 разделяет одинаковый субстрат / разные слои |
| `compose_layers_decidable` | Theorem |  |
| `LayeredObject` | Record |  |
| `layer_count_positive` | Theorem |  |
| `layer_all_L1` | Definition |  |
| `layer_all_L2` | Definition |  |
| `same_substrate_ext_equiv` | Theorem |  |

**Key lemmas (deep):**

- **`P3_layers_separation`** - P3 разделяет объекты с ОДИНАКОВЫМ субстратом, но разными информационными слоями — интенсиональность (IntensionalIdentity) на уровне информации. Element-сторона: один носитель несёт много слоёв, различимых критерием (слоем), не субстратом. _(info-layer, P3, separation)_

**Uniqueness - score 2 (new-framing).** Информационные слои над субстратом (композиция коммут./ассоц./идемпотентна, разрешимое членство) с P3-разделением одинаковый-субстрат/разный-слой.
> _Caveat:_ Слоистое моделирование информации — выбор модели; ново — привязка к P3-интенсиональности, не новая теория.

---

## #555 - `src/IntegralApplications.v` - score 2 (methods)

**Integration by parts over Q with error bounds**

- **Topic.** Product telescoping/decomposition, the increment-product bound, IBP (ftc_product / integration_by_parts) with bounds, and antiderivative uniqueness.
- **Role.** Calculus chain (IBP applications). By the code on 2026-12-26: imports CauchyReal, Differentiation, EVT_idx, MeanValueTheorem, RealField and RiemannIntegration.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith; ToS: CauchyReal; ToS: RealField; ToS: EVT_idx; ToS: Differentiation; ToS: MeanValueTheorem; ToS: RiemannIntegration
- **E/R/R.** _Elements:_ произведения функций; их приращения. _Roles:_ интегрирование по частям как роль (правило произведения для интегралов). _Rules:_ ftc_product; integration_by_parts с оценками; antiderivative_unique. _P4:_ IBP над Q в эпсилон-форме (Element); первообразная единственна с точностью до константы.
- **Classical counterpart.** Integration by parts and the antiderivative-uniqueness corollary are classical; NEW: nothing -- a constructive Q IBP via the product rule with explicit error bounds.
- **Tags.** IBP, integration, antiderivative, calculus, methods

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `Qeq_Qle` | Lemma |  |
| `product_tele/decomp/triple_abs_bound/increment_product_bound/product_error_bound` | Fixpoint/Lemma | телескоп и оценка произведения |
| `product_tele_collapse` | Lemma |  |
| `riemann_sum_ext` | Lemma |  |
| `increment_from_udiff` | Lemma |  |
| `udiff_ext` | Lemma |  |
| `udiff_product/square/ftc_product/integration_by_parts/ibp_bound/antiderivative_unique` | Lemma | ★ интегрирование по частям + единственность первообразной |
| `ibp_self` | Lemma |  |
| `udiff_negate` | Lemma |  |
| `udiff_sub` | Lemma |  |
| `ibp_identity` | Lemma |  |
| `Qabs_le_all_eps_zero` | Lemma |  |
| `antiderivative_unique_exact` | Theorem |  |

**Key lemmas (deep):**

- **`integration_by_parts`** - Интегрирование по частям над Q через правило произведения с явной ошибкой — Element-сторона исчисления. Antiderivative_unique (первообразная единственна до константы) завершает картину интеграла как процесса с контролем. _(IBP, product-rule, antiderivative)_

**Uniqueness - score 2 (methods).** Интегрирование по частям над Q с оценками ошибки + единственность первообразной.
> _Caveat:_ IBP классично; вклад — конструктивное Q-исполнение.

---

## #556 - `src/IntensionalIdentity.v` - score 3 (new-framing)

**Intensional identity: P3 separation (extensional /=> intensional)**

- **Topic.** CriterionOver and extensional equivalence, P3_eq implies ext_equiv but not conversely, a concrete counterexample (two criteria, same elements, different criterion), and that criterion fixes level.
- **Role.** Core E/R/R (P3 intensional identity). Defines CriterionOver/ext_equiv/int_equiv. Imports Core_ERR.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, List; ToS: TheoryOfSystems_Core_ERR
- **E/R/R.** _Elements:_ критерии CriterionOver; их экстенсионалы. _Roles:_ интенсиональная идентичность (по критерию) против экстенсиональной (по элементам). _Rules:_ P3_eq ⟹ ext_equiv, но ext_equiv ⇏ P3_eq (контрпример). _P4:_ система — это критерий, не множество элементов; P3-сепарация: одинаковый экстенсионал не делает системы тождественными.
- **Classical counterpart.** Intensional vs extensional equality (same extension, different criterion) is a classical distinction (Frege sense/reference); NEW is only the P3 formalization: a CriterionOver with ext_equiv, proving extensional equality does NOT imply intensional (criterion) equality, with a concrete counterexample.
- **Tags.** intensional-identity, P3, ERR, extensional, new-framing

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `CriterionOver/ext_equiv/ext_equiv_refl/sym/trans/ext_equiv_element_transfer` | Record/Definition/Lemma | критерий и экстенсиональная эквивалентность |
| `P3_eq_implies_ext/same_criterion_same_level/different_level_different_criterion` | Lemma | P3-равенство ⟹ экстенсиональное; критерий фиксирует уровень |
| `co_all_L1` | Definition |  |
| `co_all_L2` | Definition |  |
| `ext_equiv_counterexample/P3_neq_counterexample/extensional_not_implies_intensional/system_P3_separation` | Lemma/Theorem | ★ контрпример: экстенсионально равны, интенсионально различны |
| `sys_all_nat_L1` | Definition |  |
| `sys_all_nat_L2` | Definition |  |

**Key lemmas (deep):**

- **`extensional_not_implies_intensional`** - P3-сепарация: две системы с ОДИНАКОВЫМ набором элементов, но разными критериями, интенсионально РАЗЛИЧНЫ (конкретный контрпример). Формализует «система = критерий, не множество» — фрегевское sense/reference в типах ToS. Ядро интенсиональной онтологии E/R/R. _(P3, intensional, extensional, separation)_

**Uniqueness - score 3 (new-framing).** P3 интенсиональная сепарация: экстенсиональное равенство НЕ влечёт интенсиональное (критериальное), с конкретным контрпримером — «система = критерий, не множество».
> _Caveat:_ Интенсиональность/экстенсиональность — классическое различие (Фреге); вклад — формализация как P3-принцип ToS, не новая логика.

---

## #559 - `src/IVT_CauchyReal.v` - score 3 (new-framing)

**IVT as a Cauchy real: bisection to an epsilon-root (exact root impossible over Q)**

- **Topic.** Bisection producing a Cauchy sequence in the interval, the composed function converging to zero, and the IVT real (ivt_cauchy_real) -- a CauchyReal where f is arbitrarily small, not an exact zero.
- **Role.** Calculus (IVT, Cauchy-real form). Imports CauchyReal. By the code on 2026-12-26: imports Archimedean_ERR, CauchyReal and IVT_ERR.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith; ToS: Archimedean_ERR; ToS: IVT_ERR; ToS: CauchyReal
- **E/R/R.** _Elements:_ бисекция при смене знака; составная функция. _Roles:_ IVT-корень как Cauchy-РЕАЛ (epsilon-корень), не точный нуль. _Rules:_ bisection_f_converges_to_zero; ivt_cauchy_real. _P4:_ точный f(x)=0 НЕВОЗМОЖЕН над Q (нет полноты); IVT даёт Cauchy-реал, где \|f\|<eps для любого eps — честный role-limit.
- **Classical counterpart.** The intermediate value theorem (a sign change forces a root) is classical and FAILS to give an exact root over Q; NEW is the honest epsilon-IVT: bisection converges to a Cauchy real where \|f\|<eps for every eps (exact f(x)=0 is impossible over Q).
- **Tags.** IVT, epsilon-root, cauchy-real, bisection, new-framing

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `is_Cauchy_to_is_cauchy` | Lemma |  |
| `is_cauchy_to_is_Cauchy` | Lemma |  |
| `equiv_to_converges` | Lemma |  |
| `bisection_cauchy_seq/in_interval/continuous_compose_cauchy/compose_cauchy_seq` | Definition/Lemma | бисекция — Cauchy в интервале |
| `bisection_f_converges_to_zero/ivt_cauchy_real/ivt_cauchy_real_equiv` | Lemma/Theorem/Corollary | ★ IVT-реал: \|f\| произвольно мал (не точный нуль) |

**Key lemmas (deep):**

- **`ivt_cauchy_real`** - IVT даёт Cauchy-РЕАЛ, где f произвольно мал (\|f\|<eps для любого eps), а НЕ точный нуль — потому что точный корень невозможен над Q без полноты ℝ. Честная epsilon-форма (role-limit): корень = предел бисекционного процесса, наблюдаемый с любой точностью. _(IVT, epsilon-root, cauchy-real, honest-limitation)_

**Uniqueness - score 3 (new-framing).** IVT как Cauchy-реал: бисекция к epsilon-корню (|f|<eps для любого eps), точный f(x)=0 невозможен над Q — честный role-limit вместо ложного точного корня.
> _Caveat:_ IVT классичен; вклад — честная epsilon-Q-форма (корень как процесс/role-limit), а не точный нуль; фундаментально, не ограничение.

---

## #560 - `src/IVT_ERR.v` - score 2 (methods)

**IVT as a bisection process (ERR form, sign via Qlt_le_dec)**

- **Topic.** A bisection state machine choosing the sub-interval by sign (Qlt_le_dec), the process being Cauchy with halving width, sign preservation, and IVT_process producing the epsilon-root.
- **Role.** Calculus (IVT, ERR/process form). By the code on 2026-12-26: imports Archimedean_ERR and ToS_Axioms.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qfield, Lia, ZArith, Setoid; ToS: ToS_Axioms; ToS: Archimedean_ERR
- **E/R/R.** _Elements:_ бисекционная машина; знак через Qlt_le_dec. _Roles:_ IVT как процесс бисекции; выбор половины по знаку. _Rules:_ bisection_step делит по знаку; ширина делится пополам; знаки сохраняются. _P4:_ IVT-корень = ПРОЦЕСС бисекции (epsilon-форма); выбор половины РАЗРЕШИМ (Qlt_le_dec) — детерминированно, не оракул.
- **Classical counterpart.** The intermediate value theorem via bisection is classical; NEW is the ERR/process form: a bisection process (sign-decided via Qlt_le_dec) yielding an epsilon-root as a process, with explicit width control.
- **Tags.** IVT, bisection, decidable, process, methods

**Lemmas (21):**

| name | kind | role |
|---|---|---|
| `in_interval` | Definition |  |
| `equiv` | Definition |  |
| `ContinuousFunction` | Definition |  |
| `uniformly_continuous_on` | Definition |  |
| `apply_to_process` | Definition |  |
| `Qpow2_0` | Lemma |  |
| `two_nonzero` | Lemma |  |
| `div_1` | Lemma |  |
| `div_2_mul` | Lemma |  |
| `Qpow2_Sn` | Lemma |  |
| `pow2_mono_strict` | Lemma |  |
| `half_le_full` | Lemma |  |
| `Qle_half_sum_l` | Lemma |  |
| `Qle_half_sum_r` | Lemma |  |
| `Qle_sub_r` | Lemma |  |
| `Qle_sub_l` | Lemma |  |
| `Qle_sub_trans` | Lemma |  |
| `Qabs_between` | Lemma |  |
| `BisectionState/bisection_step/iter/process/step_halves/width/iter_bounds/nested` | Record/Definition/Fixpoint/Lemma | ★ бисекционная машина (ширина пополам) |
| `step_nested` | Lemma |  |
| `bisection_in_interval/shrinks/is_Cauchy/preserves_signs_weak/IVT_process` | Lemma/Theorem | ★ процесс Cauchy, сохраняет знаки, даёт epsilon-корень |

**Key lemmas (deep):**

- **`IVT_process`** - IVT как детерминированный процесс бисекции: выбор половины РАЗРЕШИМ через Qlt_le_dec по знаку (не оракул), процесс Cauchy с делением ширины пополам, знаки сохраняются. Element/role-limit: корень = предел разрешимо-выбираемого процесса (перекликается с веной B — выбор правилом). _(IVT, bisection-process, decidable-sign)_

**Uniqueness - score 2 (methods).** IVT как детерминированный бисекционный процесс над Q (выбор половины разрешим через Qlt_le_dec), epsilon-корень с контролем ширины.
> _Caveat:_ Бисекционный IVT стандартен; вклад — процессное Q-исполнение с разрешимым выбором, перекликается с веной B.

---

## #561 - `src/Judgments.v` - score 2 (methods)

**Judgments: HasType / HasElem / SystemEquiv with contexts**

- **Topic.** Context entries and well-formedness, lookup (decidable), the HasType/HasElem/SystemEquiv judgments, has_type implies P1, has_elem satisfies criterion, weakening, type uniqueness, and P2.
- **Role.** Type-theory infrastructure (judgments). Imports Core_ERR. June 2026 wave-4 tail: ce_name_total was the vacuous exists n, ce_name e = n -> zero-or-successor dichotomy.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat, micromega.Lia; ToS: TheoryOfSystems_Core_ERR; ToS: UniversePolymorphism
- **E/R/R.** _Elements:_ контексты CtxEntry; суждения HasType/HasElem/SystemEquiv. _Roles:_ суждения как роли типизации/членства; контекст well-formed. _Rules:_ ctx_lookup; weakening; has_type ⟹ P1; has_elem ⟹ criterion. _P4:_ суждения связывают типизацию с принципами P1/P2; контекст конечно-проверяем (Element).
- **Classical counterpart.** Typing/membership judgments with a well-formed context, lookup, weakening and equivalence are standard PL infrastructure; NEW: nothing -- the ToS judgments (HasType/HasElem/SystemEquiv) tying typing to P1/P2.
- **Tags.** judgments, context, has-type, P1, type-theory, methods

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `CtxEntry/Context/ctx_well_formed/ctx_lookup/wf_nil/cons/lookup_dec` | Inductive/Definition/Fixpoint/Lemma | контексты и lookup |
| `ce_name` | Definition |  |
| `ce_level` | Definition |  |
| `ce_name_total` | Lemma |  |
| `ElemOf` | Definition |  |
| `HasType/HasElem/SystemEquiv/has_type_implies_P1/has_elem_satisfies_criterion/has_type_P2` | Definition/Lemma | ★ суждения связаны с P1/P2 |
| `ctx_lookup_in` | Lemma |  |
| `nat_gt5_well_typed` | Example |  |
| `nat_gt5_has_elem_7` | Example |  |
| `nat_gt5_equiv_refl` | Example |  |
| `system_equiv_refl/sym/trans/has_type_weakening/level_unique/system_equiv_same_level` | Lemma | эквивалентность; weakening; уникальность уровня |
| `level_lt_in_context` | Lemma |  |
| `has_type_in_empty_ctx` | Lemma |  |
| `has_elem_weakening` | Lemma |  |
| `system_equiv_preserves_has_type` | Lemma |  |
| `has_type_tail` | Lemma |  |
| `has_elem_tail` | Lemma |  |

**Key lemmas (deep):**

- **`has_type_implies_P1`** - Суждение HasType влечёт P1 (нет самочленства) — связывает систему типизации с фундаментальным принципом иерархии. Element-сторона: типизация в контексте уважает P1/P2; основа Soundness (парадоксы нетипизуемы). _(judgments, has-type, P1)_

**Uniqueness - score 2 (methods).** Суждения ToS-языка (HasType/HasElem/SystemEquiv в контексте) связаны с P1/P2; weakening, уникальность уровня.
> _Caveat:_ Суждения и контексты стандартны; вклад — стыковка типизации с принципами E/R/R.

---

## #562 - `src/L5Resolution.v` - score 3 (synthesis+observation)

**L5 resolution: the deterministic constitutive-order resolve (fold-min)**

- **Topic.** A general L5 resolve over a decidable total order (fold-left min), proven sound, minimal, deterministic, with the singleton/specialization lemmas -- the constitutive selection rule behind EVT_idx and the no-AC selection thread.
- **Role.** Core L5 engine (vein B determinism). Defines DecTotalOrder/l5_resolve_gen. Imported by ConstitutionChecking, Conversion, FormationRules, foundation.StructuralPath and stdlib TMap/TSearch/TSet/TSort/TTree; EVT_idx and Roles do not import it.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Arith, Lia; ToS: TheoryOfSystems_Core_ERR
- **E/R/R.** _Elements:_ список кандидатов; разрешимый тотальный порядок DecTotalOrder. _Roles:_ L5-резолв = роль конститутивного выбора (наименьший по порядку). _Rules:_ l5_resolve_gen = fold-left min; sound/minimal/deterministic. _P4:_ выбор разрешён ПРАВИЛОМ (наименьший = первый по порядку), детерминирован — движок вены B (argmax-by-index, no-AC селекция).
- **Classical counterpart.** Selecting the least element of a decidable total order (a minimum/fold) is elementary; NEW is only the L5 framing: a deterministic constitutive-order resolve (l5_resolve_gen = fold-min) that is sound/minimal/deterministic, the engine behind argmax-by-index and no-AC selection.
- **Tags.** L5, resolution, deterministic, fold-min, vein-B, constitutive-order

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `DecTotalOrder` | Class |  |
| `dto_le_refl/l5_min_step/l5_resolve_gen/nat_dto/nat_le_total/antisym/trans` | Lemma/Definition/Instance | тотальный порядок и шаг-минимум |
| `l5_min_step_le_left` | Lemma |  |
| `l5_min_step_le_right` | Lemma |  |
| `nat_dto_le_is_le` | Lemma |  |
| `fold_right_min_eq_default` | Lemma |  |
| `fold_left_min_le_init/elem/in/l5_resolve_gen_some/none_iff/in` | Lemma/Theorem | fold-min корректен и попадает в список |
| `l5_resolve_gen_minimal/deterministic/singleton/specializes` | Theorem | ★ резолв минимален, детерминирован, специализируется |

**Key lemmas (deep):**

- **`l5_resolve_gen_deterministic`** - L5-резолв детерминирован и минимален: над разрешимым тотальным порядком fold-min даёт ЕДИНСТВЕННЫЙ наименьший результат. Это движок вены B — argmax-by-index (EVT_idx), детерминированная селекция без выбора, конститутивный порядок ролей (Roles). Выбор = правило, не оракул. _(L5, deterministic, fold-min, vein-B)_

**Uniqueness - score 3 (synthesis+observation).** Детерминированный L5-резолв (fold-min над разрешимым тотальным порядком, sound/minimal/deterministic) — конститутивный движок вены B (argmax-by-index, no-AC селекция, резолюция ролей).
> _Caveat:_ Выбор минимума — элементарен; уникальность — в роли переиспользуемого конститутивного движка детерминированной селекции по всему репо, не в самой операции.

---

## #592 - `src/LevelAdjunction.v` - score 2 (methods)

**The level adjunction: embed -| forget across levels**

- **Topic.** The forward/backward transpose, the level adjunction, unit and counit (natural), triangle identities, the counit an iso for forgettable systems, and embed faithful via the adjunction.
- **Role.** Category-of-systems capstone (level adjunction). Defines adj_forward/backward/level_adjunction. Imports LevelFunctors.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** ToS: TheoryOfSystems_Core_ERR; ToS: SystemMorphism; ToS: UniversePolymorphism; ToS: stdlib.Category; ToS: stdlib.Functor; ToS: SystemCategory; ToS: LevelFunctors
- **E/R/R.** _Elements:_ системы на уровнях L и LS; транспонирования. _Roles:_ embed -\| forget как сопряжение уровней; unit/counit как роли. _Rules:_ adj_forward/backward — биекция; треугольные тождества; counit изо для забываемых. _P4:_ поднятие уровней СОПРЯЖЕНО забыванию (embed -\| forget); counit изо ровно на forgettable — структурная точность границы уровней.
- **Classical counterpart.** An adjunction between an embedding and a forgetful functor (unit/counit, triangle identities) is standard category theory; NEW is only the ToS instance: embed -\| forget across the level hierarchy with the counit an iso exactly on forgettable systems.
- **Tags.** category, adjunction, level, embed-forget, methods

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `adj_forward/backward/forward_backward/backward_forward/level_adjunction/adj_bijection_compat` | Definition/Lemma | ★ транспонирование = биекция (сопряжение) |
| `adj_backward` | Definition |  |
| `adj_natural_S` | Lemma |  |
| `adj_natural_T` | Lemma |  |
| `adjunction_unit_component/natural/is_iso/counit_component/natural/is_iso_for_forgettable` | Definition/Lemma | ★ unit/counit естественны; counit изо для забываемых |
| `triangle_identity_1/2/embed_faithful_via_adjunction/adj_preserves_iso/reflects_iso` | Lemma | треугольные тождества; embed верен через сопряжение |
| `embed_reflects_iso` | Lemma |  |
| `adjunction_unique_extension` | Lemma |  |
| `forget_embed_adjunction_tight` | Lemma |  |
| `adj_forward_id` | Lemma |  |
| `adj_backward_id` | Lemma |  |
| `counit_embed_is_id` | Lemma |  |
| `embed_injective_on_elem_types` | Lemma |  |
| `adj_forward_via_unit` | Lemma |  |
| `adj_backward_via_counit` | Lemma |  |
| `adj_naturality_square` | Lemma |  |

**Key lemmas (deep):**

- **`level_adjunction`** - embed -\| forget: поднятие систем по уровням СОПРЯЖЕНО забыванию, с естественными unit/counit и треугольными тождествами. counit — изоморфизм ровно на forgettable-системах (где забывание обратимо). Категорная вершина уровневой структуры ToS. _(adjunction, level, embed-forget)_

**Uniqueness - score 2 (methods).** Сопряжение уровней embed -| forget (unit/counit естественны, треугольные тождества, counit изо для забываемых) — категорная вершина уровневой структуры ToS.
> _Caveat:_ Сопряжения embed/forget стандартны; вклад — ToS-инстанс уровневой иерархии, не новая категорная теорема.

---

## #593 - `src/LevelFunctors.v` - score 2 (methods)

**Level functors: embedding and forgetful across the level hierarchy**

- **Topic.** An embed functor raising systems across levels (faithful, preserves embedding/surjection/iso), the forgettable predicate and forget functor, their roundtrips, and P1 obstructing total forgetting (a witness L-system that is not forgettable).
- **Role.** Category-of-systems (level functors). Defines embed_obj/EmbedFunctor/forget_obj. Imports SystemCategory.
- **Counts.** Qed 27 / Admitted 0 / axioms 0
- **Imports.** ToS: TheoryOfSystems_Core_ERR; ToS: SystemMorphism; ToS: UniversePolymorphism; ToS: stdlib.Category; ToS: stdlib.Functor; ToS: SystemCategory
- **E/R/R.** _Elements:_ системы на разных уровнях; кросс-уровневые отображения. _Roles:_ EmbedFunctor (поднятие) и forget (забывание) как функторы между уровнями. _Rules:_ embed верен, сохраняет iso; forget_embed roundtrip; P1 препятствует тотальному забыванию. _P4:_ поднятие уровней верно и обратимо частично; P1 (нет самочленства) ОБСТРУКЦИЯ тотальному forget — структурная граница.
- **Classical counterpart.** Functors between subcategories (an embedding and a forgetful), faithfulness and iso preservation are standard; NEW is only the ToS instance: an embed functor across levels and a forgetful one, with P1 obstructing total forgetting.
- **Tags.** category, level-functor, forgetful, embedding, P1, methods

**Lemmas (25):**

| name | kind | role |
|---|---|---|
| `embed_obj/mor/faithful/preserves_embedding/surjection/EmbedFunctor/preserves_iso` | Definition/Lemma | ★ верный функтор-вложение уровней, сохраняет iso |
| `embed_obj_elem_eq` | Lemma |  |
| `embed_mor_compat` | Lemma |  |
| `embed_mor_id` | Lemma |  |
| `embed_mor_comp` | Lemma |  |
| `EmbedFunctor_obj` | Lemma |  |
| `embed_preserves_iso_pair` | Lemma |  |
| `embed_preserves_iso` | Lemma |  |
| `is_forgettable/forget_obj/forget_mor/forget_faithful/forget_embed_roundtrip/embed_forget_roundtrip` | Definition/Lemma | забывающий функтор и roundtrip'ы |
| `embed_is_forgettable` | Lemma |  |
| `forget_obj_elem_eq` | Lemma |  |
| `forget_mor_compat` | Lemma |  |
| `forget_mor_id` | Lemma |  |
| `forget_mor_comp` | Lemma |  |
| `forget_preserves_embedding` | Lemma |  |
| `forget_embed_mor_roundtrip` | Lemma |  |
| `embed_forget_mor_roundtrip` | Lemma |  |
| `embed_forget_elem_roundtrip` | Lemma |  |
| `witness_L_system` | Definition |  |
| `witness_L_not_forgettable/P1_obstructs_total_forget/is_forgettable_dec/embed_empty_is_initial` | Lemma/Theorem | ★ P1 препятствует тотальному забыванию |
| `embed_obj_2` | Definition |  |
| `embed_obj_2_elem_eq` | Lemma |  |
| `embed_2_forgettable_to_LS` | Lemma |  |
| `embed_2_forgettable_to_L` | Lemma |  |
| `embed_2_forget_roundtrip` | Lemma |  |

**Key lemmas (deep):**

- **`P1_obstructs_total_forget`** - P1 (нет самочленства) — структурная ОБСТРУКЦИЯ тотальному забывающему функтору: есть L-система-свидетель, которую нельзя забыть на нижний уровень. Связывает категорную структуру уровней с фундаментальным P1, готовя сопряжение (LevelAdjunction). _(level-functor, forgetful, P1-obstruction)_

**Uniqueness - score 2 (methods).** Функторы уровней: верный embed (поднятие, сохраняет iso) и forgetful, с P1 как структурной обструкцией тотальному забыванию.
> _Caveat:_ Embed/forgetful функторы стандартны; вклад — ToS-инстанс + P1-обструкция, основа сопряжения уровней.

---

## #608 - `src/LinearAlgebra.v` - score 1 (exposition)

**Linear algebra over Q: vectors, dot product, matrix-vector multiply**

- **Topic.** map2-based componentwise vector ops, QVec with add/scale/dot product (commutative, distributive, vector-space laws), and QMat matrix-vector multiplication.
- **Role.** Linear algebra over Q (foundation for physics/spectral files). Self-contained.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, List, Lia
- **E/R/R.** _Elements:_ Q-векторы QVec; матрицы QMat. _Roles:_ векторное пространство над Q; скалярное произведение/умножение матриц. _Rules:_ qv_add/scale/dot_product; vector-space laws; mat_vec_mul. _P4:_ конечномерная линейная алгебра над Q точна (Element).
- **Classical counterpart.** Vectors/matrices over Q (componentwise ops, dot product, matrix-vector multiply) with the vector-space laws are standard; NEW: nothing -- a constructive Q vector/matrix library.
- **Tags.** linear-algebra, vector-space, matrix, Q, exposition

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `map2/QVec/qv_add/scale/dot_product/qv_eq` | Fixpoint/Record/Definition | Q-векторы и операции |
| `map2_length` | Lemma |  |
| `map2_comm` | Lemma |  |
| `map2_assoc` | Lemma |  |
| `map_map2_distrib` | Lemma |  |
| `map2_Qmult_zero_r` | Lemma |  |
| `nth_map_Qeq` | Lemma |  |
| `fold_left_Qplus_zeros` | Lemma |  |
| `fold_left_Qplus_init_compat` | Lemma |  |
| `fold_left_Qplus_Qeq` | Lemma |  |
| `qv_nth` | Definition |  |
| `qv_zero` | Definition |  |
| `qv_eq_refl` | Lemma |  |
| `qv_eq_sym` | Lemma |  |
| `qv_eq_trans` | Lemma |  |
| `qv_zero_nth` | Theorem |  |
| `qv_add_comm/assoc/scale_distrib/assoc/dot_product_comm/zero_right` | Theorem | ★ аксиомы векторного пространства |
| `qv_scale_zero` | Theorem |  |
| `qv_scale_one` | Theorem |  |
| `QMat/mat_vec_mul/mat_vec_mul_length` | Record/Definition/Theorem | умножение матрица-вектор |

**Key lemmas (deep):**

- **`qv_add_comm`** - Q-векторы образуют векторное пространство (коммутативность/ассоциативность сложения, дистрибутивность скаляра) над точной рациональной арифметикой. Element-сторона: конечномерная линейная алгебра — фундамент для physics/linalg/spectral файлов. _(linear-algebra, vector-space, Q)_

**Uniqueness - score 1 (exposition).** Линейная алгебра над Q (векторы/матрицы, скалярное произведение, законы векторного пространства).
> _Caveat:_ Векторы/матрицы стандартны; ценность инфраструктурная (фундамент physics/spectral).

---

## #609 - `src/MeanValueTheorem.v` - score 2 (methods)

**Mean value theorem over Q via a bounded walk (grid form)**

- **Topic.** A walk over a grid with uniform-difference bounds, bounded-derivative-implies-bounded-increment, zero-derivative-near-constant, sign of derivative implies monotonicity, local Lipschitz, and a quadratic-midpoint MVT instance.
- **Role.** Calculus chain (MVT, grid/constructive form). By the code on 2026-12-26: imports CauchyReal, Differentiation, EVT_idx, RealField and analysis.Continuity.
- **Counts.** Qed 29 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith; ToS: CauchyReal; ToS: RealField; ToS: EVT_idx; ToS: Differentiation; ToS: analysis.Continuity
- **E/R/R.** _Elements:_ функции и производные; прогулка walk по сетке. _Roles:_ MVT как роль связи среднего наклона и производной (приближённо над Q). _Rules:_ bounded_deriv ⟹ bounded_increment; pos_deriv ⟹ increases. _P4:_ MVT в эпсилон-форме над Q: точное равенство (∃c, f'(c)=среднее) невозможно над Q — приближённые оценки наклона (Element), не точная точка c.
- **Classical counterpart.** The mean value theorem and its corollaries (zero derivative => constant, sign of derivative => monotonicity) are classical; NEW is only a constructive Q grid-MVT via a 'walk' with explicit bounds (exact equality is impossible over Q).
- **Tags.** MVT, calculus, grid, monotonicity, methods

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `walk_point/udiff_on/walk_point_in_interval/walk_step_small/udiff_pointwise` | Fixpoint/Definition/Lemma | прогулка по сетке с оценками разности |
| `walk_point_qeq` | Lemma |  |
| `walk_step_pos` | Lemma |  |
| `step_upper_bound` | Lemma |  |
| `step_lower_bound` | Lemma |  |
| `bounded_deriv_bounded_increment/zero_deriv_near_constant/pos_deriv_increases/neg_deriv_decreases` | Lemma | ★ MVT-следствия (монотонность, постоянство) |
| `udiff_continuous_at` | Lemma |  |
| `nonneg_deriv_approx_nondec` | Lemma |  |
| `bounded_deriv_lipschitz_local/quadratic_udiff/mvt_quadratic_midpoint` | Lemma | локальный Липшиц; квадратичный MVT-инстанс |
| `walk_endpoint_qeq` | Lemma |  |
| `affine_udiff` | Lemma |  |
| `Qabs_pos_of_neq` | Lemma |  |
| `continuous_at_qeq_values` | Lemma |  |
| `udiff_on_sub` | Lemma |  |
| `bounded_deriv_increment_exact` | Theorem |  |
| `bounded_deriv_lipschitz` | Theorem |  |
| `bounded_deriv_Lipschitz_on` | Corollary |  |
| `zero_deriv_constant` | Theorem |  |
| `pos_deriv_strictly_increasing` | Theorem |  |
| `udiff_respects_qeq` | Lemma |  |
| `udiff_walk_endpoint_value` | Lemma |  |
| `local_modulus_continuous_at` | Lemma |  |

**Key lemmas (deep):**

- **`pos_deriv_increases`** - Положительная производная ⟹ функция возрастает (через прогулку по сетке с оценками) — конструктивная MVT-форма над Q. Точное ∃c с f'(c)=среднее невозможно над Q (нет полноты), потому даются приближённые оценки наклона с явной ошибкой. _(MVT, monotonicity, grid)_

**Uniqueness - score 2 (methods).** MVT над Q в сеточной форме (bounded-deriv⟹bounded-increment, знак производной⟹монотонность) с явными оценками; точная точка c недостижима над Q.
> _Caveat:_ MVT классичен; вклад — конструктивная сеточная Q-версия + честная невозможность точного c, не новая теорема.

---

## #610 - `src/Measure.v` - score 2 (methods)

**Step-function integral and interval measure over Q**

- **Topic.** Step functions, the step integral (additive/scalable/monotone/nonneg), total width, interval measure (nonneg, additive), and integral bounds.
- **Role.** Calculus/measure (step integral). Pairs with analysis/StepIntegral. Self-contained.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, List, Lqa, Lia
- **E/R/R.** _Elements:_ ступенчатые функции; интеграл; мера интервала. _Roles:_ интеграл/мера как роли; аддитивность. _Rules:_ integral_step аддитивен/монотонен; interval_measure аддитивна. _P4:_ ступенчатый интеграл и мера интервала конечны над Q (Element); основа measure-from-integral.
- **Classical counterpart.** The integral of step functions, additivity/monotonicity and measure of an interval are the classical start of measure theory; NEW: nothing -- a constructive Q step integral with interval measure and integral bounds.
- **Tags.** measure, step-integral, interval-measure, methods

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `StepFunc/integral_step/total_width/const_step/step_add/scale/neg/le/mono/nonneg` | Definition/Fixpoint/Lemma | ★ ступенчатый интеграл (аддитивен/монотонен) |
| `widths_nonneg` | Definition |  |
| `integral_const_step` | Lemma |  |
| `total_width_const` | Lemma |  |
| `integral_step_add` | Lemma |  |
| `integral_step_scale` | Lemma |  |
| `integral_step_neg` | Lemma |  |
| `interval_measure/measure_nonneg/additive/integral_constant/integral_bounds/abs_bound/app` | Definition/Lemma | ★ мера интервала (аддитивна) |
| `zip_step` | Definition |  |
| `lower_upper_bound` | Lemma |  |
| `integral_step_abs_bound` | Lemma |  |
| `integral_step_app` | Lemma |  |
| `total_width_app` | Lemma |  |

**Key lemmas (deep):**

- **`measure_additive`** - Мера интервала аддитивна и неотрицательна, выведена из ступенчатого интеграла над Q — Element-сторона теории меры (пара к analysis/LebesgueMeasure measure-from-integral). Конструктивно, без сигма-алгебры. _(measure, additivity, step-integral)_

**Uniqueness - score 2 (methods).** Ступенчатый интеграл и мера интервала над Q (аддитивность/монотонность) — конструктивная основа меры.
> _Caveat:_ Интеграл простых функций классичен; вклад — Q-исполнение, пара к measure-from-integral.

---

## #611 - `src/MonotoneConvergence.v` - score 2 (methods)

**Monotone convergence over Q: bounded monotone => Cauchy**

- **Topic.** Increasing/decreasing bounded sequences are Cauchy (via the Archimedean unbounded-jumps argument), the MCT limit as least upper bound, the squeeze theorem, and constant sequences.
- **Role.** Calculus chain (MCT). By the code on 2026-12-26: imports CauchyReal, Completeness and ToS_Axioms.
- **Counts.** Qed 15 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat; ToS: ToS_Axioms; ToS: CauchyReal; ToS: Completeness
- **E/R/R.** _Elements:_ монотонные ограниченные последовательности. _Roles:_ MCT как role-limit (ограниченная монотонная сходится); sup как наименьшая верхняя граница. _Rules:_ jumps_unbounded ⟹ ограниченная монотонная — Cauchy; squeeze. _P4:_ ограниченная монотонная — Cauchy-процесс (Element-стадии), предел = role-limit (sup); скорость через архимедовость.
- **Classical counterpart.** The monotone convergence theorem (a bounded monotone sequence converges) and the squeeze theorem are classical; NEW: nothing -- a constructive Q form (bounded monotone => Cauchy, least upper bound, squeeze).
- **Tags.** MCT, monotone, squeeze, convergence, methods

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `inc_le/dec_le/nat_archimedean/jumps_unbounded/q_inc_bounded_cauchy/q_dec_bounded_cauchy` | Lemma/Theorem | ★ ограниченная монотонная — Cauchy |
| `mct_limit_inc/dec/inc_upper_bound/inc_least/squeeze_equiv/squeeze_cauchy_le` | Definition/Lemma | ★ MCT-предел = sup; squeeze |
| `cauchy_le_trans` | Lemma |  |
| `cauchy_le_antisym` | Lemma |  |
| `mct_inc_limit_const` | Lemma |  |
| `mct_const_seq` | Lemma |  |
| `seq_increasing` | Definition |  |
| `seq_decreasing` | Definition |  |
| `seq_bounded_above` | Definition |  |
| `seq_bounded_below` | Definition |  |
| `seq_converges_to` | Definition |  |
| `seq_increasing_le` | Lemma |  |

**Key lemmas (deep):**

- **`q_inc_bounded_cauchy`** - Ограниченная возрастающая последовательность — Cauchy (иначе бесконечно много прыжков ≥ε нарушают границу, jumps_unbounded). Element-сторона MCT: монотонность+ограниченность ⟹ процесс сходится; предел — наименьшая верхняя граница (role-limit). _(MCT, monotone-bounded, cauchy)_

**Uniqueness - score 2 (methods).** MCT над Q (ограниченная монотонная — Cauchy через архимедовость, предел=sup) + squeeze.
> _Caveat:_ MCT и squeeze классичны; вклад — конструктивное Q-исполнение.

---

## #656 - `src/PhaseA_Examples.v` - score 1 (exposition)

**Phase-A examples: concrete E/R/R instances**

- **Topic.** A nat system at L2, nat-to-Q as a process, a list system as a sigma, a Cauchy reciprocal sequence as observable, decidable evenness, the nat system's erasure, and an integration check.
- **Role.** Examples/exposition (instantiating the core). Imports many core files. By the code on 2026-12-26: imports 10 files, among them CoinductiveSystems, ConstitutionChecking, DependentSystems, ErasureTheory, InductiveSystems, ProcessGeneral.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat, micromega.Lia, Bool.Bool, QArith.QArith; ToS: TheoryOfSystems_Core_ERR; ToS: SystemMorphism; ToS: DependentSystems; ToS: InductiveSystems; ToS: CoinductiveSystems; ToS: ProcessGeneral; ToS: ConstitutionChecking; ToS: ErasureTheory; ToS: Roles; ToS: UniversePolymorphism
- **E/R/R.** _Elements:_ конкретные примеры систем (nat, list, Cauchy-поток). _Roles:_ примеры как роль экспозиции (инстансы ядра E/R/R). _Rules:_ nat_system_L2; cauchy_is_observable; nat_system_erasure. _P4:_ конкретные E/R/R-инстансы демонстрируют ядро (Element); связывают системы, процессы, наблюдаемость, стирание.
- **Classical counterpart.** Worked examples instantiating the framework (a nat system, a list sigma, an observable Cauchy stream, erasure) are exposition; NEW: nothing -- concrete E/R/R instances demonstrating the core types.
- **Tags.** examples, ERR, exposition
- **Notes.** PowerShell flagged Adm=1 but it is a comment mention; actual Admitted = 0. Imports note (hand-written, moved from the imports field 2026-12-23): ToS (Core_ERR, CoinductiveSystems, ErasureTheory, ...).

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `Q_system_L2/nat_to_Q/list_nat_system_L2/recip_seq/cauchy_is_observable/is_even` | Definition/Lemma | конкретные системы/процессы/наблюдаемые |
| `nat_to_Q_is_pi` | Lemma |  |
| `nat_list_is_sigma` | Lemma |  |
| `even_is_decidable` | Lemma |  |
| `nat_element_ac` | Definition |  |
| `nat_role_ac` | Definition |  |
| `nat_rule_ac` | Definition |  |
| `nat_components/nat_system_erasure/finitely_generated_observable/integration_check/pi_system_level_depth` | Definition/Lemma | ★ E/R/R-инстансы (стирание, наблюдаемость) |
| `nat_system_erasure_no_roles` | Lemma |  |
| `nat_system_erasure_rules` | Lemma |  |
| `observable_prefix_finite` | Lemma |  |

**Key lemmas (deep):**

- **`cauchy_is_observable`** - Cauchy-последовательность (recip_seq) ЕСТЬ наблюдаемая (Observable) — конкретно связывает анализ (CauchyReal), коиндукцию (наблюдаемость) и E/R/R-ядро. Демонстрирует когерентность фреймворка на примере; integration_check проверяет сборку. _(examples, observable, cauchy)_

**Uniqueness - score 1 (exposition).** Конкретные E/R/R-инстансы (nat-система, list-sigma, Cauchy-наблюдаемая, стирание) — демонстрация когерентности ядра.
> _Caveat:_ Проработанные примеры — экспозиция; ценность — демонстрация сборки фреймворка. Слово 'Admitted' в комментарии (0 реальных).

---

## #686 - `src/PInterval_CROWN.v` - score 3 (methods)

**CROWN ReLU bounds over Q: sound and tighter than IBP**

- **Topic.** The Q ReLU, lower/upper linear relaxation bounds (sound for positive/negative/mixed cases), the CROWN backward propagation, and that CROWN is tighter than interval-bound-propagation (crown_tighter_ibp).
- **Role.** Neural-net verification over Q (CROWN). Pairs with RoundingSafety. Self-contained.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Qfield, Lia, ZArith, Setoid
- **E/R/R.** _Elements:_ ReLU над Q; линейные релаксации (нижняя/верхняя). _Roles:_ CROWN-границы как роль верификации нейросети; tighter than IBP. _Rules:_ relu_lower/upper_bound_sound; crown_backward_sound; crown_tighter_ibp. _P4:_ CROWN-границы ReLU КОРРЕКТНЫ и ТОЧНЕЕ IBP (Element): линейная релаксация точно над Q, верификация нейросети как доказательство.
- **Classical counterpart.** CROWN-style linear relaxation bounds for ReLU networks (lower/upper affine bounds, backward propagation) are standard neural-net verification; NEW is only the constructive Q form: sound CROWN ReLU bounds proven tighter than interval-bound-propagation (IBP).
- **Tags.** CROWN, relu, neural-verification, interval, methods

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `relu_Q/relu_lower_pos/neg/mixed/lower_bound_sound/upper_bound_sound` | Definition/Lemma/Theorem | ★ корректные нижние/верхние границы ReLU |
| `relu_Q_nonneg` | Lemma |  |
| `relu_Q_pos` | Lemma |  |
| `relu_Q_neg` | Lemma |  |
| `relu_Q_le_x` | Lemma |  |
| `relu_Q_ge_x` | Lemma |  |
| `Qsub_pos` | Lemma |  |
| `Qsub_nonneg` | Lemma |  |
| `triangle_nonneg` | Lemma |  |
| `Qmult_le_l_neg_local` | Lemma |  |
| `Qmult_le_cancel_r_pos` | Lemma |  |
| `relu_upper_mixed` | Lemma |  |
| `relu_upper_pos` | Lemma |  |
| `relu_upper_neg` | Lemma |  |
| `linear_fn` | Definition |  |
| `crown_backward_nonneg/neg/sound/crown_width_le_ibp_width_mixed/crown_tighter_ibp` | Lemma/Theorem | ★ CROWN backward; CROWN точнее IBP |
| `Qmult_le_compat_r_neg` | Lemma |  |
| `ibp_relu_width` | Definition |  |
| `triangle_le_u` | Lemma |  |

**Key lemmas (deep):**

- **`crown_tighter_ibp`** - CROWN-границы ReLU КОРРЕКТНЫ и СТРОГО ТОЧНЕЕ interval-bound-propagation (меньшая ширина в смешанном случае) над Q. Element-сторона: верификация нейросети как машинное доказательство — линейная релаксация ReLU точна над рациональной арифметикой, превосходя наивный IBP. Прикладная верифицированная численность. _(CROWN, relu, tighter-than-IBP, neural-verification)_

**Uniqueness - score 3 (methods).** CROWN-границы ReLU над Q: корректны и СТРОГО точнее IBP (crown_tighter_ibp) — верификация нейросети как доказательство над точной арифметикой.
> _Caveat:_ CROWN-релаксация — известный метод верификации нейросетей; вклад — конструктивная Q-формализация с доказанной точностью vs IBP, не новый метод.

---

## #687 - `src/PipelineExtraction.v` - score 1 (exposition)

**Pipeline extraction: validators total and decidable**

- **Topic.** Totality of the pipeline/ASK/gate validators, gate-passed iff pass, convergence and paradigm-shift decidable, and extraction completeness.
- **Role.** Reasoning-architecture (extraction readiness). Imports PipelineSemantics/DomainValidation.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Bool.Bool, Extraction; ToS: DomainTypes; ToS: DomainValidation; ToS: PipelineSemantics
- **E/R/R.** _Elements:_ валидаторы конвейера. _Roles:_ тотальность/разрешимость как роль извлекаемости. _Rules:_ validate_*_is_total; has_converged_decidable; extraction_completeness. _P4:_ валидаторы тотальны и разрешимы (Element) ⟹ извлекаемы в исполнимый код.
- **Classical counterpart.** That validators/decision procedures are total/decidable (extractable) is routine; NEW: nothing -- totality/decidability of the reasoning-pipeline validators for extraction.
- **Tags.** extraction, pipeline, decidable, exposition

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `validate_pipeline_is_total` | Lemma |  |
| `validate_ask_is_total` | Lemma |  |
| `validate_pipeline/ask/gate_is_total/gate_passed_iff_pass/has_converged_decidable/needs_paradigm_shift_decidable/extraction_completeness` | Lemma | ★ валидаторы тотальны и разрешимы (извлекаемы) |

**Key lemmas (deep):**

- **`extraction_completeness`** - Все валидаторы конвейера ТОТАЛЬНЫ и РАЗРЕШИМЫ ⟹ извлекаемы в исполнимый код (OCaml). Element-сторона: методология рассуждения не только формализована, но и АЛГОРИТМИЧНА — можно запускать как программу-проверяльщик. _(extraction, total, decidable)_

**Uniqueness - score 1 (exposition).** Тотальность/разрешимость валидаторов конвейера рассуждения ⟹ извлекаемость в исполнимый код.
> _Caveat:_ Тотальность валидаторов рутинна; ценность — извлекаемость D1-D6 методологии.

---

## #688 - `src/PipelineSemantics.v` - score 2 (new-framing)

**Pipeline semantics: bounded run, convergence detection, paradigm shift**

- **Topic.** A PipelineProcess, the pe_distance, convergence and paradigm-shift detection, gate passing, a fuel-bounded run_pipeline, convergence monotonicity, expansion triggering a shift, and shift preserving validation.
- **Role.** Reasoning-architecture pipeline operational semantics. Imports DomainTypes. By the code on 2026-12-26: imports DomainTypes and DomainValidation.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Bool.Bool, Arith.PeanoNat, micromega.Lia; ToS: DomainTypes; ToS: DomainValidation
- **E/R/R.** _Elements:_ итеративный конвейер рассуждения; расстояние pe_distance. _Roles:_ семантика прогона как роль; сходимость/paradigm-shift. _Rules:_ run_pipeline_bounded; has_converged; expanding_triggers_shift. _P4:_ прогон конвейера ФИНИТЕН (топливо); сходимость детектируется; расширение запускает сдвиг — рассуждение как финитный процесс (Element).
- **Classical counterpart.** Operational semantics for an iterative pipeline with convergence, gates, and a paradigm-shift trigger is domain modelling; NEW is only the ToS reasoning-pipeline run semantics (bounded fuel, convergence detection, shift on expansion).
- **Tags.** reasoning-pipeline, semantics, convergence, new-framing

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `PipelineIteration` | Definition |  |
| `PipelineProcess/pe_distance/has_converged/needs_paradigm_shift/run_pipeline/bounded` | Definition/Fixpoint/Lemma | ★ финитный прогон конвейера |
| `pipeline_process` | Definition |  |
| `shift_ask` | Definition |  |
| `gate_passed` | Definition |  |
| `all_gates_passed` | Definition |  |
| `first_failing_gate_helper` | Fixpoint |  |
| `first_failing_gate` | Definition |  |
| `run_pipeline_zero_fuel` | Lemma |  |
| `run_pipeline_converged` | Lemma |  |
| `run_pipeline_positive` | Lemma |  |
| `pe_distance_sym` | Lemma |  |
| `pe_distance_self` | Lemma |  |
| `converged_self` | Lemma |  |
| `convergence_monotone/expanding_triggers_shift/shift_preserves_erfragte/bumps_complexity/all_gates_implies_each` | Lemma | ★ сходимость монотонна; расширение ⟹ сдвиг |
| `shift_preserves_sub_questions` | Lemma |  |
| `gate_failure_breaks_all` | Lemma |  |
| `no_failing_gate_means_all_pass` | Lemma |  |
| `valid_pipeline_answer_earned` | Lemma |  |
| `shift_preserves_ask_validation` | Lemma |  |

**Key lemmas (deep):**

- **`run_pipeline_bounded`** - Прогон конвейера рассуждения ФИНИТЕН (ограничен топливом), со сходимостью и детекцией paradigm-shift при расширении. Element-сторона: методология рассуждения исполнима как финитный процесс; перекликается с ReasoningConvergence (сходимость как сжатие). _(pipeline, bounded-run, convergence)_

**Uniqueness - score 2 (new-framing).** Операционная семантика конвейера рассуждения (финитный прогон, детекция сходимости, paradigm-shift при расширении).
> _Caveat:_ Семантика пайплайна — доменное моделирование; ново — формализация D1-D6 методологии как исполнимого процесса.

---

## #689 - `src/PowerSeries.v` - score 2 (methods)

**Power series over Q: ratio test, the exponential series**

- **Topic.** Partial-sum manipulation, geometric domination, the ratio test, power-series convergence (Cauchy), and the exponential series exp_series converging via its ratio bound.
- **Role.** Calculus chain (power series / exp). By the code on 2026-12-26: imports CauchyReal, MonotoneConvergence, RealField and SeriesConvergence.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat; ToS: CauchyReal; ToS: RealField; ToS: MonotoneConvergence; ToS: SeriesConvergence
- **E/R/R.** _Elements:_ степенные ряды; частичные суммы; exp-ряд. _Roles:_ сходимость как role-limit; ratio test как роль критерия. _Rules:_ ratio_test_abs ⟹ Cauchy; геом. доминирование; exp_series сходится. _P4:_ степенной ряд = ПРОЦЕСС частичных сумм (Element-стадии); сходимость через геометрическую мажоранту, предел — role-limit.
- **Classical counterpart.** Convergence of power series via the ratio test and the exponential series are classical; NEW: nothing -- a constructive Q ratio test with geometric domination, applied to the exp series, 0-axiom.
- **Tags.** power-series, exp, ratio-test, convergence, methods
- **Notes.** 15.12.2026 (аудит тома, Часть XVI, 341-а): утверждения прежние; доказательства идут по явной оценке хвоста, `classic` не нужен — все объявления Closed under the global context. Новая лемма `cauchy_from_tail`.

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `Qabs_Qpow` | Lemma |  |
| `partial_sum_scale/split/geometric_domination/ratio_test_abs/power_term_ratio_bound` | Lemma/Theorem | ★ ratio test через геом. доминирование |
| `partial_sum_Qeq` | Lemma |  |
| `cauchy_from_tail` | Lemma |  |
| `power_series_converges/limit/Qfact/exp_term/exp_series/exp_ratio_bound/exp_series_cauchy/exp_limit` | Theorem/Definition/Fixpoint/Lemma | ★ exp-ряд сходится (Cauchy) |
| `is_cauchy_Qeq_compat` | Lemma |  |
| `Qfact_pos` | Lemma |  |
| `Qfact_nonzero` | Lemma |  |
| `exp_term_ratio` | Lemma |  |
| `exp_term_abs_ratio` | Lemma |  |
| `exp_term_zero` | Lemma |  |
| `exp_partial_sum_zero` | Lemma |  |
| `exp_series_zero` | Lemma |  |
| `exp_term_pos` | Lemma |  |

**Key lemmas (deep):**

- **`exp_series_cauchy`** - Экспоненциальный ряд сходится (Cauchy) через геометрическую мажоранту своего ratio-bound над Q — конкретный нетривиальный степенной ряд как процесс частичных сумм. Element-сторона: каждая частичная сумма актуальна, exp = role-limit. _(power-series, exp, ratio-test, cauchy)_

**Uniqueness - score 2 (methods).** Степенные ряды над Q (ratio test через геом. доминирование) + сходимость exp-ряда как процесса.
> _Caveat:_ Ratio test и exp-ряд классичны; вклад — конструктивное Q-исполнение.

---

## #690 - `src/Probability.v` - score 2 (new-framing)

**Probability and fallacy detection: Bayes, base-rate/conjunction/gambler**

- **Topic.** Conditional probability (nonneg, <=1), Bayes' rule, independence (symmetric), and the base-rate / conjunction / gambler's fallacies formalized as detectable absurdities.
- **Role.** Probability + reasoning-architecture link (fallacy detection). Self-contained.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lia, ZArith
- **E/R/R.** _Elements:_ условные вероятности; независимость. _Roles:_ Байес/независимость как роли; ошибки рассуждения как обнаружимые нарушения. _Rules:_ bayes_rule; conjunction_fallacy_absurd (P(A&B)>P(A) абсурд). _P4:_ вероятностные ошибки формализованы как ОБНАРУЖИМЫЕ нарушения (Element-проверка); мост к Architecture_of_Reasoning.
- **Classical counterpart.** Conditional probability, Bayes' rule, independence, and the base-rate/conjunction/gambler's fallacies are classical; NEW is only the ToS framing: the fallacies formalized as detectable violations (e.g. conjunction P(A&B)>P(A) is absurd), tying to the reasoning-architecture branch.
- **Tags.** probability, bayes, fallacy-detection, reasoning, new-framing

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `Qnonneg_nonzero_pos` | Lemma |  |
| `cond_prob/nonneg/le_one/bayes_rule/independent/sym/cond` | Definition/Lemma/Theorem | ★ Байес и независимость |
| `base_rate_fallacy_detected/conjunction_fallacy_detected/absurd/gamblers_fallacy_detected/absurd/bayes_asymmetry` | Theorem | ★ ошибки как обнаружимые абсурды |

**Key lemmas (deep):**

- **`conjunction_fallacy_absurd`** - Ошибка конъюнкции (P(A&B)>P(A)) формализована как АБСУРД — машинно-обнаружимое нарушение вероятностной логики. Связывает вероятность с ветвью Architecture_of_Reasoning (детектор ошибок): ошибка рассуждения = доказуемое противоречие, не эвристика. _(bayes, fallacy-detection, conjunction)_

**Uniqueness - score 2 (new-framing).** Вероятностные ошибки (база ставки/конъюнкция/игрок) формализованы как обнаружимые абсурды + Байес/независимость — мост к Architecture_of_Reasoning.
> _Caveat:_ Вероятность и эти ошибки классичны (Канеман-Тверски); вклад — формализация как доказуемые нарушения, не новая теория вероятностей.

---

## #1035 - `src/ProcessContinuumHypothesis.v` - score 4 (synthesis+observation)

**A process Continuum Hypothesis: enumerable XOR perfect subtree (structural dichotomy)**

- **Topic.** Closed collections of binary processes as pruned trees; a closed non-enumerable collection contains a perfect subtree (Cantor-Bendixson flavour); the structural dichotomy (enumerable or perfect, no intermediate) and process_continuum_hypothesis.
- **Role.** Uncountability/process capstone (vein C/E). Imports ProcessTypes/ProcessDiagonal. Uses ShrinkingIntervals exports.
- **Counts.** Qed 41 / Admitted 0 / axioms 2
- **Imports.** Stdlib: Init.Nat, List, PeanoNat, Compare_dec, Cantor, Wf_nat, Lia, Bool; ToS: ToS_Axioms; ToS: ProcessTypes; ToS: ProcessDiagonal
- **E/R/R.** _Elements:_ замкнутые коллекции бинарных процессов как pruned-деревья; совершенные поддеревья. _Roles:_ счётность против совершенного поддерева как дихотомия типов процесса. _Rules:_ замкнутая не-счётная коллекция содержит совершенное поддерево; промежуточного типа нет. _P4:_ ПРОЦЕССНАЯ дихотомия (счётно XOR совершенно), РАЗРЕШИМАЯ структурно — НЕ ZFC CH (та независима); континуум как процессное дерево, не кардинальный объект.
- **Classical counterpart.** The (set-theoretic) Continuum Hypothesis is independent of ZFC (Goedel/Cohen); NEW is a DIFFERENT, decidable statement: a structural dichotomy for binary-process collections -- every closed collection is either enumerable OR contains a perfect (non-enumerable) subtree, with no intermediate process-type. NOT the ZFC CH.
- **Tags.** continuum-hypothesis, process, dichotomy, perfect-subtree, vein-C, vein-E
- **Notes.** 16.12.2026 (аудит тома, Часть XX, 365-а; только шапка): снизу: дихотомия о всяком дереве даёт LPO — `foundation/DichotomyOfCollections.v`.

**Lemmas (30):**

| name | kind | role |
|---|---|---|
| `is_closed/closed_has_tree/countable_union_from_fam/not_enum_superset` | Definition/Lemma | замкнутые коллекции и деревья |
| `countable_union_enum` | Lemma |  |
| `enum_add_one` | Lemma |  |
| `extends_prefix_app_cons` | Lemma |  |
| `extends_prefix_app_val` | Lemma |  |
| `extends_prefix_to_bp_prefix` | Lemma |  |
| `paths_extending_parent` | Lemma |  |
| `paths_split_lr` | Lemma |  |
| `not_enum_paths_child` | Lemma |  |
| `paths_extending_empty_if_not_in_tree` | Lemma |  |
| `perf_subtree/in_tree/not_enum/nonempty/has_child/is_perfect` | Definition/Lemma | ★ совершенное поддерево не-счётно |
| `perf_subtree_root` | Lemma |  |
| `perf_subtree_prefix_closed` | Lemma |  |
| `chain/chain_process/chain_in_perf/pick_dir/perf_path_is_T_path` | Fixpoint/Definition/Lemma | цепь-путь в совершенном поддереве |
| `chain_length` | Lemma |  |
| `chain_other_enum` | Lemma |  |
| `chain_nth_sigma` | Lemma |  |
| `chain_nth_pick` | Lemma |  |
| `chain_followers_eq` | Lemma |  |
| `follows_chain_eq` | Lemma |  |
| `path_classification/no_split_implies_enum/not_enum_has_perfect_subset` | Lemma/Theorem | ★ не-счётность ⟹ совершенное подмножество |
| `chain_starts_with_sigma` | Lemma |  |
| `chain_is_sigma_app` | Lemma |  |
| `perf_subtree_has_splitting` | Lemma |  |
| `perf_subtree_is_tree` | Lemma |  |
| `process_continuum_hypothesis/no_intermediate_process_type/PCH_structural_dichotomy` | Theorem | ★ дихотомия: счётно XOR совершенно, без промежуточного типа |
| `full_not_enum_restated` | Lemma |  |
| `full_collection_closed` | Lemma |  |
| `full_has_perfect` | Theorem |  |
| `empty_closed_enum` | Lemma |  |

**Key lemmas (deep):**

- **`PCH_structural_dichotomy`** - Структурная дихотомия: всякая замкнутая коллекция бинарных процессов либо СЧЁТНА, либо содержит СОВЕРШЕННОЕ (не-счётное) поддерево — промежуточного типа процесса НЕТ. Это РАЗРЕШИМОЕ структурное утверждение (Кантор-Бендиксон-аромат), в отличие от ZFC CH (независимой). Континуум как процессное дерево, не кардинал. _(continuum, dichotomy, perfect-subtree, vein-C)_
- **`not_enum_has_perfect_subset`** - Не-счётная замкнутая коллекция СОДЕРЖИТ совершенное подмножество (построенное как ветвящаяся цепь pick_dir) — конструктивное ядро дихотомии. Перекликается с settheory/CantorBendixsonFull (производная КБ) на процессных деревьях. _(perfect-subset, cantor-bendixson, constructive)_

**Uniqueness - score 4 (synthesis+observation).** Процессная Гипотеза Континуума: замкнутая коллекция бинарных процессов СЧЁТНА XOR содержит совершенное поддерево (структурная дихотомия, без промежуточного типа) — РАЗРЕШИМО, в отличие от независимой ZFC CH; континуум как дерево, не кардинал.
> _Caveat:_ Кантор-Бендиксон/совершенные множества классичны; ЯВНО не ZFC CH (честно помечено). Уникальность — в процессной переформулировке как разрешимой дихотомии, не в решении CH.

---

## #1036 - `src/ProcessDiagonal.v` - score 4 (synthesis+observation)

**Binary processes are not enumerable: the axiom-free flip diagonal**

- **Topic.** The flip (negation) diagonal of an enumeration of binary processes, its involutivity and difference at the diagonal point, binary_processes_not_enumerable, and the not-enumerable closure under supersets/injections.
- **Role.** Uncountability core (vein E). Defines diagonal/binary_processes_not_enumerable. Imports ProcessTypes.
- **Counts.** Qed 20 / Admitted 0 / axioms 1
- **Imports.** Stdlib: Init.Nat, List, PeanoNat, Lia, Bool, Classical_Pred_Type; ToS: ToS_Axioms; ToS: ProcessTypes
- **E/R/R.** _Elements:_ перечисления бинарных процессов (nat→BinProcess); диагональ flip. _Roles:_ несчётность как правило (диагональ не в перечислении); flip = самоотрицание. _Rules:_ diagonal n = flip ((enum n) n); отличается от каждого enum n в точке n. _P4:_ несчётность бинарных процессов аксиомо-свободно (то же negb-семя, что cs/halting); BinProcess = nat→bool — процесс, не завершённое множество; БЕЗ Аксиомы Бесконечности.
- **Classical counterpart.** Cantor's diagonal showing 2^N uncountable is classical; NEW is only the axiom-free process form: binary processes (nat->bool) are not enumerable via the flip diagonal, with NO Axiom of Infinity -- the same negb seed as the cs branch.
- **Tags.** uncountability, diagonal, process, vein-E, no-AoI

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `flip/diagonal/flip_involutive/flip_neq/flip_eq_iff` | Definition/Lemma | flip-диагональ и её свойства |
| `flip_true` | Lemma |  |
| `flip_false` | Lemma |  |
| `diagonal_at_n/diagonal_ne_at_n/diagonal_differs/diagonal_constructive` | Lemma | ★ диагональ отличается от enum n в точке n |
| `binary_processes_not_enumerable/cantor_for_processes/full_collection_not_enumerable/subcollection_not_enumerable` | Theorem/Lemma | ★ бинарные процессы не перечислимы (Кантор, 0-ax) |
| `not_enum_surj` | Lemma |  |
| `diagonal_prefix_determines` | Lemma |  |
| `not_enum_superset/inject/enum_subset` | Lemma | не-перечислимость замкнута под надмножествами/инъекциями |
| `enum_empty_fun` | Lemma |  |
| `bp_eq_not_enum_witness` | Lemma |  |

**Key lemmas (deep):**

- **`binary_processes_not_enumerable`** - Бинарные процессы (nat→bool) не перечислимы через flip-диагональ, аксиомо-свободно — то же negb-семя, что в cs/HaltingRoleLimit и settheory/CantorTheoremGeneral. Несчётность как ПРАВИЛО над процессами, БЕЗ Аксиомы Бесконечности. Канторовская грань вены E в процессной онтологии. _(uncountability, diagonal, vein-E, no-AoI)_

**Uniqueness - score 4 (synthesis+observation).** Бинарные процессы не перечислимы через flip-диагональ, аксиомо-свободно, БЕЗ Аксиомы Бесконечности — то же negb-семя, что cs/halting и общий Кантор (одна диагональ, вена E).
> _Caveat:_ Диагональ Кантора классична; уникальность — в аксиомо-свободном процессном исполнении (без AoI) + явной унификации с cs/settheory-гранями, не в теореме.

---

## #1037 - `src/ProcessGeneral.v` - score 2 (new-framing)

**General processes: observe, finite prefixes, Cauchy-Q bridge**

- **Topic.** GenProcess with observe and prefixes, process equivalence, the is_cauchy_gen predicate bridging Cauchy-Q sequences to processes, process maps preserving equivalence/Cauchy, and constant processes.
- **Role.** Process-ontology core (vein C). Defines GenProcess/observe. Bridges CauchyReal to processes.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, List, PeanoNat, Lia, QArith, Qabs, Lqa; ToS: TheoryOfSystems_Core_ERR; ToS: CauchyReal
- **E/R/R.** _Elements:_ общие процессы GenProcess; их конечные префиксы/наблюдения. _Roles:_ observe как роль наблюдения; процесс как роль (поток, не объект). _Rules:_ prefix/observe; process_equiv; is_cauchy_gen мостит Cauchy-Q. _P4:_ процесс наблюдается КОНЕЧНЫМИ префиксами (Element-стадии); общая абстракция вены C, связывающая Cauchy-Q с потоками.
- **Classical counterpart.** A general 'process = observation stream' with finite-prefix observation and a Cauchy structure is the constructive view of streams/reals; NEW: nothing -- the GenProcess abstraction with observe and Cauchy-Q bridge underlying the process ontology.
- **Tags.** process, observe, cauchy-bridge, vein-C, new-framing

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `GenProcess/observe/prefix/process_map/const_process/prefix_length/nth` | Definition/Fixpoint/Lemma | общий процесс, наблюдение, префиксы |
| `process_equiv/refl/sym/trans/process_map_equiv` | Definition/Lemma | эквивалентность процессов |
| `is_cauchy_gen/cauchy_seq_is_gen_process/process_map_cauchy/compose/id` | Definition/Lemma | ★ мост Cauchy-Q ↔ процесс |
| `gen_monotone` | Definition |  |
| `Qdist` | Definition |  |
| `cauchy_Q_equiv` | Lemma |  |
| `const_process_cauchy` | Lemma |  |
| `observe_in_prefix` | Lemma |  |
| `monotone_shift` | Lemma |  |
| `const_process_equiv` | Lemma |  |
| `prefix_const` | Lemma |  |

**Key lemmas (deep):**

- **`cauchy_seq_is_gen_process`** - Cauchy-Q последовательность ЕСТЬ общий процесс (GenProcess) — мост между анализом (CauchyReal) и процесс-онтологией. Element-сторона: процесс наблюдается конечными префиксами; вена C в общей форме (X = поток наблюдений, не завершённый объект). _(process, cauchy-bridge, vein-C)_

**Uniqueness - score 2 (new-framing).** Общая абстракция процесса (GenProcess/observe) с конечно-префиксным наблюдением и мостом Cauchy-Q ↔ процесс — основа процесс-онтологии (вена C).
> _Caveat:_ Потоки/конструктивные реалы как наблюдения известны (Bishop/коиндукция); вклад — общая GenProcess-абстракция как хаб вены C, не новая теория.

---

## #1038 - `src/ProcessTypes.v` - score 2 (methods)

**Binary processes and pruned trees: the Cantor-space substrate**

- **Topic.** BinProcess (nat->bool) with prefix agreement and decidable equality at depth, BinCollection enumerability/emptiness, PrunedTree with splitting/path/perfect/isolated, and the decidability of tree membership and splitting.
- **Role.** Substrate for ProcessDiagonal/ProcessContinuumHypothesis. Defines BinProcess/BinCollection/PrunedTree. By the code on 2026-12-26: imports ToS_Axioms.
- **Counts.** Qed 29 / Admitted 0 / axioms 1
- **Imports.** Stdlib: Init.Nat, List, PeanoNat, Lia, Bool; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ бинарные процессы BinProcess=nat→bool; pruned-деревья; пути. _Roles:_ коллекции/деревья как роли пространства Кантора; совершенство/изолированность. _Rules:_ bp_prefix/agree; is_splitting/is_path/is_perfect; разрешимость членства в дереве. _P4:_ процессы и деревья конечно-наблюдаемы по префиксам (Element); пространство Кантора как процессный субстрат, не завершённое множество.
- **Classical counterpart.** Cantor space 2^N, pruned trees, perfect sets, paths and enumerability are classical descriptive set theory; NEW: nothing -- the constructive process/tree substrate (BinProcess, PrunedTree, is_perfect) underlying the process-uncountability files.
- **Tags.** cantor-space, pruned-tree, binary-process, decidable, methods

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `BinProcess/bp_eq/bp_prefix/bp_agree/BinCollection/is_enumerable/is_empty` | Definition | бинарные процессы и коллекции |
| `PrunedTree/is_tree/has_left/right/is_splitting/is_path/is_perfect/has_perfect_subset/is_isolated` | Definition | ★ pruned-деревья (совершенство/пути) |
| `extends_prefix` | Definition |  |
| `bp_agree_*/bp_prefix_*/bp_eq_dec_at_n/tree_mem_dec/has_left_dec/is_splitting_dec` | Lemma | ★ префиксы и разрешимость членства/расщепления |
| `bool_eq_dec` | Lemma |  |
| `has_right_dec` | Lemma |  |
| `enumerable_empty/singleton_enumerable/enum_union_enum/not_enum_union/paths_extending` | Lemma/Definition | перечислимость замкнута под объединением; пути |
| `bp_eq_refl` | Lemma |  |
| `bp_eq_sym` | Lemma |  |
| `bp_eq_trans` | Lemma |  |
| `tree_root` | Lemma |  |
| `path_prefix_in_tree` | Lemma |  |
| `extends_prefix_nil` | Lemma |  |
| `extends_prefix_bp_prefix` | Lemma |  |
| `paths_extending_nil` | Lemma |  |

**Key lemmas (deep):**

- **`is_splitting_dec`** - Разрешимость расщепления/членства в pruned-дереве над конечными префиксами — Element-сторона субстрата: пространство Кантора наблюдается конечными префиксами, на которых строятся диагональ (ProcessDiagonal) и дихотомия (PCH). Совершенство/изолированность как процессные роли. _(pruned-tree, decidable, cantor-space)_

**Uniqueness - score 2 (methods).** Субстрат пространства Кантора как процессы/pruned-деревья над Q (BinProcess, PrunedTree, разрешимое членство/расщепление) — основа процессной несчётности.
> _Caveat:_ Пространство Кантора/совершенные множества классичны; вклад — конструктивный процессный субстрат под ProcessDiagonal/PCH.

---

## #1039 - `src/Progress.v` - score 2 (methods)

**Progress: a well-typed closed term is a value, steps, or benignly stuck**

- **Topic.** The progress result with a benign-stuck classification, no value has a process/layer type, benign-stuck not a value and no step, the general progress theorem, and per-construct progress (beta/fst/snd/resolve/observe).
- **Role.** Type-theory core (progress). Imports Typing_Expr/Reduction.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat; ToS: Expressions; ToS: Reduction; ToS: Typing_Expr
- **E/R/R.** _Elements:_ замкнутые типизированные термы. _Roles:_ progress как роль безопасности (значение или шаг); benign-stuck. _Rules:_ well-typed closed ⟹ value ∨ steps ∨ benign-stuck. _P4:_ типизированный замкнутый терм НЕ застревает аварийно (Element): значение, шаг, или benign-stuck (безопасная нередуцируемость).
- **Classical counterpart.** Progress (a well-typed closed term is a value or steps) is the standard progress half of type safety; NEW: nothing -- progress for the ToS language with a 'benign stuck' classification for non-reducible-but-safe forms.
- **Tags.** progress, type-safety, benign-stuck, type-theory, methods

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `is_benign_stuck/progress_result/no_value_has_process_type/layer_type/benign_stuck_no_step` | Inductive/Definition/Lemma | классификация benign-stuck |
| `empty_ctx_var_impossible` | Lemma |  |
| `benign_stuck_not_value` | Lemma |  |
| `progress_general/progress/no_unexpected_stuck/progress_beta/fst_pair/snd_pair/resolve_const/observe_value` | Theorem/Lemma | ★ прогресс по каждой конструкции |
| `progress_const_ok` | Lemma |  |
| `progress_system_ok` | Lemma |  |
| `progress_lam_ok` | Lemma |  |
| `progress_exclusive` | Theorem |  |

**Key lemmas (deep):**

- **`progress`** - Progress: всякий well-typed замкнутый терм — значение, шагает, или benign-stuck (безопасная нередуцируемость, напр. process/layer-тип). no_unexpected_stuck исключает аварийное застревание. Вторая половина type-safety; вместе с subject_reduction даёт tos_lang_main_theorem. _(progress, type-safety, benign-stuck)_

**Uniqueness - score 2 (methods).** Progress для ToS-языка (well-typed closed ⟹ значение/шаг/benign-stuck, без аварийного застревания).
> _Caveat:_ Progress — стандартная метатеория; вклад — ToS-инстанс с benign-stuck классификацией.

---

## #1047 - `src/RealField.v` - score 2 (methods)

**The field structure of Cauchy reals: multiplication and inverse**

- **Topic.** Multiplication of Cauchy processes (bounded, preserves Cauchy, commutative/associative/distributive), the inverse of a positive (apart-from-zero) real, and the field laws.
- **Role.** Calculus chain (field structure over CauchyReal). By the code on 2026-12-26: imports CauchyReal.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith; ToS: CauchyReal
- **E/R/R.** _Elements:_ Cauchy-процессы; их произведения/обратные. _Roles:_ поле реалов-процессов; обратный для apart-from-zero. _Rules:_ умножение сохраняет Cauchy; обратный для положительного; дистрибутивность. _P4:_ реалы-процессы образуют ПОЛЕ; обратный требует apart-from-zero (конструктивная положительность), не просто ≠0 — честная конструктивная граница.
- **Classical counterpart.** That the constructive reals form a field (multiplication, inverse of an apart-from-zero real) is classical constructive analysis; NEW: nothing -- multiplication/inverse on Cauchy processes preserving Cauchy, the field structure over RealProcess.
- **Tags.** real-field, multiplication, inverse, apartness, methods

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `Qabs_Qmult` | Lemma |  |
| `Qdiv_lt_from_mul` | Lemma |  |
| `cauchy_bounded/cauchy_mul/mul_is_cauchy/mul_comm/assoc/one/distrib_l/distrib_r` | Lemma/Definition | ★ умножение сохраняет Cauchy, поле-законы |
| `cauchy_mul_compat` | Lemma |  |
| `cauchy_mul_one_r` | Lemma |  |
| `cauchy_mul_one_l` | Lemma |  |
| `cauchy_mul_zero_r` | Lemma |  |
| `cauchy_mul_neg_r` | Lemma |  |
| `cauchy_inv_is_cauchy/inv_pos/mul_inv_r_pos/pos_add/pos_mul` | Lemma/Definition | ★ обратный для положительного (apart-from-zero) |

**Key lemmas (deep):**

- **`cauchy_mul_inv_r_pos`** - Обратный Cauchy-реала существует для ПОЛОЖИТЕЛЬНОГО (apart-from-zero) реала и сохраняет Cauchy — конструктивная полевая структура. Честная граница: обратный требует конструктивной положительности (apart), не классического ≠0, что и есть P4-разрез поля реалов-процессов. _(field, inverse, apartness, constructive)_

**Uniqueness - score 2 (methods).** Полевая структура Cauchy-реалов (умножение/обратный сохраняют Cauchy, обратный для apart-from-zero) над RealProcess.
> _Caveat:_ Конструктивное поле реалов ≈ Бишоп; вклад — Q-исполнение над RealProcess, не новая алгебра.

---

## #1048 - `src/RealPointMetric.v` - score 2 (methods)

**The metric on real points: rp_dist (well-defined, triangle)**

- **Topic.** Cauchy operations (abs/sub) preserving Cauchy, the rp_dist distance well-defined on equivalence classes, nonnegativity, symmetry, dist=0 iff equal, and the triangle inequality.
- **Role.** Real-point (quotient) metric. Imports CauchyReal. By the code on 2026-12-26: imports CauchyReal and RealPointSetoid.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Setoid, Morphisms; ToS: CauchyReal; ToS: RealPointSetoid
- **E/R/R.** _Elements:_ реал-точки (классы Cauchy-эквивалентности); расстояние rp_dist. _Roles:_ метрика на реал-точках как роль. _Rules:_ rp_dist корректна на классах; nonneg/sym/triangle/eq_zero_iff. _P4:_ метрика определена на классах Cauchy-процессов (Element); расстояние = Cauchy-процесс модуля разности.
- **Classical counterpart.** The metric on constructive reals (distance well-defined on equivalence classes, nonneg/sym/triangle) is classical constructive analysis; NEW: nothing -- the rp_dist metric on RealPoint (Cauchy-real quotient) with the metric axioms.
- **Tags.** metric, real-point, cauchy, methods

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `cs_const` | Lemma |  |
| `cs_add` | Lemma |  |
| `cs_neg` | Lemma |  |
| `cs_sub` | Lemma |  |
| `Qabs_abs_sub_le` | Lemma |  |
| `cs_abs/cauchy_abs_is_cauchy/rp_dist/cs_rp_dist/rp_dist_compat` | Definition/Lemma | расстояние корректно на классах |
| `cauchy_abs` | Definition |  |
| `cauchy_abs_compat` | Lemma |  |
| `cauchy_equiv_pointwise` | Lemma |  |
| `cauchy_sub_compat` | Lemma |  |
| `dist_of_dists_le` | Lemma |  |
| `cauchy_dist_is_cauchy` | Lemma |  |
| `pointwise_dist_is_cauchy` | Lemma |  |
| `rp_dist_Proper` | Instance |  |
| `rp_dist_nonneg/sym/self_zero/eq_zero_iff/triangle` | Lemma | ★ аксиомы метрики (включая треугольное) |

**Key lemmas (deep):**

- **`rp_dist_triangle`** - Треугольное неравенство для rp_dist на реал-точках (классах Cauchy-эквивалентности), корректно определённое — делает реал-точки метрическим пространством. Element-сторона: метрика = Cauchy-процесс \|x−y\|, согласованный с эквивалентностью. _(metric, real-point, triangle)_

**Uniqueness - score 2 (methods).** Метрика rp_dist на реал-точках (классах Cauchy) — корректна на классах, аксиомы метрики включая треугольное.
> _Caveat:_ Метрика конструктивных реалов классична; вклад — Q-исполнение на фактор-классах.

---

## #1049 - `src/RealPointSetoid.v` - score 1 (exposition)

**Real points as a setoid: well-defined arithmetic on classes**

- **Topic.** RealPoint (the Cauchy-real setoid) with addition and multiplication shown well-defined on equivalence classes.
- **Role.** Real-point setoid (quotient structure). Imports CauchyReal. By the code on 2026-12-26: imports CauchyReal, RealField and process.ProcessCore.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Setoid, Morphisms; ToS: process.ProcessCore; ToS: CauchyReal; ToS: RealField
- **E/R/R.** _Elements:_ реал-точки как сетоид (фактор по Cauchy-эквивалентности). _Roles:_ RealPoint как сетоид; операции корректны на классах. _Rules:_ add/mul well-defined на классах. _P4:_ реал = класс эквивалентности Cauchy-процессов; арифметика уважает классы (сетоид).
- **Classical counterpart.** Constructive reals as a setoid (quotient by Cauchy equivalence) with well-defined operations is classical; NEW: nothing -- RealPoint as a setoid with addition/multiplication well-defined on classes.
- **Tags.** setoid, real-point, quotient, exposition

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `cauchy_equiv_Equivalence` | Instance |  |
| `process_equiv_Equivalence` | Instance |  |
| `RealPoint/realpoint_add_well_defined/mul_well_defined` | Definition/Example | ★ арифметика корректна на классах эквивалентности |
| `cauchy_add_Proper` | Instance |  |
| `cauchy_mul_Proper` | Instance |  |
| `cauchy_neg_Proper` | Instance |  |

**Key lemmas (deep):**

- **`realpoint_mul_well_defined`** - Умножение реал-точек корректно определено на классах Cauchy-эквивалентности — делает RealPoint настоящим сетоидом (фактор-структурой). Element-сторона: операции уважают эквивалентность процессов; реал = класс, не представитель. _(setoid, real-point, well-defined)_

**Uniqueness - score 1 (exposition).** RealPoint как сетоид: сложение/умножение корректны на классах Cauchy-эквивалентности.
> _Caveat:_ Сетоид конструктивных реалов стандартен; ценность инфраструктурная (фактор-структура).

---

## #1050 - `src/RealPointTopology.v` - score 1 (exposition)

**Topology of real points: open balls well-defined on classes**

- **Topic.** The rp_in_ball predicate well-defined on equivalence classes and the centre lying in its own ball.
- **Role.** Real-point topology (balls). Imports RealPointMetric. By the code on 2026-12-26: imports CauchyReal, RealPointMetric and RealPointSetoid.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, Setoid, Morphisms; ToS: CauchyReal; ToS: RealPointSetoid; ToS: RealPointMetric
- **E/R/R.** _Elements:_ реал-точки; открытые шары rp_in_ball. _Roles:_ топология реал-точек (шары) как роль. _Rules:_ rp_in_ball корректен на классах; центр в своём шаре. _P4:_ топология на фактор-классах (Element); шар = Cauchy-условие на расстояние.
- **Classical counterpart.** Open balls and membership well-defined on the real-point quotient is classical; NEW: nothing -- rp_in_ball well-defined on classes with the centre in its own ball.
- **Tags.** topology, real-point, ball, exposition

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `cauchy_le_compat` | Lemma |  |
| `cauchy_le_Proper` | Instance |  |
| `rp_in_ball/well_defined/centre` | Definition/Lemma | ★ шар корректен на классах; центр в своём шаре |
| `rp_in_ball_contains_boundary` | Lemma |  |
| `rp_in_open_ball` | Definition |  |
| `rp_in_open_ball_well_defined` | Lemma |  |
| `rp_in_open_ball_centre` | Lemma |  |
| `rp_open_ball_excludes_boundary` | Lemma |  |
| `rp_open_ball_is_open` | Lemma |  |

**Key lemmas (deep):**

- **`rp_in_ball_well_defined`** - Принадлежность открытому шару корректно определена на классах реал-точек — основа топологии фактор-пространства. Element-сторона: шар = Cauchy-условие rp_dist < r, согласованное с эквивалентностью. _(topology, ball, well-defined)_

**Uniqueness - score 1 (exposition).** Открытые шары реал-точек корректны на классах (центр в своём шаре) — топология фактор-пространства.
> _Caveat:_ Топология конструктивных реалов стандартна; ценность инфраструктурная.

---

## #1051 - `src/ReasoningConvergence.v` - score 2 (methods)

**Reasoning convergence: pipeline as a contraction to a unique answer**

- **Topic.** A reasoning pipeline contraction, convergence to a unique fixed point, iteration bounds, start-independence, stall analysis (near fixed point), paradigm-shift resets, perturbation, and the confidence gap vanishing.
- **Role.** Convergence application (Regulus bridge). Builds on FixedPoint. By the code on 2026-12-26: imports CauchyReal, Completeness, FixedPoint, MonotoneConvergence and SeriesConvergence.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith.QArith, QArith.Qabs, QArith.Qminmax, micromega.Lqa, micromega.Lia, ZArith.ZArith, Arith.PeanoNat; ToS: CauchyReal; ToS: Completeness; ToS: MonotoneConvergence; ToS: SeriesConvergence; ToS: FixedPoint
- **E/R/R.** _Elements:_ конвейер рассуждения как итеративный процесс; уверенность. _Roles:_ сходимость к единственному ответу как role-limit; paradigm shift как сброс. _Rules:_ pipeline contraction ⟹ converges; stall ⟹ near fixpoint; confidence_gap_vanishes. _P4:_ рассуждение = процесс сжатия к единственному ответу (role-limit); итерации актуальны (Element); скорость и независимость от старта явны (FixedPoint).
- **Classical counterpart.** A contraction-based iterative process converging to a unique fixed point (with stall/perturbation analysis) is classical; NEW is only the ToS application: a reasoning pipeline as a contraction converging to a unique answer, with paradigm-shift resets and confidence-gap vanishing.
- **Tags.** reasoning, convergence, contraction, regulus, methods

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `confidence_lo` | Definition |  |
| `confidence_hi` | Definition |  |
| `is_pipeline/pipeline_in_range/initial_displacement_bounded/pipeline_converges/limit` | Definition/Lemma | ★ конвейер сходится |
| `pipeline_approximate_fixpoint` | Lemma |  |
| `step_size_bound` | Lemma |  |
| `convergence_iteration_bound/sufficient_iterations_exist/start_independent/unique_convergence/unique_fixpoint` | Lemma | ★ оценка итераций; единственный стартонезависимый предел |
| `qpow_vanishes` | Lemma |  |
| `pipeline_start_independent` | Lemma |  |
| `stall_iterate_bound` | Lemma |  |
| `stall_means_near_fixpoint/paradigm_shift_resets/in_range/perturbation/confidence_gap_vanishes` | Lemma | stall/paradigm-shift; уверенность сходится |
| `pipeline_unique_convergence` | Lemma |  |
| `pipeline_unique_fixpoint` | Lemma |  |
| `pipeline_perturbation` | Lemma |  |
| `pipeline_iterate_contraction` | Lemma |  |
| `displacement_vanishes` | Lemma |  |

**Key lemmas (deep):**

- **`pipeline_unique_convergence`** - Конвейер рассуждения как сжатие сходится к ЕДИНСТВЕННОМУ ответу, независимо от старта (через FixedPoint). Stall = близость к неподвижной точке; paradigm_shift = сброс. role-limit: ответ = предел детерминированного процесса; мост к Regulus (extraction). Confidence_gap_vanishes связывает с уверенностью. _(reasoning, convergence, unique-fixpoint, regulus)_

**Uniqueness - score 2 (methods).** Конвейер рассуждения как сжатие к единственному стартонезависимому ответу (stall/paradigm-shift, confidence gap →0) — мост к Regulus.
> _Caveat:_ Сходимость сжатия классична (Banach); вклад — применение к pipeline рассуждения + Regulus-стыковка, не новая теорема.

---

## #1052 - `src/Reduction.v` - score 2 (methods)

**Operational semantics: deterministic small-step + fuel evaluation**

- **Topic.** The step relation (beta, fst/snd of pairs, resolve), multi_step, a try_step fuel evaluator, eval_fuel terminating, step determinism, value-no-step, and multi-step congruences.
- **Role.** Type-theory core (operational semantics). Defines step/eval_fuel. Imports Expressions. June 2026 wave-4 tail: eval_fuel_terminates was the vacuous exists v, eval_fuel fuel e = v -> valuehood decidability at every fuel stage (via is_value_dec).
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, micromega.Lia; ToS: Expressions
- **E/R/R.** _Elements:_ шаги редукции step; топливная оценка eval_fuel. _Roles:_ малый шаг как роль вычисления; детерминизм. _Rules:_ beta/fst/snd/resolve; step_deterministic; value_no_step. _P4:_ вычисление детерминировано и финитно (eval_fuel terminates); значение не шагает — нормальная форма (Element).
- **Classical counterpart.** Small-step operational semantics (beta, projections), fuel-based evaluation, determinism and value-no-step are standard; NEW: nothing -- the ToS language step relation with deterministic small-step and fuel evaluation that terminates.
- **Tags.** reduction, operational-semantics, deterministic, fuel, type-theory, methods

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `step/multi_step/try_step/eval_fuel/eval_fuel_terminates/eval_fuel_value` | Inductive/Fixpoint/Lemma | ★ малый шаг и топливная оценка (финитна) |
| `try_step_app_lam_rhs` | Definition |  |
| `try_step_app_lam_eq` | Lemma |  |
| `try_step_app_lam_val` | Lemma |  |
| `try_step_app_lam_step` | Lemma |  |
| `try_step_app_lam_stuck` | Lemma |  |
| `try_step_app_nval_rhs` | Definition |  |
| `try_step_value_none` | Lemma |  |
| `eval_fuel_zero` | Lemma |  |
| `try_step_fst_pair_rhs` | Definition |  |
| `try_step_fst_pair_eq` | Lemma |  |
| `try_step_fst_pair` | Lemma |  |
| `try_step_snd_pair_rhs` | Definition |  |
| `try_step_snd_pair_eq` | Lemma |  |
| `try_step_snd_pair` | Lemma |  |
| `try_step_some_step` | Lemma |  |
| `step_deterministic/value_no_step_rel/try_step_none_value/l5_step_deterministic` | Lemma | ★ шаг детерминирован; значение не шагает |
| `resolve_const_step` | Lemma |  |
| `multi_step_app_fun/arg/pair_left/fst/snd/step_implies_not_value` | Lemma | конгруэнции multi-step |
| `multi_step_pair_right` | Lemma |  |

**Key lemmas (deep):**

- **`step_deterministic`** - Малый шаг ДЕТЕРМИНИРОВАН (включая l5-резолв) — каждое выражение шагает не более чем одним способом, и eval_fuel финитно завершается. Element-сторона: вычисление = детерминированный финитный процесс; значение = нормальная форма (не шагает). Основа subject reduction/progress. _(operational-semantics, deterministic, fuel)_

**Uniqueness - score 2 (methods).** Операционная семантика ToS-языка: детерминированный малый шаг + финитная топливная оценка (eval_fuel terminates), значение=нормальная форма.
> _Caveat:_ Малошаговая семантика и fuel стандартны; вклад — ToS-инстанс (incl. l5-резолв), основа type-safety.

---

## #1053 - `src/RiemannIntegration.v` - score 2 (methods)

**Riemann integration over Q: sums, telescoping, grid FTC**

- **Topic.** Riemann sums (constant/add/scale/nonneg/monotone/abs-bound), the telescope collapse, a grid FTC (ftc_grid), affine/constant integrals, and linearity/comparison.
- **Role.** Calculus chain (Riemann integration). By the code on 2026-12-26: imports CauchyReal, Differentiation, EVT_idx, MeanValueTheorem and RealField.
- **Counts.** Qed 21 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith; ToS: CauchyReal; ToS: RealField; ToS: EVT_idx; ToS: Differentiation; ToS: MeanValueTheorem
- **E/R/R.** _Elements:_ Риман-суммы на сетке над Q. _Roles:_ интеграл как предел Риман-сумм; телескоп связывает с FTC. _Rules:_ линейность/монотонность сумм; telescope_collapse; ftc_grid. _P4:_ Риман-сумма конечна (Element-стадия); интеграл — предел процесса; FTC через телескоп с явной ошибкой.
- **Classical counterpart.** Riemann sums, their linearity/monotonicity/telescoping, and a grid FTC are classical; NEW: nothing -- a constructive Q Riemann sum with telescope-collapse FTC and explicit error bounds.
- **Tags.** riemann, integration, FTC, telescope, methods

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `riemann_sum/tele_sum/const/add/scale/nonneg/monotone/abs_bound/width/global_bound` | Fixpoint/Lemma | Риман-суммы и их свойства |
| `telescope_collapse/rs_tele_error_bound/ftc_grid/ftc_constant/affine/nonneg_integral/linearity/comparison` | Lemma | ★ телескоп-коллапс; сеточный FTC |
| `rs_tele_error_level` | Lemma |  |
| `grid_step_antitone` | Lemma |  |
| `ftc_grid_eventually` | Theorem |  |
| `udiff_add` | Lemma |  |
| `udiff_scale` | Lemma |  |

**Key lemmas (deep):**

- **`ftc_grid`** - Сеточный FTC через телескоп-коллапс: интеграл производной = приращение функции с явной ошибкой над Q. Element-сторона: интеграл = конечная Риман-сумма-процесс; телескопирование делает FTC вычислимым без вещественного предела. _(riemann, FTC, telescope)_

**Uniqueness - score 2 (methods).** Риман-интегрирование над Q (линейность/монотонность сумм, телескоп-FTC) с явными оценками ошибки.
> _Caveat:_ Риман-суммы и FTC классичны; вклад — конструктивное Q-исполнение.

---

## #1054 - `src/Roles.v` - score 4 (synthesis+observation)

**Roles: L4-grounded role assignment, ERR well-formedness, paradox = circular status dependency**

- **Topic.** Role assignment grounded in L4 (no orphans), the E/R/R category separation, deterministic role resolution, status functions, acyclic dependencies, and the unification: circular_dep_is_paradox with Russell/Liar exhibited as circular status dependencies; negb_no_fixpoint the seed.
- **Role.** Core E/R/R well-formedness + paradox unification (vein E). Defines RoleAssignment/ERR_WellFormed. Imports Core_ERR.
- **Counts.** Qed 50 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, List, PeanoNat, Lia, Classical_Pred_Type; ToS: ToS_Axioms; ToS: TheoryOfSystems_Core_ERR
- **E/R/R.** _Elements:_ роли, их кандидаты, назначения; статусы; зависимости. _Roles:_ RoleAssignment grounded в L4; ERR_WellFormed; статус как роль. _Rules:_ resolve_role детерминирован; зависимости ацикличны; circular status ⟹ парадокс. _P4:_ роль обоснована L4 (нет сирот); парадокс = циркулярная Status-зависимость s=f(s); negb_no_fixpoint — семя; реификация самоотрицающей роли запрещена.
- **Classical counterpart.** That self-referential paradoxes (Russell, Liar) are fixed points of a negation/self-application is the Tarski-Lawvere insight; NEW is only the in-repo unification: every paradox = a circular STATUS dependency (s = f(s)), blocked by L4-grounded acyclic role assignment, with negb_no_fixpoint the seed.
- **Tags.** roles, ERR, paradox, circular-status, L4, vein-E, well-formedness

**Lemmas (58):**

| name | kind | role |
|---|---|---|
| `ElemOf` | Definition |  |
| `ConcreteRoles/Plan/State/slot_zero_or_one/fill/fill_at/fill_other/release/release_at/release_other/essential_has_one/operational` | Module/Record/Theorem/Definition/Lemma | ★ построение от роли: объявленная роль даёт одно место, 0 или 1 носитель; назначение и освобождение |
| `eligible` | Definition |  |
| `empty` | Definition |  |
| `count` | Definition |  |
| `key_eq` | Definition |  |
| `staffed` | Definition |  |
| `role_instances_per_level` | Lemma |  |
| `RoleAssignment/positions_grounded/L4_grounded/grounded_unique_bearer/check_role_positions/unique_role_bearers_iff/concrete_assignments_grounded/L4_grounded_implies_no_orphans/ERR_Category/CategorizedComponent/categories_exclusive` | Record/Definition/Lemma/Theorem/Inductive | проверка прежних записей: покрытие мест (positions_grounded) и единственность носителя роли при UniquePerRole; E/R/R-категории исключительны |
| `assignment_role_id` | Definition |  |
| `unique_role_positions` | Definition |  |
| `check_role_positions_spec` | Lemma |  |
| `err_cat_eq_dec` | Lemma |  |
| `err_element_not_rule` | Theorem |  |
| `err_rule_not_element` | Theorem |  |
| `role_level_valid` | Definition |  |
| `role_instance_respects_P2` | Lemma |  |
| `role_candidates` | Definition |  |
| `wf_L5_from_structure` | Lemma |  |
| `resolve_role/resolve_role_deterministic/resolve_role_le_all_candidates` | Definition/Lemma | ★ детерминированный резолв роли (минимум кандидатов) |
| `ElementStatus` | Inductive |  |
| `StatusFunction/status_deterministic/status_context_independent/ERR_WellFormed/wf_has_L5` | Definition/Lemma/Record | статус детерминирован; well-formedness |
| `concrete_assignments` | Definition |  |
| `zero_role/successor_role/nat_role_coverage/nat_roles_disjoint/err_category_exhaustive` | Definition/Lemma | конкретные роли nat; покрытие/дизъюнктность |
| `zero_fulfills_zero_role` | Lemma |  |
| `succ_fulfills_successor_role` | Lemma |  |
| `err_categories_distinct` | Lemma |  |
| `RoleFilling` | Definition |  |
| `filling_valid` | Definition |  |
| `fillings_respect_levels` | Definition |  |
| `filling_parent_differs` | Lemma |  |
| `filling_three_levels` | Lemma |  |
| `MathStatus` | Inductive |  |
| `EpistemicStatus` | Inductive |  |
| `math_status_eq_dec` | Lemma |  |
| `ep_status_eq_dec` | Lemma |  |
| `StatusAssignment` | Record |  |
| `status_assignment_deterministic` | Lemma |  |
| `DepDirection` | Inductive |  |
| `Dependency/deps_acyclic/strongly_acyclic/vertical_deps_acyclic/wf4_no_self_dep` | Definition/Lemma | ацикличные зависимости |
| `no_direct_loop` | Definition |  |
| `ranked_by` | Definition |  |
| `check_rank` | Definition |  |
| `check_rank_spec` | Lemma |  |
| `check_rank_sound` | Lemma |  |
| `dep_path` | Inductive |  |
| `deps_no_return` | Definition |  |
| `path_lowers_rank` | Lemma |  |
| `acyclic_no_return` | Theorem |  |
| `no_return_no_loop` | Lemma |  |
| `acyclic_no_direct_loop` | Lemma |  |
| `reachable_in` | Fixpoint |  |
| `ERR_WellFormed_Full` | Record |  |
| `wf4_implies_category_separation` | Theorem |  |
| `wf4_filling_below_parent` | Theorem |  |
| `wf4_no_filling_in_own_level` | Theorem |  |
| `wf4_no_return` | Theorem |  |
| `circular_status/circular_dep_is_paradox/russell_is_circular_status/liar_is_circular_status/no_fixpoint_no_status/negb_no_fixpoint/well_formed_no_paradox` | Definition/Lemma | ★ парадокс = циркулярный статус; Рассел/Лжец унифицированы; negb-семя |

**Key lemmas (deep):**

- **`circular_dep_is_paradox`** - Унификация: КАЖДЫЙ парадокс = циркулярная Status-зависимость s=f(s). Рассел и Лжец явно опознаны как её инстансы (russell/liar_is_circular_status), а well_formed_no_paradox показывает, что L4-обоснованное ацикличное назначение их исключает. Та же одна диагональ (negb_no_fixpoint), что в cs/ — вена E на уровне ядра ToS. _(paradox, circular-status, unification, vein-E)_
- **`resolve_role_deterministic`** - Резолв роли детерминирован (минимум по кандидатам, как L5) — роль назначается ПРАВИЛОМ, не выбором. Перекликается с веной B (детерминированная селекция): статус/роль фиксированы структурой. _(role-resolution, deterministic, L5)_

**Uniqueness - score 4 (synthesis+observation).** Унификация парадоксов на уровне ролей: всякий парадокс = циркулярная Status-зависимость s=f(s) (Рассел/Лжец — инстансы), исключаемая L4-обоснованным ацикличным назначением; negb_no_fixpoint — семя (вена E).
> _Caveat:_ Парадокс-как-неподвижная-точка известен (Тарский/Ловер); уникальность — в систематической привязке к E/R/R-статусам и well-formedness, не в новизне идеи.

---

## #1055 - `src/RoundingSafety.v` - score 2 (methods)

**Rounding safety: sound interval widening over Q**

- **Topic.** Interval widening (strictly larger, preserves containment), rounding-safe bounds, IBP rounding steps, CROWN-affine rounding, and double-rounding error -- sound numeric verification.
- **Role.** Verified numerics (interval rounding). Pairs with PInterval_CROWN. Self-contained.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, ZArith, Lqa
- **E/R/R.** _Elements:_ интервалы; расширение (widening). _Roles:_ округление-безопасность как роль (расширение сохраняет вложение). _Rules:_ widen_strictly_larger; rounding_safe; interval_subset_widened. _P4:_ расширение интервала СОХРАНЯЕТ вложение (Element): округление безопасно (содержит истину), не теряет корректность.
- **Classical counterpart.** Sound interval rounding (widening preserves containment, idempotent up to error) for verified numerics is standard interval arithmetic; NEW: nothing -- a constructive Q widening with rounding-safe bounds tying to the CROWN neural-net verification.
- **Tags.** rounding-safety, interval-arithmetic, CROWN, verified-numerics, methods

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `in_interval/widen_lo/hi/in_widened/widen_strictly_larger/interval_subset_widened` | Definition/Lemma | ★ расширение сохраняет вложение |
| `rounding_safe/ibp_safe/rounding_step/crown_affine_rounding/double_rounding_error` | Theorem/Definition/Lemma | ★ округление безопасно (CROWN-аффинное) |
| `rounding_nonneg` | Lemma |  |
| `ibp_rounding_base` | Lemma |  |
| `ibp_two_steps` | Lemma |  |
| `crown_affine_rounding_neg` | Lemma |  |
| `widen_width` | Lemma |  |
| `ibp_width_increase` | Lemma |  |
| `rounding_idempotent_approx` | Lemma |  |

**Key lemmas (deep):**

- **`rounding_safe`** - Расширение интервала (widening) СОХРАНЯЕТ вложение истинного значения — округление безопасно (over-approximation). Element-сторона верифицированной численности: округление никогда не теряет корректность, лишь огрубляет границы; основа CROWN-верификации нейросетей (PInterval_CROWN). _(rounding-safe, interval, widening)_

**Uniqueness - score 2 (methods).** Безопасное расширение интервалов над Q (widening сохраняет вложение, CROWN-аффинное округление) — корректная верифицированная численность.
> _Caveat:_ Интервальная арифметика/округление стандартны; вклад — Q-исполнение для CROWN-верификации нейросетей.

---

## #1056 - `src/SchroederBernstein_ERR.v` - score 3 (new-framing)

**Schroeder-Bernstein constructively: back-and-forth via rooted depth**

- **Topic.** Partial inverses of two injections, the B-rooted depth classification of chains, the explicit bijection h built by the back-and-forth chain separation, and its injectivity/surjectivity.
- **Role.** Cardinality (Schroeder-Bernstein, constructive). Pairs with settheory/CardinalityWithoutChoice. By the code on 2026-12-26: imports ToS_Axioms.
- **Counts.** Qed 22 / Admitted 0 / axioms 2
- **Imports.** Stdlib: Classical_Pred_Type, Init.Nat, PeanoNat, Wf_nat; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ две инъекции f,g; цепи и их корневая глубина. _Roles:_ биекция h как роль, построенная back-and-forth; B-rooted глубина классифицирует цепи. _Rules:_ chain_separation по корню; h инъективна и сюръективна. _P4:_ Шрёдер-Бернштейн КОНСТРУКТИВНО (явная h через корневую глубину цепей), без выбора — Element-сторона кардинальности.
- **Classical counterpart.** The Schroeder-Bernstein theorem (mutual injections => bijection) is classical; NEW is only the constructive back-and-forth (chain/rooted-depth) form over the ToS setting, with the bijection h built explicitly, no choice.
- **Tags.** schroeder-bernstein, cardinality, back-and-forth, no-AC, new-framing

**Lemmas (23):**

| name | kind | role |
|---|---|---|
| `em_inf` | Lemma |  |
| `f_preimage_unique` | Lemma |  |
| `g_preimage_unique` | Lemma |  |
| `f_inv/g_inv/f_inv_spec/g_inv_spec/no_f_preimage/no_g_preimage` | Definition/Lemma | частичные обратные инъекций |
| `B_rooted_depth/B_rooted/depth_A_to_B/B_to_A/g_preserves_B_rooted/chain_separation` | Inductive/Definition/Lemma | ★ классификация цепей по корневой глубине |
| `B_rooted_in_B_depth` | Inductive |  |
| `B_rooted_in_B` | Definition |  |
| `B_rooted_depth_has_g_preimage` | Lemma |  |
| `B_rooted_has_g_preimage` | Lemma |  |
| `depth_A_to_B_aux` | Lemma |  |
| `B_rooted_in_B_implies_B_rooted_g` | Lemma |  |
| `f_preimage_B_rooted` | Lemma |  |
| `h/h_injective/h_surjective/Schroeder_Bernstein` | Definition/Theorem | ★ явная биекция h (инъективна+сюръективна) |
| `back` | Inductive |  |
| `A_stops` | Definition |  |
| `B_stops` | Definition |  |
| `never_stops` | Definition |  |
| `back_extend` | Lemma |  |
| `B_rooted_depth_back` | Lemma |  |
| `back_B_rooted_depth` | Lemma |  |
| `B_rooted_iff_B_stops` | Lemma |  |
| `chain_trichotomy` | Theorem |  |
| `Schroeder_Bernstein_definite` | Theorem |  |

**Key lemmas (deep):**

- **`Schroeder_Bernstein`** - Шрёдер-Бернштейн с ЯВНОЙ биекцией h, построенной back-and-forth через корневую глубину цепей (B_rooted_depth) — конструктивно, без выбора. Element-сторона кардинальности; пара к settheory/CardinalityWithoutChoice (где это antisymmetry без AC). _(schroeder-bernstein, back-and-forth, constructive, no-AC)_

**Uniqueness - score 3 (new-framing).** Шрёдер-Бернштейн конструктивно: явная биекция h через корневую глубину цепей (back-and-forth), без выбора — Element-сторона кардинальности.
> _Caveat:_ Шрёдер-Бернштейн классичен и конструктивизируем; вклад — явное back-and-forth исполнение в ToS-сеттинге, пара к no-AC кардинальности.

---

## #1057 - `src/SeriesConvergence.v` - score 2 (methods)

**Series convergence over Q: geometric, comparison, absolute**

- **Topic.** Qpow machinery (monotone, vanishing), Bernoulli's inequality, the geometric series Cauchy/limit, the comparison test, absolute convergence, and nonneg upper bounds.
- **Role.** Calculus chain (series). By the code on 2026-12-26: imports CauchyReal, Completeness and MonotoneConvergence.
- **Counts.** Qed 22 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat; ToS: CauchyReal; ToS: Completeness; ToS: MonotoneConvergence
- **E/R/R.** _Elements:_ ряды; Qpow степени; частичные суммы. _Roles:_ сходимость как role-limit; comparison/absolute как критерии. _Rules:_ Qpow_vanish; geometric_series_cauchy; comparison_test. _P4:_ ряд = процесс частичных сумм (Element); геометрический ряд сходится с явной скоростью (Qpow_vanish).
- **Classical counterpart.** Geometric series, the comparison test, absolute convergence and Bernoulli's inequality are classical; NEW: nothing -- a constructive Q treatment (Qpow machinery, geometric Cauchy, comparison/absolute convergence).
- **Tags.** series, geometric, comparison-test, convergence, methods
- **Notes.** 15.12.2026 (аудит тома, Часть XVI, 341-а): доказательства сравнения и абсолютной сходимости — прямо из критерия Коши, без теоремы о монотонной последовательности; на `classic` осталась `partial_sum_nonneg_bound`. Dec 2026: the aborted attempt partial_sum_tail is removed from the file (decision 550-B of 2026-12-23); a note stands in its place; earlier mentions of Abort in this record describe the state before that.

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `Qpow/nonneg/monotone_dec/vanish/cauchy/limit_zero/bernoulli_ineq` | Fixpoint/Lemma | ★ Qpow убывает к нулю; неравенство Бернулли |
| `Qpow_bound_1` | Lemma |  |
| `Qpow_wd` | Lemma |  |
| `Qpow_1` | Lemma |  |
| `Qpow_mul_distr` | Lemma |  |
| `Qpow_inv_cancel` | Lemma |  |
| `Qpow_pos` | Lemma |  |
| `partial_sum` | Fixpoint |  |
| `partial_sum_nonneg_inc` | Lemma |  |
| `partial_sum_monotone` | Lemma |  |
| `partial_sum_nonneg_bound` | Lemma |  |
| `Qle_div_r` | Lemma |  |
| `geometric_sum_identity/partial_sum_bound/geometric_series_cauchy/comparison_test/absolute_convergence/series_limit/geometric_limit` | Lemma/Theorem/Definition | ★ геом. ряд Cauchy; comparison/absolute |
| `series_nonneg_upper_bound` | Lemma |  |

**Key lemmas (deep):**

- **`geometric_series_cauchy`** - Геометрический ряд сходится (Cauchy) с явной скоростью (Qpow_vanish) над Q — базовый сходящийся ряд, на котором стоят comparison/absolute тесты и PowerSeries. Element-сторона: частичные суммы — процесс, скорость вычислима. _(geometric-series, comparison-test, cauchy)_

**Uniqueness - score 2 (methods).** Сходимость рядов над Q (геометрический Cauchy, comparison, absolute, Бернулли) конструктивно.
> _Caveat:_ Тесты сходимости классичны; вклад — конструктивное Q-исполнение.

---

## #1068 - `src/ShrinkingIntervals_ERR.v` - score 4 (synthesis+observation)

**Uncountability of [0,1] cap Q via adaptive ternary trisection (axiom-free, no AoI)**

- **Topic.** The flagship uncountability file (167 Qed): bisection and trisection interval processes over Q, the Archimedean/pow2/pow3 machinery, a smart trisection that adaptively avoids each enumerated real E_n keeping a 2*delta < w/3 gap, the diagonal interval process Cauchy and in [0,1], and unit_interval_uncountable_trisect_v2.
- **Role.** Uncountability FLAGSHIP (vein E). Exports unit_interval_uncountable_trisect_v2 (used by PCH). Axiom-free. Invariant-heavy (~3600 lines). Imports note (hand-written, moved from the imports field 2026-12-23): ToS_Axioms (classic).
- **Counts.** Qed 166 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qfield, Lia, ZArith, PeanoNat, PArith.Pnat, Classical_Pred_Type; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ вложенные интервалы над Q; трисекции; перечисление E реалов-процессов. _Roles:_ несчётность как ПРАВИЛО (диагональ-интервал избегает каждого E_n); трисекция как роль уклонения. _Rules:_ smart_trisect выбирает треть, держа зазор 2*delta < w/3 от E_n; диагональ-интервал — Cauchy в [0,1]. _P4:_ несчётность БЕЗ завершённой ℝ и БЕЗ Аксиомы Бесконечности: диагональ — конечно-стадийный процесс уклонения над Q; «избегает каждого перечисленного» — правило, не объект.
- **Classical counterpart.** Cantor's uncountability of [0,1] (a diagonal avoiding every enumerated point) is classical and usually phrased via decimal digits and the Axiom of Infinity; NEW is the ternary nested-interval form: a TRISECTION that adaptively avoids each enumerated real, axiom-free over Q (no completed real line, no AoI), with a synced 2*delta < w/3 invariant.
- **Tags.** uncountability, trisection, no-AoI, vein-E, diagonal, cauchy, flagship

**Lemmas (162):**

| name | kind | role |
|---|---|---|
| `RealProcess/is_Regular_Cauchy/IntervalProcess/pow2/pow3/pow10/Archimedean*/width_shrinks` | Definition/Record/Fixpoint/Theorem/Lemma | процессы, регулярность Коши, архимедова машина (степени 2/3/10) |
| `is_Cauchy` | Definition |  |
| `regular_modulus` | Definition |  |
| `midpoint_process` | Definition |  |
| `Qplus_comm_le` | Lemma |  |
| `Qle_plus_to_minus` | Lemma |  |
| `Qpow2` | Definition |  |
| `Qpow2_pos` | Lemma |  |
| `Qpow2_double` | Lemma |  |
| `pow2_mono` | Lemma |  |
| `pow2_mono_Z` | Lemma |  |
| `Qpow3` | Definition |  |
| `Qpow3_pos` | Lemma |  |
| `Qpow3_neq0` | Lemma |  |
| `Qpow3_triple` | Lemma |  |
| `pow3_pos` | Lemma |  |
| `trisect_width_formula` | Lemma |  |
| `trisect_delta_bound` | Lemma |  |
| `pow3_ge_Sn` | Lemma |  |
| `pow3_mono` | Lemma |  |
| `Qpow3_inv_mono` | Lemma |  |
| `pow2_ge_Sn` | Lemma |  |
| `pow2_exceeds_pos` | Lemma |  |
| `pow2_unbounded` | Lemma |  |
| `pow2_nat_pos` | Lemma |  |
| `pow2_nat_nonzero` | Lemma |  |
| `pow2_eq_of_nat` | Lemma |  |
| `inv_mono_pow2` | Lemma |  |
| `Regular_implies_Cauchy` | Lemma |  |
| `Qlt_minus_pos` | Lemma |  |
| `halving_width` | Lemma |  |
| `shrinking_interval_Cauchy` | Theorem |  |
| `Qpow10` | Definition |  |
| `Qpow10_pos` | Lemma |  |
| `geometric_bound_eq` | Lemma |  |
| `geometric_bound_step` | Lemma |  |
| `digit_sum` | Fixpoint |  |
| `digit_sum_closed` | Lemma |  |
| `Qpow10_nonzero` | Lemma |  |
| `digit_sum_bounded` | Lemma |  |
| `pow10_S_eq` | Lemma |  |
| `pow10_ge_n` | Lemma |  |
| `pow10_exceeds` | Lemma |  |
| `archimedean_pow10` | Lemma |  |
| `Enumeration` | Definition |  |
| `valid_enumeration` | Definition |  |
| `valid_regular_enumeration` | Definition |  |
| `valid_regular_implies_valid` | Lemma |  |
| `equiv` | Definition |  |
| `not_equiv` | Definition |  |
| `BisectionState/bisect_*/bisect_is_Cauchy/midpoint_in_interval*` | Record/Definition/Lemma/Fixpoint/Theorem | бисекционный процесс (Cauchy, вложенность) |
| `initial_width` | Definition |  |
| `midpoint_ge_left` | Lemma |  |
| `midpoint_le_right` | Lemma |  |
| `midpoint_in_earlier_interval` | Lemma |  |
| `points_in_interval_diff` | Lemma |  |
| `midpoint_in_earlier_interval_indexed` | Lemma |  |
| `precision_buffer` | Definition |  |
| `adaptive_ref` | Definition |  |
| `midpoint_left_gap` | Lemma |  |
| `midpoint_right_gap` | Lemma |  |
| `Z_triple` | Lemma |  |
| `pos_expand` | Lemma |  |
| `Qabs_nonneg_eq` | Lemma |  |
| `Qabs_nonpos_eq` | Lemma |  |
| `Qabs_Qle_condition` | Lemma |  |
| `left_mid_le_parent_mid` | Lemma |  |
| `parent_mid_le_right_mid` | Lemma |  |
| `gap_left_identity` | Lemma |  |
| `gap_right_identity` | Lemma |  |
| `neg_gap_right` | Lemma |  |
| `gap_left_simplified` | Lemma |  |
| `gap_left_case` | Lemma |  |
| `gap_right_case` | Lemma |  |
| `gap_left_case_abs` | Lemma |  |
| `Qge_Qeq_compat` | Lemma |  |
| `Qle_compat_r` | Lemma |  |
| `Qle_compat_l` | Lemma |  |
| `gap_right_case_abs` | Lemma |  |
| `exclusion_with_gap` | Lemma |  |
| `D_ref_distance_from_boundary` | Lemma |  |
| `TrisectChoice/trisect_left/middle/right/trisect_*_valid/nested/smart_trisect_choice` | Inductive/Definition/Lemma | ★ трисекция и умный выбор трети |
| `trisect_step` | Definition |  |
| `trisect_left_width` | Lemma |  |
| `trisect_middle_width` | Lemma |  |
| `trisect_right_width` | Lemma |  |
| `Qminus_nonneg` | Lemma |  |
| `Qdiv3_nonneg` | Lemma |  |
| `Qdiv3_le` | Lemma |  |
| `Qmult_2_nonneg` | Lemma |  |
| `trisect_left_right_bound` | Lemma |  |
| `trisect_middle_left_bound` | Lemma |  |
| `trisect_middle_right_bound` | Lemma |  |
| `trisect_right_left_bound` | Lemma |  |
| `trisect_left_nested` | Lemma |  |
| `trisect_middle_nested` | Lemma |  |
| `trisect_right_nested` | Lemma |  |
| `trisect_step_nested` | Lemma |  |
| `Qle_diff_nonneg` | Lemma |  |
| `Qplus_nonneg2` | Lemma |  |
| `interval_diameter_bound` | Lemma |  |
| `Qabs_gap_lower` | Lemma |  |
| `Qabs_gap_lower_sym` | Lemma |  |
| `in_interval_upper` | Lemma |  |
| `in_interval_lower` | Lemma |  |
| `confidence_interval` | Definition |  |
| `conf_below` | Definition |  |
| `conf_above` | Definition |  |
| `Qle_minus_compat` | Lemma |  |
| `Qlt_sub_iff` | Lemma |  |
| `Qminus_lt_compat_r` | Lemma |  |
| `Qlt_minus_to_plus` | Lemma |  |
| `conf_below_gives_right` | Lemma |  |
| `conf_above_gives_left` | Lemma |  |
| `gap_when_right` | Lemma |  |
| `gap_when_left` | Lemma |  |
| `smart_choice_excludes_confidence` | Lemma |  |
| `trisect_iter_smart` | Fixpoint |  |
| `trisect_ref` | Definition |  |
| `avoid_E_adaptive/diagonal_intervals_adaptive/E_n_excluded_from_next_interval*/diagonal_adaptive_in_interval` | Definition/Lemma | ★ адаптивное уклонение от E_n с зазором |
| `avoid_E` | Definition |  |
| `diagonal_intervals` | Definition |  |
| `unit_interval_valid` | Lemma |  |
| `unit_interval_valid_le` | Lemma |  |
| `diagonal_intervals_is_Cauchy` | Theorem |  |
| `diagonal_intervals_in_unit` | Theorem |  |
| `avoid_E_adaptive_chose_right` | Lemma |  |
| `avoid_E_adaptive_chose_left` | Lemma |  |
| `interval_at_adaptive` | Definition |  |
| `interval_width_at_adaptive` | Lemma |  |
| `diagonal_adaptive_in_earlier_interval` | Lemma |  |
| `adaptive_ref_exceeds_modulus` | Lemma |  |
| `adaptive_ref_precision` | Lemma |  |
| `regular_approx_close` | Lemma |  |
| `regular_E_bounded_by_approx` | Lemma |  |
| `avoid_E_chose_right` | Lemma |  |
| `avoid_E_chose_left` | Lemma |  |
| `interval_at` | Definition |  |
| `interval_width_at` | Lemma |  |
| `diagonal_in_interval` | Lemma |  |
| `diagonal_in_earlier_interval` | Lemma |  |
| `exclusion_gap` | Lemma |  |
| `diagonal_strictly_inside` | Lemma |  |
| `trisect_delta/third_width_gt_6_delta/gap_gt_third_implies_ge_6delta/trisect_iter_v2/diagonal_trisect_v2` | Definition/Lemma/Fixpoint | ★ синхро-инвариант зазора 2*delta < w/3 |
| `trisect_delta_pos` | Lemma |  |
| `gap_gt_third_implies_gt_6delta` | Lemma |  |
| `trisect_iter_v2_width` | Lemma |  |
| `diagonal_v2_in_interval` | Lemma |  |
| `trisect_ref_delta_relation` | Lemma |  |
| `inv_le` | Lemma |  |
| `two_over_ref` | Lemma |  |
| `regular_Cauchy_with_trisect_ref` | Lemma |  |
| `Pos_of_nat_lt` | Lemma |  |
| `one_over_lt` | Lemma |  |
| `sum_lt_double` | Lemma |  |
| `trisect_ref_pos` | Lemma |  |
| `regular_Cauchy_strict` | Lemma |  |
| `trisect_iter_v2_in_unit` | Lemma |  |
| `diagonal_trisect` | Definition |  |
| `regular_excluded_by_trisection_v2` | Lemma |  |
| `diagonal_trisect_v2_is_Cauchy/in_unit/differs_from_E_n/unit_interval_uncountable_trisect_v2` | Lemma/Theorem | ★ диагональ Cauchy в [0,1], отличается от каждого E_n ⟹ несчётность |
| `min_gap_eq_6_delta` | Lemma |  |

**Key lemmas (deep):**

- **`unit_interval_uncountable_trisect_v2`** - [0,1]∩Q несчётно через АДАПТИВНУЮ ТЕРНАРНУЮ трисекцию: на каждом шаге диагональ-интервал выбирает треть, держащую зазор 2*delta < w/3 от перечисленного E_n, оставаясь Cauchy в [0,1]. Без аксиом, БЕЗ завершённой ℝ и БЕЗ Аксиомы Бесконечности. Ключевое решение: трисекция (не digit-диагональ) обходит нестабильность Qfloor над Q — вена E без онтологического долга. _(uncountability, trisection, no-AoI, vein-E)_
- **`E_n_excluded_from_next_interval_adaptive`** - Каждый перечисленный E_n ИСКЛЮЧАЕТСЯ из следующего интервала с явным зазором (6*delta) — несущий инвариант, делающий уклонение строгим. Локализует, ПОЧЕМУ диагональ отличается от всякого E_n: не предельное свойство, а конечно-проверяемый зазор на каждом шаге. _(exclusion, gap-invariant, adaptive)_

**Uniqueness - score 4 (synthesis+observation).** Несчётность [0,1]∩Q через адаптивную ТЕРНАРНУЮ трисекцию, без аксиом, БЕЗ завершённой ℝ и Аксиомы Бесконечности; трисекция обходит нестабильность Qfloor цифровой диагонали — несчётность как процесс-правило (вена E).
> _Caveat:_ Несчётность Кантора классична; уникальность — в трисекционном Q-исполнении без AoI/без ℝ + честном обходе digit-нестабильности, не в самой теореме. Огромный (167 Qed) инвариант-тяжёлый файл.

---

## #1069 - `src/SoftmaxProbability.v` - score 1 (exposition)

**Softmax over Q: probability bounds and monotonicity**

- **Topic.** A Q sum (nonneg, positive), order-preserving list comparison, the softmax probability soundness (bounds), and consistency of probability bounds.
- **Role.** ML/probability (softmax over Q). Self-contained.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, List, Lqa, Lia
- **E/R/R.** _Elements:_ логиты; softmax-вероятности. _Roles:_ softmax как роль нормализации в распределение; монотонность. _Rules:_ Qsum положительна; softmax_probability_sound (границы). _P4:_ softmax над Q даёт корректное распределение (Element); границы вероятностей проверяемы.
- **Classical counterpart.** That softmax outputs are nonnegative, sum to 1 and are order-preserving (monotone in logits) is standard; NEW: nothing -- a constructive Q softmax with probability-bounds soundness and monotonicity.
- **Tags.** softmax, probability, ML, exposition

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `Qsum/app/nonneg/positive/list_le/length/nth/nonneg` | Fixpoint/Lemma | Q-сумма и порядок списков |
| `pos_implies_nonneg` | Lemma |  |
| `Forall_nth_default` | Lemma |  |
| `Qsum_le` | Lemma |  |
| `Qmult_le_l` | Lemma |  |
| `cross_mul_lower/upper/softmax_probability_sound/probability_bounds_consistent` | Lemma/Theorem | ★ корректность softmax-вероятностей (границы) |

**Key lemmas (deep):**

- **`softmax_probability_sound`** - Softmax над Q даёт корректные вероятности (в [0,1], согласованные границы) — Element-сторона ML над точной рациональной арифметикой. Монотонность по логитам сохраняет порядок. Связь с InfoLayer/ML-применениями репо. _(softmax, probability-bounds, ML)_

**Uniqueness - score 1 (exposition).** Softmax над Q (корректные вероятностные границы, монотонность по логитам).
> _Caveat:_ Свойства softmax стандартны; ценность — точная Q-формализация для ML-применений.

---

## #1070 - `src/Soundness.v` - score 3 (synthesis+observation)

**Soundness: typing blocks paradox -- Russell and Liar are untypable**

- **Topic.** Typing implies the level hierarchy, P2 and no-self-membership, hence safety; Russell's set and the Liar are untypable; circular dependencies blocked; preservation under P3/subsumption/weakening; type uniqueness; canonical forms.
- **Role.** Type-theory capstone (paradox blocking via typing, vein E). Imports Core_ERR, IntensionalIdentity, Roles, Judgments, FormationRules, Conversion, Subtyping and UniversePolymorphism; Typing_Expr is not imported.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat, micromega.Lia; ToS: TheoryOfSystems_Core_ERR; ToS: UniversePolymorphism; ToS: IntensionalIdentity; ToS: Judgments; ToS: FormationRules; ToS: Conversion; ToS: Subtyping; ToS: Roles
- **E/R/R.** _Elements:_ типизированные термы; парадоксальные конструкции (Рассел/Лжец). _Roles:_ типизация ⟹ безопасность; парадоксы как НЕтипизуемые. _Rules:_ typing ⟹ level hierarchy + no-self-membership; russell_untypable; liar_untypable. _P4:_ ★ Рассел и Лжец НЕТИПИЗУЕМЫ — система типов блокирует парадокс структурно (вена E); циркулярные зависимости заблокированы типизацией.
- **Classical counterpart.** That a sound type system blocks paradoxical self-reference is the design goal; NEW is only the ToS theorems: typing implies level hierarchy/no-self-membership, Russell and the Liar are UNTYPABLE, circular dependencies blocked by typing.
- **Tags.** soundness, paradox-blocking, russell-untypable, type-safety, vein-E

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `typing_implies_level_hierarchy/P2/no_self_membership/safe` | Lemma/Theorem | ★ типизация ⟹ иерархия + нет самочленства ⟹ безопасность |
| `russell_untypable/liar_untypable/circular_dep_blocked/no_self_reference_by_P1` | Lemma | ★ Рассел/Лжец НЕтипизуемы; циркулярность заблокирована |
| `preservation_under_P3/subsumption/weakening/type_uniqueness_P3/canonical_form/soundness_all_levels` | Lemma | preservation; уникальность типа; каноничность |
| `well_typed_ctx_wf` | Lemma |  |
| `soundness_composition` | Lemma |  |
| `level_antisym_for_typed` | Lemma |  |
| `typed_P2_always` | Lemma |  |
| `typed_no_fixpoint_status` | Lemma |  |
| `soundness_no_bool_paradox` | Lemma |  |
| `example_nat_system_safe` | Example |  |
| `example_nat_system_level` | Example |  |

**Key lemmas (deep):**

- **`russell_untypable`** - Множество Рассела и парадокс Лжеца НЕТИПИЗУЕМЫ в ToS-языке — система типов блокирует парадокс СТРУКТУРНО (через level hierarchy + no-self-membership), а не патчем. Та же одна диагональ/самоотрицание (вена E), что в Roles.circular_dep_is_paradox и cs/. Соединяет type-safety с парадокс-блокировкой. _(soundness, russell-untypable, paradox-blocking, vein-E)_

**Uniqueness - score 3 (synthesis+observation).** Типизация ToS-языка СТРУКТУРНО блокирует парадокс: Рассел и Лжец НЕтипизуемы (через иерархию+no-self-membership), циркулярные зависимости заблокированы — связь type-safety с веной E.
> _Caveat:_ Типы против парадоксов — классическая идея (Рассел-Уайтхед); вклад — машинная демонстрация untypability в ToS-языке + стыковка с E/R/R-парадокс-унификацией, не новая логика.

---

## #1780 - `src/SubjectReduction.v` - score 2 (methods)

**Subject reduction: type preservation under step/multi-step/fuel**

- **Topic.** Type preservation for each step rule (beta/fst/snd/resolve/observe/layer), the congruence (xi) cases, subject_reduction, multi_step_preservation, and eval_fuel_preservation.
- **Role.** Type-theory core (preservation). Imports Typing_Expr/Reduction.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, micromega.Lia, Lists.List; ToS: Expressions; ToS: Reduction; ToS: Typing_Expr
- **E/R/R.** _Elements:_ типизированные термы; их редукты. _Roles:_ сохранение типа как роль безопасности (preservation). _Rules:_ e:T и e→e' ⟹ e':T (по каждому правилу шага). _P4:_ тип СОХРАНЯЕТСЯ при редукции (preservation) — половина type-safety; multi-step и fuel сохраняют тип.
- **Classical counterpart.** Subject reduction / type preservation (e:T and e->e' imply e':T) is the standard preservation half of type safety; NEW: nothing -- preservation for the ToS language step relation, multi-step and fuel evaluation.
- **Tags.** subject-reduction, preservation, type-safety, type-theory, methods

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `step_beta_type/fst/snd/resolve/observe_nat/layer_type/xi_app_fun/arg_type` | Lemma | сохранение типа по каждому правилу шага |
| `subject_reduction/multi_step_preservation/eval_fuel_preservation/preservation_closed/reduces_to_value_preserves_type` | Theorem/Lemma | ★ сохранение типа (шаг/multi-step/fuel) |
| `well_typed_value_no_step` | Lemma |  |
| `const_type_nat` | Lemma |  |
| `multi_step_preservation_closed` | Lemma |  |
| `subject_reduction_chain` | Lemma |  |

**Key lemmas (deep):**

- **`subject_reduction`** - Subject reduction (e:T и e→e' ⟹ e':T) для ToS-языка — preservation-половина type-safety. Через substitution_preserves_typing (для beta) и инверсии типизации. Multi-step и eval_fuel наследуют сохранение. Element-сторона: типы устойчивы к вычислению. _(subject-reduction, preservation, type-safety)_

**Uniqueness - score 2 (methods).** Subject reduction (сохранение типа при шаге/multi-step/fuel) для ToS-языка — preservation-половина type-safety.
> _Caveat:_ Preservation — стандартная метатеория; вклад — ToS-инстанс, не новый результат.

---

## #1781 - `src/Subtyping.v` - score 2 (methods)

**Subtyping: subsystems, subsumption, Pi-contravariance / Sigma-covariance**

- **Topic.** The subsystem relation via embeddings (reflexive, transitive), subsumption, embedding preserves criterion/level, weak antisymmetry, Pi contravariant in domain, Sigma covariant, and a concrete nat-gt10 <: nat-gt5 example.
- **Role.** Type-theory (subtyping). Imports SystemMorphism. By the code on 2026-12-26: imports DependentSystems, Judgments, SystemMorphism and TheoryOfSystems_Core_ERR.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Lists.List, Arith.PeanoNat, micromega.Lia; ToS: TheoryOfSystems_Core_ERR; ToS: SystemMorphism; ToS: Judgments; ToS: DependentSystems
- **E/R/R.** _Elements:_ подсистемы (вложения); subsumption. _Roles:_ subtyping как роль порядка систем; вариантность Pi/Sigma. _Rules:_ is_subsystem рефлексивен/транзитивен; Pi контравариантен, Sigma ковариантен. _P4:_ subtyping = вложение подсистем (Element); вариантность уважает направление стрелок.
- **Classical counterpart.** Subtyping via subsystem embeddings, subsumption, reflexivity/transitivity, and Pi-contravariance/Sigma-covariance is standard; NEW: nothing -- the ToS subsystem order with embedding-based subtyping and variance.
- **Tags.** subtyping, subsystem, variance, type-theory, methods

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `is_subsystem/refl/trans/subsumption/embedding_preserves_criterion/preserves_level` | Definition/Lemma | ★ порядок подсистем + subsumption |
| `id_is_embedding` | Lemma |  |
| `subsystem_refl` | Lemma |  |
| `compose_embedding` | Lemma |  |
| `subsystem_trans` | Lemma |  |
| `subsystem_respects_has_type` | Lemma |  |
| `subsystem_preserves_level` | Lemma |  |
| `iso_implies_subsystem/antisym_weak/pi_contravariant_domain/sigma_covariant` | Lemma | ★ Pi контравариантен, Sigma ковариантен |
| `iso_implies_mutual_subsystem` | Lemma |  |
| `subsystem_antisym_weak` | Lemma |  |
| `subsystem_via_id` | Lemma |  |
| `embedding_injective_elems` | Lemma |  |
| `has_elem_subsystem_transfer` | Lemma |  |
| `subsystem_compose_explicit` | Lemma |  |
| `nat_gt5` | Definition |  |
| `nat_gt10` | Definition |  |
| `gt10_to_gt5_map` | Definition |  |
| `gt10_to_gt5_preserves` | Lemma |  |
| `nat_gt10_subsystem_nat_gt5/gt10_to_gt5/embeds_in_gt5` | Lemma/Definition | конкретный пример подтипа |

**Key lemmas (deep):**

- **`pi_contravariant_domain`** - Pi контравариантен в области, Sigma ковариантен — стандартная вариантность субтипинга, выведенная из вложений подсистем. Element-сторона: subtyping = embedding, вариантность следует из направления морфизмов. Конкретно nat-gt10 <: nat-gt5. _(subtyping, variance, subsystem)_

**Uniqueness - score 2 (methods).** Субтипинг через вложения подсистем (subsumption, Pi-контравариантность, Sigma-ковариантность).
> _Caveat:_ Субтипинг и вариантность стандартны; вклад — ToS-инстанс через подсистемы.

---

## #1784 - `src/SystemCategory.v` - score 2 (methods)

**The category of ToS systems: SystemCat with initial/terminal**

- **Topic.** Systems at a level as objects, SystemMorphisms as arrows, SystemCat as a Category, iso iff isomorphism, embedding=>mono, surjection=>epi, the empty system initial, the unit terminal, and L1 vacuity.
- **Role.** Category-of-systems core. Defines SystemCat/empty_system/unit_system. Imports SystemMorphism.
- **Counts.** Qed 29 / Admitted 0 / axioms 0
- **Imports.** ToS: TheoryOfSystems_Core_ERR; ToS: SystemMorphism; ToS: UniversePolymorphism; ToS: stdlib.Category
- **E/R/R.** _Elements:_ системы на уровне (объекты); морфизмы систем (стрелки). _Roles:_ SystemCat как категория; начальный/терминальный как универсальные роли. _Rules:_ композиция/тождество; iso ⟺ изоморфизм; пустая начальна, unit терминальна. _P4:_ системы образуют категорию; L1 вакуумен (нет системы с witness на L1) — типовая граница.
- **Classical counterpart.** Building a category (objects, morphisms, identity/composition, mono/epi, initial/terminal, iso) is standard; NEW is only the instance: ToS systems at a level form a category SystemCat with an initial empty and terminal unit, and the L1-vacuity observation.
- **Tags.** category, system-category, initial-terminal, methods

**Lemmas (26):**

| name | kind | role |
|---|---|---|
| `compose_compat` | Lemma |  |
| `SystemCat/SystemCat_valid/comp_is_compose/id_is_id/iso_iff_isomorphism` | Definition/Lemma | ★ категория систем |
| `SystemCat_eq_is_morphism_eq` | Lemma |  |
| `embedding_implies_SystemCat_mono` | Lemma |  |
| `surjection_implies_SystemCat_epi` | Lemma |  |
| `iso_pair_gives_SystemCat_iso` | Lemma |  |
| `SystemCat_iso_gives_iso_pair` | Lemma |  |
| `SystemCat_id_iso` | Lemma |  |
| `SystemCat_iso_compose` | Lemma |  |
| `embedding_implies_mono/surjection_implies_epi/iso_compose/comp_mono/comp_epi` | Lemma | вложение=моно, сюръекция=эпи |
| `empty_system/empty_is_initial/unit_system/unit_is_terminal/initial_unique/terminal_unique` | Definition/Lemma | ★ начальный (пустой) и терминальный (unit) объекты |
| `empty_morphism` | Definition |  |
| `empty_morphism_unique` | Lemma |  |
| `empty_system_LS` | Definition |  |
| `empty_system_LS_is_initial` | Lemma |  |
| `to_unit_morphism` | Definition |  |
| `unit_morphism_unique` | Lemma |  |
| `SystemCat_initial_unique` | Lemma |  |
| `SystemCat_terminal_unique` | Lemma |  |
| `SystemCat_iso_sym` | Lemma |  |
| `SystemCat_iso_is_mono` | Lemma |  |
| `SystemCat_iso_is_epi` | Lemma |  |
| `SystemCat_comp_mono` | Lemma |  |
| `SystemCat_comp_epi` | Lemma |  |
| `SystemCat_iso_in_opposite` | Lemma |  |
| `no_system_at_L1_with_witness/L1_criterion_absurd/SystemCat_L1_vacuous/LS_has_initial_and_terminal` | Lemma | L1-вакуумность |

**Key lemmas (deep):**

- **`empty_is_initial`** - Пустая система начальна, unit терминальна в SystemCat — даёт категории систем универсальные объекты. Element-сторона: ToS-системы — настоящая категория, на которой строятся функторы уровней (LevelFunctors) и сопряжение (LevelAdjunction). _(category, initial, terminal)_

**Uniqueness - score 2 (methods).** Категория ToS-систем SystemCat (mono/epi, начальный пустой/терминальный unit, iso⟺изоморфизм) + наблюдение L1-вакуумности.
> _Caveat:_ Построение категории стандартно; вклад — инстанс для ToS-систем как основа функторов/сопряжения уровней.

---

## #1785 - `src/SystemMorphism.v` - score 1 (exposition)

**System morphisms: identity, composition, embeddings, isomorphisms**

- **Topic.** SystemMorphism with identity/composition (associative, unital), morphism equality, embeddings (injective) and surjections, isomorphism pairs and their symmetry, and predicate equivalence under iso.
- **Role.** Foundation of SystemCat. Defines SystemMorphism/compose_morphism. Imports Core_ERR.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** ToS: TheoryOfSystems_Core_ERR
- **E/R/R.** _Elements:_ морфизмы систем; их композиции. _Roles:_ вложение (инъекция)/сюръекция/изоморфизм как роли морфизма. _Rules:_ композиция ассоциативна/унитальна; iso-пара симметрична. _P4:_ морфизмы конечно-структурны; изоморфизм = взаимное вложение+сюръекция.
- **Classical counterpart.** Structure-preserving maps with identity/composition, embeddings (mono), surjections (epi) and isomorphism pairs are standard; NEW: nothing -- the morphism layer the system category is built on.
- **Tags.** morphism, category, embedding, isomorphism, exposition

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `ElemOf` | Definition |  |
| `SystemMorphism/id_morphism/compose_morphism/morphism_eq/refl/sym/trans/compose_assoc/id_left/id_right` | Record/Definition/Lemma/Theorem | морфизмы, композиция (ассоц./унит.) |
| `is_embedding/is_surjection/embedding_injective/compose/surjection_compose/id_embedding` | Definition/Theorem | вложения и сюръекции замкнуты под композицией |
| `id_surjection` | Theorem |  |
| `is_iso_pair/is_isomorphism/iso_pair_symmetric/iso_symmetric/iso_pair_implies_embedding/surjection/iso_pair_predicate_equiv` | Definition/Theorem | ★ изоморфизм-пары и их свойства |
| `id_iso_pair` | Theorem |  |

**Key lemmas (deep):**

- **`compose_assoc`** - Композиция морфизмов систем ассоциативна и унитальна — категорные законы, делающие SystemMorphism основой SystemCat. Вложения/сюръекции замкнуты под композицией, изоморфизм = взаимное вложение+сюръекция. _(morphism, composition, category-laws)_

**Uniqueness - score 1 (exposition).** Морфизмы систем (композиция ассоц./унит., вложения=моно, сюръекции=эпи, изоморфизм-пары) — основа категории систем.
> _Caveat:_ Стандартный морфизменный слой; ценность инфраструктурная (под SystemCat).

---

## #1786 - `src/TaylorSeries.v` - score 2 (methods)

**Taylor approximation over Q: remainder bound, convexity, second-derivative test**

- **Topic.** First-order Taylor via FTC, the remainder bound, IBP-based remainder decomposition, Taylor convexity/concavity, the local-min (second-derivative) test, and the sandwich for constant-derivative.
- **Role.** Calculus chain (Taylor). By the code on 2026-12-26: imports CauchyReal, Differentiation, EVT_idx, IntegralApplications, MeanValueTheorem, RealField and RiemannIntegration.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith; ToS: CauchyReal; ToS: RealField; ToS: EVT_idx; ToS: Differentiation; ToS: MeanValueTheorem; ToS: RiemannIntegration; ToS: IntegralApplications
- **E/R/R.** _Elements:_ функции и производные; Тейлор-остаток. _Roles:_ Тейлор-приближение как роль локальной аппроксимации; остаток как роль ошибки. _Rules:_ taylor1_ftc; remainder bound; convexity из 2-й производной. _P4:_ Тейлор в эпсилон-форме над Q (Element): приближение с явным остатком, не бесконечный ряд.
- **Classical counterpart.** Taylor's theorem with remainder, the remainder bound, convexity/concavity from the second derivative and the second-derivative test are classical; NEW: nothing -- a constructive Q first-order Taylor with explicit remainder bounds.
- **Tags.** taylor, remainder, convexity, calculus, methods

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `udiff_const/bmt/taylor_remainder_udiff/taylor1_ftc/bound/affine/quadratic` | Lemma | ★ Тейлор-1 с остатком |
| `bmt_sq_udiff` | Lemma |  |
| `ibp_taylor1_decomp` | Lemma |  |
| `ibp_remainder_crude` | Lemma |  |
| `rs_bmt_half_sq` | Lemma |  |
| `taylor1_var_bound` | Lemma |  |
| `taylor_nonneg_remainder` | Lemma |  |
| `taylor_convexity/concavity/taylor_local_min/sandwich_const_deriv/sandwich` | Lemma | ★ выпуклость/тест второй производной |

**Key lemmas (deep):**

- **`taylor1_bound`** - Тейлор первого порядка с явной границей остатка над Q — Element-сторона: приближение функции линейным членом + контролируемая ошибка (не бесконечный ряд). Выпуклость и тест второй производной (taylor_local_min) выводятся отсюда. _(taylor, remainder-bound, convexity)_

**Uniqueness - score 2 (methods).** Тейлор-приближение над Q (остаток, выпуклость, тест второй производной) с явными границами.
> _Caveat:_ Теорема Тейлора классична; вклад — конструктивное Q-исполнение первого порядка.

---

## #1787 - `src/TernaryRepresentation_ERR.v` - score 2 (methods)

**Ternary representation over Q: digits, partial sums, structural separation**

- **Topic.** Ternary expansions, partial sums bounded in [0,1], digit extraction via Qfloor/Qfrac, the approximation error formula, structural digit separation, and the ternary-flip diagonal pieces.
- **Role.** Ternary substrate for DiagonalArgument_ERR. By the code on 2026-12-26: imports ToS_Axioms.
- **Counts.** Qed 54 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qfield, PeanoNat, Lia, ZArith; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ троичные разложения; цифры; частичные суммы. _Roles:_ троичное представление как роль кодирования реала в [0,1]. _Rules:_ partial_sum в [0,1]; extract_digit через Qfloor; structural separation. _P4:_ троичное представление — конечно-стадийный процесс над Q (Element); цифры извлекаются разрешимо.
- **Classical counterpart.** Ternary (base-3) positional representation of reals in [0,1] and digit extraction are classical; NEW: nothing -- the ternary machinery (partial sums, digit extraction via Qfloor, structural digit separation) over Q, supporting the digit-diagonal.
- **Tags.** ternary, representation, qfloor, digit-separation, methods

**Lemmas (54):**

| name | kind | role |
|---|---|---|
| `pow3/TernaryExp/partial_sum/to_Q/term_bound/partial_sum_in_unit/tail_bound_strong` | Fixpoint/Record/Definition/Lemma | троичные суммы в [0,1] |
| `Qpow3` | Definition |  |
| `Qpow3_pos` | Lemma |  |
| `Qpow3_nonzero` | Lemma |  |
| `Qpow3_S` | Lemma |  |
| `Qinv_pow3_pos` | Lemma |  |
| `inv_pow3_sum` | Lemma |  |
| `inv_pow3_mono` | Lemma |  |
| `digit_bounds` | Lemma |  |
| `digit_nonneg` | Lemma |  |
| `partial_sum_0` | Lemma |  |
| `partial_sum_S` | Lemma |  |
| `partial_sum_nonneg` | Lemma |  |
| `partial_sum_arith_helper` | Lemma |  |
| `partial_sum_bound_step` | Lemma |  |
| `partial_sum_bound` | Lemma |  |
| `partial_sum_mono` | Lemma |  |
| `Z_identity_tail` | Lemma |  |
| `Zpos_mul_assoc` | Lemma |  |
| `term_eq_diff` | Lemma |  |
| `Qminus_le_self` | Lemma |  |
| `tail_bound_max` | Lemma |  |
| `Qfloor/Qfrac/extract_digit/extract_digit_range/from_Q_raw/floor_approx_bound/extracted_equals_floor_exists` | Definition/Lemma | ★ извлечение цифр через Qfloor/Qfrac |
| `Qfloor_le` | Lemma |  |
| `Qfloor_lt` | Lemma |  |
| `Qfrac_bounds` | Lemma |  |
| `Qfloor_nonneg` | Lemma |  |
| `digit_contribution` | Definition |  |
| `extracted_partial_sum` | Fixpoint |  |
| `scaled_frac` | Definition |  |
| `scaled_frac_bounds` | Lemma |  |
| `Z_over_pos_eq_div` | Lemma |  |
| `floor_div_eq` | Lemma |  |
| `approx_error_formula` | Lemma |  |
| `digit_expansion_approx_weak` | Lemma |  |
| `digit_diff_contribution` | Lemma |  |
| `prefix_sum_eq` | Lemma |  |
| `structural_bound_le` | Lemma |  |
| `Q_sub_same_denom` | Lemma |  |
| `two_minus_one_pow3` | Lemma |  |
| `Qminus_le_nonneg` | Lemma |  |
| `Qlt_minus_neg` | Lemma |  |
| `Qge_minus_nonneg` | Lemma |  |
| `abs_diff_bound` | Lemma |  |
| `tail_nonneg` | Lemma |  |
| `tail_diff_bound` | Lemma |  |
| `digits_differ_by_two/structural_digit_separation/ternary_flip/diagonal_digit/diagonal_Q_separation_structural` | Lemma/Definition/Theorem | ★ структурное разделение цифр; flip |
| `ternary_flip_valid` | Lemma |  |
| `ternary_flip_differs` | Lemma |  |
| `ternary_flip_diff_ge_1` | Lemma |  |
| `diagonal_digit_valid` | Lemma |  |
| `diagonal_exp` | Definition |  |
| `diagonal_differs_structurally` | Theorem |  |
| `diagonal_partial` | Definition |  |

**Key lemmas (deep):**

- **`structural_digit_separation`** - Структурное разделение троичных цифр (различие ≥1 в позиции) над Q — несущий механизм цифровой диагонали (DiagonalArgument_ERR). Element-сторона: цифры извлекаются разрешимо через Qfloor/Qfrac, разделение конечно-проверяемо. _(ternary, digit-separation, qfloor)_

**Uniqueness - score 2 (methods).** Троичное представление над Q (частичные суммы в [0,1], извлечение цифр через Qfloor/Qfrac, структурное разделение) — субстрат цифровой диагонали.
> _Caveat:_ Позиционное представление классично; вклад — конструктивный Q-субстрат, замещённый трисекцией для несчётности.

---

## #1789 - `src/TheoryOfSystems_Core_ERR.v` - score 4 (synthesis+observation)

**The ToS core: levels, criteria, systems, places, generators, the E/R/R FunctionalSystem**

- **Topic.** Level (L1/LS) with the strict order level_lt; Criterion and System, whose label lies below their level; StructuredSystem, where one element has one place; generators whose step gives something other; the record FunctionalSystem with Elements, Roles and Rules. The theorems about the paradoxes say that no criterion carries the label of its own level.
- **Role.** The foundational hub of the repo: 112 files import it directly, 350 depend on it. Defines Level, Criterion, System, StructuredSystem, FunctionalSystem. Imports ToS_Axioms, but no theorem of the file uses an axiom.
- **Counts.** Qed 38 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, List, PeanoNat, Lia, Classical_Pred_Type, QArith, Qabs; ToS: ToS_Axioms
- **E/R/R.** _Elements:_ Level (L1/LS); Criterion, System; позиции (nat) и элементы на них; шаг процесса — номер вместе со значением (process_steps). _Roles:_ место элемента в StructuredSystem; отношение в FunctionalSystem (get_Roles); роли-функции с требованиями — в Roles.v. _Rules:_ метка критерия строго ниже уровня системы (crit_level_valid); порядок уровней строгий (level_lt_irrefl, level_lt_trans); один элемент — одно место (ss_L5_valid); шаг генератора даёт не то, с чего начал (pgen_productive). _P4:_ генератор и процесс конечной глубины; башня уровней без последнего этажа. Собрание всех систем не формируется: критерий не несёт метку собственного уровня.
- **Classical counterpart.** A strict order on labels of levels (ranks, types) against self-membership is a standard move. Here it stands in one set of records with places (one element, one place), generators of finite depth and the triad Elements / Roles / Rules.
- **Tags.** core, ERR, level-hierarchy, P1, P2, P3, L4, L5, foundation
- **Notes.** 15.12.2026 (аудит foundation, шаг 55, слово автора «Все А - делай»: 329-а … 332-а). Исправлен пример двух пустых систем (прежнему критерию отвечало число 4); L4_equiv_Difference доказано без classic; шаги процесса вместо значений; настоящее условие Коши; заглушка three_levels_of_being снята (теорема — foundation/ERRBeingAndStatus.v); слова об уровнях и о сущности — по страницам «Теория Систем» и «Тождество»; восстановлены знаки. Оценка 5 → 4. Определения Level, Criterion, System, StructuredSystem, FunctionalSystem не менялись.

**Lemmas (72):**

| name | kind | role |
|---|---|---|
| `Level/L2/L3/level_lt/level_depth` | Inductive/Definition/Fixpoint | метки уровней и порядок на них |
| `L4_level` | Definition |  |
| `level_lt_irrefl/trans/level_lt_depth/L1_lt_L2/L2_lt_L3` | Lemma | ★ порядок уровней строгий: иррефлексивен и транзитивен |
| `L1_lt_L3` | Lemma |  |
| `P1_no_self_membership` | Theorem | ★ P1 об уровнях: никакой уровень не предшествует самому себе |
| `russell_paradox_blocked/cantor_paradox_blocked_v1/no_self_level_elements/cantor_no_system_of_all_L2_systems` | Theorem | критерий не несёт метку собственного уровня; условие об области в доказательствах не участвует |
| `QCriterion` | Definition |  |
| `QSystem` | Definition |  |
| `StepCriterion` | Definition |  |
| `StepSystem` | Definition |  |
| `Sequence` | Definition |  |
| `total_to_assignment` | Definition |  |
| `Criterion/P2_valid/P2_always_holds/System/example_nat_system` | Record/Definition/Lemma | критерии и системы; P2 — поле записи критерия |
| `nat_gt_5_criterion` | Definition |  |
| `PositionBound` | Inductive |  |
| `UniquenessConstraint` | Inductive |  |
| `systems_intensionally_equal/P3_two_empty_systems_differ` | Definition/Theorem | ★ P3: «чётные простые больше двух» и «круглые квадраты» пусты, и это две системы |
| `even_primes_gt_2_crit` | Definition |  |
| `PlaneFigure` | Inductive |  |
| `round_squares_crit` | Definition |  |
| `empty_even_primes` | Definition |  |
| `empty_round_squares` | Definition |  |
| `SystemL2Index` | Definition |  |
| `SystemL2IndexCriterion` | Definition |  |
| `MathematicalAnalysis` | Definition |  |
| `RoleNecessity` | Inductive |  |
| `RoleSpec` | Record |  |
| `RoleInstance` | Record |  |
| `Generator` | Record |  |
| `Process` | Record |  |
| `unfold_gen` | Fixpoint |  |
| `Position` | Definition |  |
| `L4_principle/Difference_Exists/L4_holds_by_place/L4_equiv_Difference` | Definition/Theorem/Lemma | ★ в системе с местами у всякого различия есть основание — место; без аксиом |
| `StructuredSystem/element_at/PositionedAccess/access_determined_by_position/positioned_access_unique` | Record/Definition/Lemma | ★ место определяет элемент, элемент определяет место |
| `position_occupied` | Definition |  |
| `same_element_same_position` | Lemma |  |
| `L5_resolve/L5_resolve_le_all/L5_resolve_le_default` | Definition/Lemma | наименьшее из кандидатов и умолчания |
| `distinguishable_by_position` | Definition |  |
| `distinguishable_by_predicate` | Definition |  |
| `differentiated` | Definition |  |
| `system_update/update_preserves_L5/update_preserves_L4/update_increases_size` | Definition/Lemma | допустимая вставка сохраняет места и прибавляет ровно один элемент |
| `update_element_present` | Lemma |  |
| `update_preserves_old` | Lemma |  |
| `system_size` | Definition |  |
| `filter_ext_in_nat` | Lemma |  |
| `NoDup_seq_local` | Lemma |  |
| `CompleteSystem` | Record |  |
| `access_at` | Definition |  |
| `ProductiveGenerator/StructuredProcess/sp_L4_implies_grounded/unfold_productive` | Record/Lemma/Fixpoint | генератор без холостого шага; повтор он не исключает (CoreRecordsDerived.v) |
| `process_step_grounded` | Definition |  |
| `ElemType` | Definition |  |
| `position_free` | Definition |  |
| `distinguishable_from_all` | Definition |  |
| `InsertionValid` | Record |  |
| `update_assignment` | Definition |  |
| `constant_values_break_L5/injective_assignment_L5/functional_assignment_L5/process_steps/cauchy_like` | Lemma/Definition | ★ всякий процесс — система своих шагов; одних значений мало |
| `step_assignment` | Definition |  |
| `CauchyStructuredSystem` | Record |  |
| `EnumerationCriterion` | Definition |  |
| `Constitution` | Definition |  |
| `TrivialConstitution` | Definition |  |
| `EquivalenceConstitution` | Definition |  |
| `FunctionalSystem/get_Elements/get_Roles/get_Rules/NatOrderFunctionalSystem` | Record/Definition | ★ запись E/R/R: область, отношение, конституция |
| `ERR_Process/ERR_CauchyProcess/err_cauchy_equiv*/EnumerationFunctionalSystem/err_self_reference_blocked` | Definition/Record/Lemma/Theorem | процессы и их перечисления как функциональные системы |
| `ERR_Q_close` | Definition |  |
| `ERR_is_Cauchy` | Definition |  |
| `RealProcessFunctionalSystem` | Definition |  |
| `ERR_Enumeration` | Definition |  |
| `err_enum_equiv` | Definition |  |
| `err_enum_equiv_refl` | Lemma |  |
| `err_enum_equiv_sym` | Lemma |  |
| `err_enum_equiv_trans` | Lemma |  |

**Key lemmas (deep):**

- **`L4_holds_by_place`** - В StructuredSystem одно место несёт один элемент, а один элемент стоит на одном месте. Поэтому разные элементы всегда стоят на разных местах: место уже есть основание различия. L4_principle и Difference_Exists выполнены в каждой такой системе без аксиом; их равносильность (L4_equiv_Difference) — следствие. До 15.12.2026 она доказывалась с classic. _(L4, L5, places)_
- **`P3_two_empty_systems_differ`** - Обе системы пусты, и они различны: критерий одной говорит о числах, другой — о фигурах. Различие доказано через области критериев. Два всюду ложных условия на одной области эта запись не различает. _(P3, identity)_
- **`russell_paradox_blocked`** - Критерий уровня L2 не несёт метку L2: поле crit_level_valid потребовало бы L2 << L2, а это опровергнуто. Условие crit_domain = System L2 в доказательстве не используется. Само собрание Рассела разобрано в foundation/TransfiniteInductionLevel.v. Чтение: парадокс не формируется. _(russell, P1, P2)_
- **`FunctionalSystem`** - Запись E/R/R: область (Элементы), отношение на ней (Роли), конституция (Правила) и метка уровня каждого элемента ниже уровня системы. _(ERR, functional-system, core)_

**Uniqueness - score 4 (synthesis+observation).** Несущее основание библиотеки: законы, уровни, места и триада Элементы / Роли / Правила в одном наборе записей; основание различия в системе с местами доказано из самих мест, без аксиом.
> _Caveat:_ Иерархия против самочленства известна (типы, ранги). Теоремы о парадоксах говорят о метке критерия, а не о самом собрании всех систем. Уровень критерия с типом его области не связан.

---

## #1793 - `src/ToS_Axioms.v` - score 4 (synthesis+observation)

**The two ToS axioms: classic (L3) and L4_witness (P4)**

- **Topic.** The repo's exactly-two axioms centralized: classic (excluded middle, ToS law L3) re-exported from Distinction, L4_witness (ex -> sig constructive witness, P4), and NNPP derived from classic.
- **Role.** Axiom centralization hub (foundation cluster). Imported wherever LEM or constructive witnesses are needed.
- **Counts.** Qed 2 / Admitted 0 / axioms 2
- **Imports.** Stdlib: Logic.Classical_Prop
- **E/R/R.** _Elements:_ две аксиомы как именованные сущности. _Roles:_ classic = роль L3 (исключённое третье); L4_witness = роль P4 (конструктивный свидетель). _Rules:_ ex ⟹ sig (L4_witness); NNPP выводится из classic. _P4:_ ровно ДВЕ аксиомы, помеченные законами ToS; всё остальное — 0-аксиомно; честная централизация цены логики.
- **Classical counterpart.** Excluded middle (LEM) and the choice/constructive-indefinite-description bridge are classical logical axioms; NEW is only the deliberate MINIMALITY and ToS-law labelling: exactly two axioms (classic=L3, L4_witness=P4) centralized, with NNPP derived.
- **Tags.** axioms, LEM, L3, P4, minimality, foundation
- **Notes.** This file legitimately declares 2 axioms (the repo's only core axioms); axioms=2 here is correct, not a 0-axiom file. Imports note (hand-written, moved from the imports field 2026-12-23): foundation.Distinction (classic).

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `L4_witness` | Axiom |  |
| `L3_informative/L4_definite` | Lemma | законы-метки для двух аксиом |
| `NNPP_from_L3` | Lemma | ★ двойное отрицание выводится из classic (L3) |

**Key lemmas (deep):**

- **`NNPP_from_L3`** - Двойное отрицание (NNPP) выведено из classic — показывает, что центральная логическая сила репо сведена к ОДНОЙ аксиоме L3 (плюс L4_witness для свидетелей). Минимальность axiom-базы = честность всего проекта (0-axiom повсюду, кроме этих двух). _(LEM, NNPP, axiom-minimality)_

**Uniqueness - score 4 (synthesis+observation).** РОВНО две аксиомы (classic=L3, L4_witness=P4) централизованы и помечены законами ToS; всё остальное в репо 0-аксиомно. Минимальность axiom-базы как принцип.
> _Caveat:_ LEM и конструктивное описание — стандартные аксиомы; уникальность — в дисциплине минимальности + ToS-маркировке, не в самих аксиомах.

---

## #1794 - `src/ToS_Lang_Extraction.v` - score 1 (exposition)

**ToS language extraction: checker/evaluator computable, structurally recursive**

- **Topic.** Constructor-dichotomy computability of typecheck/typecheck_ann/eval/classify/safe_eval/erase (option None-or-Some, EvalResult trichotomy, valuehood decidability, erased-size successor); structural recursion is certified by Coq's termination checker, not restated in-logic.
- **Role.** Type-theory (extraction readiness for the language). Imports TypeChecker/Evaluator. June 2026 wave-4 tail: all 6 computable-lemmas were the vacuous exists r, f x = r -> constructor dichotomies; the 2 structurally_recursive duplicates DELETED (vacuity documents nothing) — 8 Qed -> 6.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, extraction.ExtrOcamlBasic, extraction.ExtrOcamlNatInt; ToS: TheoryOfSystems_Core_ERR; ToS: UniversePolymorphism; ToS: Expressions; ToS: Reduction; ToS: Typing_Expr; ToS: TypeChecker; ToS: Evaluator
- **E/R/R.** _Elements:_ проверяльщик/вычислитель ToS-языка. _Roles:_ вычислимость как конструкторная дихотомия результата (роль извлекаемости). _Rules:_ extraction_*_computable: option None-or-Some; EvalResult-трихотомия; разрешимость значения; размер стирания = successor. _P4:_ результат checker/evaluator инспектируем по конструкторам (Element) ⟹ извлекаемы в OCaml (tos_lang); структурная рекурсия сертифицируется при определении Fixpoint.
- **Classical counterpart.** That a type checker/evaluator is computable and structurally recursive (hence extractable to OCaml) is routine; NEW: nothing -- the computability/structural-recursion witnesses for the ToS language checker/evaluator.
- **Tags.** extraction, computable, type-checker, exposition

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `extraction_typecheck_computable` | Lemma |  |
| `extraction_typecheck_ann_computable` | Lemma |  |
| `extraction_eval_computable` | Lemma |  |
| `extraction_classify_computable` | Lemma |  |
| `extraction_safe_eval_computable` | Lemma |  |
| `extraction_typecheck/ann/eval/classify/safe_eval/erase_computable` | Lemma | ★ конструкторные дихотомии результатов checker/eval |

**Key lemmas (deep):**

- **`extraction_classify_computable`** - Результат classify_eval инспектируем: ER_Value/ER_Partial/ER_TypeError — настоящая трихотомия (June 2026: была вакуумная exists r, _ = r). Element-сторона: верифицированный язык не только доказан безопасным, но и ИСПОЛНИМ — мост к extraction/tos_lang. _(extraction, computable, constructor-dichotomy)_

**Uniqueness - score 1 (exposition).** Вычислимость и структурная рекурсия checker/evaluator ToS-языка ⟹ извлекаемость в OCaml (tos_lang CLI).
> _Caveat:_ Извлекаемость структурно-рекурсивных функций рутинна; ценность — исполнимость верифицированного языка.

---

## #1795 - `src/TypeChecker.v` - score 2 (methods)

**The ToS type checker: sound, deterministic, with annotations**

- **Topic.** typecheck (sound, deterministic) with inversion lemmas per construct, the annotated typecheck_ann over ExprAnn with erase_ann, soundness of the annotated checker, and worked examples.
- **Role.** Type-theory (decidable checker). Defines typecheck/typecheck_ann. Imports Typing_Expr.
- **Counts.** Qed 26 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, Lists.List; ToS: TheoryOfSystems_Core_ERR; ToS: UniversePolymorphism; ToS: Expressions; ToS: Typing_Expr
- **E/R/R.** _Elements:_ проверяльщик типов typecheck; аннотированные ExprAnn. _Roles:_ type checker как разрешающая роль (Some T корректно); аннотации с erasure. _Rules:_ typecheck_sound; deterministic; typecheck_ann_sound с erase_ann. _P4:_ типизация РАЗРЕШИМА (typecheck вычислим, sound, детерминирован) — Element-сторона; аннотации стираемы (erase_ann).
- **Classical counterpart.** A decidable bidirectional type checker, sound (typecheck=Some T => has type T) and deterministic, plus an annotated variant with erasure, is standard; NEW: nothing -- the ToS language checker (typecheck/typecheck_ann) sound and deterministic.
- **Tags.** type-checker, decidable, sound, annotations, type-theory, methods

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `typecheck/typecheck_sound/var/const/system/app_inversion/pair_inversion/deterministic` | Fixpoint/Theorem/Lemma | ★ проверяльщик sound и детерминирован |
| `typecheck_lam_none` | Lemma |  |
| `typecheck_elem_none` | Lemma |  |
| `typecheck_layer_none` | Lemma |  |
| `typecheck_resolve` | Lemma |  |
| `typecheck_fst_inversion` | Lemma |  |
| `typecheck_snd_inversion` | Lemma |  |
| `typecheck_observe_inversion` | Lemma |  |
| `ExprAnn/erase_ann/typecheck_ann/typecheck_ann_sound/deterministic` | Inductive/Fixpoint/Theorem/Lemma | ★ аннотированный проверяльщик + erasure |
| `typecheck_ann_var` | Lemma |  |
| `typecheck_ann_const` | Lemma |  |
| `typecheck_ann_system` | Lemma |  |
| `typecheck_ann_lam` | Lemma |  |
| `typecheck_identity/app_identity/pair_example/nested_lam/resolve_example` | Example | проработанные примеры |
| `typecheck_fst_example` | Example |  |

**Key lemmas (deep):**

- **`typecheck_sound`** - Проверяльщик типов КОРРЕКТЕН (typecheck G e = Some T ⟹ G ⊢ e:T) и детерминирован — типизация ToS-языка РАЗРЕШИМА. Element-сторона: типы вычисляются, не угадываются; аннотированный вариант (typecheck_ann) поддерживает erasure для извлечения. Основа Evaluator/AIInterface. _(type-checker, decidable, sound)_

**Uniqueness - score 2 (methods).** Разрешимый корректный детерминированный проверяльщик типов ToS-языка (typecheck/typecheck_ann + erasure).
> _Caveat:_ Бидирекциональная проверка типов стандартна; вклад — ToS-инстанс, основа safe_eval/AI-пайплайна.

---

## #1796 - `src/TypeSafety.v` - score 3 (methods)

**Type safety: tos_lang_main_theorem (well-typed never stuck) + no paradox**

- **Topic.** The combined type safety (preservation + progress), P4 evaluation terminates, no stuck state, determinism/confluence, multi-step safety, the main theorem tos_lang_main_theorem, and safety_implies_no_paradox.
- **Role.** Type-theory capstone. Combines SubjectReduction + Progress. Imports both. June 2026 wave-4 tail: P4_evaluation_terminates -> valuehood-decidability form, following the rewritten Reduction.eval_fuel_terminates.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Lists.List, Arith.PeanoNat; ToS: Expressions; ToS: Reduction; ToS: Typing_Expr; ToS: SubjectReduction; ToS: Progress
- **E/R/R.** _Elements:_ типизированные вычисления. _Roles:_ type-safety как роль (не застревает); безопасность ⟹ нет парадокса. _Rules:_ preservation + progress ⟹ safety; eval terminates; safety_implies_no_paradox. _P4:_ type-safe вычисление ФИНИТНО завершается без аварийного застревания (P4); безопасность ⟹ нет парадокса (стыковка с Soundness).
- **Classical counterpart.** Type safety (well-typed terms don't get stuck; preservation + progress) is the standard syntactic-safety theorem; NEW is only the ToS capstone tos_lang_main_theorem and the tie safety => no paradox.
- **Tags.** type-safety, main-theorem, no-paradox, type-theory, methods
- **Notes.** PowerShell flagged Adm=1 but it is a comment mention; actual Admitted = 0. 15.12.2026 (аудит тома, Часть XV, 336-а): комментарий к P4_evaluation_terminates указывает, где доказано завершение типизированной программы, — TypedTermination.well_typed_terminates.

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `type_safety/P4_evaluation_terminates/no_stuck_state/eval_deterministic/step_confluence` | Theorem | ★ type-safety (preservation+progress), финитность |
| `safety_chain` | Theorem |  |
| `multi_step_safety` | Theorem |  |
| `eval_fuel_progress` | Theorem |  |
| `tos_lang_main_theorem/safety_implies_no_paradox/value_is_normal_form/type_safety_strong` | Theorem | ★ главная теорема языка; безопасность ⟹ нет парадокса |
| `preservation_two_steps` | Theorem |  |

**Key lemmas (deep):**

- **`tos_lang_main_theorem`** - Главная теорема ToS-языка: well-typed + топливо ⟹ well-typed результат без застревания (preservation+progress скомбинированы), вычисление финитно завершается (P4). safety_implies_no_paradox связывает с парадокс-блокировкой (Soundness). Капстоун верифицированного ядра языка. _(type-safety, main-theorem, no-paradox, P4)_

**Uniqueness - score 3 (methods).** Type-safety ToS-языка (tos_lang_main_theorem: well-typed никогда не застревает, финитно завершается) + стыковка safety ⟹ нет парадокса.
> _Caveat:_ Type-safety (preservation+progress) — стандартная метатеория; вклад — ToS-капстоун + связь с парадокс-блокировкой. Слово 'Admitted' в комментарии (0 реальных).

---

## #1797 - `src/Typing_Expr.v` - score 2 (methods)

**Typing for the ToS language: types, canonical forms, weakening/substitution**

- **Topic.** The Ty types (arrow/pair/nat/system), expr_has_type, canonical forms per type, type uniqueness, weakening, substitution preserves typing, and resolve/observe/app typing.
- **Role.** Type-theory core (the typing relation). Defines expr_has_type. Imports Expressions.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, micromega.Lia, Lists.List; ToS: TheoryOfSystems_Core_ERR; ToS: UniversePolymorphism; ToS: Expressions
- **E/R/R.** _Elements:_ типы Ty (arrow/pair/nat/system); контексты. _Roles:_ отношение типизации; канонические формы; уникальность типа. _Rules:_ weakening; substitution_preserves_typing; canonical forms. _P4:_ типизация конечно-проверяема; канонические формы и уникальность типа — типовая дисциплина (Element).
- **Classical counterpart.** A typing relation with arrow/pair/nat/system types, canonical forms, weakening and substitution-preserves-typing is standard; NEW: nothing -- the ToS language typing with system types and resolve/observe typing.
- **Tags.** typing, type-theory, canonical-forms, substitution, methods

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `Ty/TyCtx/expr_has_type/ty_eq_dec/const_has_type_nat/lam_has_type_arrow/system_has_type_system` | Inductive/Definition/Lemma | типы и отношение типизации |
| `var_type_unique/canonical_arrow/pair/nat/system/value_has_type_inv` | Lemma | ★ канонические формы; уникальность типа |
| `empty_ctx_no_var` | Lemma |  |
| `typing_in_empty_ctx` | Lemma |  |
| `nth_error_app_split` | Lemma |  |
| `identity_well_typed` | Lemma |  |
| `weakening_general/expr/substitution_preserves_typing/resolve_preserves_type/app_type_arrow/observe_type` | Lemma | ★ weakening; подстановка сохраняет тип |
| `substitution_preserves_typing_general` | Lemma |  |
| `fst_type_consistent` | Lemma |  |
| `snd_type_consistent` | Lemma |  |

**Key lemmas (deep):**

- **`substitution_preserves_typing`** - Подстановка сохраняет типизацию — несущая лемма для subject reduction (preservation). Element-сторона: типы устойчивы к редукции; канонические формы (value_has_type_inv) питают progress. Основа type-safety ToS-языка. _(typing, substitution, preservation-lemma)_

**Uniqueness - score 2 (methods).** Типизация ToS-языка (arrow/pair/nat/system, канонические формы, weakening, подстановка сохраняет тип) — основа type-safety.
> _Caveat:_ Правила типизации стандартны; вклад — ToS-инстанс с system-типами, основа метатеории.

---

## #1798 - `src/UniformConvergence.v` - score 2 (methods)

**Uniform convergence over Q: continuity, limit-integral/derivative exchange, Dini**

- **Topic.** Uniform vs pointwise convergence, uniform Cauchy, uniform limit of continuous is continuous, integral/derivative limit exchange, uniform limit preserves derivative bounds, and Dini's monotone theorem.
- **Role.** Calculus chain (uniform convergence). Dec 2026: the aborted attempt derivative_limit_exchange is removed from the file (decision 540-A of 2026-12-23); earlier mentions of Abort in this record describe the state before that. By the code on 2026-12-26: imports CauchyReal, Completeness, Differentiation, IntegralApplications, MeanValueTheorem, MonotoneConvergence and RiemannIntegration.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat; ToS: CauchyReal; ToS: Completeness; ToS: MonotoneConvergence; ToS: Differentiation; ToS: MeanValueTheorem; ToS: RiemannIntegration; ToS: IntegralApplications
- **E/R/R.** _Elements:_ последовательности функций; равномерная/точечная сходимость. _Roles:_ равномерный предел как роль (сохраняет непрерывность); обмен предела с интегралом/производной. _Rules:_ uniform_limit_continuous; integral/derivative_limit_exchange; Dini. _P4:_ равномерная сходимость с явным модулем (Element); обмен пределов обоснован равномерностью, не постулирован.
- **Classical counterpart.** Uniform convergence, uniform limit of continuous is continuous, exchange of limit with integral/derivative, and Dini's theorem are classical; NEW: nothing -- a constructive Q treatment with explicit moduli.
- **Tags.** uniform-convergence, continuity, dini, calculus, methods

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `fun_seq/pointwise_converges/uniform_converges/uniform_cauchy/uniform_implies_pointwise/uniform_limit_unique` | Definition/Theorem | равномерная/точечная сходимость |
| `pointwise_limit_const` | Theorem |  |
| `uniform_limit_const` | Theorem |  |
| `continuous_on` | Definition |  |
| `uniform_limit_continuous_at/on/integral_limit_exchange/derivative_limit_exchange/uniform_deriv_preserves_bound/dini_monotone` | Theorem | ★ непрерывность предела; обмен с интегралом/производной; Dini |
| `uniform_cauchy_of_convergent` | Theorem |  |
| `uniform_cauchy_pointwise` | Theorem |  |
| `riemann_sum_sub` | Lemma |  |
| `riemann_sum_close` | Theorem |  |
| `integral_uniform_cauchy` | Theorem |  |
| `riemann_sum_uniform_bound` | Theorem |  |
| `udiff_close` | Theorem |  |
| `bounded_deriv_diff_increment` | Theorem |  |
| `uniform_limit_add` | Theorem |  |
| `finite_max_N` | Lemma |  |

**Key lemmas (deep):**

- **`uniform_limit_continuous_on`** - Равномерный предел непрерывных функций непрерывен (с явным модулем) над Q — ядро равномерной сходимости. Обмен предела с интегралом/производной обоснован равномерностью; Dini связывает монотонную + точечную с равномерной. Element-сторона с вычислимыми модулями. _(uniform-convergence, continuity, limit-exchange)_

**Uniqueness - score 2 (methods).** Равномерная сходимость над Q (непрерывность предела, обмен с интегралом/производной, Dini) с явными модулями.
> _Caveat:_ Равномерная сходимость классична; вклад — конструктивное Q-исполнение.

---

## #1799 - `src/UniversePolymorphism.v` - score 2 (methods)

**Level arithmetic: addition, LS injective-not-surjective, trichotomy**

- **Topic.** Level addition (assoc, monotone), level depth additive/injective, LS injective but not surjective, forall-levels quantification and induction, L1 minimal, and level trichotomy.
- **Role.** Foundation (level/universe arithmetic). Imports Core_ERR.
- **Counts.** Qed 23 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, Lia; ToS: TheoryOfSystems_Core_ERR
- **E/R/R.** _Elements:_ уровни и их арифметика (level_add). _Roles:_ сложение/преемник уровней как роли; L1 минимален. _Rules:_ level_add ассоц./монотонно; LS инъективен, не сюръективен; трихотомия. _P4:_ уровневая арифметика конечно-структурна; LS не сюръективен ⟹ иерархия растёт без верха (role-limit-узор).
- **Classical counterpart.** Level/universe arithmetic (addition, monotonicity, a successor that is injective but not surjective, trichotomy) is standard; NEW is only the ToS level instance: level_add, LS not surjective, forall-levels induction, L1 minimal.
- **Tags.** level-arithmetic, universe, successor, trichotomy, methods

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `level_add/zero/succ/assoc/monotone/level_depth_add/injective` | Fixpoint/Lemma | ★ сложение уровней (ассоц./монотонно) |
| `level_depth_positive` | Lemma |  |
| `level_lt_depth_gap` | Lemma |  |
| `level_eq_dec` | Lemma |  |
| `LS_injective/LS_not_surjective/level_lt_LS/L1_minimal/level_trichotomy/level_lt_dec` | Lemma | ★ LS инъективен не сюръективен; трихотомия; L1 минимален |
| `level_pred_exists` | Lemma |  |
| `level_lt_antisym` | Lemma |  |
| `L1_lt_any_LS` | Lemma |  |
| `any_LS_gt_L1` | Lemma |  |
| `ForAllLevels/forall_levels_impl/conj/induction/LS_preserves_lt` | Definition/Lemma | квантификация и индукция по уровням |
| `level_add_preserves_lt` | Lemma |  |

**Key lemmas (deep):**

- **`LS_not_surjective`** - Преемник уровня LS инъективен, но НЕ сюръективен — иерархия уровней растёт без верха (тот же role-limit-узор no-maximum, что no_maximal_rung/cardinality). L1 минимален (низ). Element-сторона: уровневая арифметика разрешима, но восхождение неограниченно. _(level-arithmetic, successor, no-maximum)_

**Uniqueness - score 2 (methods).** Арифметика уровней (сложение ассоц./монотонно, LS инъективен-не-сюръективен, трихотомия, L1 минимален) — иерархия растёт без верха.
> _Caveat:_ Уровневая арифметика стандартна; вклад — ToS-инстанс + узор no-maximum.

---

## #1862 - `src/Andre_reflection.v` - score 2 (methods)

**Andre's reflection form of the Catalan number: C_n = C(2n,n) - C(2n,n+1), with explicit reflection involution**

- **Topic.** Derives the second classical closed form of the Catalan number, C_n = C(2n,n) - C(2n,n+1), algebraically equivalent to the cycle-lemma form C(2n,n)/(n+1) from Catalan.v, and exhibits the genuine reflection involution reflect_at (flip steps after an index) with its count-transfer lemmas.
- **Role.** Companion to Catalan.v: imports num_dyck, binomial, catalan_explicit_formula, Path/Step and the count_* machinery from it; Catalan_recurrence does not import it; not imported by other files. Standalone combinatorics, no downstream physics.
- **Counts.** Qed 20 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat Factorial List Lia ZArith ArithRing Permutation; ToS.Catalan
- **E/R/R.** _Elements:_ пути-списки шагов {U=true,D=false} (Path); 'плохие' сбалансированные пути (касаются y=-1); длины-2n пути с (n+1) D-шагами — все конечны (P4). _Roles:_ отражение reflect_at k = роль-операция L2 на L1-путях (хранит первые k шагов, инвертирует остаток); первый спуск ниже 0 = L5-каноническая позиция (наименьший индекс). _Rules:_ тождество (n+1)·C(2n,n+1) = n·C(2n,n) (замкнутый образ отражения); reflect_at — инволюция (flip_step∘flip_step=id); count_U/count_D переносятся через отражение. _P4:_ ОДНО значение C_n, ДВА L5-канонических разреза: cycle-lemma (орбита, argmin) против reflection (инволюция на плохих путях, первый спуск). Слабый инстанс L4 (достаточное основание): у замкнутой формы несколько комбинаторных ПРИЧИН.
- **Classical counterpart.** Andre's reflection principle (1887) and the closed form C_n = C(2n,n) - C(2n,n+1) are textbook combinatorics (Catalan numbers, ballot problem); the identity (n+1)C(2n,n+1)=nC(2n,n) is elementary. NEW here is only the 0-axiom nat-level Coq formalization (involution reflect_at proved an involution, count-transfer lemmas) and the explicit machine-checked equivalence with the cycle-lemma form of Catalan.v; no new mathematics.
- **Tags.** catalan, combinatorics, reflection, involution, binomial, nat, no-AC

**Lemmas (25):**

| name | kind | role |
|---|---|---|
| `binomial_andre_identity` | Lemma | ★ ключевое тождество (n+1)·C(2n,n+1) = n·C(2n,n) (через binomial_fact, отмена факториалов) |
| `binomial_2n_n_ge_n1` | Lemma | C(2n,n+1) <= C(2n,n) (чтобы вычитание в nat не уходило в 0) |
| `catalan_andre_formula` | Theorem | ★ Andre: num_dyck n = C(2n,n) - C(2n,n+1) |
| `catalan_cycle_form` | Theorem | cycle-форма (n+1)·num_dyck n = C(2n,n) (= catalan_explicit_formula) |
| `catalan_andre_form` | Theorem | Andre-форма без вычитания: num_dyck n + C(2n,n+1) = C(2n,n) |
| `catalan_forms_consistent` | Theorem | взаимная согласованность cycle-формы и Andre-формы (Qed-проверка) |
| `flip_step` | Definition | инверсия одного шага U<->D |
| `reflect_at` | Definition | отражение в позиции k: firstn k ++ map flip_step (skipn k) |
| `first_neg_idx_aux` | Fixpoint | наименьший индекс, где префиксная сумма впервые достигает -1 |
| `first_neg_idx` | Definition | обёртка first_neg_idx_aux p 0 0 |
| `flip_step_involution` | Lemma | flip_step — инволюция |
| `map_flip_step_involution` | Lemma | map flip_step — инволюция на списках |
| `reflect_at_length` | Lemma | reflect_at сохраняет длину пути |
| `count_U_map_flip` | Lemma | count_U (map flip_step l) = count_D l |
| `count_D_map_flip` | Lemma | count_D (map flip_step l) = count_U l |
| `count_U_reflect_at` | Lemma | count_U после отражения = count_U(firstn) + count_D(skipn) |
| `count_D_reflect_at` | Lemma | count_D после отражения = count_D(firstn) + count_U(skipn) |
| `count_U_split` | Lemma | count_U p = count_U(firstn k) + count_U(skipn k) |
| `count_D_split` | Lemma | count_D p = count_D(firstn k) + count_D(skipn k) |
| `reflect_at_involution` | Lemma | ★ reflect_at k — инволюция (reflect_at k (reflect_at k p) = p) |
| `is_balanced_b` | Definition | булев тест: count_U = n и count_D = n |
| `num_balanced_binomial` | Lemma | число сбалансированных путей длины 2n = C(2n,n) |
| `num_paths_n1_D_binomial` | Lemma | число путей длины 2n с (n+1) D-шагами = C(2n,n+1) |
| `bad_balanced_count` | Theorem | #{плохих сбалансированных} = C(2n,n) - num_dyck n = C(2n,n+1) |
| `reflection_bijection_cardinality` | Theorem | итог биекции-отражения = catalan_andre_form |

**Key lemmas (deep):**

- **`binomial_andre_identity`** - Алгебраическое сердце файла: (n+1)·C(2n,n+1) = n·C(2n,n). Доказано через binomial_fact (связь биномов с факториалами) и отмену общего множителя fact(Sn')·fact n'; это замкнутый образ комбинаторной биекции-отражения между 'плохими' путями и длины-2n путями с (n+1) D-шагами. Из него обе формы Каталана выводятся как Qed. Честно: само тождество классично и элементарно. _(binomial, andre, identity, catalan)_
- **`reflect_at_involution`** - Настоящая (не только алгебраическая) инволюция Andre: отразить хвост пути после индекса k и отразить ещё раз = тождество. Это единственный геном-факт, дающий биективное, а не чисто счётное, обоснование формулы C(2n,n)-C(2n,n+1). В ToS-прочтении это L5-каноническая операция (первый спуск задаёт уникальный k). Тем не менее полная Permutation-биекция между множествами здесь НЕ собрана — кардинальность (bad_balanced_count) берётся из catalan_andre_formula, а инволюция стоит рядом как структурный свидетель. _(involution, reflection, bijection, L5)_
- **`catalan_forms_consistent`** - Демонстрирует тезис файла: ОДНО C_n, ДВЕ L5-канонические биекции (орбита-цикл против инволюции-отражение), численно тождественные. Уровень — методический/экспозиционный: оба классических вывода Каталана сведены в один Coq-файл с машинной проверкой их эквивалентности; новизна только в 0-аксиомной формализации над nat, не в математике. _(consistency, dual-derivation, L4)_

**Uniqueness - score 2 (methods).** Вторая (отражательная) замкнутая форма числа Каталана и настоящая инволюция reflect_at, машинно сведённые к cycle-форме Catalan.v; всё над nat, 0 аксиом, 0 AC.
> _Caveat:_ Полностью классика (принцип отражения Andre, формула C(2n,n)-C(2n,n+1)). Ново только формализация. Честный пробел: полная Permutation-биекция между плохими путями и (n+1)-D путями НЕ собрана — кардинальность берётся алгебраически из catalan_andre_formula, инволюция стоит как структурный, не доведённый до счёта, свидетель.

---

## #1863 - `src/CantorHeineQ.v` - score 3 (new-framing)

**Cantor-Heine FAILS over Q: f(x)=1/(x^2-2) on [1,2]∩Q is pointwise-continuous but not uniformly continuous**

- **Topic.** Builds a concrete rational witness that the Cantor-Heine theorem (pointwise continuity on a compact => uniform continuity) genuinely fails over Q: at the absent √2-pole f=1/(x^2-2) is continuous at every rational point of [1,2]∩Q, yet Pell convergents make |f| blow up so that |f(x_k)-f(x_{k+1})|>=1 across arbitrarily small windows.
- **Role.** Closes FORMALIZATION-BACKLOG F-21 against analysis/Continuity.v. Imports Sqrt2Approx (Pell witness sx/qq/pp), analysis.Sqrt2Irrational (no_rational_sqrt2), analysis.Continuity (continuous_on / uniformly_continuous_on). Sibling of QIntervalNotCompact (F-20, the compactness step that fails). No reuse downstream; honest-limitation content.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lqa ZArith Lia Qminmax; ToS.Sqrt2Approx; ToS.analysis.Sqrt2Irrational; ToS.analysis.Continuity
- **E/R/R.** _Elements:_ рациональные точки [1,2]∩Q; Пелля-приближения x_k = sx k; значения f(x_k) = ±q_k^2 — все актуальны (P4). _Roles:_ √2-полюс = role-limit (отсутствующая особенность, недостижимая из Q); равномерность = роль-ТРЕБОВАНИЕ, не следствие непрерывности. _Rules:_ f непрерывна поточечно (знаменатель отделён от 0 у каждой точки, δ=min(\|A0\|/8, ε\|A0\|^2/16)); равномерность ломается у √2-зазора (соседние x_k 1/(q_k q_{k+1})-близки, но \|f x_k - f x_{k+1}\| >= q_{k+1}^2 - q_k^2 >= 1). _P4:_ непрерывное-но-не-равномерное = ДОКАЗАННЫЙ контрпример: Cantor-Heine над Q ложен, потому что шаг компактности проваливается у √2-зазора (F-20). ToS не нуждается в Cantor-Heine: равномерность = явное правило-роль (Липшиц-маршрут Continuity.lipschitz_uniform).
- **Classical counterpart.** The Cantor-Heine theorem (continuous on a compact metric space => uniformly continuous) is classical, as is the fact that it requires completeness/compactness and fails on non-complete or non-compact domains (e.g. 1/x on (0,1)). NEW here is the explicit machine-checked rational witness over [1,2]∩Q built from Pell convergents (\|x_k^2-2\|=1/q_k^2 exactly), tying the failure precisely to the absent-√2 pole and the parallel Q-non-compactness (QIntervalNotCompact, F-20); the negative phenomenon is known, the concrete Q-only formalization is the contribution.
- **Tags.** cantor-heine, uniform-continuity, Q-limitation, sqrt2, pell, no-completeness, finitization-boundary, F-21

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `f` | Definition | свидетель f(x) = / (x*x - 2) — полюс у отсутствующего √2 |
| `Qabs_inv` | Lemma | Q-помощник: Qabs(/a) == /Qabs a |
| `Qabs_div_loc` | Lemma | Q-помощник: Qabs(a/b) == Qabs a / Qabs b |
| `div_lt` | Lemma | Q-помощник: num < e*den (den>0) => num/den < e |
| `Qmid` | Lemma | division-free midpoint helper для lra над Q |
| `cantor_heine_continuous` | Theorem | ★ f непрерывна на [1,2]∩Q в каждой точке (явная δ через \|x0^2-2\|) |
| `f_abs_val` | Lemma | \|f(x_k)\| == q_k^2 (точно, из sx_abs_eq) |
| `sx_consec_abs` | Lemma | \|x_k - x_{k+1}\| == 1/(q_k q_{k+1}) (детерминант Пелля ±1) |
| `sx_consec_small` | Lemma | \|x_k - x_{k+1}\| <= 1/(k+1) (соседние convergent'ы близки) |
| `nat_archimedean` | Lemma | архимедовость: для q есть n с q < n (через Qarchimedean) |
| `cantor_heine_not_uniform` | Theorem | ★ f НЕ равномерно непрерывна (ε=1, магнитудный разрыв q_{k+1}^2-q_k^2>=1) |
| `cantor_heine_fails_Q` | Theorem | ★ КАПСТОУН: непрерывна ∧ не-равномерно-непрерывна => Cantor-Heine над Q ложен |

**Key lemmas (deep):**

- **`cantor_heine_not_uniform`** - Ядро негативного результата: ε=1, и никакая δ не работает. Используя Пелля-тождество \|x_k^2-2\|=1/q_k^2 точно, имеем \|f(x_k)\|=q_k^2->∞, а соседние convergent'ы 1/(q_k q_{k+1})-близки; обратное неравенство треугольника даёт \|f x_k - f x_{k+1}\| >= q_{k+1}^2 - q_k^2 >= 1. Конструктивный рациональный свидетель провала равномерности — без какого-либо знака, только магнитудный зазор. Это и есть точка, где компактность [0,1]∩Q ломается (√2 отсутствует). _(uniform-continuity, pell, sqrt2, counterexample, Q-limitation)_
- **`cantor_heine_continuous`** - Положительная половина: в каждой рациональной точке x0 знаменатель x0^2-2 отделён от 0 (т.к. √2∉Q), значит f липшицево-непрерывна локально с явной δ=min(\|A0\|/8, ε\|A0\|^2/16). Тяжёлая Q-арифметика (Qabs, division-free неравенства) — чтобы lra/nra над Q прошли. Показывает, что поточечная непрерывность держится ВЕЗДЕ, и именно глобальная (компактностная) равномерность — то единственное, что отказывает. _(pointwise-continuity, delta-epsilon, Q-arithmetic)_
- **`cantor_heine_fails_Q`** - Капстоун F-21: одно утверждение, склеивающее обе половины — Cantor-Heine над Q опровергнут конкретным машинно-проверенным свидетелем. В ToS-прочтении: теорема Cantor-Heine = правило 'поточечно => равномерно' ЧЕРЕЗ завершённую компактность; над Q компактность проваливается у √2-зазора, поэтому правило надо заменить равномерностью-как-явным-требованием. Заголовок файла называет это 'новой теоремой'; честнее — известный негативный феномен (Cantor-Heine требует полноты/компактности), инстанцированный явным рациональным контрпримером. _(capstone, cantor-heine, finitization-boundary, synthesis)_

**Uniqueness - score 3 (new-framing).** Конкретный 0-аксиомный рациональный контрпример к Cantor-Heine над Q (Пелля-свидетель: |f x_k - f x_{k+1}| >= 1 в сколь угодно малых окнах), локализующий провал у отсутствующего √2 и связывающий его с Q-некомпактностью; равномерность пересобрана как явное правило-роль ToS.
> _Caveat:_ Сам негативный феномен классичен: Cantor-Heine требует полноты/компактности и заведомо ложен на неполных областях. Заголовок файла называет результат 'новой теоремой' — лёгкий оверклейм; ново не утверждение, а явный машинно-проверенный РАЦИОНАЛЬНЫЙ свидетель и его сведение к √2-зазору. Иррациональность √2 и Пелля-аппарат импортированы (Sqrt2Irrational/Sqrt2Approx).

---

## #1864 - `src/Catalan.v` - score 2 (methods)

**Catalan numbers via the Dvoretzky-Motzkin cycle lemma: (n+1)*C_n = C(2n,n), fully constructive (0 AC)**

- **Topic.** Derives the explicit Catalan formula C_n = C(2n,n)/(n+1) inside ToS by formalizing the cycle lemma end-to-end: cyclic rotations of augmented sequences (n+1 U's, n D's), the last-min-index selection of the unique 'good' rotation, a Phi-bijection giving (2n+1)*num_good = num_augmented = C(2n+1,n), and the algebraic step to (n+1)*num_dyck n = C(2n,n).
- **Role.** Root of the small combinatorics cluster: defines Step/Path/count_U/count_D/height_at/is_dyck, binomial (Pascal), all_paths, num_dyck and the whole cycle-lemma apparatus reused by Andre_reflection, Catalan_recurrence and Motzkin. Self-contained (only Stdlib); no physics downstream.
- **Counts.** Qed 84 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat Factorial List Lia ZArith ArithRing Permutation
- **E/R/R.** _Elements:_ Step = bool (U=true/D=false) — примитивное двузначное различение A/не-A; Path = list Step; augmented-последовательности (n+1 U, n D, длина 2n+1) — всё структурно конечно (P4). _Roles:_ позиция pi: шаги->[1,2n] (L5 горизонтальная); высота height_at = #U-#D в префиксе; циклический сдвиг rotate_k = L2-операция на L1-объектах; last_min_idx (наибольший индекс минимума префикс-сумм) = L5-канонический выбор уникальной 'хорошей' ротации. _Rules:_ Constitution is_dyck = замыкание (count_U=count_D, L4) + неотрицательность высот (L4+L2); is_good = строго положительные высоты; aperiodicity gcd(n+1,n)=1 даёт 2n+1 различных ротаций. _P4:_ C_n считает КОНЕЧНЫЙ процесс: семейство {Dyck_n} порождает конечные системы по запросу — никакой аксиомы бесконечности, никакого AC, доказательство полностью конструктивно. L5-минимальный-индекс — движок цикл-леммы.
- **Classical counterpart.** The Catalan number formula C_n = C(2n,n)/(n+1) and the Dvoretzky-Motzkin cycle lemma (1947) are textbook combinatorics; binomial-via-Pascal and the ballot/Dyck-path counting are standard. NEW here is only the fully constructive, 0-axiom, AC-free nat-level Coq formalization of the ENTIRE cycle-lemma pipeline (rotation invariants, last-min-index canonical selection, Phi-bijection as an explicit Permutation, num_dyck as a computable filter count proven equal to the closed form); the mathematics is classical, the end-to-end constructive mechanization is the contribution.
- **Tags.** catalan, combinatorics, cycle-lemma, dyck-paths, binomial, no-AC, P4, L5, constructive, nat
- **Notes.** Header STATUS говорит 'Cycle lemma core + aperiodicity stated with proof sketch' и финальный блок перечисляет 8 'REMAINING ADMITTED' (cycle_lemma_exists/unique, good_to_dyck, ...), но это УСТАРЕВШИЙ комментарий: фактически Admitted=0, все перечисленные доказаны Qed (cycle_lemma_exists/unique/count, good_to_dyck, dyck_to_good, num_augmented_binomial — все с Qed). build_catalan_system намеренно опущен (документирован как Record CatalanSystem). Qed actual = 84.

**Lemmas (117):**

| name | kind | role |
|---|---|---|
| `Step` | Definition | Elements: двузначное различение (bool) |
| `U` | Definition | up-step = true |
| `D` | Definition | down-step = false |
| `Path` | Definition | конечная последовательность шагов = list Step |
| `count_U` | Fixpoint | число U-шагов |
| `count_D` | Fixpoint | число D-шагов |
| `count_U_app` | Lemma | count_U аддитивен по ++ |
| `count_D_app` | Lemma | count_D аддитивен по ++ |
| `count_UD_length` | Lemma | count_U + count_D = length |
| `length_app_nat` | Lemma | длина конкатенации = сумма длин |
| `height_at` | Definition | знаковая высота префикса длины k (в Z) |
| `total_height` | Definition | высота всего пути |
| `firstn_all_eq` | Lemma | firstn (length p) p = p |
| `total_height_eq` | Lemma | total_height = #U - #D |
| `is_dyck` | Definition | Constitution: баланс + неотрицательные высоты |
| `rotate_one` | Definition | сдвиг на одну позицию |
| `rotate_k` | Fixpoint | сдвиг на k позиций |
| `rotate_one_length` | Lemma | rotate_one сохраняет длину |
| `rotate_k_length` | Lemma | rotate_k сохраняет длину |
| `rotate_one_count_U` | Lemma | rotate_one сохраняет count_U |
| `rotate_one_count_D` | Lemma | rotate_one сохраняет count_D |
| `rotate_k_count_U` | Lemma | rotate_k сохраняет count_U |
| `rotate_k_count_D` | Lemma | rotate_k сохраняет count_D |
| `rotate_k_total_height` | Lemma | rotate_k сохраняет total_height |
| `is_augmented` | Definition | augmented: n+1 U, n D, длина 2n+1 |
| `augmented_total_height` | Lemma | augmented => total_height = 1 |
| `is_good` | Definition | все непустые префиксы строго положительной высоты |
| `rotate_k_augmented` | Lemma | ротация сохраняет augmented-ность |
| `heightZ_at_bool` | Definition | обёртка высоты для булевой версии |
| `forall_pos_heights` | Fixpoint | булева проверка всех высот >= 1 |
| `is_good_b` | Definition | булева версия is_good |
| `find_good_aux` | Fixpoint | поиск good-ротации (наименьший индекс) |
| `find_good` | Definition | обёртка find_good_aux |
| `rotate_k_compose` | Lemma | rotate_k k (rotate_k j p) = rotate_k (k+j) p |
| `rotate_one_skipn` | Lemma | rotate_one (x::rest) = rest ++ [x] |
| `height_at_rotate_one_le` | Lemma | сдвиг высот при rotate_one (явная форма) |
| `height_at_rotate_one_le_gen` | Lemma | то же для любого непустого пути |
| `height_at_rotate_one_top` | Lemma | формула высоты на верхушке ротации |
| `height_at_0` | Lemma | height_at p 0 = 0 |
| `height_at_rotate_k_no_wrap` | Lemma | формула высот ротации (без переноса) |
| `augmented_length` | Lemma | augmented => length = 2n+1 |
| `prefix_heights_from` | Fixpoint | список префиксных высот с аккумулятором |
| `prefix_heights` | Definition | список префиксных высот |
| `prefix_heights_from_length` | Lemma | длина списка высот = S (length p) |
| `prefix_heights_length` | Lemma | то же для prefix_heights |
| `nth_prefix_heights_from` | Lemma | nth списка высот = acc + height_at |
| `nth_prefix_heights` | Lemma | nth prefix_heights = height_at |
| `find_last_min` | Fixpoint | наибольший индекс минимума в списке |
| `last_min_idx` | Definition | ★ L5-движок: наибольший индекс минимума префикс-сумм |
| `find_last_min_lt` | Lemma | оценка выхода find_last_min |
| `last_min_idx_le_length` | Lemma | last_min_idx <= length (свойство 1) |
| `find_last_min_correct` | Lemma | инвариантная корректность find_last_min |
| `last_min_idx_correct` | Lemma | корректность last_min_idx через nth |
| `last_min_idx_is_min` | Lemma | свойство 2: это минимум высот |
| `last_min_idx_strict_after` | Lemma | свойство 3: строго больше после индекса |
| `height_at_rotate_k_wrap` | Lemma | формула высот ротации (с переносом) |
| `cycle_lemma_exists` | Theorem | ★ цикл-лемма (существование): у augmented есть good-ротация |
| `good_aug_no_nontrivial_good_rotation` | Lemma | у good-augmented нет нетривиальной good-ротации |
| `cycle_lemma_unique` | Theorem | ★ цикл-лемма (единственность) good-ротации |
| `strip_first` | Definition | удалить первый шаг (tl) |
| `prepend_U` | Definition | дописать U в начало |
| `good_augmented_starts_U` | Lemma | good-augmented начинается с U |
| `height_at_cons_U` | Lemma | высоты при дописывании U сдвигаются на +1 |
| `good_to_dyck` | Lemma | strip good-augmented => Dyck длины 2n |
| `dyck_to_good` | Lemma | prepend_U Dyck => good-augmented (обратное) |
| `binomial` | Fixpoint | биномиальный коэффициент через правило Паскаля (nat, без деления) |
| `binomial_0_0` | Lemma | C(0,0)=1 |
| `binomial_n_0` | Lemma | C(n,0)=1 |
| `binomial_lt` | Lemma | n<k => C(n,k)=0 |
| `binomial_n_n` | Lemma | C(n,n)=1 |
| `fact_S_eq` | Lemma | fact(Sn) = Sn * fact n |
| `binomial_S_S_eq` | Lemma | Паскаль: C(Sn,Sk)=C(n,k)+C(n,Sk) |
| `binomial_fact` | Lemma | ★ связь бинома с факториалами: C(n,k)*(k!*(n-k)!)=n! |
| `cycle_to_catalan_identity` | Theorem | ★ ключевой шаг: (n+1)*C(2n+1,n) = (2n+1)*C(2n,n) |
| `all_paths` | Fixpoint | перечисление всех бинарных путей длины m |
| `all_paths_length` | Lemma | всё в all_paths m имеет длину m |
| `is_dyck_b_aux` | Fixpoint | булева проверка Dyck через отслеживание высоты |
| `is_dyck_b` | Definition | булев тест Dyck |
| `num_dyck` | Definition | ★ число Dyck-путей длины 2n (= C_n) |
| `is_augmented_b` | Definition | булев тест augmented |
| `num_augmented` | Definition | число augmented-последовательностей |
| `filter_map_cons_length` | Lemma | filter по map(cons b) сводится к filter под cons |
| `count_D_eq_binomial` | Lemma | ★ #{пути длины len, count_D=k} = C(len,k) |
| `is_augmented_b_eq_count_D` | Lemma | is_augmented_b сводится к проверке count_D |
| `num_augmented_binomial` | Theorem | num_augmented n = C(2n+1,n) |
| `num_good` | Definition | число good augmented-последовательностей |
| `forall_pos_heights_with_neg_first` | Lemma | ложь при первом отрицательном |
| `is_good_b_false_cons` | Lemma | is_good_b (false::_) = false |
| `forall_pos_heights_iff` | Lemma | рефлексия forall_pos_heights |
| `is_good_b_iff` | Lemma | is_good_b отражает is_good |
| `is_dyck_b_aux_iff` | Lemma | рефлексия is_dyck_b_aux |
| `is_dyck_b_iff` | Lemma | is_dyck_b отражает Dyck-свойство |
| `length_2n_count_U_iff_height_0` | Lemma | для длины 2n: count_U=n <=> высота в конце 0 |
| `good_aug_true_iff_dyck_b` | Lemma | andb(aug_b,good_b)(U::p) = is_dyck_b p |
| `num_good_eq_num_dyck` | Lemma | ★ num_good = num_dyck (биекция strip/prepend) |
| `cycle_lemma_exists_b` | Lemma | булева версия существования good-ротации |
| `cycle_lemma_unique_b` | Lemma | булева версия единственности |
| `is_augmented_b_iff_pred` | Lemma | is_augmented_b <=> is_augmented при длине 2n+1 |
| `rotate_one_injective` | Lemma | rotate_one инъективен на равной длине |
| `rotate_k_injective` | Lemma | rotate_k инъективен на равной длине |
| `firstn_S_split` | Lemma | firstn(Sj)=firstn j ++ [nth j] |
| `skipn_cons_split` | Lemma | skipn j = nth j :: skipn(Sj) |
| `rotate_k_skipn_firstn` | Lemma | rotate_k j p = skipn j p ++ firstn j p |
| `rotate_k_full` | Lemma | ротация на длину = тождество |
| `all_paths_complete` | Lemma | всякий путь длины \|p\| есть в all_paths |
| `all_paths_complete_len` | Lemma | то же по заданной длине m |
| `NoDup_map_cons_step` | Lemma | map(cons b) сохраняет NoDup |
| `NoDup_app_disj` | Lemma | NoDup конкатенации непересекающихся NoDup |
| `NoDup_all_paths` | Lemma | all_paths без повторов |
| `NoDup_map_inj_on` | Lemma | инъективная f сохраняет NoDup map |
| `list_prod_length_eq` | Lemma | длина list_prod = произведение длин |
| `NoDup_list_prod` | Lemma | list_prod без повторов |
| `rotation_count_relation` | Lemma | ★ Phi-биекция: (2n+1)*num_good = num_augmented |
| `cycle_lemma_count` | Theorem | ★ (2n+1)*num_dyck n = C(2n+1,n) |
| `catalan_explicit_formula` | Theorem | ★★ ГЛАВНОЕ: (n+1)*num_dyck n = C(2n,n) |
| `catalan_factorial_formula` | Theorem | ★ факториальная форма: n!*(n+1)!*C_n = (2n)! |
| `CatalanSystem` | Record | E/R/R-обёртка: пути(Elements)+Dyck(Rules)+позиция(Role)+формула(Theorem) |

**Key lemmas (deep):**

- **`catalan_explicit_formula`** - Капстоун всего файла: (n+1)*num_dyck n = C(2n,n), т.е. C_n = C(2n,n)/(n+1). Собирается из cycle_lemma_count (счётная цикл-лемма) и cycle_to_catalan_identity (алгебра биномов) через nia. Замечателен тем, что num_dyck — ВЫЧИСЛИМЫЙ счёт по конкретному filter (а не определение через формулу), так что это настоящая теорема, а не свёртка определения. Полностью конструктивно, 0 аксиом, 0 AC — что и есть ToS-тезис P4 (счёт конечного процесса без бесконечности/выбора). _(catalan, cycle-lemma, capstone, P4, no-AC)_
- **`rotation_count_relation`** - Техническое сердце: (2n+1)*num_good = num_augmented доказано через явную Permutation между map phi (list_prod good_list (seq 0 m)) и aug_list, с инъективностью phi из good_aug_no_nontrivial_good_rotation (каждая орбита размера 2n+1 содержит ровно одну good-последовательность). Это и есть конструктивная цикл-лемма Дворецкого-Моцкина в виде равенства списков, без аксиомы выбора — нетривиальный кусок формализации (~150 строк). _(cycle-lemma, bijection, permutation, orbit)_
- **`last_min_idx`** - L5-движок цикл-леммы: наибольший индекс, достигающий минимума префикс-сумм, выбирает УНИКАЛЬНУЮ good-ротацию (cycle_lemma_exists/unique). В ToS-прочтении это Закон Порядка L5, делающий канонический детерминированный выбор без AC — та же идея 'детерминированный выбор без выбора' (argmax/argmin по индексу), что в EVT_idx и теме определённости-без-AC. Свойства 1-3 (bound/min/strict-after) доказаны через nth-характеризацию prefix_heights. _(L5, argmin, no-AC, canonical-choice, engine)_
- **`cycle_to_catalan_identity`** - Алгебраический мост: (n+1)*C(2n+1,n) = (2n+1)*C(2n,n), оба = (2n+1)!/(n!n!). Доказано через binomial_fact и отмену множителя fact n * fact n. Именно этот шаг переводит счётную цикл-лемму ((2n+1)*num_dyck=C(2n+1,n)) в стандартную форму Каталана. Классическое элементарное тождество, аккуратно проведённое над nat без деления. _(binomial, identity, factorial)_

**Uniqueness - score 2 (methods).** Сквозная конструктивная (0 аксиом, 0 AC) формализация цикл-леммы Дворецкого-Моцкина над nat: ротационные инварианты, L5-канонический выбор last_min_idx, Phi-биекция как явная Permutation, и num_dyck как вычислимый filter-счёт, доказанно равный C(2n,n)/(n+1).
> _Caveat:_ Математика полностью классическая (формула Каталана, цикл-лемма, биномы по Паскалю). Ново только мехнизация: безаксиомность, AC-free, num_dyck как настоящий счёт а не определение-формула. ER/RR-разметка (L1/L5/P4) — обрамление, не новый результат. Внутренний комментарий-эпилог называет ряд лемм 'REMAINING ADMITTED', но фактически Admitted=0 (все доказаны) — устаревший комментарий, см. notes.

---

## #1865 - `src/Catalan_recurrence.v` - score 2 (methods)

**Catalan recurrence C_{n+1} = sum_{i} C_i C_{n-i}, full bijective proof via first-return decomposition (0 AC)**

- **Topic.** Proves the classical Catalan recurrence num_dyck (S n) = sum_{i=0}^n num_dyck i * num_dyck (n-i) constructively, via the canonical first-return decomposition p = U a D b (k = first_return p) and its inverse dyck_compose, assembling a Permutation between dyck_list (S n) and the triple_list of (i, Dyck_i, Dyck_{n-i}).
- **Role.** Builds directly on Catalan.v (imports num_dyck, Path, is_dyck, is_dyck_b, all_paths, height_at, count_*, rotation/NoDup helpers). Together with Andre_reflection it completes the Catalan trilogy: explicit formula (Catalan), reflection form (Andre), recurrence (this). No physics downstream.
- **Counts.** Qed 51 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat List Permutation Lia ZArith; ToS.Catalan
- **E/R/R.** _Elements:_ Dyck-пути длины 2(n+1); тройки (i, a, b) с a∈Dyck_i, b∈Dyck_{n-i}; склейка dyck_compose a b = U::a++[D]++b — конечные списки (P4). _Roles:_ first_return = L5-каноническая позиция (НАИМЕНЬШИЙ k>0 с h(k)=0, позиция парного D к стартовому U); decompose/compose = взаимно-обратные роли-операции на L1-путях. _Rules:_ compose сохраняет Dyck (dyck_compose_is_dyck), first_return∘compose = length a + 2 (first_return_compose), decompose∘compose = id, compose инъективен на Dyck-парах — даёт биекцию-Permutation. _P4:_ C_{n+1} считается по КОНЕЧНОМУ треугольнику num_dyck 0..n; биекция first-return полностью конструктивна, без AC. L5 (наименьший first-return) детерминирует разбор каждого пути единственным образом.
- **Classical counterpart.** The Catalan recurrence C_{n+1} = sum_{i=0}^n C_i C_{n-i} and its first-return (Dyck arch) decomposition bijection are classical combinatorics (Stanley, Catalan numbers). NEW here is only the fully constructive, 0-axiom, AC-free Coq formalization: first_return as an L5-canonical smallest-index selector, dyck_compose/dyck_decompose proven mutually inverse and injective, and the bijection assembled as an explicit Permutation between dyck_list and triple_list, with num_dyck a computable count. Mathematics classical; constructive mechanization is the contribution.
- **Tags.** catalan, recurrence, combinatorics, first-return, bijection, dyck-paths, no-AC, P4, L5, constructive

**Lemmas (59):**

| name | kind | role |
|---|---|---|
| `sum_to` | Definition | сумма f(i), i=0..n (через fold_right над seq) |
| `sum_to_0` | Lemma | sum_to f 0 = f 0 |
| `catalan_conv` | Definition | ★ свёртка Каталана: sum_{i=0}^n C_i*C_{n-i} |
| `catalan_conv_0` | Lemma | catalan_conv 0 = C_0*C_0 |
| `first_return_aux` | Fixpoint | поиск первого k>0, где высота возвращается в 0 |
| `first_return` | Definition | ★ L5: позиция первого возврата (парный D) |
| `dyck_compose` | Definition | ★ склейка двух Dyck: U::a++[D]++b |
| `dyck_decompose` | Definition | ★ разбор пути в пару (a,b) по first_return |
| `dyck_compose_length` | Lemma | длина склейки = S(S(\|a\|+\|b\|)) |
| `dyck_compose_count_U` | Lemma | count_U склейки = S(count_U a + count_U b) |
| `dyck_compose_count_D` | Lemma | count_D склейки = S(count_D a + count_D b) |
| `dyck_compose_balanced` | Lemma | склейка сбалансированных сбалансирована |
| `height_at_app_left` | Lemma | высота на левой части ++ (k<=\|p\|) |
| `catalan_conv_0_explicit` | Lemma | граничный случай n=0 свёртки |
| `height_at_app_right` | Lemma | высота на правой части ++ (сдвиг total_height p) |
| `total_height_cons_U` | Lemma | total_height(U::p) = 1 + total_height p |
| `height_at_cons_D` | Lemma | высоты при дописывании D (-1) |
| `dyck_total_height_0` | Lemma | у Dyck total_height = 0 |
| `dyck_compose_is_dyck` | Lemma | ★ краеугольная: склейка двух Dyck есть Dyck |
| `dyck_starts_U` | Lemma | непустой Dyck начинается с U |
| `dyck_length_even` | Lemma | длина Dyck чётна (= 2*count_U) |
| `first_return_aux_le` | Lemma | оценка диапазона first_return_aux |
| `first_return_aux_spec` | Lemma | ★ спецификация: наименьший возврат, до него высота != 0 |
| `first_return_aux_find` | Lemma | если k — свидетель, то first_return_aux = idx+k |
| `first_return_dyck` | Lemma | ★ для Dyck: 2<=k<=\|p\|, h(k)=0, до k высоты>=1 |
| `height_at_parity_eq` | Lemma | h(k) = 2*count_U(firstn k) - k (чётность) |
| `first_return_dyck_even` | Lemma | first_return Dyck всегда чётен |
| `height_at_step` | Lemma | шаг высоты между соседними позициями ±1 |
| `first_return_dyck_prev` | Lemma | высота перед first_return = 1 |
| `first_return_dyck_step_D` | Lemma | шаг в позиции (first_return-1) есть D |
| `dyck_decompose_recovers` | Lemma | ★ p = compose(decompose p) (восстановление) |
| `dyck_decompose_a_length` | Lemma | длина внутренней части a = first_return-2 |
| `dyck_decompose_b_length` | Lemma | длина внешней части b = \|p\|-first_return |
| `firstn_split_at_one` | Lemma | firstn(Sj) p = firstn 1 ++ firstn j (skipn 1) |
| `height_at_skipn_0` | Lemma | height_at (skipn n p) 0 = 0 |
| `height_at_skipn` | Lemma | высота под skipn (сдвиг на h(n)) |
| `height_at_firstn` | Lemma | высота под firstn (k<=n) |
| `dyck_decompose_b_is_dyck` | Lemma | ★ внешняя часть b есть Dyck |
| `dyck_decompose_a_is_dyck` | Lemma | ★ внутренняя часть a есть Dyck (h_a j = h_p(Sj)-1) |
| `first_return_compose` | Lemma | ★ first_return(compose a b) = 2 + \|a\| |
| `decompose_compose_a` | Lemma | decompose∘compose даёт a |
| `decompose_compose_b` | Lemma | decompose∘compose даёт b |
| `dyck_compose_length_split` | Lemma | \|a\|+2+\|b\| = \|compose a b\| |
| `dyck_compose_injective` | Lemma | ★ compose инъективен на Dyck-парах |
| `dyck_list` | Definition | список всех Dyck-путей длины 2n |
| `dyck_list_length_eq` | Lemma | \|dyck_list n\| = num_dyck n |
| `in_dyck_list` | Lemma | элементы dyck_list: длина 2n и Dyck |
| `in_dyck_list_iff` | Lemma | характеризация принадлежности dyck_list |
| `triple_list` | Definition | ★ flat_map склеек по (i, Dyck_i x Dyck_{n-i}) |
| `length_flat_map_seq` | Lemma | длина flat_map = сумма длин |
| `triple_list_length` | Lemma | ★ \|triple_list n\| = catalan_conv n |
| `in_list_prod_dyck` | Lemma | элементы list_prod: a,b Dyck нужных длин |
| `NoDup_flat_map_disj` | Lemma | NoDup flat_map при непересекающихся группах |
| `NoDup_triple_list` | Lemma | ★ triple_list без повторов (инъективность compose) |
| `compose_in_dyck_list` | Lemma | склейка попадает в dyck_list (S n) |
| `triple_list_in_dyck_list` | Lemma | всякая тройка даёт элемент dyck_list |
| `dyck_list_in_triple_list` | Lemma | ★ всякий Dyck-путь раскладывается в тройку |
| `dyck_list_perm_triple_list` | Lemma | ★ Permutation dyck_list(S n) и triple_list n |
| `catalan_recurrence` | Theorem | ★★ ГЛАВНОЕ: num_dyck(S n) = catalan_conv n |

**Key lemmas (deep):**

- **`catalan_recurrence`** - Капстоун: классическая рекуррентность Каталана C_{n+1} = sum C_i C_{n-i}, доказанная конструктивно через биекцию first-return (p = U a D b <-> (i, a, b), i=(k-2)/2). Сводится к Permutation_length биекции dyck_list(S n) <-> triple_list n + равенству длин. Поскольку num_dyck — вычислимый счёт (из Catalan.v), это настоящая теорема. 0 Admitted, 0 классических аксиом, 0 AC — повторяет ToS-тезис P4 (конечный треугольник num_dyck 0..n). _(catalan, recurrence, bijection, capstone, no-AC)_
- **`first_return_dyck`** - L5-ядро разбора: для непустого Dyck первый возврат высоты в 0 находится в позиции k с 2<=k<=\|p\|, h(k)=0, и все промежуточные высоты >=1. Это НАИМЕНЬШИЙ такой индекс (Закон Порядка L5), делающий разбор каждого пути единственным и детерминированным — без AC. Доказано через first_return_aux_spec (тяжёлая индукция по структуре пути с отслеживанием Z-высоты). _(L5, first-return, canonical, no-AC)_
- **`dyck_compose_injective`** - Инъективность склейки на Dyck-парах — то, что превращает счёт троек в биекцию (а не только сюръекцию). Доказывается через decompose_compose_a/b: разбор однозначно восстанавливает (a,b) из U a D b, опираясь на first_return_compose = 2+\|a\|. Вместе с dyck_decompose_recovers даёт обе стороны взаимной обратности compose/decompose. _(injective, compose, bijection)_
- **`dyck_compose_is_dyck`** - Прямое направление биекции: склейка U::a++[D]++b двух Dyck-путей есть Dyck. Тонкость — проверка неотрицательности высот на стыке: на левом блоке (U::a) высоты сдвинуты на +1, на правом (после согласующего D) высота снова = высота b. Аккуратная работа с height_at_app_left/right и total_height. Структурно несёт всё содержание 'каждый Dyck-путь однозначно открывается стартовым U и его парным D'. _(compose, dyck-preservation, height)_

**Uniqueness - score 2 (methods).** Полная биективная (0 аксиом, 0 AC) формализация рекуррентности Каталана через first-return разбор: first_return как L5-наименьший-индекс, compose/decompose взаимно обратны и инъективны, биекция как явная Permutation dyck_list<->triple_list.
> _Caveat:_ Классическая комбинаторика (рекуррентность Каталана, разбор по первой арке). Ново лишь конструктивная мехнизация и ER/RR-обрамление (L5 first-return, P4 конечный треугольник). Conditional-формулировка в Part V (комментарий о 'IF num_dyck(S n)=catalan_conv n') — устаревшая преамбула; фактическая теорема catalan_recurrence доказана безусловно.

---

## #1866 - `src/Motzkin.v` - score 2 (methods)

**Motzkin numbers over a ternary alphabet: num_motzkin n = sum_{k} C(n,2k) Cat_k, proved via binomial transform of the Dyck count**

- **Topic.** Introduces the ternary step set {MU,MD,MF} (first non-binary Element) and proves the Motzkin closed form num_motzkin n = sum_{k=0}^{n/2} C(n,2k)*num_dyck k, by showing a ternary path is Motzkin iff its U/D-extraction (drop the flats) is Dyck, then expressing the count as the binomial transform of the Dyck count and collapsing odd terms.
- **Role.** Third file of the combinatorics cluster, reuses Catalan.v as a factor: imports Path, all_paths, binomial, num_dyck, is_dyck_b/is_dyck_b_aux and the count machinery; the Catalan count num_dyck k appears as Cat_k inside the Motzkin closed form. Self-contained otherwise; no physics downstream.
- **Counts.** Qed 36 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat List Lia ZArith Wf_nat; ToS.Catalan
- **E/R/R.** _Elements:_ ТЕРНАРНЫЙ шаг MStep = {MU,MD,MF} — первое НЕбинарное различение в комбинаторной ветви; MPath = list MStep; флет MF не меняет высоту (нейтральный) — всё конечно (P4). _Roles:_ позиция (последовательностная семантика, L5); знаковая высота Mheight_at; Mextract = роль-проекция, стирающая F и оставляющая U/D-подслово; выбор позиций F (binomial) против Dyck-укладки U/D (Catalan). _Rules:_ is_motzkin = баланс (count_U=count_D) + неотрицательные высоты; ключ: is_motzkin_b p = is_dyck_b (Mextract p) (F прозрачен для высоты); биномиальное преобразование счёта Dyck, коллапс нечётных членов. _P4:_ M_n считается filter'ом по Mall_paths (3^n путей) — конечный процесс, без завершённой бесконечности. L5-канон: СНАЧАЛА позиции F (binomial), ПОТОМ Dyck-укладка U/D (Catalan) — два слоя одного конечного перечисления.
- **Classical counterpart.** Motzkin numbers (1,1,2,4,9,21,...), the ternary-path model, and the closed form M_n = sum_k C(n,2k) C_k (Motzkin = binomial transform of Catalan, by inserting flat steps) are classical combinatorics. NEW here is only the 0-axiom Coq formalization: the exact reduction is_motzkin_b = is_dyck_b ∘ Mextract (flats transparent to height), the binomial-transform identity count_ext = binsum2 ∘ NP, and the even-index collapse — reusing Catalan.v's num_dyck as the factor; the full closed form num_motzkin = motzkin_closed is proved (NOT future work as the header still says). Mathematics classical; mechanization is the contribution.
- **Tags.** motzkin, combinatorics, ternary, binomial-transform, catalan, no-AC, P4, constructive, nat
- **Notes.** Header (Part VIII + Part 'CURRENT STATE') УСТАРЕЛ: называет 'num_motzkin n = motzkin_closed n' как 'FUTURE WORK' и состояние как 'closed-form definition', но теорема num_motzkin_closed фактически доказана Qed (Part IX-X), и файл оканчивается 'Print Assumptions num_motzkin_closed'. Qed actual = 36, 0 Admitted, 0 axioms (Print Assumptions подтверждает). 21.12.2026 (аудит тома, вопрос 472): только шапка — замкнутая формула доказана для всякого n (`num_motzkin_closed`); рекуррентность цитируется.

**Lemmas (55):**

| name | kind | role |
|---|---|---|
| `MStep` | Inductive | ★ тернарный шаг {MU,MD,MF} — первое небинарное Element |
| `MPath` | Definition | путь = list MStep |
| `Mcount_U` | Fixpoint | число MU-шагов |
| `Mcount_D` | Fixpoint | число MD-шагов |
| `Mcount_F` | Fixpoint | число MF-шагов |
| `Mcount_partition` | Lemma | U+D+F = length |
| `Mheight_at` | Definition | знаковая высота после k шагов (в Z) |
| `Mheight_at_0` | Lemma | Mheight_at p 0 = 0 |
| `is_motzkin` | Definition | Constitution: баланс + неотрицательные высоты |
| `Mall_paths` | Fixpoint | перечисление всех тернарных путей длины n (3^n) |
| `Mall_paths_length` | Lemma | всё в Mall_paths n имеет длину n |
| `is_motzkin_b_aux` | Fixpoint | булева проверка Motzkin через высоту |
| `is_motzkin_b` | Definition | булев тест Motzkin |
| `num_motzkin` | Definition | ★ число Motzkin-путей длины n (= M_n) |
| `msum_to` | Definition | сумма f(i), i=0..upper |
| `motzkin_closed` | Definition | ★ замкнутая форма: sum_{k=0}^{n/2} C(n,2k)*num_dyck k |
| `M_0` | Example | M_0 = 1 (reflexivity) |
| `M_1` | Example | M_1 = 1 (vm_compute) |
| `M_2` | Example | M_2 = 2 |
| `M_3` | Example | M_3 = 4 |
| `M_4` | Example | M_4 = 9 (последовательность 1,1,2,4,9,21,51,...) |
| `Mextract` | Fixpoint | ★ проекция: U/D-подслово (стирает F) -> бинарный Path |
| `is_motzkin_b_aux_extract` | Lemma | ★ Motzkin-тест = Dyck-тест экстракции (F прозрачен) |
| `is_motzkin_b_extract` | Lemma | is_motzkin_b p = is_dyck_b (Mextract p) |
| `NP` | Definition | #бинарных путей длины j, удовлетворяющих P |
| `count_ext` | Definition | #тернарных путей длины n, чья экстракция удовлетворяет P |
| `num_motzkin_count_ext` | Lemma | num_motzkin n = count_ext is_dyck_b n |
| `Mfilter_map_cons_length` | Lemma | filter по map(cons s) для тернарных шагов |
| `NP_S` | Lemma | рекуррентность NP по первому биту |
| `count_ext_S` | Lemma | ★ рекуррентность count_ext (MU/MD дописывают бит, MF стирает) |
| `binsum2` | Fixpoint | биномиальное преобразование с встроенным Паскалем |
| `binsum2_ext` | Lemma | экстенсиональность binsum2 |
| `binsum2_add` | Lemma | аддитивность binsum2 |
| `count_ext_binsum2` | Lemma | ★ count_ext P n = binsum2 (NP P) n |
| `num_motzkin_binsum2` | Corollary | num_motzkin = binsum2 (NP is_dyck_b) |
| `gsum` | Fixpoint | сумма f по списку nat |
| `gsum_app` | Lemma | gsum аддитивен по ++ |
| `gsum_add` | Lemma | gsum суммы = сумма gsum |
| `gsum_ext` | Lemma | экстенсиональность gsum |
| `gsum_map_S` | Lemma | gsum f (map S l) = gsum (f∘S) l |
| `seq_cons0` | Lemma | seq 0 (Sn) = 0 :: map S (seq 0 n) |
| `fold_sum` | Definition | явная форма: sum_{j=0}^n C(n,j)*g j |
| `fold_sum_head` | Lemma | выделение члена j=0 |
| `gsum_seq_top_zero` | Lemma | сброс зануляющегося верхнего члена |
| `fold_sum_S` | Lemma | ★ рекуррентность Паскаля для биномиально-взвешенной суммы |
| `binsum2_fold` | Lemma | binsum2 g n = fold_sum g n (две формы совпадают) |
| `NP_dyck_even` | Lemma | NP is_dyck_b (2k) = num_dyck k |
| `gsum_fold_right` | Lemma | gsum = fold_right Nat.add 0 ∘ map |
| `is_dyck_b_aux_balance` | Lemma | is_dyck_b_aux=true => высотный баланс |
| `is_dyck_b_balanced` | Lemma | Dyck => count_U = count_D |
| `length_filter_all_false` | Lemma | filter всё-ложно => длина 0 |
| `NP_dyck_odd` | Lemma | ★ NP is_dyck_b (нечёт) = 0 (Dyck-слово чётной длины) |
| `gsum_double_peel` | Lemma | выделение двух нижних членов суммы |
| `even_collapse` | Lemma | ★ коллапс нечётно-зануляющейся суммы на чётные индексы |
| `num_motzkin_closed` | Theorem | ★★ ГЛАВНОЕ: num_motzkin n = motzkin_closed n |

**Key lemmas (deep):**

- **`num_motzkin_closed`** - Капстоун: num_motzkin n = sum_{k=0}^{n/2} C(n,2k)*num_dyck k. Цепочка: num_motzkin = count_ext is_dyck_b (F прозрачен) = binsum2(NP is_dyck_b) (биномиальное преобразование) = fold_sum, затем even_collapse выбрасывает нечётные члены (NP_dyck_odd) и NP_dyck_even подставляет Cat_k. Делает формализацию Каталана ПЕРЕИСПОЛЬЗУЕМОЙ как множитель Motzkin. Файл завершается Print Assumptions num_motzkin_closed — публичный аудит 0 аксиом. _(motzkin, closed-form, binomial-transform, capstone)_
- **`is_motzkin_b_aux_extract`** - Структурное ядро: булев Motzkin-тест на тернарном пути РАВЕН булеву Dyck-тесту на его U/D-экстракции, потому что флет MF не трогает Z-высоту (is_motzkin_b_aux p h = is_dyck_b_aux (Mextract p) h по индукции). Это и есть точная редукция тернарной задачи к бинарной — без неё нет ни биномиального преобразования, ни связи с Каталаном. В ER/RR: F = нейтральный шаг, его позиции выбираются отдельно (binomial), укладка U/D остаётся Dyck (Catalan). _(extraction, ternary-to-binary, flat-transparent)_
- **`count_ext_binsum2`** - Комбинаторный мост: число тернарных путей длины n, чья экстракция удовлетворяет P, есть биномиальное преобразование binsum2(NP P) бинарного счёта NP P. Доказано индукцией через count_ext_S (MU/MD дописывают бит, MF стирает — три ветви Mall_paths) и NP_S. Это общий факт о 'вставке нейтрального символа', инстанцируемый затем на P=is_dyck_b. Аккуратная работа с двумя представлениями суммы (binsum2 Fixpoint vs fold_sum). _(binomial-transform, count, recurrence)_
- **`even_collapse`** - Технический финал: сумма sum_{j=0}^n C(n,j)*g(j), где g зануляется на нечётных j, сворачивается на чётные индексы sum_{k=0}^{n/2} C(n,2k)*g(2k). Доказано сильной индукцией (well_founded_ind lt_wf) с двойным выделением членов (gsum_double_peel) и арифметикой деления n/2. Применяется к g=C(n,j)*NP is_dyck_b j (нечёт=0 по NP_dyck_odd, т.к. Dyck-слова чётной длины), давая ровно motzkin_closed. _(even-collapse, well-founded, parity)_

**Uniqueness - score 2 (methods).** 0-аксиомная формализация чисел Моцкина над тернарным алфавитом с ДОКАЗАННОЙ замкнутой формой num_motzkin = sum C(n,2k)*Cat_k: точная редукция Motzkin->Dyck через Mextract (флет прозрачен), биномиальное преобразование count_ext=binsum2∘NP, коллапс на чётные индексы; Каталан переиспользован как множитель.
> _Caveat:_ Полностью классическая комбинаторика (числа Моцкина, M_n = биномиальное преобразование Каталана). Ново только мехнизация + первое небинарное (тернарное) Element в ветви. Заголовок файла УСТАРЕЛ: называет полную биекцию/закрытую форму 'future work' и состояние 'closed-form definition', тогда как num_motzkin_closed фактически ДОКАЗАНА (Qed). См. notes.

---

## #1867 - `src/QIntervalNotCompact.v` - score 3 (new-framing)

**ℚ∩[1,2] closed & bounded but NOT compact, as a proved theorem (√2-gap cover, no finite subcover)**

- **Topic.** Builds an explicit open cover Uₖ = {x : |x²−2| > 1/(k+1)} of [1,2]∩ℚ (each open, union total since √2∉ℚ + Archimedes) and proves NO finite subfamily covers it: any largest index N is dodged by a Pell convergent xₙ with |xₙ²−2| ≤ 1/(k+1) for all k≤N. Compactness over ℚ genuinely fails.
- **Role.** Honest 'ℚ не компактно' (V.2 §2.5 / FORMALIZATION-BACKLOG F-20) turned from stated limitation into a fact. Imports Sqrt2Approx (sqrt2_uncovered witness) and analysis.Sqrt2Irrational (no_rational_sqrt2). Companion to HeineBorel_ERR.v (Lebesgue-number replacement) and CantorHeineQ.v.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, ZArith, Lia, PeanoNat, List, Qminmax; ToS: Sqrt2Approx; ToS: analysis.Sqrt2Irrational; ToS: stdlib.Topology; ToS: HeineBorel_ERR
- **E/R/R.** _Elements:_ рациональные точки [1,2]∩ℚ; конечный список индексов L; приближения Пелля xₙ — все актуальны (P4). _Roles:_ √2 = role-limit (отсутствующая предельная точка); покрытия Uₖ = роль-окрестности; «компактность» = role-limit-свойство. _Rules:_ Uₖ покрывают (x²≠2 из иррациональности √2 + Архимед); конечного подпокрытия нет — xₙ у √2-зазора не попадает ни в один выбранный Uₖ. _P4:_ некомпактность ℚ — ДОКАЗАННЫЙ факт (свидетель xₙ), не дефект формализации; ToS-замена = число Лебега (операциональное измельчение, HeineBorel_ERR). Классическое «завершённое покрытие завершённого множества точек» реифицирует Element-тотальность = ошибка P4.
- **Classical counterpart.** The fact that [a,b]∩ℚ is closed and bounded but not compact (and the Heine–Borel theorem it fails) is standard real analysis / constructive analysis folklore; NEW here is only the explicit Coq witness — a √2-dodging open cover whose finite-subcover failure is driven by a Pell convergent crowding the absent √2 — framed as the P4 'completed cover of a completed point-set' category error vs the Lebesgue-number replacement.
- **Tags.** non-compactness, sqrt2, pell, heine-borel, lebesgue-number, P4, constructive-analysis

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `inC` | Definition | носитель [1,2]∩ℚ: 1 ≤ x ≤ 2 |
| `U` | Definition | k-е множество покрытия \|x²−2\| > 1/(k+1), записано без обратной дроби (кросс-умножение) |
| `in_le_max` | Lemma | элемент списка ≤ максимума списка (fold_right Nat.max) — helper для конечного N |
| `nat_archimedean` | Lemma | над любым рациональным есть натуральное (Архимед, через Qarchimedean) |
| `covers` | Theorem | ★ покрытие покрывает всё [1,2]∩ℚ: каждый x лежит в некотором Uₖ (x²≠2 + Архимед) |
| `no_finite_subcover` | Theorem | ★ для любого конечного L есть x∈[1,2]∩ℚ, не покрытый ни одним Uₖ, k∈L (свидетель Пелля) |
| `Q_interval_not_compact` | Theorem | ★ КАПСТОУН: покрытие тотально ∧ конечного подпокрытия нет — [1,2]∩ℚ не компактно |
| `U_open` | Lemma |  |
| `gap` | Definition |  |
| `C_gap` | Definition |  |
| `gap_pos` | Lemma |  |
| `C_gap_valid` | Lemma |  |
| `covered_far_from_gap` | Lemma |  |
| `inv_le_of` | Lemma |  |
| `small_gap_level` | Lemma |  |
| `is_covered_In` | Lemma |  |
| `C_gap_no_finite_subcover` | Theorem |  |
| `classical_Heine_Borel_fails_over_Q` | Theorem |  |
| `C_gap_not_uniform` | Corollary |  |

**Key lemmas (deep):**

- **`no_finite_subcover`** - Сердце результата: всякое конечное подсемейство имеет наибольший индекс N, а sqrt2_uncovered N даёт рациональное приближение Пелля xₙ∈[1,2] с \|xₙ²−2\| ≤ 1/(k+1) для ВСЕХ k≤N — т.е. xₙ не лежит ни в одном выбранном Uₖ. Конкретно реализует «рациональные сгущаются у √2, а √2 отсутствует»: это и есть провал компактности над ℚ. Честно: сама теорема классична (ℚ не полно ⟹ не компактно), новизна — машинный свидетель и P4-обрамление. _(non-compactness, sqrt2-gap, pell-witness, no-finite-subcover)_
- **`covers`** - Доказывает тотальность покрытия: для каждого рационального x∈[1,2] имеем x²≠2 (иррациональность √2, no_rational_sqrt2), значит \|x²−2\|>0, и Архимед помещает его за некоторое 1/(k+1). Element-сторона: каждая точка покрыта актуальной окрестностью. Контраст с no_finite_subcover делает дихотомию «тотально, но не конечно» наглядной. _(open-cover, archimedean, irrationality, total)_

**Uniqueness - score 3 (new-framing).** Некомпактность [1,2]∩ℚ предъявлена как ДОКАЗАННАЯ теорема с явным √2-додж-покрытием и свидетелем Пелля, обрамлённая как P4-ошибка завершённого покрытия против числа Лебега (операциональная замена).
> _Caveat:_ Классика: над ℚ замкнутое-ограниченное ≠ компактное, Гейне–Борель не выполняется — это стандарт конструктивного анализа. Ново только машинный свидетель + E/R/R-рамка; финитно/над-ℚ, 0 собственных аксиом.

---

## #1868 - `src/RealFieldApart.v` - score 3 (new-framing)

**Cauchy reals as an APARTNESS (Heyting) FIELD: invertible exactly when a gap from 0 is exhibited**

- **Topic.** Defines apart0 x = ∃q>0, eventually |xₙ|>q and proves: an apart real is eventually one-signed (apart0_sign), every apart real has a multiplicative inverse with x·y ~~ 1 (apart_has_inverse), and apartness is irreflexive at 0 (apart0_zero_absurd) — the witnessed replacement for '≠ 0'.
- **Role.** Closes FORMALIZATION-BACKLOG F-25 (IV.3 §3.6.4 'деление частично'): upgrades the POSITIVE-only inverse of RealField.v to total invertibility on apart elements. Imports CauchyReal + RealField (cauchy_inv_pos, cauchy_mul_inv_r_pos, ring/ordered-field laws). Part of the calculus_chain.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lqa Lia; ToS.CauchyReal; ToS.RealField
- **E/R/R.** _Elements:_ Коши-процессы nat→ℚ; свидетель-зазор q>0 с \|xₙ\|>q в конце концов — актуально предъявлен (P4). _Roles:_ апартность x#0 = роль-условие обратимости; обратный элемент = роль, назначаемая правилом ТОЛЬКО при наличии зазора; знак = роль (в конце концов один). _Rules:_ обратимость требует свидетеля-апартности (P4 ex→sig); Коши + \|xₙ\|>q ⟹ знак в конце концов один (скачок >q невозможен за модулем); x#0 ⟺ (−x)#0. _P4:_ классическое поле реифицирует завершённое множество обратимых (все ненулевые по голому ¬(x=0)); ToS — поле апартности: обратный там и только там, где зазор ПРЕДЪЯВЛЕН. ¬(x~~0) над конструктивным числом обратного не даёт — нужен свидетель. «Частичность деления» = честное содержание, не дефект.
- **Classical counterpart.** Apartness fields / Heyting fields (an element invertible iff apart from 0, a # b := ∃ separating gap) are standard in Bishop-style constructive analysis (Bishop, Bridges, Troelstra–van Dalen); NEW here is only the ToS framing — 'partiality of division' recast as the P4 ex→sig demand to EXHIBIT a gap, on the repo's own Cauchy-process reals built on RealField.v.
- **Tags.** apartness, heyting-field, constructive-reals, inverse, ex-to-sig, P4, calculus-chain

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `qabs_gt_pos` | Lemma | 0≤a ∧ q<\|a\| ⟹ q<a (извлечение знака из зазора, положительный случай) |
| `qabs_gt_neg` | Lemma | a≤0 ∧ q<\|a\| ⟹ q<−a (извлечение знака, отрицательный случай) |
| `apart0` | Definition | апартность от 0: ∃q>0 ∃N ∀n≥N, q<\|xₙ\| (зазор предъявлен) |
| `cauchy_apart` | Definition | апартность двух реалов = апартность их разности x+(−y) |
| `apart0_sign` | Lemma | ★ апартный реал в конце концов ОДНОЗНАЧНО знаков: apart0 x ⟹ cauchy_pos x ∨ cauchy_pos(−x) |
| `apart_has_inverse` | Theorem | ★ всякий apart0 x обратим: ∃y, x·y ~~ 1 (положит. = cauchy_inv_pos; отриц. = −((−x)⁻¹)) |
| `inverse_implies_apart` | Theorem |  |
| `invertible_iff_apart` | Theorem |  |
| `apart0_zero_absurd` | Lemma | ★ ¬ apart0 0 — нельзя быть апартным от 0, будучи 0 (замена «≠0») |
| `apartness_field` | Theorem | ★ КАПСТОУН: знак-резолюция ∧ тотальный обратный на апартных ∧ иррефлексивность в 0 = поле апартности |

**Key lemmas (deep):**

- **`apart_has_inverse`** - Тотальная обратимость на апартных элементах: каждый apart0 x имеет y с cauchy_mul x y ~~ cauchy_one. Положительный случай делегирует существующий cauchy_inv_pos из RealField; отрицательный берёт y=−((−x)⁻¹) и сводит цепочкой equiv/коммутативности/neg_r. Это закрывает «открытую частичность» RealField (там был только односторонний положительный зазор). Содержательно стандартно (апартность ⟹ обратимость в конструктивном поле), ценность — полнота над собственными процесс-реалами, 0 аксиом. _(apartness, total-inverse, heyting-field, ex-to-sig)_
- **`apart0_sign`** - Конструктивная резолюция апартности в знак: последовательность Коши с \|xₙ\|>q не может сменить знак, не совершив скачок >q, что невозможно за модулем Коши — поэтому apart0 x распадается в cauchy_pos x ∨ cauchy_pos(−x). Это аналог конструктивной co-transitivity апартности и мост, переносящий односторонний инверс на оба знака. Классический факт конструктивного анализа; здесь — на repo-процессах. _(sign-resolution, cauchy-modulus, constructive, apartness)_

**Uniqueness - score 3 (new-framing).** Коши-реалы repo показаны как поле апартности (Гейтинга): обратимость = предъявленный зазор от 0 (P4 ex→sig), с тотальным обратным на апартных, знак-резолюцией и иррефлексивностью в 0 — поверх существующего RealField, 0 аксиом.
> _Caveat:_ Поле апартности / условие «обратим ⟺ апартен от 0» — стандарт конструктивного анализа (Bishop, Bridges). Ново только ToS-обрамление «частичность деления = честное P4-содержание» и реализация над собственными процесс-реалами; финитно-конструктивно.

---

## #1869 - `src/Sqrt2Approx.v` - score 2 (methods)

**Pell convergents of √2 as a PROCESS: exact error |xₖ²−2|=1/qₖ², reusable √2-uncovered brick**

- **Topic.** Defines the integer Pell sequence (1,1)→(p+2q,p+q), proves the ring invariant pₖ²−2qₖ²=±1, growth qₖ≥k+1 and range 1≤pₖ/qₖ≤2, hence xₖ=pₖ/qₖ satisfies EXACTLY |xₖ²−2|=1/qₖ². Capstone sqrt2_uncovered N yields a rational in [1,2] with |x²−2|≤1/(k+1) for all k≤N.
- **Role.** Reusable tool (the file self-labels уровень «инструмент»). Pure Stdlib QArith/ZArith. Consumed by QIntervalNotCompact.v (F-20, no finite subcover) and the Cantor–Heine-over-ℚ failure (F-21). Sibling of the surd↔Pell process files Sqrt3Pell / GoldenFibonacci / LucasFibonacci.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith Qabs Lqa ZArith Lia
- **E/R/R.** _Elements:_ пары Пелля (pₖ,qₖ:ℤ); приближение xₖ=pₖ/qₖ∈ℚ — каждое актуально (P4). _Roles:_ √2 = role-limit (незавершённый процесс, никогда не достигается); xₖ = роль-приближение, точная ошибка \|xₖ²−2\|=1/qₖ² назначается правилом-инвариантом. _Rules:_ рекуррентность Пелля + ring-инвариант pₖ²−2qₖ²=±1 (один ring-шаг на индукцию) ⟹ точная ошибка 1/qₖ², qₖ↑→∞. _P4:_ xₖ — Element-сторона (рациональны, \|xₖ²−2\|>0 ВСЕГДА, ибо √2∉ℚ); √2 само = role-limit, к которому процесс сходится, но не доходит. Уровень файла: инструмент для F-20/F-21.
- **Classical counterpart.** Pell's equation x²−2y²=±1, its recurrence pₖ₊₁=pₖ+2qₖ / qₖ₊₁=pₖ+qₖ, and the convergents pₖ/qₖ→√2 with error 1/qₖ² are classical number theory (continued fraction of √2 = [1;2,2,…]); NEW here is only packaging it as a reusable Coq brick whose output sqrt2_uncovered feeds the ℚ-non-compactness and Cantor–Heine-failure files, framed as √2 = role-limit process.
- **Tags.** pell, sqrt2, convergents, role-limit, tool, number-theory, process, P4

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `injZ_lt` | Lemma | ℤ<ℤ ⟹ inject_Z< inject_Z (мост, ручное разворачивание) |
| `injZ_le` | Lemma | ℤ≤ℤ ⟹ inject_Z ≤ inject_Z |
| `injZ_pos` | Lemma | 0<z ⟹ 0< inject_Z z |
| `injZ_neq0` | Lemma | z≠0 ⟹ inject_Z z ≠ 0 (как Qeq) |
| `injZ_sub` | Lemma | inject_Z(a−b) = inject_Z a − inject_Z b |
| `Qinv_antitone` | Lemma | обратная антитонна на положительных: 0<a≤b ⟹ /b ≤ /a |
| `pell` | Fixpoint | целочисленное ядро Пелля: (1,1) → (p+2q, p+q) |
| `pp` | Definition | pₖ = fst (pell k) |
| `qq` | Definition | qₖ = snd (pell k) |
| `pell_S` | Lemma | разворот шага: p(S k)=pₖ+2qₖ ∧ q(S k)=pₖ+qₖ |
| `pell_inv` | Lemma | позитивность+диапазон: 0<qₖ ≤ pₖ ≤ 2qₖ (даёт 1≤p/q≤2) |
| `qq_ge` | Lemma | рост знаменателя: qₖ ≥ k+1 |
| `pell_pm` | Lemma | ★ инвариант Пелля: pₖ²−2qₖ²=±1 (один ring-шаг на индукцию) |
| `sx` | Definition | рациональное приближение xₖ=pₖ/qₖ |
| `sx_num_eq` | Lemma | inject_Z уважает числитель квадрат-отклонения |
| `sx_range` | Lemma | 1 ≤ xₖ ≤ 2 |
| `sx_abs_eq` | Lemma | ★ ТОЧНАЯ ошибка: \|xₖ²−2\| = 1/qₖ² |
| `sqrt2_uncovered` | Theorem | ★ КАПСТОУН-инструмент: ∀N ∃x∈[1,2]∩ℚ, \|x²−2\|≤1/(k+1) ∀k≤N (x=xₙ Пелля) |

**Key lemmas (deep):**

- **`sx_abs_eq`** - Точная (не оценочная) формула ошибки \|xₖ²−2\|=1/qₖ²: выводится из ring-инварианта pₖ²−2qₖ²=±1 делением на qₖ². Именно равенство (а не ≤) делает кирпич сильным — приближение контролируется в обе стороны, и 1/qₖ²→0 при qₖ↑. Классика теории Пелля / цепной дроби √2=[1;2,2,…]; ценность файла — машинная упаковка для повторного использования. _(pell-invariant, exact-error, convergents, ring)_
- **`sqrt2_uncovered`** - Капстоун-инструмент, ради которого файл существует: для любого N даёт рациональное xₙ∈[1,2] с \|xₙ²−2\|≤1/(k+1) для всех k≤N (через антитонность обратной + qₙ≥N+1). Это ровно свидетель, который QIntervalNotCompact.v использует, чтобы дожировать любое конечное подпокрытие, и аналогично для провала Кантора–Гейне над ℚ. √2 как role-limit-процесс, инстанцированный конкретными Element-приближениями. _(sqrt2-uncovered, role-limit, tool, F-20, F-21)_

**Uniqueness - score 2 (methods).** Сходимость Пелля к √2 упакована как переиспользуемый процесс-кирпич с ТОЧНОЙ ошибкой 1/qₖ² и готовым свидетелем sqrt2_uncovered для F-20/F-21; √2 — role-limit, приближения — Element-сторона.
> _Caveat:_ Уравнение Пелля, рекуррентность сходимостей и оценка ошибки 1/qₖ² — классическая теория чисел (цепная дробь √2). Новизна — 0-аксиомная Coq-формализация и роль reusable-инструмента; сам файл честно помечает уровень «инструмент». Финитно, над ℚ/ℤ.

---

## #2124 - `src/CommensurationQ.v` - score 2 (methods)

**Rationals as Commensuration: Equation q * u = p, Zero Divisor Analysis, and Cut Records**

- **Topic.** Analyzes Coq's standard rational type Q through the commensuration equation q * u == p, contrasting type-level exclusion of zero denominators with total library division x / 0 = 0 and introducing subtype division step_of over NonZeroQ. Also formalizes the positional small-step reading, mediant insertion inside (0,1), and an isomorphic cut-indexed record Commens carrying steps and internal unit cuts.
- **Role.** Foundational arithmetic audit module for Volume III Chapter III.2, bridging Stdlib QArith and SternBrocot mediants with the E/R/R commensuration reading of rationals.
- **Counts.** Qed 35 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, Qreduction, Qfield, Setoid, PArith.Pnat; ToS: stdlib.SternBrocot
- **E/R/R.** _Elements:_ Finite rational records p # q in Q and commensurate pairs (cm_steps : Z, cm_cuts : nat) in Commens. _Roles:_ Small measuring step 1/q, measured position p * (1/q), and internal cuts (one fewer than parts) subdividing the unit. _Rules:_ Commensuration equation q * u == p uniquely determines u iff ~ q == 0; cross-product equivalence Qeq / cm_eq identifies records. _P4:_ Strictly finite pairs of integers and cut counts without quotient types or completed infinite sets of rationals.
- **Classical counterpart.** Field of fractions Frac(Z) = Q and total division x / 0 = 0; here read via commensuration q * u = p, typed nonzero divisors NonZeroQ, and a cut-based record Commens.
- **Tags.** src, Q-arithmetic, commensuration, Stern-Brocot, setoid, 0-axioms
- **Notes.** Фактический счёт: 35 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 45 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (45):**

| name | kind | role |
|---|---|---|
| `half_neq_two_quarters` | Lemma | несовпадение записей 1#2 и 2#4 по интенсиональному равенству |
| `half_Qeq_two_quarters` | Lemma | равенство рациональных значений 1#2 и 2#4 по Qeq |
| `Qeq_is_cross_product` | Lemma | критерий равенства дробей Qeq через равенство перекрёстных произведений в Z |
| `denominator_never_zero` | Lemma | отличие от нуля любого положительного знаменателя записи Q |
| `Qinv_m3_4` | Lemma | пример вычисления обратного к -3#4 в стандартной библиотеке |
| `Qinv_neg_general` | Lemma | формула обращения отрицательной дроби Z.neg p # q |
| `Qinv_pos_general` | Lemma | формула обращения положительной дроби Z.pos p # q |
| `Qinv_of_zero` | Lemma | тотальное значение / 0 = 0 для обращения нуля в QArith |
| `Qdiv_by_zero_example` | Lemma | пример тотального деления 1 / 0 = 0 в библиотеке |
| `Qdiv_by_zero` | Lemma | тождество x / 0 == 0 для произвольного рационального x |
| `inverse_law_fails_at_zero` | Lemma | нарушение закона мультипликативного обратного 0 * / 0 == 1 в нуле |
| `commensuration_solved` | Theorem | разрешимость уравнения соизмерения q * (p / q) == p при ~ q == 0 |
| `commensuration_unique` | Theorem | единственность с точностью до Qeq решения q * u == p при ~ q == 0 |
| `zero_parts_no_step` | Theorem | отсутствие решений уравнения 0 * u == p при ненулевом p |
| `zero_parts_any_step` | Theorem | вырожденное выполнение 0 * u == 0 для любого шага u |
| `determines_step` | Definition | предикат однозначной определимости шага u уравнением q * u == p |
| `commensuration_determines_iff` | Theorem | эквивалентность однозначной определимости шага в q * u == p условию ~ q == 0 |
| `library_value_at_zero_is_not_a_solution` | Theorem | непригодность библиотечного значения p / 0 как решения 0 * u == p при ~ p == 0 |
| `NonZeroQ` | Definition | подтип рациональных делителей q с доказательством ~ q == 0 |
| `step_of` | Definition | операция деления p на типизированный ненулевой делитель из NonZeroQ |
| `step_of_spec` | Theorem | существование и единственность решения уравнения соизмерения для step_of |
| `two_has_no_integer_inverse` | Lemma | неразрешимость уравнения 2 * z = 1 в кольце целых чисел Z |
| `Z_has_no_inverse_operation` | Lemma | отсутствие всюду на ненулевых целых операции мультипликативного обращения в Z |
| `position_is_multiple_of_small_step` | Lemma | разложение дроби p # q как p-кратного малого шага 1 # q |
| `small_steps_make_unit` | Lemma | сложение q малых шагов 1 # q обратно в единицу |
| `new_step_reading` | Lemma | прочтение позиции p # q через равенство q * (p # q) == p |
| `inner_point` | Lemma | строгая принадлежность правильной дроби k # n интервалу (0, 1) при k < n |
| `mediant_between_Q` | Lemma | строгое расположение медианты (a+c)#(b+d) между дробями a#b < c#d |
| `mediant_1_3_1_2` | Example | числовой пример медианты 2#5 строго между 1#3 и 1#2 |
| `Commens` | Record | запись соизмеримой позиции из числа шагов Z и числа внутренних разрезов nat |
| `cm_parts` | Definition | число долей единицы S (cm_cuts x) как положительное число positive |
| `cm_to_Q` | Definition | перевод записи соизмеримой позиции Commens в стандартную дробь Q |
| `cm_of_Q` | Definition | перевод стандартной дроби Q в запись Commens через число разрезов знаменателя |
| `cm_eq` | Definition | отношение эквивалентности записей Commens по перекрёстному произведению |
| `cm_parts_count` | Lemma | связь числа долей cm_parts со сдвигом S от числа разрезов cm_cuts |
| `cm_to_of` | Lemma | строгое обращение композиции cm_to_Q и cm_of_Q на записях Q |
| `cm_of_to` | Lemma | строгое обращение композиции cm_of_Q и cm_to_Q на записях Commens |
| `cm_eq_iff_Qeq` | Lemma | совпадение эквивалентности cm_eq с равенством Qeq образов в Q |
| `cm_no_cuts_is_integer` | Lemma | совпадение позиции без внутренних разрезов mkCm z 0 с целым числом inject_Z z |
| `cm_position` | Lemma | представление образа cm_to_Q как кратного малому шагу единицы |
| `cm_add` | Definition | сложение записей соизмеримых позиций Commens с пересчётом числа разрезов |
| `cm_mul` | Definition | умножение записей соизмеримых позиций Commens с пересчётом числа разрезов |
| `cm_parts_mul` | Lemma | мультипликативность Pos.of_succ_nat при комбинировании разрезов двух позиций |
| `cm_add_to_Q` | Lemma | точное сохранение сложения при переводе cm_to_Q в стандартное Qplus |
| `cm_mul_to_Q` | Lemma | точное сохранение умножения при переводе cm_to_Q в стандартное Qmult |

**Key lemmas (deep):**

- **`commensuration_determines_iff`** - Для любых рациональных q, p : Q уравнение q * u == p имеет единственное с точностью до Qeq решение (determines_step q p) тогда и только тогда, когда ~ q == 0; при q == 0 единственность рушится сдвигом u + 1. _(Q-arith, commensuration, uniqueness, 0-axioms)_
- **`step_of_spec`** - Для любого p : Q и ненулевого делителя q : NonZeroQ (несущего свидетельство ~ proj1_sig q == 0) частное step_of p q удовлетворяет proj1_sig q * step_of p q == p и единственно с точностью до Qeq. _(Q-arith, subtype-division, 0-axioms)_
- **`mediant_between_Q`** - При посылке строгого неравенства дробей a # b < c # d (для a, c : Z и b, d : positive) медианта (a + c) # (b + d) строго заключена между ними: a # b < (a + c) # (b + d) < c # d (через SternBrocot). _(mediant, Stern-Brocot, order, 0-axioms)_
- **`cm_add_to_Q`** - Для любых записей x, y : Commens без дополнительных посылок перевод в Q сохраняет сложение буквально (пропозициональное равенство записей): cm_to_Q (cm_add x y) = cm_to_Q x + cm_to_Q y. _(isomorphism, Commens, Q-arith, 0-axioms)_

**Uniqueness - score 2 (methods).** Систематическое сопоставление тотального деления QArith (x / 0 = 0), типизированного соизмерения по NonZeroQ и изоморфной на уровне конструкторов записи Commens (шаги и разрезы вместо долей).
> _Caveat:_ Все результаты относятся к элементарной арифметике стандартного типа Q и сетоидному равенству Qeq; собственный фактор-тип рациональных чисел не строится.

---

## #2125 - `src/CoordinateIntegersLaws.v` - score 2 (methods)

**Coordinate Integers: Repetition Multiplication, Sign Rule from Two Flips, and Anchor Shift**

- **Topic.** Completes the setoid correspondence between FormalDiff pairs of natural counts and Coq's Z, proves every equivalence class has a unique one-sided reduced pair, and defines multiplication as iterated displacement fd_mul_rep. Derives (-x)*(-y) = x*y directly from two orientation flips and involutivity of fd_opp, and formalizes relative signs with respect to a movable series anchor.
- **Role.** Extends CoordinateIntegers.v to audit Volume III Chapter III.1 on integer arithmetic laws, canonical representatives, and anchor relativity.
- **Counts.** Qed 35 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith, Lia, PeanoNat; ToS: CoordinateIntegers
- **E/R/R.** _Elements:_ FormalDiff pairs (fd_pos, fd_neg : nat) of step counts around an anchor and series indices k, n : nat. _Roles:_ Two-sided integer displacement, movable reference anchor k, and multiplier y acting as a repetition/flip instruction. _Rules:_ Equivalence a + d = b + c (fd_equiv), involutive sign flip fd_opp, and repeated addition fd_rep / fd_mul_rep. _P4:_ Finite step counts and finite repetition loops over nat without quotient types or completed infinite lines.
- **Classical counterpart.** Grothendieck group construction of Z from N x N pairs; here proves the sign rule (-a)(-n) = a*n from two orientation flips of repeated displacement without unfolding pair multiplication.
- **Tags.** src, integers, Grothendieck-group, sign-rule, canonical-representative, 0-axioms
- **Notes.** Фактический счёт: 35 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 41 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (41):**

| name | kind | role |
|---|---|---|
| `fd_of_to_Z` | Lemma | обратный обход fd_of_Z (fd_to_Z x) с точностью до эквивалентности пар fd_equiv |
| `fd_of_to_Z_not_eq` | Lemma | опровержение буквального равенства пар fd_of_Z (fd_to_Z x) = x на неприведённом примере |
| `fd_to_Z_not_injective` | Lemma | неинъективность отображения fd_to_Z на различных эквивалентных парах |
| `fd_add_compat` | Lemma | согласованность сложения пар fd_add с отношением эквивалентности fd_equiv |
| `fd_mul_compat` | Lemma | согласованность умножения пар fd_mul с отношением эквивалентности fd_equiv |
| `fd_opp_compat` | Lemma | согласованность смены ориентации fd_opp с эквивалентностью fd_equiv |
| `fd_one` | Definition | каноническая пара-единица mkFD 1 0 с одним шагом в положительную сторону |
| `fd_one_to_Z` | Lemma | отображение канонической единицы fd_one в целую единицу 1 : Z |
| `fd_le` | Definition | отношение порядка на парах FormalDiff через перекрёстную сумму натуральных счётчиков |
| `fd_le_iff_Z` | Lemma | эквивалентность порядка пар fd_le стандартному порядку в Z после перевода fd_to_Z |
| `FormalDiff_iso_Z` | Theorem | сводная теорема о сетоидном изоморфизме классов FormalDiff и кольца Z с порядком |
| `fd_add_assoc` | Lemma | строгая ассоциативность покомпонентного сложения пар fd_add |
| `fd_add_opp_r` | Lemma | аннигиляция пары с противоположной fd_opp в класс нуля fd_zero по fd_equiv |
| `fd_add_zero_r` | Lemma | строгая правая нейтральность пары fd_zero относительно fd_add |
| `fd_add_comm_eq` | Lemma | строгая коммутативность сложения пар fd_add на уровне записей |
| `fd_mul_comm_eq` | Lemma | строгая коммутативность формульного умножения пар fd_mul на уровне записей |
| `fd_mul_neg_neg_by_definition` | Example | вычислительный пример перехода двух отрицательных счётчиков на положительную сторону в fd_mul |
| `fd_rep` | Fixpoint | рекурсивное n-кратное повторение смещения FormalDiff посредством fd_add |
| `fd_mul_rep` | Definition | умножение пар как прямое повторение fd_pos y раз плюс перевёрнутое повторение fd_neg y раз |
| `fd_rep_formula` | Lemma | явная покомпонентная формула n-кратного повторения смещения fd_rep |
| `fd_opp_rep` | Lemma | перестановочность смены ориентации fd_opp с операцией повторения fd_rep |
| `fd_opp_add` | Lemma | гомоморфность смены ориентации fd_opp относительно сложения пар fd_add |
| `fd_mul_rep_eq` | Theorem | буквальное совпадение умножения через повторение fd_mul_rep с формулой fd_mul |
| `fd_mul_rep_to_Z` | Corollary | сохранение умножения при переводе fd_mul_rep в стандартное произведение в Z |
| `fd_mul_rep_opp_r` | Theorem | вынесение переворота второго сомножителя наружу в fd_mul_rep |
| `fd_mul_rep_opp_l` | Theorem | вынесение переворота первого сомножителя наружу в fd_mul_rep |
| `fd_sign_rule_from_two_flips` | Theorem | вывод правила знаков (-x)*(-y) = x*y из двух переворотов и инволютивности fd_opp |
| `fd_sign_four_cases` | Corollary | разбор всех четырёх знаковых комбинаций односторонних пар для fd_mul_rep |
| `fd_mul_rep_comm` | Corollary | коммутативность умножения через повторение fd_mul_rep |
| `fd_reduced` | Definition | предикат приведённой пары со счётчиками только на одной из двух сторон |
| `fd_of_Z_reduced` | Lemma | приведённость образа любого целого числа при отображении fd_of_Z |
| `fd_reduced_round` | Lemma | точное восстановление приведённой пары композицией fd_of_Z и fd_to_Z |
| `fd_of_Z_injective` | Lemma | инъективность канонического вложения целых чисел fd_of_Z в тип FormalDiff |
| `unique_reduced_in_class` | Theorem | существование и единственность приведённой пары в каждом классе эквивалентности fd_equiv |
| `fd_equiv_iff_reduced` | Lemma | критерий эквивалентности двух пар через совпадение их приведённых представителей |
| `position_from` | Definition | пара-позиция точки ряда n относительно выбранного якоря k |
| `position_sign` | Lemma | зависимость знака позиции точки n от взаимного расположения с якорем k |
| `anchor_shift` | Lemma | уменьшение целой отметки позиции на единицу при сдвиге якоря с k на S k |
| `same_point_both_signs` | Lemma | пример смены знака одной и той же точки S n при переходе между якорями 0 и S (S n) |
| `every_integer_is_position` | Lemma | представимость любого целого числа z как позиции некоторой точки от некоторого якоря |
| `position_order` | Lemma | инвариантность порядка позиций точек ряда относительно выбора якоря k |

**Key lemmas (deep):**

- **`FormalDiff_iso_Z`** - Без дополнительных посылок устанавливает полное сетоидное соответствие между парами FormalDiff (с отношением fd_equiv и порядком fd_le) и типом Z, сохраняющее 0, 1, сложение, умножение, противоположный элемент и порядок. _(integers, Grothendieck-pairs, setoid-isomorphism, 0-axioms)_
- **`fd_sign_rule_from_two_flips`** - Для любых пар x, y : FormalDiff доказывает строгое равенство записей fd_mul_rep (fd_opp x) (fd_opp y) = fd_mul_rep x y исключительно переписыванием через fd_mul_rep_opp_l, fd_mul_rep_opp_r и инволютивность fd_opp_involutive без обращения к Z. _(sign-rule, operational-semantics, integers, 0-axioms)_
- **`unique_reduced_in_class`** - Для любой пары x : FormalDiff существует единственная пара r (а именно fd_of_Z (fd_to_Z x)), которая приведена (fd_reduced r, т.е. fd_pos r = 0 \/ fd_neg r = 0) и эквивалентна x по fd_equiv. _(canonical-form, equivalence-class, integers, 0-axioms)_

**Uniqueness - score 2 (methods).** Операциональное построение умножения пар FormalDiff через итерированное смещение fd_mul_rep с выводом правила минус-на-минус из двойной инволюции ориентации без раскрытия алгебраической формулы произведения.
> _Caveat:_ Классы эквивалентности формализованы сетоидно через отношение fd_equiv (тип FormalDiff не изоморфен Z теоретико-множественно), а отсчёты используют готовый индуктивный тип nat.

---

## #2126 - `src/CountabilityQValues.v` - score 2 (methods)

**Countability of Rational Values: Qeq Separation, Coprime Restriction, and Fuel Independence**

- **Topic.** Proves that the Calkin-Wilf enumeration enum_Q and index map index_of_Q from Countability_Q.v induce a true value-level bijection on Q modulo Qeq (equal fractions get the exact same index, and distinct values never repeat). Also shows enum_QPos bijects onto coprime positive pairs while missing reducible pairs like (2,4), constructs an abstract counter-scheme showing roundtrips alone do not force value injectivity, and proves fuel independence of path_to_node_fuel.
- **Role.** Strengthens Countability_Q.v for Volume III Chapters III.2-III.3 by upgrading raw round-trip identities to full setoid-value bijectivity.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qreduction, Qcanon (Required), ZArith, PArith.Pnat, PeanoNat, Lia; ToS: Countability_Q
- **E/R/R.** _Elements:_ Natural indices nat, unreduced fraction records Q, and positive Calkin-Wilf node pairs QPos. _Roles:_ Rational value as a Qeq class, reduced coprime representative via Qred, and unique natural index of a value. _Rules:_ Calkin-Wilf traversal enum_Q / index_of_Q factoring through Qred, plus Euclidean path extraction bounded by fuel a + b. _P4:_ Pointwise finite traversal and fuel-stabilized recursion over finite pairs without forming a completed infinite set Q.
- **Classical counterpart.** Calkin-Wilf bijection between N and Q+ / Q; here lifted explicitly to Qeq equivalence classes on raw Q records with fuel-independence and a counterexample showing two roundtrips alone fail value-injectivity.
- **Tags.** src, countability, Q-values, Calkin-Wilf, fuel-independence, 0-axioms
- **Notes.** Фактический счёт: 14 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 14 объявлений Closed under the global context. В заголовке присутствует строка From Stdlib Require Qcanon, не используемая в теле доказательств; счётчик 14 Qed полностью совпадает с STATUS. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `index_of_Q_Qeq` | Lemma | инвариантность индекса index_of_Q относительно равенства рациональных значений Qeq |
| `enum_Q_Qeq_injective` | Theorem | отсутствие повторов рациональных значений по Qeq в перечислении enum_Q |
| `index_of_Q_inj_Qeq` | Theorem | разделение неэквивалентных рациональных значений функцией индекса index_of_Q |
| `Q_bijection_values` | Theorem | полная биекция между nat и рациональными значениями с учётом эквивалентности Qeq |
| `qpos_coprime_Qeq_eq` | Lemma | совпадение взаимно простых положительных пар при равенстве их дробей по Qeq |
| `enum_QPos_value_injective` | Theorem | инъективность положительного обхода enum_QPos на уровне рациональных значений |
| `enum_QPos_value_surjective` | Theorem | достижимость каждого положительного рационального значения обходом enum_QPos с точностью до Qeq |
| `enum_QPos_each_value_once` | Theorem | существование и единственность индекса в enum_QPos для любого положительного рационального q |
| `enum_QPos_bijection_coprime` | Theorem | взаимная однозначность enum_QPos и index_of_QPos на подмножестве взаимно простых пар |
| `enum_QPos_misses_2_4` | Lemma | недостижимость сократимой пары (2, 4) положительным перечислением enum_QPos |
| `index_of_QPos_not_injective` | Lemma | совпадение индекса index_of_QPos на неравных парах (2, 4) и (1, 2) |
| `roundtrip_fails_off_coprime` | Lemma | нарушение обратного перехода cw_node (path_to_node (2, 4)) на сократимой паре |
| `roundtrips_do_not_force_value_injectivity` | Lemma | контрпример сетоидной схемы с двумя обходами, но повторением эквивалентных значений |
| `path_fuel_indep` | Lemma | независимость пути path_to_node_fuel от запаса топлива при запасе не меньше a + b |

**Key lemmas (deep):**

- **`Q_bijection_values`** - Без дополнительных посылок объединяет четыре свойства перечисления Q: index_of_Q (enum_Q n) = n, enum_Q (index_of_Q q) == q, эквивалентность q == q' <-> index_of_Q q = index_of_Q q' и инъективность enum_Q n == enum_Q m <-> n = m. _(countability, Calkin-Wilf, setoid-bijection, 0-axioms)_
- **`roundtrips_do_not_force_value_injectivity`** - Строит явную модель на nat (отношение R x y := div2 x = div2 y и тождественные E, I), где выполнены оба обхода I (E n) = n и R (E (I x)) x, но R (E 0) (E 1) при 0 <> 1, доказывая логическую независимость отсутствия повторов значений от одних лишь обходов. _(counterexample, setoid-bijection, methodology, 0-axioms)_
- **`path_fuel_indep`** - Для любых запасов топлива f1, f2 : nat и любых положительных пар a, b : positive (включая сократимые) при посылках f1 >= Pos.to_nat a + Pos.to_nat b и f2 >= Pos.to_nat a + Pos.to_nat b доказывает path_to_node_fuel f1 a b = path_to_node_fuel f2 a b. _(fuel-invariance, Calkin-Wilf, termination, 0-axioms)_

**Uniqueness - score 2 (methods).** Чистое разведение биекции на типе записей и биекции на классах Qeq для дерева Калкина—Уилфа, дополненное формальным контрпримером о недостаточности пары полуобходов без согласованности индекса с эквивалентностью.
> _Caveat:_ Базовые функции обхода дерева Калкина—Уилфа импортированы из Countability_Q.v; модуль Stdlib Qcanon подключён через Require, но в доказательствах не задействован.

---

## #2127 - `src/EVT_ArgmaxNotCauchy.v` - score 3 (new-framing)

**EVT Counterexample: Uniformly Continuous Function Whose Grid Argmax Process Is Not Cauchy**

- **Topic.** Constructs an explicit Lipschitz-6 (hence uniformly continuous) piecewise-linear bimodal function two_peaks : Q -> Q on [0,1] with equal peaks of height 1 at 1/3 and 1/2, and proves that its grid argmax_process oscillates by 1/6 between stages 6N+1 and 6N+2 and is therefore not Cauchy. Complements EVT_idx.v, where sup_process on the same grids is Cauchy.
- **Role.** Provides the sharp constructive boundary companion to EVT_idx.v, separating convergence of maximum values from non-convergence of maximum positions.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Qminmax, Lqa, Lia, ZArith, PeanoNat, List; ToS: EVT_idx
- **E/R/R.** _Elements:_ Uniform rational grid nodes k/(n+1) on [0,1] and rational peak locations 1/3 and 1/2. _Roles:_ Stage-maximum position role (argmax_process) versus stage-maximum value role (sup_process) under L5 tie-breaking. _Rules:_ At resolution 6N+2 the grid hits 1/2 and misses 1/3; at resolution 6N+3 it hits 1/3 and misses 1/2, forcing a persistent 1/6 jump. _P4:_ Point-of-maximum as a single completed limit object fails to exist as a Cauchy process even for rational peaks, while the value process converges.
- **Classical counterpart.** Constructive non-constructivity of point-of-maximum in the Extreme Value Theorem (Bishop-style bimodal counterexample); here realized purely on rational grids without irrational numbers or Brouwerian omniscience.
- **Tags.** src, EVT, argmax, counterexample, constructive-analysis, Lipschitz, 0-axioms
- **Notes.** Фактический счёт: 22 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 24 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `tent` | Definition | зубчатая кусочно-линейная функция пика 1 - 6 * \|x - c\| с наклоном 6 |
| `two_peaks` | Definition | неотрицательная двухпиковая функция на Q с равными максимумами 1 в точках 1/3 и 1/2 |
| `tent_at` | Lemma | достижение единичного значения функцией tent в её вершине x == c |
| `tent_ge_1` | Lemma | единственность точки x == c достижения функцией tent уровня не ниже 1 |
| `two_peaks_ge_1_at_half` | Lemma | оценка снизу единицей значения two_peaks в точке x == 1#2 |
| `two_peaks_ge_1_at_third` | Lemma | оценка снизу единицей значения two_peaks в точке x == 1#3 |
| `two_peaks_ge_1` | Lemma | локализация всех точек с two_peaks x >= 1 ровно в двух пиках 1#3 или 1#2 |
| `grid_list_aux_elem` | Lemma | представимость любого элемента вспомогательного списка сетки в виде узла grid_point |
| `argmax_point` | Lemma | принадлежность точки argmax_on_grid множеству узлов сетки при n > 0 |
| `gp01_scale` | Lemma | масштабирование узла сетки на [0, 1] умножением на число ячеек M |
| `gp01_eq_iff_cross` | Lemma | критерий совпадения узла сетки на [0, 1] с рациональным c через линейное уравнение |
| `gp01_half_iff` | Lemma | арифметический критерий 2 * j = M попадания узла сетки [0, 1] в точку 1#2 |
| `gp01_third_iff` | Lemma | арифметический критерий 3 * j = M попадания узла сетки [0, 1] в точку 1#3 |
| `argmax_value_ge` | Lemma | мажорирование значения в любом узле сетки значением в точке argmax_on_grid |
| `argmax_at_half` | Lemma | точное равенство позиции максимума 1#2 на сетке из 6*N + 2 ячеек |
| `argmax_at_third` | Lemma | точное равенство позиции максимума 1#3 на сетке из 6*N + 3 ячеек |
| `argmax_two_peaks_not_Cauchy` | Theorem | нарушение условия Коши у процесса позиций максимума argmax_process для two_peaks |
| `sup_two_peaks_ge_1_half` | Lemma | достижение процессом супремума sup_process уровня не ниже 1 на подпоследовательности 6*N + 1 |
| `tent_lip` | Lemma | односторонняя липшицева оценка с константой 6 для одиночного пика tent |
| `two_peaks_nonneg` | Lemma | неотрицательность двухпиковой функции two_peaks при любом рациональном аргументе |
| `two_peaks_lip_one` | Lemma | односторонняя липшицева оценка с константой 6 для двухпиковой функции two_peaks |
| `two_peaks_lipschitz` | Lemma | двусторонняя липшицева оценка \|two_peaks x - two_peaks y\| <= 6 * \|x - y\| |
| `two_peaks_uniformly_continuous` | Theorem | равномерная непрерывность функции two_peaks на любом отрезке [a, b] |
| `argmax_process_need_not_be_Cauchy` | Theorem | существование равномерно непрерывной на [0, 1] функции с не-Коши процессом argmax_process |

**Key lemmas (deep):**

- **`argmax_two_peaks_not_Cauchy`** - Без аксиом доказывает ~ is_Cauchy (argmax_process two_peaks 0 1): при eps = 1#12 для любого порога N соседние стадии 6*N + 1 и 6*N + 2 дают позиции 1#2 и 1#3 (по argmax_at_half и argmax_at_third), расстояние между которыми равно 1#6 >= 1#12. _(EVT, counterexample, argmax, non-Cauchy, 0-axioms)_
- **`two_peaks_uniformly_continuous`** - Для любых рациональных концов a, b : Q доказывает uniformly_continuous_on two_peaks a b, выбирая по eps > 0 модуль delta := eps / 6 на основании глобальной 6-липшицевости two_peaks_lipschitz. _(uniform-continuity, Lipschitz, EVT, 0-axioms)_
- **`argmax_process_need_not_be_Cauchy`** - Итоговая теорема-контрпример: существует функция f : Q -> Q (свидетель two_peaks), удовлетворяющая посылке теоремы Вейерштрасса uniformly_continuous_on f 0 1, для которой сеточный процесс позиций максимума argmax_process f 0 1 не является фундаментальным. _(EVT, constructive-analysis, counterexample, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Конструктивный 0-аксиомный контрпример к фундаментальности сеточного процесса argmax_process из EVT_idx.v на полностью рациональных пиках 1/3 и 1/2, демонстрирующий расхождение ролей «значение максимума» и «позиция максимума» за счёт делимости шага сетки.
> _Caveat:_ Результат относится к конкретному детерминированному сеточному оператору argmax_on_grid на равномерном разбиении из n+1 ячеек (не отрицая классического существования точки максимума через бисекцию с выбором).

---

## #2128 - `src/LevelForgetFunctor.v` - score 3 (new-framing)

**Forgettable Systems Subcategory, Forgetful Functor, and Level Adjunction Record**

- **Topic.** Cuts out the full subcategory ForgettableCat L of SystemCat (LS L) satisfying is_forgettable L, turns level forgetting and level embedding into genuine Functor instances, and packages them into an Adjunction record LevelAdj satisfying both triangle identities, naturality of unit/counit, and hom-set bijection. Also proves the domain restriction is forced because SystemCat L1 is empty (no_functor_to_base) and every level has non-forgettable systems.
- **Role.** Upgrades the conditional lemmas of LevelFunctors.v and LevelAdjunction.v into first-class stdlib Category/Functor/Adjunction instances.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** ToS: TheoryOfSystems_Core_ERR, SystemMorphism, UniversePolymorphism, SystemCategory, LevelFunctors, LevelAdjunction; ToS stdlib: stdlib.Category, stdlib.Functor, stdlib.Adjunction
- **E/R/R.** _Elements:_ Level-L systems in SystemCat L, sigma-paired forgettable systems in ForgettableCat L, and structure-preserving SystemMorphisms. _Roles:_ Predicate is_forgettable admitting downward passage, left-adjoint embedding functor, and right-adjoint forgetful functor. _Rules:_ Full subcategory inheritance of morphisms/identities/composition, triangle identities of LevelAdj, and P1 obstruction to total forgetting. _P4:_ Purely finitary categorical packaging across adjacent finite levels L and LS L without infinite towers or choice axioms.
- **Classical counterpart.** Free/forgetful adjunction between stratified system categories restricted to a full subcategory where the partial forgetful map is defined.
- **Tags.** src, category-theory, adjunction, functor, levels, ERR-core, 0-axioms
- **Notes.** Фактический счёт: 8 Qed + 2 Defined (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 13 объявлений Closed under the global context. Два конструктора функторов (ForgetFunctor и EmbedToForgettable) завершены прозрачно через Defined (8 Qed + 2 Defined = 10 доказанных деклараций). Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `full_subcat` | Definition | конструктор полной подкатегории произвольной категории C по предикату на объектах P |
| `ForgettableCat` | Definition | полная подкатегория забываемых систем уровня LS L в категории SystemCat (LS L) |
| `ForgetFunctor` | Definition | функтор забывания уровня из подкатегории ForgettableCat L в SystemCat L |
| `EmbedToForgettable` | Definition | функтор вложения систем уровня L в подкатегорию забываемых систем ForgettableCat L |
| `Forget_Embed_obj` | Theorem | строгое возвращение исходной системы при забывании после вложения на объектах |
| `EmbedToForgettable_obj` | Theorem | совпадение первой проекции объекта EmbedToForgettable с исходным embed_obj |
| `LevelAdj` | Definition | запись сопряжения Adjunction с левым функтором EmbedToForgettable и правым ForgetFunctor |
| `level_adj_is_adjunction` | Theorem | выполнение обоих тождеств треугольника для межуровневого сопряжения LevelAdj |
| `level_adj_unit_natural` | Theorem | естественность единицы сопряжения LevelAdj по морфизмам категории SystemCat L |
| `level_adj_counit_natural` | Theorem | естественность коединицы сопряжения LevelAdj по морфизмам категории ForgettableCat L |
| `embed_forget_hom_bijection` | Theorem | взаимная обратность отображений множеств морфизмов Hom(embed S, T) и Hom(S, forget T) |
| `no_functor_to_base` | Theorem | несуществование тотального функтора из всей категории SystemCat (LS L1) в пустую SystemCat L1 |
| `forgettable_subcategory_is_proper` | Theorem | собственность подкатегории ForgettableCat L на каждом уровне L из-за препятствия P1 |

**Key lemmas (deep):**

- **`level_adj_is_adjunction`** - Для любого уровня L : Level без аксиом доказывает предикат is_adjunction (LevelAdj L), проверяя оба тождества треугольника (triangle_left и triangle_right) поточечной рефлексивностью на элементах систем. _(category-theory, adjunction, levels, 0-axioms)_
- **`no_functor_to_base`** - Доказывает (forall F : Functor (SystemCat (LS L1)) (SystemCat L1), False): категория верхнего уровня SystemCat (LS L1) населена объектом unit_system, тогда как любой объект в SystemCat L1 противоречит L1_criterion_absurd. _(impossibility, category-theory, L1-base, 0-axioms)_
- **`forgettable_subcategory_is_proper`** - Для каждого уровня L : Level предъявляет систему S : System (LS L) (из P1_obstructs_total_forget), не лежащую в образе proj1_sig объектов полной подкатегории ForgettableCat L. _(P1-obstruction, full-subcategory, levels, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Замыкание межуровневого перехода embed/forget в полноценную запись сопряжения функторов LevelAdj за счёт выделения полной подкатегории ForgettableCat L и строгого доказательства невозможности тотального функтора забывания.
> _Caveat:_ Единица и коединица сопряжения ведут себя на носителях тождественно, поэтому проверка тождеств треугольника и естественности сводится к рефлексивности после раскрытия определений из LevelAdjunction.v.

---

## #2129 - `src/RealPointComplete.v` - score 3 (new-framing)

**Metric Completeness of RealPoint Classes: Regular Zero-Axiom Case vs L4_witness Case**

- **Topic.** Defines Cauchy sequences and limits on RealPoint equivalence classes via the RealPoint-valued metric rp_dist, proves setoid invariance under representative replacement, and builds a parameterized diagonal limit core. Instantiates completeness in two regimes: regular_class_complete (0 axioms when representatives carry is_Regular_Cauchy moduli) and class_complete_L4 (arbitrary CauchySeq representatives using L4_witness without classic).
- **Role.** Completes the RealPointSetoid / RealPointMetric / RealPointTopology stack by proving metric completeness of Cauchy-real classes and isolating the exact witness-extraction cost.
- **Counts.** Qed 11 / Admitted 0 / axioms 1
- **Imports.** Stdlib: QArith, Qabs, Lqa, Lia, ZArith; ToS: CauchyReal, RealPointSetoid, RealPointMetric, RealPointTopology, process.ProcessCore (Required), ToS_Axioms (Required)
- **E/R/R.** _Elements:_ Rational approximations cs_seq (s k) n and diagonal rational stages k \|-> cs_seq (s k) (idx k). _Roles:_ Diagonal process occupying the limit-point role diag_idx_limit and per-point convergence threshold role idx k. _Rules:_ Class-metric Cauchy condition class_cauchy via rp_dist and diagonal tail control bounded by vanishing radii r k. _P4:_ Completeness is a rule building a new rational process from finite stages of given processes rather than a property of a completed continuum.
- **Classical counterpart.** Cauchy completeness of the quotient metric space R = Cauchy(Q)/~; here split by exact constructive cost between modulated (0 axioms) and unmodulated Prop-Cauchy representatives (countable L4_witness without LEM).
- **Tags.** src, completeness, RealPoint, diagonal-process, L4_witness, reverse-constructive
- **Notes.** Фактический счёт: 11 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv из 15 объявлений 14 Closed under the global context; опираются на аксиомы (1): class_complete_L4. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `class_cauchy` | Definition | условие фундаментальности последовательности точек RealPoint в классовой метрике rp_dist |
| `class_limit` | Definition | предикат сходимости последовательности точек RealPoint к предельной точке L по rp_dist |
| `class_limit_compat` | Lemma | инвариантность предела class_limit при замене представителей точек на эквивалентные по ~~ |
| `class_cauchy_compat` | Lemma | инвариантность фундаментальности class_cauchy при замене представителей последовательности по ~~ |
| `rp_le_const_unfold` | Lemma | раскрытие оценки cauchy_le (rp_dist a b) (cauchy_const e) в рациональное неравенство с запасом delta |
| `Qabs_tri3` | Lemma | тройное неравенство треугольника \|x - z\| <= \|x - a\| + \|a - b\| + \|b - z\| в Q |
| `inv_nat_small` | Lemma | архимедово существование натурального N >= 1 с оценкой 1 / N < eps |
| `diag_idx_is_cauchy` | Lemma | фундаментальность диагональной последовательности рациональных стадий вдоль порогов idx k |
| `diag_idx_limit` | Definition | предельная точка RealPoint, собранная из диагонального процесса и доказательства его фундаментальности |
| `diag_idx_converges` | Lemma | сходимость исходной последовательности точек к диагональному пределу diag_idx_limit по метрике rp_dist |
| `inv_S` | Definition | гармонический радиус хвоста 1 / (k + 1) на стадии k |
| `inv_S_pos` | Lemma | строгая положительность гармонического радиуса inv_S k при любом k |
| `inv_S_small` | Lemma | стремление гармонического радиуса inv_S k к нулю при росте индекса k |
| `regular_class_complete` | Theorem | безаксиомная полнота пространства классов RealPoint для регулярных представителей Коши |
| `class_complete_L4` | Theorem | полнота пространства классов RealPoint для произвольных представителей Коши через L4_witness |

**Key lemmas (deep):**

- **`diag_idx_converges`** - Внутри секции DiagonalCore при посылках контроля хвостов Hidx (с радиусами r k), стремления r k -> 0 (Hr) и фундаментальности Hs : class_cauchy s доказывает class_limit s diag_idx_limit без каких-либо аксиом. _(completeness, diagonal-argument, Cauchy-reals, 0-axioms)_
- **`regular_class_complete`** - Для любой последовательности s : nat -> RealPoint при посылках регулярности всех представителей (forall k, ProcessCore.is_Regular_Cauchy (cs_seq (s k))) и class_cauchy s строит предел L с class_limit s L полностью без аксиом (порог idx k := S k вычисляется явно). _(completeness, regular-Cauchy, constructive-analysis, 0-axioms)_
- **`class_complete_L4`** - Для произвольной последовательности s : nat -> RealPoint из одной лишь посылки class_cauchy s выводит exists L, class_limit s L, извлекая пороги сходимости из Prop-доказательств cs_cauchy через счётное применение ToS_Axioms.L4_witness без использования classic. _(completeness, Cauchy-reals, choice-calibration, L4_witness)_

**Uniqueness - score 3 (new-framing).** Точная калибровка логической цены метрической полноты вещественных точек RealPoint: единое диагональное ядро даёт 0-аксиомную полноту на регулярных представителях и требует ровно L4_witness (без закона исключённого третьего) при Prop-стёртых модулях сходимости.
> _Caveat:_ Теорема class_complete_L4 опирается на аксиому ToS_Axioms.L4_witness (тогда как regular_class_complete и все остальные леммы файла замкнуты без аксиом; classic нигде не используется); кроме того, из-за значений rp_dist в RealPoint полнота сформулирована через собственный предикат class_cauchy/class_limit, а не через stdlib/MetricSpace.is_complete_metric.

---

## #2130 - `src/Sqrt2Processes.v` - score 2 (methods)

**Square Root of Two as a Process Class: Newton, Continued Fraction, and Bisection Equivalence**

- **Topic.** Defines the signed rational-process predicate gives_pos_sqrt2 (non-negative stages whose squares converge to 2) and proves that the Cauchy property and uniqueness up to process_equiv follow automatically, whereas the unsigned predicate gives_sqrt2 splits into two non-equivalent classes (+sqrt(2) and -sqrt(2)). Proves explicit convergence bounds and pairwise process equivalence for three concrete algorithms: continued fractions (identified stage-by-stage with Pell), Newton's method (|x_n^2 - 2| <= 1/2^n with strict per-step improvement), and rational midpoint bisection (|m_n^2 - 2| <= 4/2^n).
- **Role.** Unifies Sqrt2Approx.v, RefinementSqrt.v, ShrinkingIntervals_ERR.v, Archimedean_ERR.v and ProcessCore.v for Volume III Chapter III.4.
- **Counts.** Qed 51 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Qabs, Lqa, ZArith, Lia; ToS: Sqrt2Approx, stdlib.RefinementSqrt, ShrinkingIntervals_ERR (Required), Archimedean_ERR (Required), process.ProcessCore (Required), stdlib.ProcessRefinement (Required), analysis.Sqrt2Irrational (Required)
- **E/R/R.** _Elements:_ Finite-stage rational approximations R n : Q produced by Newton, continued-fraction/Pell, and bisection recurrences. _Roles:_ Role-limit predicate gives_pos_sqrt2 singling out the unique equivalence class of positive root-2 processes. _Rules:_ Algebraic gap inequality 2*\|x - y\| <= \|x^2 - y^2\| on [1, inf), quadratic Newton contraction, Pell identity, and midpoint square test. _P4:_ Irrational sqrt(2) exists strictly as an equivalence class of rational processes with explicit finite-stage error bounds, never as a single fraction.
- **Classical counterpart.** Dedekind/Cauchy uniqueness of positive square root sqrt(2) in R and equivalence of Newton, Pell/continued-fraction, and bisection approximations.
- **Tags.** src, sqrt2, Newton-method, continued-fractions, bisection, Cauchy-processes, 0-axioms
- **Notes.** Фактический счёт: 52 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 58 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно. 24.12.2026 (ответ автора на вопрос 589): лемма `repo_sqrt2_process_is_newton` перенесена в `src/stdlib/QPhysicsProcesses.v`; файл больше не импортирует `stdlib.QPhysicsProcesses`. Счёт после переноса: 51 Qed, 57 объявлений. 01.01.2027: файл QPhysicsProcesses.v, названный в этой записи, снят из хранилища 01.01.2027 (второй шаг после снятия ветки физики).

**Lemmas (57):**

| name | kind | role |
|---|---|---|
| `newton_3` | Lemma | вычисление третьей итерации Ньютона sqrt2_newton 3 == 577#408 |
| `cf_3` | Lemma | вычисление третьей подходящей цепной дроби sqrt2_cf 3 == 17#12 |
| `newton_sq_1` | Lemma | квадрат первой итерации Ньютона sqrt2_newton 1, равный 9#4 |
| `newton_sq_2` | Lemma | квадрат второй итерации Ньютона sqrt2_newton 2, равный 289#144 |
| `newton_cf_not_process_eq` | Lemma | несовпадение процессов Ньютона и цепной дроби при постадийном сравнении process_eq |
| `quality_comparable` | Lemma | линейная сравнимость погрешностей квадрата Ньютона и цепной дроби на любой стадии K |
| `Cauchy_SI_iff_PC` | Lemma | эквивалентность определений фундаментальности из ShrinkingIntervals_ERR и ProcessCore |
| `Cauchy_AR_iff_PC` | Lemma | эквивалентность определений фундаментальности из Archimedean_ERR и ProcessCore |
| `sq_to_2` | Definition | предикат сходимости квадратов членов рационального процесса к числу 2 |
| `gives_sqrt2` | Definition | беззнаковый предикат фундаментального процесса со стремящимся к 2 квадратом |
| `gives_pos_sqrt2` | Definition | знаковый предикат неотрицательного процесса со стремящимся к 2 квадратом |
| `Q01` | Lemma | вспомогательное строгое неравенство 0 < 1 в типе Q |
| `sq_close_ge1` | Lemma | оценка снизу x >= 1 для неотрицательного рационального x при \|x^2 - 2\| < 1 |
| `two_abs_le` | Lemma | оценка удвоенного расстояния 2 * \|x - y\| <= \|x^2 - y^2\| при x >= 1 и y >= 1 |
| `sq_diff_triangle` | Lemma | оценка \|x^2 - y^2\| суммой невязок \|x^2 - 2\| + \|y^2 - 2\| |
| `pos_sqrt2_unique` | Theorem | единственность с точностью до process_equiv любого процесса, удовлетворяющего gives_pos_sqrt2 |
| `pos_sqrt2_Cauchy` | Theorem | автоматическая фундаментальность любого процесса, удовлетворяющего знаковому предикату gives_pos_sqrt2 |
| `pos_gives_sqrt2` | Theorem | следствие беззнакового предиката gives_sqrt2 из знакового gives_pos_sqrt2 |
| `sq_to_2_opp` | Lemma | сохранение сходимости квадрата к 2 при поточечной смене знака процесса |
| `Cauchy_opp` | Lemma | сохранение фундаментальности процесса при поточечной смене знака |
| `gives_sqrt2_opp` | Theorem | замкнутость беззнакового предиката gives_sqrt2 относительно смены знака процесса |
| `pos_not_equiv_opp` | Theorem | неэквивалентность положительного процесса корня из двух и его противоположного процесса |
| `inv_nat_small` | Lemma | архимедова малость обратной величины 1 / (n + 1) начиная с некоторого индекса N |
| `sx_sq_to_2` | Theorem | сходимость квадратов процесса Пелля sx к числу 2 |
| `cf_pell` | Lemma | одновременное совпадение числителей и знаменателей цепной дроби sqrt2_cf с последовательностями Пелля |
| `cf_eq_sx` | Lemma | постадийное равенство Qeq процесса цепной дроби sqrt2_cf и процесса Пелля sx |
| `cf_gives_pos_sqrt2` | Theorem | выполнение знакового предиката gives_pos_sqrt2 для процесса цепной дроби sqrt2_cf |
| `newton_step_ge1` | Lemma | сохранение оценки снизу 1 <= x одним шагом метода Ньютона (x + 2/x)/2 |
| `newton_ge1` | Lemma | оценка снизу единицей всех итераций Ньютона sqrt2_newton n |
| `newton_step_sq` | Lemma | алгебраическое тождество квадратичного убывания невязки x'^2 - 2 = (x^2 - 2)^2 / (4*x^2) |
| `newton_step_quality` | Lemma | уменьшение невязки квадрата минимум в четыре раза за шаг Ньютона при x >= 1 и \|x^2 - 2\| <= 1 |
| `Qpow2_ge1` | Lemma | оценка снизу единицей степени двойки SI.Qpow2 n при любом натуральном n |
| `newton_quality_bound` | Lemma | явная экспоненциальная оценка невязки \|x_n^2 - 2\| * 2^n <= 1 для процесса Ньютона |
| `newton_sq_to_2` | Theorem | сходимость квадратов итераций Ньютона sqrt2_newton к числу 2 |
| `newton_gives_pos_sqrt2` | Theorem | выполнение знакового предиката gives_pos_sqrt2 для процесса Ньютона sqrt2_newton |
| `quality_pos` | Lemma | строгая положительность невязки \|x^2 - 2\| > 0 при любом рациональном x в силу иррациональности корня из 2 |
| `newton_strictly_improves` | Theorem | строгое убывание невязки sqrt2_quality на каждом шаге процесса Ньютона |
| `sqrt2_choose` | Definition | булево правило выбора левой или правой половины отрезка по сравнению квадрата середины с 2 |
| `sqrt2_start` | Definition | начальный отрезок бисекции [1, 2] для локализации квадратного корня из двух |
| `sqrt2_bisect` | Definition | рациональный процесс середин вложенных отрезков бисекции для корня из двух |
| `sqrt2_bisect_Cauchy` | Theorem | фундаментальность процесса бисекции sqrt2_bisect в смысле ShrinkingIntervals_ERR |
| `sqrt2_bisect_inv` | Lemma | инвариант отрезков бисекции: l_n in [1, 2], r_n in [1, 2], l_n^2 <= 2 <= r_n^2 и l_n <= r_n |
| `sqrt2_bisect_quality` | Lemma | явная оценка невязки квадрата середины бисекции \|m_n^2 - 2\| <= 4 / 2^n |
| `sqrt2_bisect_sq_to_2` | Theorem | сходимость квадратов процесса бисекции sqrt2_bisect к числу 2 |
| `sqrt2_bisect_gives_pos_sqrt2` | Theorem | выполнение знакового предиката gives_pos_sqrt2 для процесса бисекции sqrt2_bisect |
| `newton_gives_sqrt2` | Theorem | выполнение беззнакового предиката gives_sqrt2 для процесса Ньютона |
| `cf_gives_sqrt2` | Theorem | выполнение беззнакового предиката gives_sqrt2 для процесса цепной дроби |
| `bisect_gives_sqrt2` | Theorem | выполнение беззнакового предиката gives_sqrt2 для процесса бисекции |
| `newton_Cauchy_SI` | Theorem | фундаментальность процесса Ньютона в формулировке модуля ShrinkingIntervals_ERR |
| `cf_Cauchy_SI` | Theorem | фундаментальность процесса цепной дроби в формулировке модуля ShrinkingIntervals_ERR |
| `newton_cf_equiv` | Theorem | эквивалентность процесса Ньютона и процесса цепной дроби по process_equiv |
| `newton_bisect_equiv` | Theorem | эквивалентность процесса Ньютона и процесса бисекции по process_equiv |
| `cf_bisect_equiv` | Theorem | эквивалентность процесса цепной дроби и процесса бисекции по process_equiv |
| `page_predicate_two_classes` | Theorem | существование двух неэквивалентных процессов (+sqrt2_cf и -sqrt2_cf) для беззнакового предиката главы |
| `interval_process_Cauchy` | Theorem | теорема о фундаментальности процесса внутри явно заданных вложенных отрезков ширины w / 2^m |
| `newton_distance_bound` | Theorem | оценка расстояния между стадиями Ньютона \|x_m - x_n\| <= 1 / 2^m при m <= n |
| `newton_Cauchy_by_shrinking` | Theorem | альтернативный вывод фундаментальности процесса Ньютона через теорему о стягивающихся отрезках |

**Key lemmas (deep):**

- **`pos_sqrt2_unique`** - Для любых двух процессов R, S : nat -> Q, удовлетворяющих gives_pos_sqrt2 (неотрицательность всех членов и сходимость квадратов к 2, без предварительной посылки фундаментальности), доказывает их эквивалентность PC.process_equiv R S через оценку 2*\|x - y\| <= \|x^2 - y^2\| на [1, inf). _(sqrt2, process-equivalence, uniqueness, 0-axioms)_
- **`pos_sqrt2_Cauchy`** - Показывает, что для любого R : nat -> Q из одних лишь условий (forall n, 0 <= R n) и sq_to_2 R вытекает фундаментальность PC.is_Cauchy R — в отличие от беззнакового предиката, где знак мог бы осциллировать между +sqrt(2) и -sqrt(2). _(sqrt2, Cauchy-criterion, sign-condition, 0-axioms)_
- **`newton_strictly_improves`** - Для каждого натурального n доказывает строгое неравенство sqrt2_quality (sqrt2_newton (S n)) < sqrt2_quality (sqrt2_newton n), соединяя четырёхкратное сжатие невязки newton_step_quality с иррациональностью корня из двух (no_rational_sqrt2, гарантирующей \|x_n^2 - 2\| > 0). _(Newton-method, irrationality, convergence-rate, 0-axioms)_
- **`page_predicate_two_classes`** - Демонстрирует неполноту беззнакового определения gives_sqrt2 из текста главы: процессы sqrt2_cf и (fun n => - sqrt2_cf n) оба удовлетворяют gives_sqrt2, но не эквивалентны по PC.process_equiv. _(specification-audit, sqrt2, equivalence-classes, 0-axioms)_

**Uniqueness - score 2 (methods).** Единая 0-аксиомная верификация трёх классических алгоритмов приближения sqrt(2) (Ньютон, цепные дроби/Пелль, бисекция) с согласованием разных определений фундаментальности в репозитории и выявлением необходимости знакового условия для единственности класса.
> _Caveat:_ Анализируется конкретная константа sqrt(2) над Q без обобщения на корни произвольной степени или произвольные положительные рациональные подкоренные числа.

---

## #2131 - `src/UnitIntervalUncountableGeneral.v` - score 3 (new-framing)

**General Uncountability of [0,1]: Resampling Along Convergence Moduli and Axiom Price**

- **Topic.** Extends the trisection uncountability theorem of ShrinkingIntervals_ERR.v from regular enumerations to arbitrary Cauchy enumerations on [0,1] by resampling each enumerated process along a convergence modulus (regularize) and transferring apartness back (not_equiv_transfer). Calibrates four exact versions: given modulus (0 axioms), explicit EM + unique-witness premises via least modulus (0 axioms), L4_witness alone without classic, and classic + L4_witness.
- **Role.** Upgrades ShrinkingIntervals_ERR.v to arbitrary Cauchy enumerations while charting the reverse-constructive cost of modulus extraction.
- **Counts.** Qed 12 / Admitted 0 / axioms 2
- **Imports.** Stdlib: QArith, Qabs, Lia, ZArith, PeanoNat, Lqa, Wf_nat, PArith.Pnat; ToS: ToS_Axioms, ShrinkingIntervals_ERR
- **E/R/R.** _Elements:_ Enumerations E : nat -> nat -> Q of Cauchy processes in [0,1] and per-process convergence moduli mu : nat -> nat -> nat. _Roles:_ Convergence modulus in three roles: given finite data, unique least witness determined by EM, or arbitrary witness extracted by L4_witness. _Rules:_ Subsequence resampling regularize E mu into a regular enumeration, trisection diagonalization, and apartness transfer back to E n. _P4:_ Separates constructive finite-data diagonalization (given rate) from logical extraction of Prop-erased convergence rates.
- **Classical counterpart.** Cantor's uncountability of [0,1] for arbitrary sequences of Cauchy reals; here calibrated across explicit modulus (0 axioms), least-modulus via EM + unique choice (0 axioms with explicit premises), and countable L4_witness.
- **Tags.** src, uncountability, Cantor-trisection, convergence-modulus, L4_witness, classic, reverse-constructive
- **Notes.** Фактический счёт: 12 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv из 16 объявлений 14 Closed under the global context; опираются на аксиомы (2): unit_interval_uncountable_general_L3_L4, unit_interval_uncountable_general. Шапка указывает «no axioms of its own» (собственные Axiom не объявляются), однако две инстанциированные теоремы в конце файла опираются на импортированные из ToS_Axioms аксиомы L4_witness и classic. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (16):**

| name | kind | role |
|---|---|---|
| `inv_nat_small` | Lemma | архимедова оценка 1 # Pos.of_nat m <= e для всех достаточно больших индексов m |
| `tri3` | Lemma | неравенство треугольника для четырёх точек \|x - w\| <= \|x - y\| + \|y - z\| + \|z - w\| |
| `not_equiv_stable_gap` | Lemma | стабилизация зазора \|D m - R m\| >= eps начиная с некоторого номера для неэквивалентных процессов Коши |
| `modulus_for` | Definition | предикат модуля сходимости mu процесса R с точностью 1/k после индекса mu k |
| `valid_modulated_enumeration` | Definition | корректное перечисление процессов в [0, 1], снабжённое явным семейством модулей сходимости |
| `regularize` | Definition | прореживание каждого процесса перечисления E вдоль его собственного модуля сходимости mu |
| `regularize_regular` | Lemma | регулярность прореженного перечисления regularize E mu при корректном модуле mu |
| `not_equiv_transfer` | Lemma | перенос отделимости not_equiv с прореженной подпоследовательности R (S (mu k)) обратно на процесс R |
| `unit_interval_uncountable_modulated` | Theorem | безаксиомная несчётность [0, 1] для любого перечисления с явно заданными модулями сходимости |
| `regular_is_modulated` | Lemma | вложение регулярных перечислений в модулированные с линейным модулем mu n k = 2*k |
| `rate_at` | Definition | предикат порога N, после которого колебание процесса E n меньше 1/k |
| `rate_exists` | Lemma | существование порога сходимости rate_at на каждой точности 1/k для любого корректного перечисления Коши |
| `least_witness_exists` | Lemma | существование и единственность наименьшего натурального свидетеля разрешимого по EM предиката |
| `unit_interval_uncountable_general_definite` | Theorem | несчётность [0, 1] для произвольного перечисления Коши при явных посылках EM и единственного выбора |
| `unit_interval_uncountable_general_L3_L4` | Theorem | несчётность [0, 1] для произвольного перечисления Коши через аксиомы classic и L4_definite |
| `unit_interval_uncountable_general` | Theorem | несчётность [0, 1] для произвольного перечисления Коши с использованием только аксиомы L4_witness |

**Key lemmas (deep):**

- **`unit_interval_uncountable_modulated`** - Для любого перечисления E и семейства модулей mu при посылке valid_modulated_enumeration E mu без аксиом строит процесс D : RealProcess с is_Cauchy D, 0 <= D m <= 1 и forall n, not_equiv D (E n) через regularize и трисекцию из ShrinkingIntervals_ERR. _(uncountability, Cantor-diagonal, modulated-Cauchy, 0-axioms)_
- **`unit_interval_uncountable_general_definite`** - При явных гипотезах закона исключённого третьего EM и дескрипции единственного свидетеля DD доказывает несчётность [0, 1] для любого valid_enumeration E без глобальных аксиом, канонически выбирая наименьший порог rate_at через least_witness_exists. _(uncountability, unique-choice, reverse-mathematics, 0-axioms)_
- **`unit_interval_uncountable_general`** - Для любого произвольного перечисления Коши E с посылкой valid_enumeration E строит диагональный процесс D в [0, 1], отделённый по not_equiv от всех E n, опираясь исключительно на глобальную аксиому ToS_Axioms.L4_witness (без classic). _(uncountability, Cauchy-processes, L4_witness)_
- **`unit_interval_uncountable_general_L3_L4`** - Выводит ту же общую теорему несчётности [0, 1] для любого valid_enumeration E подстановкой глобальных аксиом classic и L4_definite в unit_interval_uncountable_general_definite; зависит от Classical_Prop.classic и ToS_Axioms.L4_witness. _(uncountability, Cauchy-processes, classic, L4_witness)_

**Uniqueness - score 3 (new-framing).** Трёхступенчатая декомпозиция аксиоматической цены теоремы Кантора для произвольных немодулированных процессов Коши на [0, 1]: сведение к трисекции через прореживание regularize отделяет 0-аксиомное ядро от выбора наименьшего порога (EM + единственный выбор) и произвольного порога (один лишь L4_witness).
> _Caveat:_ Две финальные теоремы не замкнуты относительно глобального контекста: unit_interval_uncountable_general зависит от ToS_Axioms.L4_witness, а unit_interval_uncountable_general_L3_L4 зависит от Classical_Prop.classic и ToS_Axioms.L4_witness (так как L4_definite в ToS_Axioms построен через L4_witness); замкнутыми без аксиом являются unit_interval_uncountable_modulated и параметризованная unit_interval_uncountable_general_definite.

---

## #2203 - `src/TypedTermination.v` - score 2 (methods)

**Every well-typed closed program of ToS-Lang ends**

- **Topic.** A logical-relation proof that every well-typed closed term reaches a value or a permitted blocked form; the step function finds every step; self-application has no type in any context, and the untyped omega steps into itself forever.
- **Role.** Adds termination to the type-safety capstone (TypeSafety.v).
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Lia; ToS: Expressions, Reduction, Typing_Expr, SubjectReduction, Progress, TypeSafety
- **E/R/R.** _Elements:_ термы языка, их шаги _Roles:_ тип — роль терма: что с ним можно делать дальше _Rules:_ терм годен для типа-функции, если на всяком годном аргументе завершается _P4:_ цепь шагов типизированной программы конечна сама, без внешнего бюджета
- **Classical counterpart.** Normalization of simply typed calculi (Tait 1967) — classical.
- **Tags.** types, termination, fuel, P4
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XV, шаг 1, 334-а). Все объявления Closed under the global context.

**Lemmas (28):**

| name | kind | role |
|---|---|---|
| `typed_shift_id` | Lemma |  |
| `typed_subst_id` | Lemma |  |
| `typed_extend` | Lemma |  |
| `close` | Fixpoint |  |
| `closed_typed` | Definition |  |
| `close_typed` | Lemma |  |
| `subst_close` | Lemma |  |
| `RV/Ends/good` | Fixpoint/Definition | отношение «годен для типа» и «завершается» |
| `ms_trans` | Lemma |  |
| `ms_one` | Lemma |  |
| `ms_resolve` | Lemma |  |
| `ms_observe` | Lemma |  |
| `good_typed` | Lemma |  |
| `ends_value` | Lemma |  |
| `is_const` | Lemma |  |
| `typed_ends` | Theorem | ★ всякий типизированный терм завершается |
| `not_value_step` | Lemma |  |
| `try_step_complete` | Lemma | функция шага находит всякий шаг |
| `finished` | Definition |  |
| `finished_no_step` | Lemma |  |
| `fuel_reaches` | Lemma |  |
| `close_nothing` | Lemma |  |
| `well_typed_terminates` | Theorem | ★ есть запас горючего, после которого результат не меняется |
| `self_apply` | Definition |  |
| `ty_size` | Fixpoint |  |
| `self_apply_has_no_type` | Lemma | ★ самоприменение не имеет типа ни в каком контексте: тип содержал бы сам себя |
| `omega` | Definition |  |
| `omega_runs_forever/omega_has_no_type` | Theorem/Corollary | терм без типа шагает в самого себя |

**Key lemmas (deep):**

- **`well_typed_terminates`** - Посылка одна — тип замкнутого терма. Самоприменение, на котором стоит диагональ, типа не получает, поэтому теорема не противоречит неразрешимости остановки: язык с типами беднее языка с циклом. _(termination, types)_

**Uniqueness - score 2 (methods).** Завершаемость стоит в самом типе: горючее делает конечным всякий бег, тип — саму программу.
> _Caveat:_ Метод логических отношений классический.

