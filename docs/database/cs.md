# Database - cluster `cs`

_Generated from `cs.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**41 files / 803 Qed.** Score distribution: s5=3 / s4=13 / s3=11 / s2=12 / s1=2 / s0=0

---

## #97 - `src/cs/BoundaryDecidability.v` - score 5 (synthesis+observation)

**Element-drawn vs role-limit-drawn: the decidable finitization boundary; one diagonal, three faces**

- **Topic.** Defines the second-order predicates ElementDrawn (a decision-criterion IS decidable) and RoleLimitDrawn (no total decider — a self-negating diagonal exists), then instantiates them on the discriminant-perfect-square test (number), halting (program) and Cantor (set).
- **Role.** FLAGSHIP of vein A (decidable finitization boundary) + vein E (one diagonal). Imports cs.HaltingRoleLimit; reused by KolmogorovRoleLimit, ScaleFlowUndecidable, RecursionTheorem, ComputationModel.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, Bool; ToS: cs.HaltingRoleLimit
- **E/R/R.** _Elements:_ конкретные критерии-разрезы (дискриминант Δ, halts, surjection-флаг); решатели dec: Dom->bool. _Roles:_ ElementDrawn / RoleLimitDrawn — роли ВТОРОГО порядка: классифицируют сами критерии; решатель = роль-оракул. _Rules:_ Side d <-> dec d = true (Element) против forall dec, exists d, Side d <-> dec d = false (диагональ). _P4:_ ОДНА граница, две стороны: разрешимое = Element (терминирует), самоотрицающая диагональ = role-limit; реифицировать role-limit в тотальный решатель = категориальная ошибка, запрещённая negb-диагональю.
- **Classical counterpart.** Cantor's theorem / Lawvere's diagonal (the role-limit engine) and the decidability of perfect-square testing (the Element side) are both classical; NEW is bundling them as a SECOND-ORDER Element/role-limit classification of decision-criteria, with the discriminant as the Element coordinate.
- **Tags.** diagonal, decidable, role-limit, vein-A, vein-E, P4, synthesis
- **Notes.** 15.12.2026 (342-а): в шапке — граница применимости посылки о всякой функции (`PremiseCheck.every_boundary_drawn`).

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `ElementDrawn` | Definition | критерий Side разрешим: exists dec, forall d, Side d <-> dec d = true |
| `RoleLimitDrawn` | Definition | против каждого dec есть самоотрицающий свидетель: Side d <-> dec d = false |
| `element_drawn_implies_decidable` | Lemma | ElementDrawn даёт булеву разрешимость членства |
| `diagonal_defeats_decider` | Theorem | ★ универсальный движок: самоотрицающий свидетель ⟹ RoleLimitDrawn |
| `is_square` | Definition | булев тест полного квадрата через Nat.sqrt |
| `is_square_iff` | Lemma | is_square n = true <-> exists r, r*r = n (корректность теста) |
| `rational_split` | Definition | дискриминант d = полный квадрат (Element-сторона собственного значения) |
| `discriminant_element_drawn` | Theorem | ★ ElementDrawn rational_split — Δ-perfect-square РАЗРЕШИМ (вена A) |
| `disc_hadamard_role_limit` | Example | is_square 8 = false (иррациональный корень) |
| `disc_pell_role_limit` | Example | is_square 32 = false |
| `disc_rational_element` | Example | is_square 9 = true (рациональный корень) |
| `halting_role_limit_drawn` | Theorem | самоприменение ⟹ self-halting есть RoleLimitDrawn |
| `one_boundary_three_faces` | Theorem | ★ число (Element) / программа / множество — одна граница, один negb-движок |

**Key lemmas (deep):**

- **`diagonal_defeats_decider`** - Универсальная форма канторовской/халтинговой диагонали: если для всякого кандидата-решателя dec существует свидетель d с Side d <-> dec d = false, то Side не разрешим. Это извлечённый общий двигатель — все role-limit-грани (halting, Райс, Колмогоров, Тарский) доказываются как его инстансы, а не повторно. Сводит «несчётность/неразрешимость» к одному факту b <> negb b. _(diagonal, role-limit, engine)_
- **`discriminant_element_drawn`** - Вена A в одной теореме: вопрос «рационально ли собственное значение 2x2-матрицы» = «дискриминант Δ полный квадрат» РАЗРЕШИМ булевым тестом is_square. Это Element-сторона границы финитизации, наблюдаемо контрастирующая с role-limit-сторонами того же файла. Честно: разрешимость perfect-square тривиальна; ценность — постановка её как ОДНОЙ координаты с halting/Cantor. _(discriminant, decidable, vein-A, eigenvalue)_
- **`one_boundary_three_faces`** - Капстоун-наблюдение: число (Δ, Element), программа (halting, role-limit) и множество (Cantor, role-limit) — три грани ОДНОЙ границы Element/role-limit, и все role-limit-грани движимы единственной negb-диагональю. KolmogorovRoleLimit расширяет до четырёх граней. Уровень — синтез+наблюдение: каждая грань классична, ново их сведение в одну ось. _(synthesis, three-faces, unification)_

**Uniqueness - score 5 (synthesis+observation).** Второпорядковая классификация самих критериев-разрезов (ElementDrawn/RoleLimitDrawn) + разрешимый дискриминантный тест как Element-сторона + извлечённый универсальный диагональный движок, сводящий число/программу/множество к одной границе.
> _Caveat:_ Каждый кирпич классичен (разрешимость perfect-square, диагональ Кантора, неразрешимость halting). Ново — сведение в одну ось и второпорядковая рамка; универсальность эмпирична (≈68 инстансов в репо), НЕ мета-теорема.

---

## #98 - `src/cs/ChomskyHierarchy.v` - score 3 (new-framing)

**Chomsky hierarchy as a graded role-limit ladder; regular ⊊ context-free, proven**

- **Topic.** Casts the language classes as a finitization ladder (finite memory → stack → tape → full computation) and PROVES the bottom rung strictly: {a^n b^n} is context-free (CFG S→ε|aSb) but not regular.
- **Role.** Extends the Phase-3 regular-floor upward. Imports RegularElementFloor, PumpingRoleLimit, PumpingPigeonhole. Orthogonal to the diagonal vertical (no overlap with the concurrent capstones).
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List; cs.RegularElementFloor; cs.PumpingRoleLimit; cs.PumpingPigeonhole
- **E/R/R.** _Elements:_ слова; грамматика CFG_anbn (правила S→ε\|aSb); DFA. _Roles:_ класс языка (регулярный/контекстно-свободный) = роль-ярус иерархии; «память» (конечная/стек/лента) = роль. _Rules:_ порождение грамматикой (cfg_eps/cfg_wrap); распознавание DFA; pumping-стена. _P4:_ иерархия = лестница role-limit'ов: регулярные = Element-пол (разрешимо), каждый ярус добавляет память = поднимается по role-limit-градиенту; верх (RE) = halting role-limit.
- **Classical counterpart.** The Chomsky hierarchy and the pumping lemma (a^n b^n not regular) are standard automata theory; NEW is only the Element/role-limit 'memory ladder' framing.
- **Tags.** formal-languages, chomsky, ladder, role-limit, separation

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `CFG_anbn` | Inductive | грамматика S→ε\|aSb как индуктивный предикат над list bool |
| `repeat_snoc` | Lemma | repeat a n ++ [a] = repeat a (S n) |
| `anbn_succ` | Lemma | разворот a^(n+1) b^(n+1) = a·(a^n b^n)·b |
| `CFG_anbn_to_InL` | Lemma | грамматика ⟹ принадлежность {a^n b^n} |
| `InL_to_CFG_anbn` | Lemma | принадлежность ⟹ грамматика (обратное) |
| `CFG_anbn_iff_In_L` | Lemma | грамматика порождает РОВНО {a^n b^n} |
| `anbn_2` | Example | [a b] порождается |
| `anbn_4` | Example | [a a b b] порождается |
| `regular_recognized` | Definition | L регулярен = некоторый конечный DFA его распознаёт |
| `regular_subsetneq_context_free` | Theorem | ★ {a^n b^n} контекстно-свободен, но НЕ регулярен (строгое включение) |

**Key lemmas (deep):**

- **`regular_subsetneq_context_free`** - Строгое включение нижнего яруса лестницы: язык порождается КС-грамматикой, но никакой DFA его не распознаёт (через no_dfa_for_anbn_unconditional). Конкретное доказательство «память=стек строго мощнее конечной памяти» = строго первый шаг role-limit-градиента над Element-полом. _(separation, context-free, ladder)_
- **`CFG_anbn_iff_In_L`** - Точная характеризация: индуктивная грамматика и арифметическое описание {a^n b^n} совпадают. Мост между порождающей (грамматика) и счётной (cF/cT-баланс) формами — нужен, чтобы перенести pumping-несрегулярность на грамматический класс. _(grammar, characterization)_

**Uniqueness - score 3 (new-framing).** Иерархия Хомского переосмыслена как градуированная лестница Element/role-limit (память = роль), с машинно-проверенным строгим нижним ярусом.
> _Caveat:_ Стандартная теория автоматов; pumping/КС-грамматики классичны. Ново только обрамление-лестница. Честные пробелы: верх RE=halting лишь цитируется, LBA и regex↔DFA не формализованы.

---

## #99 - `src/cs/ComputationModel.v` - score 4 (synthesis+observation)

**The computation arena as one object; capstone: computation = the finitization boundary**

- **Topic.** Bundles a computation model into one Record CompModel, restates bounded-halting decidability on that object, and gathers the whole picture into one capstone: Element side decidable + one diagonal four faces + Lawvere root.
- **Role.** Synthesis/capstone of the diagonal vertical. Pure consolidation (0 new content). Imports HaltingRoleLimit, BoundaryDecidability, KolmogorovRoleLimit, LawvereFixedPoint. Concurrent-workstream file.
- **Counts.** Qed 3 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool; cs.HaltingRoleLimit; cs.BoundaryDecidability; cs.KolmogorovRoleLimit; cs.LawvereFixedPoint
- **E/R/R.** _Elements:_ конкретные машины (countdown); ограниченные прогоны run n. _Roles:_ CompModel — арена (объект); Element/role-limit — роли критерия-решения; решатель — роль-оракул; корень — неподвижная точка Ловера. _Rules:_ модель связывает step (L5-порядок) + halted (статус); граница «терминирует ⟺ Element» как одно правило. _P4:_ ОДНА арена несёт ОБЕ стороны: ограниченная остановка разрешима (Element), безграничная/сложность/несчётность — role-limit (одна диагональ, four faces), корень — Ловер.
- **Classical counterpart.** Church-Turing computation models and Rice/Cantor/halting are classical; NEW is only the one-object CompModel bundling and the four-faces+Lawvere consolidation (no new content).
- **Tags.** capstone, computation-model, four-faces, lawvere, synthesis, P4
- **Notes.** 15.12.2026 (аудит тома, Часть XV, 336-а): часть (1) капстоуна усилена до ElementDrawn; инстансом Ловера назван Кантор, у граней программы и сложности свидетель стоит посылкой; без посылок — ComputationBoundary.computation_boundary.

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `CompModel` | Record | арена вычисления: {cm_config; cm_step; cm_halted} |
| `cm_halts_in` | Definition | остановка в бюджете n на арене |
| `cm_halts` | Definition | полная (безграничная) остановка — role-limit-завершение |
| `cm_bounded_decidable` | Theorem | ★ Element-сторона на арене: ограниченная остановка разрешима для любой машины/бюджета |
| `countdown` | Definition | конкретный обитатель арены: счётчик-машина (pred, =0) |
| `countdown_halts_cm` | Example | countdown 3 останавливается (vm_compute) |
| `computation_is_finitization_boundary` | Theorem | ★ КАПСТОУН: ограниченная остановка нарисована терминирующим критерием (ElementDrawn) + four faces + теорема Ловера |

**Key lemmas (deep):**

- **`computation_is_finitization_boundary`** - Гранд-капстоун всей вертикали: (1) на ЛЮБОЙ машине ограниченная остановка разрешима (Element/P4); (2) role-limit-сторона = одна диагональ в ЧЕТЫРЁХ гранях (число/программа/множество/сложность); (3) корень — теорема Ловера о неподвижной точке, инстансом которой является каждая грань. Чистая консолидация HaltingRoleLimit+BoundaryDecidability+Kolmogorov+Lawvere — спина Части XV книги. _(capstone, four-faces, lawvere, synthesis)_
- **`cm_bounded_decidable`** - Element-сторона, поднятая с Section-машин на бандл-объект CompModel: для любой записи-арены и любого бюджета ограниченная остановка разрешима. Делегирует bounded_halting_decidable — показывает, что объектная упаковка не теряет разрешимости. _(element, decidable, bundling)_

**Uniqueness - score 4 (synthesis+observation).** Единый объект-арена CompModel несёт обе стороны границы финитизации; капстоун собирает Element-разрешимость + четыре грани + корень Ловера в одну теорему — спина книжной Части XV.
> _Caveat:_ Чистая консолидация, 0 нового содержания; ценность — унификация, не теорема. Параллельный поток (не мой).

---

## #100 - `src/cs/CountableDependentChoiceFree.v` - score 4 (synthesis+observation)

**Dependent choice over ℕ without DC: the least-successor chain of a decidable total relation**

- **Topic.** Builds an infinite R-chain with NO Dependent-Choice axiom: for a decidable total relation on ℕ, the least valid successor (nat_least) makes each step deterministic, so the trajectory is canonical and unique.
- **Role.** Vein B (deterministic selection without AC), countable-dependent level. Builds on CountableSelectionFree; bundled by SelectionWithoutChoiceSynthesis. Concurrent-workstream file (H50).
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Arith Lia; cs.CountableSelectionFree
- **E/R/R.** _Elements:_ ℕ — счётный носитель; разрешимое тотальное отношение R. _Roles:_ преемник next x = роль по правилу «наименьший допустимый»; цепь = детерминированная траектория. _Rules:_ nat_least выбирает наименьший преемник ⟹ детерминированный шаг ⟹ R-цепь без DC. _P4:_ зависимый выбор — Element-сторона при разрешимом+тотальном R на ℕ (наименьший-преемник, 0 акс); неразрешимое ⟹ DC = role-limit (BolzanoWeierstrass платит classic за неразрешимость критерия половины).
- **Classical counterpart.** Dependent Choice (DC) and its constructive elimination for decidable relations are known (Bishop / constructive epsilon); NEW is the least-successor packaging with uniqueness, framed as vein-B determinism.
- **Tags.** no-AC, no-DC, vein-B, selection, deterministic, P4

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `next` | Definition | детерминированный преемник = наименьший y с R x y (через nat_least) |
| `next_sound` | Lemma | преемник валиден: R x (next x) = true |
| `next_least` | Lemma | next x — наименьший: любой валидный y ≥ next x |
| `dc_chain` | Fixpoint | траектория next от x0 (цепь зависимого выбора) |
| `dc_chain_step` | Theorem | ★ цепь ЕСТЬ R-цепь: зависимый выбор без аксиомы DC |
| `dc_chain_unique` | Lemma | правило фиксирует ТУ цепь — нет выбора среди преемников |
| `lt_total` | Lemma | отношение x<y тотально (S x — преемник) |
| `lt_chain_increasing` | Example | детерминированная цепь от 0 строго возрастает на каждом шаге |
| `countable_dependent_choice_free` | Theorem | капстоун: R-цепь + каноничность + единственность |

**Key lemmas (deep):**

- **`dc_chain_step`** - Зависимый выбор без DC: для разрешимого тотального R на ℕ бесконечная R-цепь строится наименьшим-преемником (nat_least) на каждом шаге — никакой аксиомы Dependent Choice. Это вена B на уровне зависимого выбора: порядок ℕ + разрешимый тест ВЫБИРАЮТ за оракула. _(no-DC, vein-B, deterministic)_
- **`dc_chain_unique`** - Каноничность-как-детерминизм: любая функция f с f0=x0 и шагом next совпадает с dc_chain. Правило ПРИШПИЛИВАЕТ единственную цепь — нет свободного выбора среди преемников, потому и нет нужды в DC. Это ядро тезиса «выбор свободен ⟺ разрешим». _(uniqueness, determinism, no-DC)_

**Uniqueness - score 4 (synthesis+observation).** Зависимый выбор над ℕ для разрешимых тотальных отношений АКСИОМО-СВОБОДЕН через наименьший-преемник; цепь детерминирована и единственна — аналог H49 на уровне зависимого выбора.
> _Caveat:_ Наименьший-преемник-спуск стандартен при наличии nat_least; вклад — упаковка decidable-DC, её детерминизм и параллель к счётному выбору. Параллельный поток (не мой).

---

## #101 - `src/cs/CountableSelectionFree.v` - score 4 (synthesis+observation)

**Countable choice without AC: ℕ's canonical least-witness selector for decidable families**

- **Topic.** For a decidable P:ℕ→bool the LEAST witness is a canonical axiom-free selector (nat_least); hence countable choice for decidably-nonempty families is free, and the choice is the MINIMAL valid one (canonicity = determinism).
- **Role.** Vein B, countable level — bridges DecidableSelection.first_witness (finite) off finite carriers. Self-contained (ConstructiveEpsilon). Foundation for CountableDependentChoiceFree. Concurrent (H49).
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ConstructiveEpsilon PeanoNat Bool Arith Lia
- **E/R/R.** _Elements:_ ℕ — счётный носитель; разрешимый предикат P / семейство Q. _Roles:_ наименьший свидетель / функция выбора — роль, назначаемая правилом; «наименьший» = канонично (одна селекция, не свобода). _Rules:_ разрешимый тест + порядок ℕ РАЗРЕШАЮТ выбор: наименьший = первый прошедший (L5). _P4:_ счётный РАЗРЕШИМЫЙ выбор — Element-сторона: детерминирован, канонический наименьший, 0 акс; неразрешимое семейство ⟹ AC = role-limit (завершённый choice-граф, P4-запрещён).
- **Classical counterpart.** Countable Choice (AC-omega) and constructive epsilon (Bishop; ConstructiveEpsilon.epsilon_smallest) are classical; NEW is the decidable-countable-choice packaging, canonicity (minimal valid choice), and the finite->countable bridge.
- **Tags.** no-AC, countable-choice, vein-B, least-witness, deterministic, P4
- **Notes.** Header STATUS says 6 Qed; actual Qed count = 7 (geq_family_nonempty added). Drift flagged. 15.12.2026 (аудит тома, Часть XV, 336-а): число в шапке исправлено: 7 Qed.

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `nat_least` | Lemma | ★ разрешимый P над ℕ с свидетелем имеет НАИМЕНЬШИЙ свидетель (канонич. ε для ℕ, 0 акс) |
| `dec_family_choice` | Definition | функция выбора: i ↦ наименьший n с Q i n |
| `dec_family_choice_correct` | Lemma | ★★ функция выбора попадает в каждое множество — счётный выбор без аксиомы |
| `dec_family_choice_least` | Lemma | каждое значение — наименьший свидетель своего множества |
| `dec_family_choice_canonical` | Lemma | ★★ выбор правила = МИНИМАЛЬНЫЙ валидный: для любого g, choice i ≤ g i |
| `geq_family_nonempty` | Lemma | семейство {n: i≤n} разрешимо непусто |
| `geq_family_choice_correct` | Example | его выбор попадает в каждое множество (наименьший n≥i) |
| `countable_selection_free` | Theorem | капстоун: селектор + счётный выбор + каноничность |

**Key lemmas (deep):**

- **`nat_least`** - Канонический селектор ℕ: разрешимый предикат с хоть одним свидетелем имеет НАИМЕНЬШИЙ (через epsilon_smallest). Порядок + разрешимый тест разрешают выбор без оракула — это конструктивный ε и ядро всей вены B на счётном уровне (first_witness расширен с конечных списков на ℕ). _(least-witness, constructive-epsilon, vein-B)_
- **`dec_family_choice_canonical`** - Удар «без свободного выбора»: выбор правила — МИНИМАЛЬНЫЙ валидный (choice i ≤ g i для любой валидной g). Значит селекция ОПРЕДЕЛЕНА правилом (наименьший), а не выбрана свободно — ровно одна правило-селекция. Превращает «счётный выбор» из аксиомы в теорему о детерминированной функции. _(canonicity, determinism, no-AC)_

**Uniqueness - score 4 (synthesis+observation).** Счётный выбор для разрешимых семейств СВОБОДЕН (0 акс) через канонический наименьший свидетель; каноничность = детерминизм (минимальный валидный выбор). Мост finite→countable вены B.
> _Caveat:_ Конструктивный ε стандартен; вклад — упаковка decidable-countable-choice, её каноничность и мост. Параллельный поток (не мой). Заголовок указывает 6 Qed, фактически 7.

---

## #102 - `src/cs/DecidableKonig.v` - score 4 (synthesis+observation)

**König's lemma without choice on the decidable side: deterministic infinite path**

- **Topic.** Localizes the choice-content of König's lemma: given a DECIDABLE infiniteness test + the finitely-branching pigeonhole step, the infinite path is built deterministically (always the first infinite child, via first_witness) — 0 axioms, no AC/DC/WKL.
- **Role.** Vein B, König/WKL level. Builds on cs.DecidableSelection (first_witness). Bundled by SelectionWithoutChoiceSynthesis. Concurrent (H51). Self-claims a decidable König as new-in-repo.
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List PeanoNat; cs.DecidableSelection
- **E/R/R.** _Elements:_ конечно-ветвящееся дерево children; разрешимый флаг inf_b; узлы-ℕ; каждая конечная стадия пути актуальна. _Roles:_ путь = role-limit (незавершённая ветвь); next = наименьший бесконечный ребёнок (роль по правилу «первый»). _Rules:_ konig_step + разрешимый inf_b ⟹ first_witness детерминированно берёт ребёнка ⟹ путь без выбора. _P4:_ König Element-сторона при РАЗРЕШИМОМ inf (детерминир. путь, 0 акс); классическое содержание (pigeonhole) локализовано в гипотезе konig_step; без разрешимости — WKL/выбор (role-limit).
- **Classical counterpart.** Koenig's lemma and Weak Koenig's Lemma (WKL, reverse mathematics) are classical; NEW is the explicit decidable-side path extraction localizing the AC-content to the pigeonhole step (0 axioms).
- **Tags.** no-AC, konig, WKL, vein-B, deterministic, tree, P4
- **Notes.** 15.12.2026 (аудит тома, Часть XV, 336-а): число в шапке исправлено: 8 Qed; шаг Кёнига доказан в KonigLemma.v.

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `next` | Definition | детерминированный преемник: первый бесконечный ребёнок (first_witness) |
| `next_spec` | Lemma | под konig_step next берёт настоящего бесконечного ребёнка |
| `path` | Fixpoint | траектория next от корня |
| `path_inf` | Lemma | каждый узел пути бесконечен (индукция через konig_step) |
| `path_edge` | Theorem | ★★ König: из бесконечного корня — бесконечный путь из настоящих рёбер, без AC/DC/WKL |
| `path_unique` | Lemma | ★ путь единствен/детерминирован: правило пришпиливает ТУ ветвь |
| `bin_children` | Definition | полное бинарное дерево (2x+1, 2x+2) |
| `bin_konig_step` | Lemma | каждый узел бесконечен, шаг König = первый ребёнок |
| `bin_path_values` | Example | путь от корня по левым детям: 1, 3, 7 (vm_compute) |
| `bin_path_edge` | Example | каждый шаг — настоящее ребро (König инстанцирован, 0 акс) |
| `decidable_konig` | Theorem | капстоун: путь-рёбра + единственность |

**Key lemmas (deep):**

- **`path_edge`** - König без выбора: из бесконечного корня строится бесконечный путь, каждый шаг — настоящее ребро дочернего списка, БЕЗ AC/DC/WKL. Локализация: всё choice-содержание König'а — в гипотезе konig_step (pigeonhole) и в РАЗРЕШИМОСТИ inf, а не в извлечении пути. Это вершина вены B (König = «слабый выбор» в обратной математике). _(konig, no-WKL, vein-B, AC-localization)_
- **`path_unique`** - Та же подпись детерминизма, что у dc_chain_unique/path_unique: правило (first-infinite-child) задаёт ЕДИНСТВЕННУЮ ветвь — нет выбора среди детей. Делает «König-путь» теоремой о функции, а не результатом выбора. _(uniqueness, determinism)_

**Uniqueness - score 4 (synthesis+observation).** Извлечение пути канонической теоремы слабого выбора (König/WKL) — Element-сторона, как только бесконечность РАЗРЕШИМА; AC-содержание локализовано в pigeonhole-шаге. Вершина вены B.
> _Caveat:_ WKL/обратная математика хорошо изучены; угол — явная формализация разрешимой стороны + локализация цены AC. Заголовок сам помечает «новая теорема (decidable König)» + синтез. Параллельный поток (не мой).

---

## #103 - `src/cs/DecidableSelection.v` - score 4 (synthesis+observation)

**Finite selection without AC: first_witness — a decidable existential yields a computable witness**

- **Topic.** The finite base of vein B: a decidable existential over a list returns the FIRST witness (sound, complete, leftmost), giving decidable_list_choice; plus deterministic trajectories of a step function (unique, an R-chain).
- **Role.** Vein B foundation (finite level). Imported by DecidableKonig, KonigLemma, SelectionWithoutChoiceSynthesis, foundation.FinitelyBranchingAndClosedGames and settheory.NashWilliamsStepPriceAndKleeneBrouwer; CountableSelectionFree does not import it. Generalises the EVT_idx argmax-by-index idea.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat
- **E/R/R.** _Elements:_ конечный список-носитель; разрешимый предикат P; шаг-функция. _Roles:_ первый свидетель = роль по правилу (первый прошедший); траектория = детерминированная роль-цепь. _Rules:_ разрешимый ∃ над списком ⟹ вычислимый свидетель; порядок списка делает выбор «первым». _P4:_ конечный выбор — Element-сторона: детерминированный first_witness, 0 акс; основа лестницы, на которую опираются счётный/зависимый/König уровни.
- **Classical counterpart.** Constructive choice over finite sets is standard; NEW is first_witness as the leftmost-canonical finite selector (generalizing EVT_idx argmax-by-index) - the axiom-free root of the no-AC ladder.
- **Tags.** no-AC, finite-choice, vein-B, leftmost, argmax-by-index, P4

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `first_witness` | Fixpoint | первый элемент списка, проходящий P (option) |
| `first_witness_sound` | Lemma | если вернул x, то x в списке и P x |
| `first_witness_complete` | Lemma | если свидетель есть, вернёт Some (не None) |
| `first_witness_first` | Lemma | возвращает ЛЕВЫЙ свидетель (все до него — не-P) |
| `decidable_list_choice` | Lemma | ★ разрешимый выбор над списком: {x\|In x l/\P x} + {все не-P} |
| `first_gt5` | Example | первый элемент >5 в конкретном списке |
| `trajectory` | Fixpoint | итерация шаг-функции от состояния |
| `trajectory_unique` | Lemma | детерминированная траектория единственна |
| `trajectory_is_R_chain` | Lemma | соседние состояния связаны шаг-отношением |

**Key lemmas (deep):**

- **`decidable_list_choice`** - Конечная база вены B: разрешимый экзистенциал над списком ДАЁТ вычислимого свидетеля (или доказательство, что все не подходят) — сумма-тип {x\|...}+{...}, не голое ∃. Это обобщение argmax-by-index из EVT_idx: «ищи позицию, не значение» делает выбор детерминированным и Leibniz-разрешимым. Корень, который CountableSelectionFree/DecidableKonig поднимают на бесконечные носители. _(finite-choice, vein-B, computable-witness)_
- **`first_witness_first`** - Леммa о ЛЕВИЗНЕ: выбранный свидетель — первый по порядку списка (все предшествующие не-P). Это конституирующий L5-порядок, делающий выбор каноническим, а не произвольным — та же идея, что «наименьший» у nat_least. _(leftmost, L5-order, canonical)_

**Uniqueness - score 4 (synthesis+observation).** Конечный детерминированный выбор-как-теорема (first_witness, левый свидетель), обобщающий argmax-by-index; аксиомо-свободный корень всей лестницы выбора без AC.
> _Caveat:_ Линейный поиск свидетеля тривиален; распознаётся как корень, на котором держится систематическая безаксиомная замена выбора по всей вене B.

---

## #104 - `src/cs/HaltingRoleLimit.v` - score 4 (synthesis+observation)

**Halting as Element (bounded, decidable) vs role-limit (unbounded); the negb diagonal seed**

- **Topic.** The branch foundation: an abstract machine (run/halts_in/halts/diverges), bounded halting DECIDABLE (Element/P4), the negb-no-fixpoint diagonal, Cantor-no-surjection, and no_halting_decider (the role-limit).
- **Role.** FOUNDATION reused by ~all cs files (negb_no_fixpoint, bounded_halting_decidable, run/halts). The Element/role-limit split made concrete.
- **Counts.** Qed 13 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool
- **E/R/R.** _Elements:_ конфигурации Config; ограниченные прогоны run n c; конкретные машины (countdown, incr). _Roles:_ halts_in = роль-в-бюджете (P4); halts/diverges = role-limit-завершения; решатель D = роль-оракул. _Rules:_ run = «прогон k шагов, затем, может, ещё шаг»; halted-статус; negb b ≠ b — семя диагонали. _P4:_ ОГРАНИЧЕННАЯ остановка РАЗРЕШИМА (Element); безграничная — role-limit; тотальный halting-решатель = реификация role-limit в Element = категориальная ошибка (no_halting_decider).
- **Classical counterpart.** Turing's halting theorem and Cantor's diagonal (negb has no fixpoint) are classical; NEW is the bounded(Element)/unbounded(role-limit) split and the negb-seed as the repo's single shared diagonal root.
- **Tags.** halting, diagonal, decidable, role-limit, P4, foundation, vein-E
- **Notes.** 15.12.2026 (342-а): в шапке — граница применимости: посылка о всякой функции-решателе не выполняется вместе с двумя аксиомами проекта (`PremiseCheck.self_negation_fails`); о программах — `WhileLanguage.no_program_decides_halting`.

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `run` | Fixpoint | прогон n шагов машины от конфигурации |
| `halts_in` | Definition | halted (run n c) = true — остановка в бюджете n |
| `halts` | Definition | exists n, halts_in n c — role-limit-завершение |
| `diverges` | Definition | forall n, не остановилась |
| `run_S` | Lemma | разворот рекурсии run (S n) |
| `run_absorb` | Lemma | после остановки прогон стабилен |
| `halts_in_S` | Lemma | остановка в n ⟹ в (S n) |
| `halts_in_mono` | Lemma | монотонность остановки по бюджету |
| `bounded_halting_decidable` | Lemma | ★ Element: ограниченная остановка РАЗРЕШИМА (любой n, c) |
| `halts_not_diverges` | Lemma | halts и diverges несовместны |
| `countdown_halts` | Example | счётчик останавливается |
| `incr_diverges` | Example | инкремент расходится |
| `negb_no_fixpoint` | Lemma | ★ b ≠ negb b — СЕМЯ всех диагоналей репо |
| `cantor_no_surjection` | Theorem | ★ нет сюръекции A→(A→bool) (Кантор из negb) |
| `Decides` | Definition | D решает halting на самоприменении |
| `SelfProgrammable` | Definition | домен допускает диагональную программу |
| `no_halting_decider` | Theorem | ★ нет тотального halting-решателя (role-limit) |
| `no_total_halting_oracle` | Corollary | следствие: тотальный оракул невозможен |
| `decidable_implies_not_self_programmable` | Corollary | разрешимость ⟹ нет диагонали (контрапозиция) |

**Key lemmas (deep):**

- **`bounded_halting_decidable`** - Element-сторона границы: для любого бюджета n и конфигурации c вопрос «остановилась ли за n шагов» РАЗРЕШИМ (булев halted после run n). P4 в чистом виде: бесконечность — свойство процесса перебора, не объекта; каждое конечное наблюдение актуально и разрешимо. Переиспользуется как cm_bounded_decidable и в ScaleFlow. _(element, decidable, P4, foundation)_
- **`negb_no_fixpoint`** - Семя: булево отрицание не имеет неподвижной точки (b ≠ negb b), доказывается разбором случаев. Это ЕДИНСТВЕННЫЙ диагональный факт, к которому сводятся Кантор, halting, Райс, Колмогоров, Тарский, Рассел — позже все опознаны как инстансы Ловера. Минимальный корень вены E. _(diagonal, seed, vein-E)_
- **`no_halting_decider`** - Role-limit-сторона: при наличии диагональной программы (SelfProgrammable) ни один тотальный D не решает self-halting. Категориальная ошибка реификации role-limit в Element-решатель, запрещённая той же negb-диагональю. Контрапозиция (decidable_implies_not_self_programmable) связывает с Element-стороной. _(halting, role-limit, diagonal)_

**Uniqueness - score 4 (synthesis+observation).** Halting расщеплён на Element (ограниченное, разрешимое, P4) и role-limit (безграничное); negb-семя как единый корень всех диагоналей репо; хаб переиспользования всей ветки.
> _Caveat:_ Неразрешимость halting и диагональ Кантора классичны (Тьюринг/Кантор). Вклад — E/R/R/P4-обрамление + роль корня-хаба, а не сами факты.

---

## #105 - `src/cs/KolmogorovRoleLimit.v` - score 4 (synthesis+observation)

**Kolmogorov complexity as the FOURTH face: incompressibility (Element) + uncomputable complexity (role-limit)**

- **Topic.** Two views of the same E/R/R act: budget-describability with incompressibility by pure counting (Element), and the complexity boundary as RoleLimitDrawn — an instance of diagonal_defeats_decider (Berry/Chaitin). The fourth face of the boundary.
- **Role.** Bridge toward information (Part XVI). Imports HaltingRoleLimit, BoundaryDecidability; extends one_boundary_three_faces → one_boundary_four_faces. Concurrent-workstream file.
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool Lia; cs.HaltingRoleLimit; cs.BoundaryDecidability
- **E/R/R.** _Elements:_ программы-коды (nat) и объекты (nat); декомпрессор decode. _Roles:_ desc_within = бюджет-роль (P4); Complex = роль-ПРЕДЕЛ (K = минимум по ВСЕМ программам, не Element-объект); решатель = роль-оракул. _Rules:_ desc_within x n — описуемость в бюджете n; диагональ Берри/Чейтина = та же b ≠ negb b. _P4:_ ограниченная описуемость — Element (коротких программ конечно, потому incompressible_exists); невычислимость сложности — role-limit (та же диагональ, что halting/Cantor); K модель-относительна.
- **Classical counterpart.** Kolmogorov complexity, incompressibility-by-counting, and Berry/Chaitin uncomputability are classical; NEW is K as the fourth face = an instance of the shared diagonal, with honest model-relativity (no invariance theorem claimed).
- **Tags.** kolmogorov, incompressibility, diagonal, role-limit, four-faces, information, P4
- **Notes.** 15.12.2026 (аудит тома, Часть XV, 336-а): в шапке сказано, что диагональ — посылка о произвольном критерии; построение Берри / Чейтина — WhileLanguage.no_program_outputs_complex и no_program_decides_complexity. 15.12.2026 (аудит тома, Часть XVII, 347-а; только шапка): «четвёртая грань» заменена словом автора 335-а: неразрешимость — одна диагональ, разрешимость — один терминирующий критерий; K как процесс — `DescriptionLength.v`.

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `desc_within` | Definition | x описуем в бюджете n: ∃ программа ≤ n, decode = x |
| `maxd` | Fixpoint | наибольший объект от программ ≤ n (конечный скан) |
| `decode_le_maxd` | Lemma | образ [0..n] ограничен maxd n |
| `incompressible_exists` | Theorem | ★ Element/счёт: при каждом бюджете НЕКОТОРЫЙ объект несжимаем |
| `kolmogorov_role_limit_drawn` | Theorem | ★ Complex с диагональю ⟹ RoleLimitDrawn (инстанс diagonal_defeats_decider) |
| `complexity_decidable_no_diagonal` | Corollary | контрапозиция: ElementDrawn Complex ⟹ нет диагонали |
| `one_boundary_four_faces` | Theorem | ★ число/программа/множество/СЛОЖНОСТЬ — четыре грани, один движок |

**Key lemmas (deep):**

- **`incompressible_exists`** - Element-сторона чистым счётом: при бюджете n коротких программ КОНЕЧНО (образ [0..n]), поэтому объект S(maxd n) не описуем в n — несжимаем. 0 аксиом, pigeonhole. Честно: машинная инвариантность K НЕ заявляется — K модель-относительна, что и есть честный охват. _(incompressibility, counting, element)_
- **`one_boundary_four_faces`** - Расширяет one_boundary_three_faces четвёртой гранью: сложность (Колмогоров) присоединяется к числу/программе/множеству, все role-limit-грани движимы единственной negb-диагональю (корень — Ловер). Колмогоров опознан как ИНСТАНС diagonal_defeats_decider — то же ядро, что halting и Кантор, а не отдельный результат. _(four-faces, synthesis, unification)_

**Uniqueness - score 4 (synthesis+observation).** Колмогоров — ЧЕТВЁРТАЯ грань одной границы: несжимаемость = Element (счёт), невычислимость сложности = role-limit как ИНСТАНС универсального движка diagonal_defeats_decider; мост к теории информации.
> _Caveat:_ Несжимаемость (счёт) и Берри/Чейтин классичны; K здесь модель-относительна (инвариантность к машине НЕ заявлена) — честно помечено. Параллельный поток (не мой).

---

## #106 - `src/cs/LambdaGrounding.v` - score 3 (methods)

**Grounding halting in a real de Bruijn λ-machine: Ω diverges, (λx.x)(λx.x) halts**

- **Topic.** A concrete untyped λ-calculus (de Bruijn lift/subst/call-by-name step) instantiating the abstract halting machine: Ω=(λx.xx)(λx.xx) genuinely steps to itself and diverges; a real halting term; bounded halting decidable.
- **Role.** Makes the abstract Section-machines of HaltingRoleLimit concrete in an actual computation model. Imported by LambdaRecursion, SemanticRecursion.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat; cs.HaltingRoleLimit (run/halts/diverges)
- **E/R/R.** _Elements:_ термы Term (Var/Lam/App де Брёйна); конкретные omega/Omega/id_term/halt_term. _Roles:_ step = L5-правило редукции; haltedT = статус-роль; Omega = role-limit-обитатель (расходится). _Rules:_ lift/subst/step (call-by-name); haltedT через отсутствие шага. _P4:_ настоящая машина несёт обе стороны: halt_term останавливается (Element), Omega расходится (role-limit) — абстрактный halting заземлён в реальном λ.
- **Classical counterpart.** Church's untyped lambda-calculus and Omega=(\x.xx)(\x.xx) divergence are textbook; NEW is only grounding the abstract halting machine in a concrete de Bruijn reducer.
- **Tags.** lambda-calculus, de-bruijn, divergence, grounding, halting
- **Notes.** 15.12.2026 (342-а): пояснено: подстановка верна для замкнутых термов; все термы файла замкнуты.

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `Term` | Inductive | untyped λ де Брёйна: Var/Lam/App |
| `lift` | Fixpoint | сдвиг индексов де Брёйна |
| `subst` | Fixpoint | подстановка по индексу |
| `step` | Fixpoint | одношаговая call-by-name редукция (option Term) |
| `stepT` | Definition | тотализованный шаг (id при остановке) |
| `haltedT` | Definition | статус: нет шага = halted |
| `omega` | Definition | λx. x x |
| `Omega` | Definition | (λx.xx)(λx.xx) — расходящийся комбинатор |
| `step_Omega` | Lemma | ★ step Omega = Some Omega (vm_compute) |
| `haltedT_Omega` | Lemma | Omega не остановлена |
| `stepT_Omega` | Lemma | stepT Omega = Omega |
| `run_Omega` | Lemma | любой прогон Omega = Omega |
| `diverges_Omega` | Lemma | ★ Omega расходится в смысле HaltingRoleLimit.diverges |
| `id_term` | Definition | λx. x |
| `halt_term` | Definition | (λx.x)(λx.x) → λx.x |
| `halt_term_halts` | Lemma | halt_term останавливается |
| `halting_within_decidable` | Lemma | ограниченная остановка λ-терма разрешима |

**Key lemmas (deep):**

- **`diverges_Omega`** - Заземление role-limit-стороны: Omega РЕАЛЬНО расходится в конкретной λ-машине — step Omega = Some Omega (vm_compute), значит run n Omega = Omega для всех n, значит diverges по определению HaltingRoleLimit. Не абстрактная Section-машина, а настоящая редукция: даёт онтологическую опору всей ветке. _(divergence, lambda, grounding, role-limit)_
- **`halting_within_decidable`** - Element-сторона на реальном λ: ограниченная остановка терма разрешима — переносит bounded_halting_decidable на конкретный stepT/haltedT. Подтверждает, что заземление сохраняет Element-разрешимость. _(element, decidable, lambda)_

**Uniqueness - score 3 (methods).** Абстрактный halting заземлён в РЕАЛЬНОЙ de-Bruijn λ-машине: Ω вычислимо расходится, halt_term останавливается — обе стороны границы в настоящей редукции, не в Section-абстракции.
> _Caveat:_ Бестиповое λ-исчисление и Ω/Y стандартны; ценность — онтологическое заземление cs-абстракций, а не новая теория.

---

## #107 - `src/cs/LambdaRecursion.v` - score 3 (methods)

**The Y-combinator in the real machine: step (fixpoint f) = Some (App f (fixpoint f))**

- **Topic.** Constructs the Y/Curry fixpoint combinator in the grounded λ-machine and proves it actually unfolds: for closed f, fixpoint f steps to f (fixpoint f). Supporting well-scopedness lemmas (wf/closed, lift/subst invariance).
- **Role.** Vein-E/grounding: realises recursion in the actual machine (the constructive counterpart to Kleene/Lawvere recursion). Imports cs.LambdaGrounding. Imports note (hand-written, moved from the imports field 2026-12-23): cs.LambdaGrounding (Term/step/lift/subst).
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, Lia; ToS: cs.LambdaGrounding
- **E/R/R.** _Elements:_ термы; well-scoped предикат wf k t; Wf/fixpoint-конструкции. _Roles:_ fixpoint = роль-самопорождение (рекурсия как процесс); wf = роль-корректность области индексов. _Rules:_ Wf f = λx. f (x x); fixpoint f = (Wf f)(Wf f); шаг разворачивает рекурсию. _P4:_ рекурсия — процесс саморазворачивания, не завершённый объект: Y_step2 показывает ОДИН разворот, бесконечность — в итерации шага.
- **Classical counterpart.** Curry's Y / fixed-point combinator is textbook; NEW is only its operational verification in the grounded machine, linking to the categorical recursion theorem.
- **Tags.** Y-combinator, lambda-calculus, recursion, fixpoint, de-bruijn

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `wf` | Fixpoint | well-scoped: все индексы < k |
| `closed` | Definition | wf 0 t — замкнутый терм |
| `wf_mono` | Lemma | монотонность wf по границе |
| `lift_wf` | Lemma | lift не меняет well-scoped терм |
| `subst_wf` | Lemma | subst не меняет well-scoped терм |
| `lift_closed` | Lemma | lift 0 замкнутого = он сам |
| `subst_closed` | Lemma | подстановка в замкнутый = он сам |
| `Wf` | Definition | λx. f (x x) — половина Y |
| `fixpoint` | Definition | (Wf f)(Wf f) — неподвижная точка f |
| `Y_step2` | Lemma | ★ для closed f: step (fixpoint f) = Some (App f (fixpoint f)) |
| `Yc` | Definition | замкнутый Y-комбинатор как терм |
| `Y_step1` | Lemma | step (App Yc f) = Some (fixpoint f) |

**Key lemmas (deep):**

- **`Y_step2`** - Y-комбинатор РАЗВОРАЧИВАЕТСЯ в настоящей машине: для замкнутого f шаг от fixpoint f даёт App f (fixpoint f) — то есть f применяется к собственной неподвижной точке. Конструктивный двойник теоремы рекурсии Клини (которая в RecursionTheorem.v выводится как инстанс Ловера): здесь та же рекурсия реализована операционно, а не аксиоматически. _(Y-combinator, fixpoint, recursion, lambda)_
- **`subst_wf`** - Несущая лемма гигиены де Брёйна: подстановка в well-scoped терм его не меняет за границей — без неё Y_step1/Y_step2 не считаются. Типичный «скучный, но load-bearing» хелпер, который база честно отмечает как scaffolding. _(well-scoped, de-bruijn, scaffolding)_

**Uniqueness - score 3 (methods).** Y-комбинатор построен и ОПЕРАЦИОННО проверен в заземлённой λ-машине (разворачивается в f(Yf)) — конструктивная реализация рекурсии, двойник Kleene/Lawvere-вывода.
> _Caveat:_ Y-комбинатор и его разворот — учебная классика; ценность — операционное заземление и стыковка с RecursionTheorem.

---

## #108 - `src/cs/LawvereFixedPoint.v` - score 5 (synthesis+observation)

**Lawvere's fixed-point theorem — the categorical ROOT of every diagonal in the repo**

- **Topic.** Proves Lawvere's fixed-point theorem (a point-surjection forces every endo a fixed point) and shows the cs diagonals (Cantor, ℕ→ℕ non-enumerable) are its instances — identifying the single root under all role-limits.
- **Role.** ROOT of vein E. Imports cs.HaltingRoleLimit. Feeds RecursionTheorem (Kleene=Lawvere) and RussellViaLawvere, and is imported by BoundaryDichotomy, ComputationModel, OneDiagonal and ReflectionLadder; TarskiUndefinability does not import it. Imports note (hand-written, moved from the imports field 2026-12-23): cs.HaltingRoleLimit (negb_no_fixpoint).
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Bool, Lia; ToS: cs.HaltingRoleLimit
- **E/R/R.** _Elements:_ типы A, B; точка-сюръекция φ: A→(A→B); эндо-функции f: B→B. _Roles:_ point_surjective = роль-универсальность (всё представимо); неподвижная точка = вынужденная роль. _Rules:_ если φ точка-сюръективна, то любой f имеет неподвижную точку f b = b — диагональная конструкция. _P4:_ корень всех role-limit-граней: реификация role-limit (тотальный решатель/сюръекция) сталкивается с диагональю Ловера; negb — частный случай при B=bool, f=negb.
- **Classical counterpart.** Lawvere's fixed-point theorem (1969) is classical; NEW is nothing in the theorem itself but the systematic identification of THIS repo's diagonals (Cantor/halting/Rice/Tarski/Russell) as its instances.
- **Tags.** lawvere, fixpoint, diagonal, root, vein-E, unification

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `point_surjective` | Definition | φ: A→(A→B) точечно покрывает все f: A→B |
| `lawvere_fixed_point` | Theorem | ★ точка-сюръекция ⟹ всякий f: B→B имеет неподвижную точку |
| `lawvere_no_point_surjection` | Corollary | если у f нет неподвижной точки, нет точка-сюръекции |
| `cantor_via_lawvere` | Corollary | Кантор как инстанс (B=bool, f=negb) |
| `nat_fun_not_enumerable` | Corollary | ℕ→ℕ не перечислимо (инстанс с f=succ) |
| `cs_diagonals_are_lawvere` | Theorem | ★ диагонали ветки опознаны как инстансы Ловера |

**Key lemmas (deep):**

- **`lawvere_fixed_point`** - Корень: точка-сюръекция φ: A→(A→B) заставляет любой эндо f: B→B иметь неподвижную точку (диагональ a₀ с φ a₀ = λa. f(φ a a)). Доказательство в одну строку через f_equal. Контрапозиция (f без неподвижной точки, напр. negb) даёт ВСЕ диагонали — Кантор, halting, Райс, Тарский, Рассел становятся следствиями одной теоремы 1969 года. _(lawvere, fixpoint, root, vein-E)_
- **`cs_diagonals_are_lawvere`** - Явное опознание: диагонали ветки (negb_no_fixpoint, cantor_no_surjection) — инстансы Ловера, а не независимые трюки. Это и есть унификация вены E: «одна диагональ» получает категориальный корень, превращая россыпь несвязанных невозможностей в одну структуру. _(unification, diagonal, synthesis)_

**Uniqueness - score 5 (synthesis+observation).** Единый категориальный КОРЕНЬ (Ловер) всех диагоналей репо: Кантор/halting/Райс/Тарский/Рассел опознаны как инстансы одной теоремы о неподвижной точке.
> _Caveat:_ Теорема Ловера классична (1969), доказательство тривиально. Уникальность — в систематической унификации ИМЕННО диагоналей этого репо под ней (вена E), а не в самой теореме.

---

## #109 - `src/cs/PumpingPigeonhole.v` - score 2 (methods)

**Discharging the pumping hypothesis via pigeonhole: a^n b^n needs no assumption**

- **Topic.** Proves the DFA-prefix collision (two distinct a^i, a^j reach the same state) by pigeonhole over the finite state set, turning no_dfa_for_anbn into the unconditional no_dfa_for_anbn_unconditional.
- **Role.** Tightening of PumpingRoleLimit (removes its collision hypothesis). Used by ChomskyHierarchy. Reuses RegularElementFloor.run.
- **Counts.** Qed 4 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Lia; ToS: cs.RegularElementFloor; ToS: cs.PumpingRoleLimit
- **E/R/R.** _Elements:_ конечное множество состояний; префиксы word_a n; их образы под run. _Roles:_ коллизия состояний = вынужденная роль (голубятня); состояние = конечная память-роль. _Rules:_ среди \|Q\|+1 префиксов два дают одно состояние (pigeonhole) ⟹ pump. _P4:_ конечность памяти (Element-пол) ВЫНУЖДАЕТ коллизию — несрегулярность a^n b^n получается без гипотез, прямо из конечности.
- **Classical counterpart.** The pigeonhole principle and the pumping lemma are classical; NEW is only discharging the pumping hypothesis to make a^n b^n unconditional.
- **Tags.** pigeonhole, pumping, regular, automata, unconditional

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `gpref` | Definition | состояние после прочтения word_a n |
| `seq_nodup_local` | Lemma | seq не содержит дубликатов |
| `map_collision` | Lemma | отображение длинного списка в конечный ⟹ коллизия |
| `gpref_collision` | Lemma | ∃ i≠j с одинаковым состоянием-префиксом |
| `no_dfa_for_anbn_unconditional` | Theorem | ★ {a^n b^n} не распознаётся DFA — БЕЗ гипотез |

**Key lemmas (deep):**

- **`no_dfa_for_anbn_unconditional`** - Снимает гипотезу коллизии из PumpingRoleLimit: по голубятне над конечным Q два различных префикса a^i, a^j (i≠j) приводят в одно состояние, дальше pump_preserves даёт противоречие с балансом. Безусловная несрегулярность — финальный кирпич строгого включения regular ⊊ context-free. _(pigeonhole, pumping, unconditional)_
- **`map_collision`** - Чистая комбинаторная голубятня: отображение списка длиннее \|codomain\| в конечный тип даёт два индекса с равными образами. Переиспользуемый хелпер, локализующий «конечность памяти ⟹ коллизия». _(pigeonhole, finite, helper)_

**Uniqueness - score 2 (methods).** Безусловная несрегулярность a^n b^n: pumping-гипотеза разряжена голубятней над конечным множеством состояний.
> _Caveat:_ Классическая голубятня/pumping; ценность — аккуратное снятие гипотезы для строгого включения в ChomskyHierarchy.

---

## #110 - `src/cs/PumpingRoleLimit.v` - score 3 (new-framing)

**a^n b^n is not regular: the role-limit just above the Element floor**

- **Topic.** The pumping argument via letter-counting (cF/cT): pumping a loop preserves DFA acceptance but breaks the a/b balance, so {a^n b^n} escapes any finite-memory DFA — the first role-limit above the regular Element floor.
- **Role.** Phase-3 role-limit step. Provides word_a/word_b/In_L reused by PumpingPigeonhole and ChomskyHierarchy. Reuses RegularElementFloor.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Bool, Lia; ToS: cs.RegularElementFloor
- **E/R/R.** _Elements:_ слова над {a,b}; word_a/word_b; счётчики cF/cT. _Roles:_ язык {a^n b^n} = role-limit (требует неограниченной памяти-счёта); петля-pump = роль повторения. _Rules:_ repeat петли сохраняет принятие DFA; cF/cT считают буквы; баланс i=j. _P4:_ конечная память (Element) НЕ держит баланс a^n b^n — это role-limit над полом: бесконечность счёта не реифицируется в конечное состояние.
- **Classical counterpart.** The pumping lemma for regular languages (a^n b^n not regular) is classical; NEW is only the 'first role-limit above the Element floor' framing.
- **Tags.** pumping, non-regular, automata, role-limit, counting

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `repeat_word` | Fixpoint | k-кратное повторение слова |
| `loop_pump` | Lemma | петля состояния повторяется при pump |
| `pump_preserves` | Lemma | ★ pump сохраняет принятие/отвержение DFA |
| `word_a` | Definition | a^n = repeat false n |
| `word_b` | Definition | b^n = repeat true n |
| `In_L` | Definition | {w : ∃n, w = a^n b^n} |
| `cF` | Definition | число a (false) в слове |
| `cT` | Definition | число b (true) в слове |
| `cF_app` | Lemma | cF аддитивен по конкатенации |
| `cF_a` | Lemma | cF(a^n)=n |
| `cF_b` | Lemma | cF(b^n)=0 |
| `cT_app` | Lemma | cT аддитивен |
| `cT_a` | Lemma | cT(a^n)=0 |
| `cT_b` | Lemma | cT(b^n)=n |
| `anbn_balanced` | Lemma | In_L(a^j b^i) ⟹ i=j (баланс) |
| `collision_contradicts` | Theorem | коллизия состояний ⟹ противоречие с балансом |
| `no_dfa_for_anbn` | Theorem | ★ нет DFA для {a^n b^n} (при гипотезе коллизии) |

**Key lemmas (deep):**

- **`pump_preserves`** - Сердце pumping-леммы: если чтение петли возвращает DFA в то же состояние, то вставка любого числа копий петли не меняет принятие. Формализует «конечная память не различает число прокруток» — операционная причина, почему счётный баланс a^n b^n недостижим конечным автоматом. _(pumping, invariance, role-limit)_
- **`no_dfa_for_anbn`** - Role-limit над Element-полом: при коллизии состояний (later безусловной в PumpingPigeonhole) pump ломает баланс i=j, противореча anbn_balanced. Первый строгий шаг лестницы Хомского: конечная память (регулярный Element) строго слабее стека. _(non-regular, role-limit, separation)_

**Uniqueness - score 3 (new-framing).** Несрегулярность a^n b^n переосмыслена как первый role-limit над регулярным Element-полом (счётный баланс не реифицируется в конечную память).
> _Caveat:_ Pumping-лемма и счёт букв — стандарт теории автоматов; ново только обрамление Element/role-limit.

---

## #111 - `src/cs/PvsNP_Framing.v` - score 2 (new-framing)

**P vs NP as an Element/role-limit framing (NOT a proof): bounded NP-search is decidable**

- **Topic.** Frames verification as Element (a decidable check) and NP as bounded search: bounded NP-search is decidable, P⊆NP. Explicitly a framing exercise — the barriers (relativization etc.) are in comments, no resolution claimed.
- **Role.** Honest framing file. Self-contained. Marks the limit of the Element/role-limit angle: it organises P/NP, does not decide it.
- **Counts.** Qed 4 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Bool
- **E/R/R.** _Elements:_ входы Input; сертификаты Cert; верификатор v; решатель dec. _Roles:_ verifies = роль-проверка (Element); in_NP/in_P = роли-классы; поиск = роль-перебор. _Rules:_ verifies v; in_NP = ∃ верификатор; in_P = ∃ решатель; ограниченный поиск разрешим. _P4:_ проверка сертификата — Element (разрешима); НЕОГРАНИЧЕННЫЙ поиск сертификата — role-limit; ограниченный — снова Element (NP_bounded_search_decidable). P vs NP = где именно проходит граница, НЕ решается здесь.
- **Classical counterpart.** P vs NP and the verifier-based NP definition are classical; NEW is NONE as a result - explicitly a framing exercise (bounded search decidable is trivial).
- **Tags.** P-vs-NP, framing, bounded-search, element, role-limit, honest-scope
- **Notes.** 15.12.2026 (аудит тома, Часть XV, 336-а): в шапке сказано, что in_P, in_NP и P_collapses_NP этого файла цены не содержат; классы с ценой — WhileComplexity.v.

**Lemmas (9):**

| name | kind | role |
|---|---|---|
| `verifies` | Definition | v корректно проверяет сертификаты |
| `Decider` | Definition | dec решает язык |
| `in_NP` | Definition | ∃ верификатор (Element-проверка + перебор) |
| `in_P` | Definition | ∃ прямой решатель |
| `verification_is_element` | Lemma | проверка сертификата — Element-сторона |
| `P_subset_NP` | Lemma | решатель даёт верификатор: P⊆NP |
| `NP_search_decides` | Lemma | перебор сертификатов решает NP-член при разрешимой области |
| `NP_bounded_search_decidable` | Lemma | ★ ОГРАНИЧЕННЫЙ NP-поиск разрешим (Element) |
| `P_collapses_NP` | Definition | in_NP→in_P как формулируемое утверждение (не доказывается) |

**Key lemmas (deep):**

- **`NP_bounded_search_decidable`** - Точная Element-локализация: ОГРАНИЧЕННЫЙ поиск сертификата (по конечной области) разрешим — verification всегда Element, role-limit входит лишь с НЕОГРАНИЧЕННЫМ перебором. Это весь честный вклад файла: показывает, ГДЕ граница, не сдвигая её. _(bounded-search, element, decidable)_
- **`P_subset_NP`** - Тривиальное P⊆NP (решатель = верификатор, игнорирующий сертификат) — включено как каркас рамки, а не результат. Честность файла: он организует P/NP в язык Element/role-limit, явно НЕ претендуя на разрешение. _(P-subset-NP, framing)_

**Uniqueness - score 2 (new-framing).** P vs NP уложен в язык Element/role-limit (проверка=Element, неограниченный поиск=role-limit), с разрешимостью ограниченного поиска как точкой границы.
> _Caveat:_ ЯВНО не доказательство и не сдвиг барьеров (релятивизация и пр. — в комментариях). Чистое обрамление; над-брендировать нельзя.

---

## #112 - `src/cs/RecursionTheorem.v` - score 4 (synthesis+observation)

**Kleene's recursion theorem as a Lawvere instance; Rice from recursion**

- **Topic.** Derives Kleene's recursion theorem as a direct instance of lawvere_fixed_point (A=B=Prog), then chains it to Rice — exhibiting recursion and Rice as faces of the same fixed-point root.
- **Role.** Vein-E linkage. Imports LawvereFixedPoint, BoundaryDecidability, RiceRoleLimit. Connects the operational Y (LambdaRecursion) to the categorical root.
- **Counts.** Qed 4 / Admitted 0 / axioms 0
- **Imports.** cs.LawvereFixedPoint; cs.BoundaryDecidability; cs.RiceRoleLimit
- **E/R/R.** _Elements:_ программы Prog; самоприменение; неподвижные точки преобразований программ. _Roles:_ теорема рекурсии = роль-самопорождение; Rice-диагональ = роль-предел семантики. _Rules:_ Kleene = Ловер при A=B=Prog; рекурсия ⟹ Rice-диагональ. _P4:_ рекурсия и Rice — грани ОДНОГО корня неподвижной точки; реификация семантики в тотальный решатель запрещена тем же Ловером.
- **Classical counterpart.** Kleene's recursion theorem and its known equivalence to Lawvere are classical; NEW is the explicit in-repo derivation of Kleene as a Lawvere instance and the chain to Rice.
- **Tags.** kleene, recursion-theorem, lawvere, rice, vein-E, synthesis
- **Notes.** 15.12.2026 (аудит тома, Часть XV, 336-а): слово UNCONDITIONALLY из шапки убрано: универсальность по всем функциям вырождена, когда программы различимы; без посылок — WhileLanguage.no_program_decides_semantics.

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `kleene_recursion_from_lawvere` | Theorem | ★ теорема рекурсии Клини = инстанс Ловера (A=B=Prog) |
| `rice_diagonal_from_recursion` | Theorem | из рекурсии — самоотрицающая Rice-диагональ |
| `rice_from_lawvere` | Theorem | ★ Rice выведен по цепочке от Ловера |
| `universality_over_all_functions_is_degenerate` | Lemma | сюръекция на все функции Prog → Prog при различимых программах оставляет одну программу |

**Key lemmas (deep):**

- **`kleene_recursion_from_lawvere`** - Теорема рекурсии Клини получена НЕ отдельным трюком, а как прямой инстанс lawvere_fixed_point при A=B=Prog. Превращает «Kleene ≡ Lawvere» (известный факт) в машинно-проверенную внутрирепозиторную цепочку, стыкуя операционный Y (LambdaRecursion) с категориальным корнем (вена E). _(kleene, lawvere, recursion, instance)_
- **`rice_from_lawvere`** - Замыкает грань: Rice выводится по цепочке рекурсия→диагональ от того же корня Ловера. Демонстрирует, что неразрешимость семантических свойств — не новый принцип, а следствие единой неподвижной точки. _(rice, lawvere, chain)_

**Uniqueness - score 4 (synthesis+observation).** Теорема рекурсии Клини и Rice выведены как инстансы ОДНОГО корня Ловера — машинная стыковка операционной (Y) и категориальной рекурсии.
> _Caveat:_ Эквивалентность Kleene≡Lawvere известна; вклад — явная внутрирепозиторная цепочка от корня к Rice, а не новый результат.

---

## #113 - `src/cs/RegularElementFloor.v` - score 3 (new-framing)

**Regular languages = the decidable Element floor; DFA membership + Boolean closure**

- **Topic.** DFAs as the Element floor: membership is decidable, complement flips acceptance, and the product DFA gives intersection/union closure. The bottom (decidable) rung of the role-limit ladder.
- **Role.** Phase-3 Element floor. Provides run/accepts reused by PumpingRoleLimit, PumpingPigeonhole, ChomskyHierarchy.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List Bool
- **E/R/R.** _Elements:_ состояния Q; алфавит Sigma; слова; функция перехода delta. _Roles:_ язык-регулярный = Element-роль (конечная память); accept-предикат = статус-роль. _Rules:_ run = fold_left delta; accepts; произведение автоматов для ∩/∪. _P4:_ регулярные языки — Element-пол: членство РАЗРЕШИМО (конечная память актуальна), булевы операции замкнуты — низшая разрешимая ступень лестницы.
- **Classical counterpart.** DFA theory - decidable membership, product-automaton closure under intersection/union, complement - is classical; NEW is only the 'decidable Element floor' framing.
- **Tags.** automata, regular, decidable, element, floor, boolean-closure

**Lemmas (14):**

| name | kind | role |
|---|---|---|
| `run` | Definition | прогон DFA по слову (fold_left delta) |
| `run_app` | Lemma | run по конкатенации = композиция прогонов |
| `accepts` | Definition | слово принято: acc(run ...) = true |
| `membership_decidable` | Lemma | ★ членство в регулярном языке РАЗРЕШИМО (Element) |
| `complement_spec` | Lemma | дополнение-DFA принимает ⟺ исходный отвергает |
| `dprod` | Definition | переход произведения (Q1×Q2) |
| `run_prod` | Lemma | прогон произведения = пара прогонов |
| `intersection_spec` | Lemma | произведение-DFA даёт пересечение |
| `union_spec` | Lemma | произведение-DFA даёт объединение |
| `parity_delta` | Definition | пример: автомат чётности (xor) |
| `parity_acc` | Definition |  |
| `parity_accepts_empty` | Example | пустое слово принято (чётно) |
| `parity_rejects_one` | Example | одна буква отвергнута |
| `parity_accepts_two` | Example | две буквы приняты |

**Key lemmas (deep):**

- **`membership_decidable`** - Определяет Element-пол: членство в регулярном языке разрешимо булевым прогоном DFA — конечная память актуальна и наблюдаема (P4). Контраст с role-limit-ярусами выше (a^n b^n, halting) задаёт всю лестницу Element/role-limit. _(element, decidable, floor)_
- **`intersection_spec`** - Замкнутость регулярного класса под ∩ через произведение автоматов (run_prod). Показывает, что Element-пол — настоящий булев класс, а не отдельные примеры; конструктивный продукт-DFA вычислим. _(closure, product-automaton)_

**Uniqueness - score 3 (new-framing).** Регулярные языки представлены как разрешимый Element-ПОЛ лестницы role-limit'ов (членство разрешимо, булевы операции замкнуты конструктивно).
> _Caveat:_ DFA, произведение автоматов, замкнутость — стандарт; ново обрамление как «Element-пол» под ролевой лестницей.

---

## #114 - `src/cs/RiceRoleLimit.v` - score 3 (new-framing)

**Rice's theorem as Element/role-limit dichotomy: trivial properties decidable, semantic ones not**

- **Topic.** Splits program properties: trivial ones are ElementDrawn (decidable), while a nontrivial SEMANTIC property admits the Rice diagonal against every decider — hence role-limit. No semantic decider.
- **Role.** Vein-E face. Used by RecursionTheorem, SemanticRecursion. Reuses the BoundaryDecidability machinery.
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Bool; ToS: cs.BoundaryDecidability
- **E/R/R.** _Elements:_ программы Prog; семантическое свойство P; решатели dec. _Roles:_ тривиальное свойство = Element-роль (разрешимо); нетривиальное семантическое = роль-ПРЕДЕЛ. _Rules:_ P_extensional; против каждого dec есть Rice-диагональ ⟹ RoleLimitDrawn. _P4:_ семантика программы — role-limit (зависит от поведения, не текста); тотальный семантический решатель = реификация = категориальная ошибка.
- **Classical counterpart.** Rice's theorem is classical; NEW is casting it as a precise Element(trivial)/role-limit(nontrivial-semantic) dichotomy with the diagonal as an instance of the shared engine.
- **Tags.** rice, semantic, role-limit, decidable, diagonal, vein-E
- **Notes.** 15.12.2026 (аудит тома, Часть XV, 336-а): добавлен второй тривиальный случай. Свидетель против всякого решателя здесь — посылка; для определённого языка без посылок — WhileLanguage.no_program_decides_semantics. Imports note (hand-written, moved from the imports field 2026-12-23): cs.BoundaryDecidability (Element/RoleLimit).

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `trivial_property_element_drawn` | Lemma | тривиальное (константное) свойство разрешимо (Element) |
| `RiceDiagonal` | Definition | самоотрицающий свидетель против решателя dec |
| `rice_diagonal_exists` | Lemma | для нетривиального семантического P диагональ существует |
| `rice_role_limit` | Theorem | ★ нетривиальное семантическое свойство — RoleLimitDrawn |
| `rice_no_semantic_decider` | Corollary | нет тотального решателя семантического свойства |
| `empty_property_element_drawn` | Lemma | свойство, которого нет ни у одной программы, разрешимо (Element) |

**Key lemmas (deep):**

- **`rice_role_limit`** - Теорема Райса в дихотомии Element/role-limit: нетривиальное СЕМАНТИЧЕСКОЕ (экстенсиональное) свойство против каждого решателя имеет самоотрицающего свидетеля ⟹ RoleLimitDrawn (инстанс diagonal_defeats_decider). Семантика — про поведение, не про текст; её разрешение реифицирует role-limit в Element. _(rice, role-limit, semantic, diagonal)_
- **`trivial_property_element_drawn`** - Другая сторона дихотомии Райса: ТРИВИАЛЬНОЕ (константное) свойство разрешимо — Element. Делает теорему точной границей: ровно нетривиальность+семантичность толкает свойство в role-limit. _(trivial, element, decidable)_

**Uniqueness - score 3 (new-framing).** Теорема Райса как точная дихотомия Element/role-limit: тривиальное свойство разрешимо, нетривиальное семантическое — role-limit (инстанс универсального движка).
> _Caveat:_ Райс классичен; ново — постановка как Element/role-limit-граница и вывод диагонали как инстанса BoundaryDecidability, а не отдельно.

---

## #115 - `src/cs/RussellViaLawvere.v` - score 4 (synthesis+observation)

**Russell / Liar / Grelling / Cantor-Prop as ONE diagonal under Lawvere**

- **Topic.** Proves (~P)<>P (no Prop fixpoint), then derives Russell (no universal set), the Liar, Grelling, and Cantor-on-Prop — capped by paradoxes_one_diagonal: all four paradoxes are the single negb/Lawvere diagonal.
- **Role.** Vein-E breadth (paradox unification). Imports LawvereFixedPoint, TarskiUndefinability. The Prop-side mirror of the bool-side faces.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** cs.LawvereFixedPoint; cs.TarskiUndefinability
- **E/R/R.** _Elements:_ пропозиции P: Prop; предикаты членства/истинности/гетерологичности. _Roles:_ парадокс = роль-самоотрицание (s=f(s)); универсальное множество/истинность = реифицированный role-limit. _Rules:_ (~P)<>P — нет неподвижной точки отрицания на Prop; отсюда Рассел/Лжец/Греллинг. _P4:_ каждый парадокс = попытка реифицировать самоотрицающую роль в Element-объект; блокируется одной диагональю (Ловер) на типовом уровне.
- **Classical counterpart.** Russell's paradox, the Liar, Grelling, and Cantor are all known as Lawvere/diagonal phenomena; NEW is their systematic in-repo unification as ONE diagonal and the tie to the computational faces.
- **Tags.** paradox, russell, liar, grelling, diagonal, lawvere, vein-E, unification

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `not_no_fixpoint` | Lemma | (~P)<>P — отрицание не имеет неподвижной точки на Prop (через eq_rect) |
| `cantor_prop` | Corollary | Кантор на Prop как инстанс |
| `russell_no_universal_set` | Theorem | ★ нет универсального множества (Рассел) |
| `liar` | Corollary | нет p с p<->~p (Лжец) |
| `grelling` | Corollary | гетерологичность противоречива (Греллинг) |
| `paradoxes_one_diagonal` | Theorem | ★ Рассел/Лжец/Греллинг/Кантор — ОДНА диагональ |

**Key lemmas (deep):**

- **`paradoxes_one_diagonal`** - Капстоун широты вены E: Рассел, Лжец, Греллинг и Кантор-на-Prop собраны как ОДНА диагональ (через (~P)<>P, инстанс Ловера). Превращает четыре «разных» парадокса в одну структуру самоотрицания — Prop-зеркало bool-граней (число/программа/множество/сложность). _(paradox, one-diagonal, unification, vein-E)_
- **`not_no_fixpoint`** - Технически тонкий корень: (~P)<>P доказан транспортом eq_rect (а не rewrite, который не прогрессирует на голом Prop). Важна и скобочная ловушка: ~P<>P парсится как ~(P<>P), поэтому всюду явные (~P)<>P. Prop-аналог negb_no_fixpoint. _(prop-fixpoint, eq_rect, diagonal)_

**Uniqueness - score 4 (synthesis+observation).** Четыре семантических парадокса (Рассел/Лжец/Греллинг/Кантор-Prop) унифицированы как ОДНА диагональ под Ловером — Prop-зеркало вычислительных граней.
> _Caveat:_ Парадокс-как-неподвижная-точка известен со времён Тарского/Ловера (доказательства коротки). Уникальность — в систематической унификации именно этих парадоксов с вычислительными гранями репо.

---

## #116 - `src/cs/ScaleFlowUndecidable.v` - score 4 (synthesis+observation)

**Bridge halting ↔ hierarchy: a bounded/unbounded scale-flow distinction is undecidable**

- **Topic.** Builds a monotone scale-flow g(c) counting non-halting steps; it is bounded (flow_element) iff the machine halts, unbounded (flow_role_limit) iff it diverges — so the Element/role-limit flow split is undecidable, linking the halting boundary to the InterLevelCalculus hierarchy branch.
- **Role.** Cross-branch BRIDGE to «Иерархии и Каскады» (InterLevelCalculus). Replicates flow predicates locally (stale-vo avoidance). Reuses HaltingRoleLimit + BoundaryDecidability. By the code on 2027-01-01: InterLevelCalculus.v, named in this record, was removed from the repository on 2027-01-01 with the physics branch.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, ZArith, Lia, Lqa; ToS: cs.HaltingRoleLimit; ToS: cs.BoundaryDecidability
- **E/R/R.** _Elements:_ масштаб-поток ScaleFlow=nat→Q; счётчик не-остановленных шагов nh_count. _Roles:_ flow_element = ограниченный монотонный поток (Element); flow_role_limit = неограниченный (role-limit). _Rules:_ g(c) считает не-halted шаги; ограничен ⟺ останавливается, неограничен ⟺ расходится. _P4:_ та же граница Element/role-limit, что и halting, но в форме ограниченности масштаб-потока иерархии: bounded/unbounded НЕразрешимо, ибо эквивалентно halting.
- **Classical counterpart.** Undecidability of boundedness of a computable monotone sequence (reducible to halting) is classical; NEW is the cross-branch bridge identifying it with the InterLevelCalculus scale-flow Element/role-limit boundary.
- **Tags.** bridge, undecidable, scale-flow, hierarchy, halting, InterLevelCalculus, P4
- **Notes.** 15.12.2026 (342-а): шапка говорит «при посылке»; без посылки — `PremiseCheck.no_program_decides_growth`. Imports note (hand-written, moved from the imports field 2026-12-23): cs.BoundaryDecidability (replicated flow predicates).

**Lemmas (21):**

| name | kind | role |
|---|---|---|
| `ScaleFlow` | Definition | поток масштаба nat→Q |
| `nondecreasing/bounded_above/unbounded` | Definition | монотонность и (не)ограниченность потока |
| `flow_element` | Definition | монотонный + ограниченный = Element |
| `flow_role_limit` | Definition | монотонный + неограниченный = role-limit |
| `arch_nat` | Lemma | архимедовость: любой Q превзойдён inject_Z натурального |
| `Qle_of_nat_le` | Lemma | перенос ≤ с nat на Q (через Zle_Qle) |
| `RoleLimitDrawn_iff` | Lemma | перенос RoleLimitDrawn по эквивалентности предикатов |
| `not_halted` | Definition |  |
| `nh_count` | Fixpoint | число не-остановленных шагов до n |
| `g` | Definition | масштаб-поток-счётчик inject_Z(nh_count) |
| `nh_count_step/mono` | Lemma | монотонность счётчика |
| `g_nondecreasing` | Lemma | поток g не убывает |
| `nh_count_diverges` | Lemma | при расходимости счётчик растёт неограниченно |
| `g_diverges_unbounded` | Lemma | расходимость ⟹ g неограничен |
| `not_halts_diverges/diverges_iff_not_halts` | Lemma | связь halts/diverges |
| `not_halted_zero` | Lemma |  |
| `nh_count_const_after/le_N` | Lemma | после остановки счётчик постоянен/ограничен N |
| `g_halts_bounded` | Lemma | остановка ⟹ g ограничен |
| `flow_element_of_halts` | Lemma | остановка ⟹ flow_element g |
| `flow_role_limit_iff_diverges` | Lemma | ★ flow_role_limit g ⟺ расходимость |
| `scale_flow_role_limit_undecidable` | Theorem | ★ Element/role-limit разрез масштаб-потока НЕразрешим (= halting) |

**Key lemmas (deep):**

- **`scale_flow_role_limit_undecidable`** - Мост между ветками: вопрос «ограничен ли масштаб-поток g(c)» (Element против role-limit в терминах InterLevelCalculus) НЕразрешим, потому что эквивалентен halting. Показывает, что граница Element/role-limit ветки CS — ТА ЖЕ линия, что bounded/unbounded в иерархии масштабов «Иерархии и Каскады». Синергия двух направлений в одной теореме. _(bridge, undecidable, scale-flow, hierarchy)_
- **`flow_role_limit_iff_diverges`** - Несущая эквивалентность: монотонный счётчик не-остановленных шагов неограничен ТОЧНО когда машина расходится. Аккуратная Q-арифметика (arch_nat, Qle_of_nat_le обходят Zle_Qle-как-равенство) превращает halting в свойство ограниченности потока. _(equivalence, divergence, Q-arithmetic)_

**Uniqueness - score 4 (synthesis+observation).** Кросс-веточный мост: граница Element/role-limit ветки CS отождествлена с границей bounded/unbounded масштаб-потока ветки иерархий — одна неразрешимая линия, увиденная с двух сторон.
> _Caveat:_ Неразрешимость ограниченности монотонного потока следует из halting; ценность — именно мост-обрамление между двумя ветками репо, а не новая неразрешимость.

---

## #117 - `src/cs/SelectionWithoutChoiceSynthesis.v` - score 5 (synthesis+observation)

**The choice ladder: selection is axiom-free EXACTLY when a decidable test + an order resolve it**

- **Topic.** Bundles vein B's four free levels (finite / countable / dependent / König) and states the unifying thesis: all reduce to iterating the canonical least selector; AC/DC/WKL is the price ONLY at the undecidable/unordered boundary — selection-freedom ⟺ decidability.
- **Role.** FLAGSHIP synthesis of vein B. Imports DecidableSelection + CountableSelectionFree + CountableDependentChoiceFree + DecidableKonig. Ties vein B to H1/H48 (finitization boundary). Concurrent (H52).
- **Counts.** Qed 8 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List PeanoNat Bool; cs.DecidableSelection; cs.CountableSelectionFree; cs.CountableDependentChoiceFree; cs.DecidableKonig
- **E/R/R.** _Elements:_ уровни выбора (конечный/счётный/зависимый/König/граница); флаг axiom_free. _Roles:_ свободный уровень = выбор, разрешённый ПРАВИЛОМ (тест+порядок); граница = AC/DC/WKL (role-limit). _Rules:_ разрешимый тест + порядок ⟹ 0 акс (наименьший = первый); неразрешимое/неупорядоченное ⟹ цена. _P4:_ свобода выбора ⟺ РАЗРЕШИМОСТЬ — та же линия, что H48/H1; четыре уровня = итерации наименьшего селектора; AC — цена структурного дефицита.
- **Classical counterpart.** AC/DC/WKL and their constructive eliminability under decidability (reverse mathematics, Bishop constructivism) are known; NEW is the bundled ladder plus the explicit thesis 'selection-freedom <-> decidability' tying vein B to the finitization boundary.
- **Tags.** no-AC, choice-ladder, vein-B, synthesis, decidability, selection, P4

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `SelectionLevel` | Inductive | уровни: Finite/CountableChoice/CountableDC/KonigPath/UnstructuredBoundary |
| `axiom_free` | Definition | true на всех структурных уровнях, false на границе |
| `all_levels` | Definition | список всех пяти уровней |
| `count_free/count_priced` | Definition | счётчики свободных/платных уровней |
| `count_free_4` | Lemma | ★ ЧЕТЫРЕ структурных уровня аксиомо-свободны |
| `count_priced_1` | Lemma | ОДИН (неструктурированный) — граница AC/DC/WKL |
| `ladder_total` | Lemma | free+priced = длина лестницы |
| `level_finite` | Lemma | конечный уровень обитаем (decidable_list_choice) |
| `level_countable_choice` | Lemma | счётный уровень обитаем (nat_least) |
| `level_countable_dc` | Lemma | зависимый уровень обитаем (dc_chain_step) |
| `level_konig` | Lemma | König-уровень обитаем (path_edge) |
| `selection_without_choice_synthesis` | Theorem | ★ КАПСТОУН: 4 свободных уровня + 1 платная граница + тезис |

**Key lemmas (deep):**

- **`selection_without_choice_synthesis`** - Флагман вены B: собирает четыре машинно-проверенных свободных уровня (finite/countable/dependent/König) в одну теорему и формулирует объединяющий тезис — выбор аксиомо-свободен ТОЧНО когда разрешимый тест + порядок (Rule, L5) его разрешают, а AC/DC/WKL — цена ровно структурного дефицита (неразрешимый тест/неупорядоченный носитель). Все уровни — итерации канонического наименьшего селектора (nat_least/first_witness). _(choice-ladder, synthesis, vein-B, thesis)_
- **`count_free_4`** - Численный костяк тезиса: из пяти уровней лестницы 4 структурных — аксиомо-свободны, ровно 1 (неструктурированная граница) платный. reflexivity-факт, но он КОНКРЕТИЗИРУЕТ «где именно проходит цена выбора» в виде конечного перечня. _(count, ladder, boundary)_

**Uniqueness - score 5 (synthesis+observation).** Объединяющий тезис вены B: выбор аксиомо-свободен ⟺ разрешимый тест + порядок его разрешают; AC = цена структурного дефицита. Четыре уровня = итерации наименьшего селектора; selection-freedom ⟺ decidability = та же граница, что финитизация (H1/H48), с двух сторон.
> _Caveat:_ Никакой новой математики — связка результатов нити под тезисом. Сила — в синтезе/наблюдении (selection-freedom ⟺ decidability), не в новой теореме. Параллельный поток (не мой).

---

## #118 - `src/cs/SemanticRecursion.v` - score 3 (synthesis+observation)

**Reconciling Leibniz-recursion with reduction-recursion; Rice from semantic recursion**

- **Topic.** Reconciles the two recursion notions (Leibniz-equality vs reduction) — leibniz_recursion_is_semantic — and re-derives the Rice diagonal from a semantic (reduction-grounded) recursion, grounded in the λ-machine.
- **Role.** The «примирение» (reconciliation) file. Imports BoundaryDecidability + RiceRoleLimit + LambdaGrounding + LambdaRecursion (explicit, since LambdaRecursion does not re-export Term/step).
- **Counts.** Qed 4 / Admitted 0 / axioms 0
- **Imports.** cs.BoundaryDecidability; cs.RiceRoleLimit; cs.LambdaGrounding; cs.LambdaRecursion
- **E/R/R.** _Elements:_ программы/термы; отношение редукции reduces; Rice-диагональ. _Roles:_ семантическая рекурсия = роль-самопорождение через поведение; Leibniz-рекурсия = роль через равенство. _Rules:_ leibniz_recursion_is_semantic мостит две формы; reduces — индуктивная редукция. _P4:_ рекурсия как процесс (reduction) против рекурсии как завершённого равенства (Leibniz): примирение показывает, что Element-сторона (operational) согласована с role-limit-выводом Rice.
- **Classical counterpart.** Kleene's recursion theorem and the Leibniz-vs-reduction notions of recursion are classical; NEW is the explicit reconciliation and a second (operational) derivation of Rice.
- **Tags.** recursion, reconciliation, rice, semantic, lambda, grounded
- **Notes.** 15.12.2026 (342-а): шапка исправлена: полная семантическая рекурсия невозможна (`PremiseCheck.full_semantic_recursion_fails`).

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `rice_diagonal_from_sem_recursion` | Theorem | ★ Rice-диагональ из семантической рекурсии |
| `leibniz_recursion_is_semantic` | Lemma | ★ Leibniz-рекурсия = семантическая (примирение двух форм) |
| `rice_from_sem_recursion` | Theorem | Rice выведен от семантической рекурсии |
| `reduces` | Inductive | отношение многошаговой редукции (заземление) |
| `recursion_grounded` | Lemma | рекурсия заземлена в reduces (λ-машина) |

**Key lemmas (deep):**

- **`leibniz_recursion_is_semantic`** - Ядро «примирения»: показывает, что рекурсия в смысле Leibniz-равенства совпадает с семантической (поведенческой, reduction-grounded) рекурсией. Снимает кажущееся противоречие между двумя способами говорить о рекурсии в репо — операционным (Y, reduces) и пропозициональным (равенство), стыкуя Element- и role-limit-стороны. _(reconciliation, recursion, leibniz, semantic)_
- **`rice_from_sem_recursion`** - Замыкает: Rice получается и из СЕМАНТИЧЕСКОЙ рекурсии, заземлённой в reduces/λ — то есть неразрешимость семантики выводится в операционной форме, а не только категориально (RecursionTheorem). Две дороги к Rice сходятся. _(rice, semantic, grounded)_

**Uniqueness - score 3 (synthesis+observation).** Примирение двух понятий рекурсии (Leibniz-равенство vs редукция) и вывод Rice из семантической, заземлённой в λ рекурсии — стыковка операционной и пропозициональной сторон.
> _Caveat:_ Эквивалентность форм рекурсии концептуально известна; вклад — явное внутрирепозиторное примирение и второй (операционный) путь к Rice.

---

## #119 - `src/cs/TarskiUndefinability.v` - score 4 (synthesis+observation)

**Tarski's undefinability of truth as a face of the one diagonal (via Lawvere)**

- **Topic.** Proves no truth predicate can exist: the self-referential diagonal (from recursion) forces P<->~P, which is absurd (iff_not_self_absurd). Packaged both from recursion and directly from Lawvere.
- **Role.** Vein-E face (truth). Feeds RussellViaLawvere. Connects to RecursionTheorem's diagonal.
- **Counts.** Qed 6 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Setoid
- **E/R/R.** _Elements:_ пропозиции; предикат истинности True_pred; диагональное предложение. _Roles:_ истинностный предикат = реифицированный role-limit (хочет решать всю семантику); диагональ = роль-самоотрицание. _Rules:_ диагональ ⟹ P<->~P; iff_not_self_absurd: P<->~P ложно. _P4:_ тотальный предикат истины = реификация role-limit-семантики в Element = категориальная ошибка; запрещена одной диагональю (Ловер).
- **Classical counterpart.** Tarski's undefinability of truth (1936) is classical; NEW is its identification as a face of the one Lawvere diagonal, tied to the other repo faces.
- **Tags.** tarski, truth, diagonal, lawvere, vein-E, unification
- **Notes.** 15.12.2026 (аудит тома, Часть XV, 336-а): прежние посылки (диагональная лемма для всех функций Sent → Sent) противоречили отрицанию сами по себе, и обе теоремы были пусты; теперь они о преобразованиях, которые язык выражает. Лемма diag_from_recursion убрана.

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `iff_not_self_absurd` | Lemma | (P<->~P)→False — самоотрицание абсурдно |
| `tarski_no_truth_predicate` | Theorem | ★ язык, выражающий отрицание того, что он выражает, не выражает предиката своей истины (Тарский) |
| `tarski_from_lawvere` | Theorem | ★ Тарский для языка с самоприменением |
| `unrestricted_diagonal_contradicts_negation` | Lemma | диагональная лемма для всех функций противоречит отрицанию |
| `diagonal_lemma_from_self_application` | Lemma | диагональная лемма для выразимых преобразований — рассуждение Ловера |
| `tarski_premises_are_satisfiable` | Example | посылки выполнимы: предъявлен язык |

**Key lemmas (deep):**

- **`tarski_no_truth_predicate`** - Неопределимость истины как грань одной диагонали: предполагаемый тотальный предикат истинности порождает (через диагональ из рекурсии) самоотрицающее предложение P<->~P, абсурдное по iff_not_self_absurd. Семантика истины не реифицируется в Element-предикат — тот же запрет, что у halting/Rice. _(tarski, truth, diagonal, role-limit)_
- **`tarski_from_lawvere`** - Двойная упаковка: Тарский выведен и от рекурсии, и НАПРЯМУЮ от Ловера — явно помещая неопределимость истины в тот же корень, что Кантор/halting/Рассел. Делает вену E замкнутой: все «невозможности» — инстансы одной неподвижной точки. _(tarski, lawvere, unification)_

**Uniqueness - score 4 (synthesis+observation).** Неопределимость истины Тарского встроена как грань ОДНОЙ диагонали (Ловер), стыкуясь с Кантор/halting/Рассел — Prop-сторона унификации вены E.
> _Caveat:_ Теорема Тарского классична; вклад — её опознание как инстанса Ловера и стыковка с остальными гранями репо, не новый результат.

---

## #1858 - `src/cs/BoundaryDichotomy.v` - score 4 (synthesis+observation)

**Дихотомия границы: критерий-снизу vs само-отражение — ПОЧЕМУ три грани расщепляются**

- **Topic.** Вводит SelfReflective (общая форма PROGRAM/SET граней: домен отражает любой свой решатель с отрицанием), доказывает несовместимость с ElementDrawn (одно negb-семя), выводит Кантора как КОЛЛИЗИЮ двух форм, заземляет числовую грань в M2(Z): integer_eigenvalue <-> дискриминант — полный квадрат (чётностный аргумент), решатель is_squareZ∘m_disc.
- **Role.** Capstone Фазы 2 над BoundaryDecidability.one_boundary_three_faces (#97): асимметрия трёх граней — теперь ТЕОРЕМА (водораздел: P2-согласный критерий-снизу vs расселовский критерий-на-своём-уровне). Импортирует cs.HaltingRoleLimit, cs.BoundaryDecidability, cs.LawvereFixedPoint.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: ZArith Bool Lia; cs.HaltingRoleLimit; cs.BoundaryDecidability; cs.LawvereFixedPoint
- **E/R/R.** _Elements:_ конкретные матрицы M2(Z): золотая [[1,1],[1,0]] Δ=5, буст-345 [[5,4],[4,5]] Δ=64, адамарова [[1,1],[1,-1]] Δ=8; программы (Prog); булевы предикаты A->bool. _Roles:_ ElementDrawn / RoleLimitDrawn — статусы границы (из #97); SelfReflective — НОВАЯ роль-форма критерия, живущего на СВОЁМ уровне (расселовская); решатель — роль-оракул; диагональный свидетель d — роль само-применения. _Rules:_ element_drawn_excludes_self_reflective — negb-семя несовместимости; is_squareZ∘m_disc — терминирующее правило-снизу (P2 в действии); чётностный шаг (s и t одной чётности ⟹ λ=(t+s)/2 ∈ Z). _P4:_ Асимметрия граней — теорема, не наблюдение: разрешимость = критерий-снизу (терминирует, не квантифицирует по решателям своего домена); неразрешимость = критерий-на-своём-уровне (само-отражение). Кантор = коллизия форм на диагональной границе. ∃-форма SelfReflective (не code-функция) вынуждена дисциплиной вены B (функция-кодировщик потребовала бы выбора).
- **Classical counterpart.** Cantor 1891 / Lawvere 1969 (diagonal), Turing halting and the parity step of the quadratic formula are classical; NEW is naming the common SHAPE of the negative faces (SelfReflective), proving the two shapes incompatible from the one negb seed, re-deriving Cantor as the COLLISION of the shapes, and grounding the number face in real 2x2 integer matrices (integer eigenvalue <-> disc square, cs-local).
- **Tags.** dichotomy, vein-A, vein-E, P2, cantor, halting, discriminant, capstone
- **Notes.** 15.12.2026 (342-а): в шапке — граница применимости посылки о всякой функции (`PremiseCheck.self_negation_fails`).

**Lemmas (22):**

| name | kind | role |
|---|---|---|
| `M2 / m_tr / m_det / m_disc` | Record/Definition | 2x2 целочисленная матрица; след, определитель, дискриминант Δ=tr²−4·det |
| `integer_eigenvalue` | Definition | граница: есть ли ЦЕЛОЕ собственное значение (корень хар. полинома; по моничности = рациональное) |
| `is_Zsquare` | Definition |  |
| `eigenvalue_gives_square` | Lemma | λ ⟹ (2λ−tr)² = Δ — прямое направление |
| `square_gives_eigenvalue` | Lemma | Δ=s² ⟹ λ=(t+s)/2 ∈ Z — чётностный аргумент (s≡t mod 2 автоматически) |
| `integer_eigenvalue_iff_disc_square_Z` | Theorem | ★ целочисленная eigenvalue-эквивалентность (Z-сестра Q-теоремы foundation/DiscriminantCompleteEigenvalue) |
| `is_squareZ / is_squareZ_iff` | Definition/Lemma | Z-тест полного квадрата поверх nat-решателя is_square (#97); отрицательные — никогда не квадраты |
| `eigen_dec` | Definition |  |
| `matrix_boundary_element_drawn` | Theorem | ★ числовая грань на НАСТОЯЩЕМ объекте: ElementDrawn integer_eigenvalue |
| `golden_matrix` | Definition |  |
| `boost345` | Definition |  |
| `hadamard_like` | Definition |  |
| `golden_role_limit / boost345_element / boost345_eigenvalue_nine / hadamard_role_limit` | Example | атлас: Δ=5 (φ) и Δ=8 (√2) — role-limit; Δ=64 — Element (собственные 9 и 1, ось 3-4-5) |
| `SelfReflective` | Definition | Форма-2: для каждого dec есть d с Side d <-> dec d = false (расселовская форма) |
| `self_reflective_role_limit` | Theorem | Форма-2 ⟹ RoleLimitDrawn (наименование гипотезы движка #97) |
| `element_drawn_excludes_self_reflective` | Theorem | ★★ ДИХОТОМИЯ: две формы несовместимы (одно negb-семя) |
| `diagonal_side / diagonal_boundary_element_drawn` | Definition/Lemma | диагональная граница ВСЕГДА Element-drawn (negb∘diag — её решатель) |
| `surjective_diagonal_self_reflective` | Lemma | точечная сюръективность ⟹ та же граница само-отражённая |
| `cantor_via_dichotomy` | Theorem | ★★ Кантор = коллизия двух форм (третий, ОБЪЯСНЯЮЩИЙ вывод в ветке) |
| `self_programmable_gives_self_reflective` | Theorem | мост: SelfProgrammable (HaltingRoleLimit) ⟹ SelfReflective самоостановки |
| `halting_role_limit_via_dichotomy` | Corollary | PROGRAM-грань role-limit ЧЕРЕЗ дихотомию |
| `boundary_dichotomy_three_faces` | Theorem | ★ capstone: корень-несовместимость + NUMBER/PROGRAM/SET как следствия |

**Key lemmas (deep):**

- **`element_drawn_excludes_self_reflective`** - Водораздел трёх граней, сделанный теоремой: граница не может быть одновременно нарисована-снизу (ElementDrawn) и само-отражённой (SelfReflective). Доказательство — одно negb-семя: решатель на своём диагональном свидетеле даёт dec d = negb (dec d). Формальная версия P2: критерий с уровня НИЖЕ против расселовского критерия на своём уровне (Core_ERR блокирует второй типами, russell_paradox_blocked). _(dichotomy, P2, negb-seed, vein-A, vein-E)_
- **`cantor_via_dichotomy`** - Третий и объясняющий вывод Кантора в ветке (после прямого negb в HaltingRoleLimit и Ловера в LawvereFixedPoint): диагональная граница само-перечисляющего домена была бы Element-drawn (negb∘diag — решатель) И само-отражённой (из сюръективности) — коллизия форм опровергает сюръекцию. Кантор перестаёт быть третьим фактом рядом с двумя другими и становится СЛЕДСТВИЕМ водораздела. _(cantor, collision, explanation, vein-E)_
- **`integer_eigenvalue_iff_disc_square_Z`** - Числовая грань впервые на настоящем объекте: целочисленная 2x2 матрица имеет целое собственное значение ⟺ её дискриминант — полный квадрат. Обратное направление — чётностный аргумент: s и t всегда одной чётности (иначе (t+s)(t−s)=4d даёт нечётное=чётное), значит λ=(t+s)/2 ∈ Z. Дополняет Q-версию foundation/DiscriminantCompleteEigenvalue, не дублируя её: cs-локально, и по моничности целое=рациональное (MonicRationalRoot). _(vein-A, discriminant, parity, matrices)_

**Uniqueness - score 4 (synthesis+observation).** Асимметрия трёх обличий границы (#97) превращена из наблюдения в ТЕОРЕМУ: водораздел «критерий-снизу (P2) vs само-отражение (расселовская форма)», несовместимость от одного negb-семени, Кантор как коллизия форм; числовая грань заземлена в M2(Z) целочисленной eigenvalue-эквивалентностью.
> _Caveat:_ Кантор/Ловер/Тьюринг и чётность квадратичной формулы классичны; SelfReflective в ∃-форме — наименование гипотезы движка #97, не новая математика; НЕ мета-теорема о всех границах — универсальность остаётся поинстансной.

---

## #1859 - `src/cs/ReflectionLadder.v` - score 3 (new-framing)

**Лестница отражения: дихотомия (H77) и Ловер — одна структура на произвольном носителе статусов B**

- **Topic.** Раскладывает Ловера и дихотомию в лестницу: (1) ОДНО попадание φ в f-твист классификатора даёт точку отражения (слабее сюръективности); (2) отражение на самом диагональном классификаторе — неподвижная точка f (механизм Ловера, изолированный); (3) бесфиксточечный твист ИМЕНУЕТ беглеца — f-твист диагонали вне образа φ. Мост reflection_point_bool: Prop-уровневый SelfReflective = negb-отражение bool-статуса решателя; несовместимость H77 передоказана как срез B=bool, f=negb, c:=dec.
- **Role.** Слой 3 нити границы: HaltingRoleLimit → BoundaryDecidability (#97) → BoundaryDichotomy (#1858/H77) → здесь (взаимовыведение с Ловером #108, обобщение bool→B). Импортирует все четыре cs-предшественника.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Bool Lia; cs.HaltingRoleLimit; cs.LawvereFixedPoint; cs.BoundaryDecidability; cs.BoundaryDichotomy
- **E/R/R.** _Elements:_ носители статусов B (bool с negb; nat с S); перечислители φ : A -> (A -> B); классификаторы c : A -> B. _Roles:_ hit — роль «названности изнутри» (point_surjective = «всё названо»); точка отражения d — роль само-применения; твист f — роль обструкции (его неподвижные точки = где отражение безвредно); B — обобщённый носитель статусов границы. _Rules:_ ступень 1: hit твиста ⟹ точка отражения; ступень 2: отражение на диагонали ⟹ фикспойнт f; ступень 3: бесфиксточечный f ⟹ именованный беглец (f-твист диагонали). _P4:_ Лестница локализует, ГДЕ живёт невозможность: не в мощности и не в бесконечности B, а в ОДНОЙ точке — f-твист диагонали, предъявленный классификатор вне образа (конструктивно: не ¬∀, а именованный беглец). Невынужденность: Leibniz-форма hit вынуждена совместимостью с point_surjective (#108), иначе funext; ослабление до одного hit вынуждено содержанием доказательства; твист через f, не f⁻¹ — f не обязан быть инъективным.
- **Classical counterpart.** Lawvere 1969 (fixed-point theorem) and the explicit escapee of Cantor's proof are classical; NEW is the LADDER decomposition (one hit of the twist => reflection point => fixed point at the diagonal / named escapee), the machine inter-derivation with the Prop-level dichotomy (H77) via the pointwise bridge, and the bool/negb + nat/S instances in one frame.
- **Tags.** lawvere, ladder, vein-E, H77, escape-witness, bridge, generalization
- **Notes.** 15.12.2026 (342-а): пояснено, когда равносильность содержательна.

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `hit / diagB` | Definition | φ именует классификатор c (exists a, φ a = c); диагональный B-статус |
| `twist_hit_reflects` | Lemma | ★ ступень 1: одно попадание в f-твист ⟹ точка отражения (обобщает surjective_diagonal_self_reflective с bool/negb на B/f, ослабляет сюръективность до hit) |
| `reflection_at_diagonal_fixed_point` | Lemma | ★ ступень 2: отражение на диагональном классификаторе = неподвижная точка f (механизм Ловера) |
| `lawvere_via_ladder` | Theorem | Ловер (#108) ВОССТАНОВЛЕН через лестницу: сюръективность даёт hit для каждого твиста |
| `twisted_diagonal_escapes` | Theorem | ★ ступень 3: бесфиксточечный твист именует беглеца — f-твист диагонали вне образа φ |
| `no_surjection_via_escape` | Corollary | ¬сюръективность через именованного беглеца |
| `cantor_escape` | Corollary | B=bool, f=negb: Кантор с предъявленным беглецом |
| `nat_escape` | Corollary | B=nat, f=S: нет перечисления A→nat (лестничная форма nat_fun_not_enumerable) |
| `reflection_point_bool` | Lemma | поточечный мост: (P <-> c=false) <-> b = negb c при корректном бите b |
| `self_reflective_is_negb_reflection` | Theorem | ★ SelfReflective (H77) = ровно negb-отражение bool-статуса решателя |
| `prop_incompatibility_via_ladder` | Theorem | несовместимость H77 передоказана как срез лестницы (c := dec) |
| `reflection_ladder` | Theorem | ★ capstone: Ловер + беглец + Кантор + Prop-дихотомия — одна структура |

**Key lemmas (deep):**

- **`twisted_diagonal_escapes`** - Конструктивное усиление ¬сюръективности: не «не все классификаторы названы», а ПРЕДЪЯВЛЕН беглец — f-твист диагонали. Локализует невозможность в одной точке; Кантор и nat/S — инстансы. Вместе со ступенями 1–2 показывает, что весь негативный механизм ветки — три шага одной лестницы. _(escape, lawvere, constructive, vein-E)_
- **`self_reflective_is_negb_reflection`** - Мост уровней: Prop-уровневая форма SelfReflective (H77, через iff и false) при корректном решателе в точности равна B-уровневому уравнению отражения dec d = negb (c d). Через него несовместимость H77 передоказывается как срез лестницы (prop_incompatibility_via_ladder, c:=dec) — машинное взаимовыведение дихотомии и Ловера. _(bridge, H77, negb, inter-derivation)_
- **`twist_hit_reflects`** - Ослабление гипотезы — содержательный шаг: для точки отражения не нужна сюръективность, достаточно ОДНОГО попадания φ в f-твист классификатора. Именно поэтому ступень 2 (фикспойнт) и ступень 3 (беглец) — две стороны одного применения. _(weakening, reflection, vein-E)_

**Uniqueness - score 3 (new-framing).** Ловер (#108) и дихотомия границы (#1858/H77) машинно взаимовыведены как одна трёхступенчатая лестница на произвольном носителе статусов B: hit твиста ⟹ отражение ⟹ фикспойнт/именованный беглец; Кантор и nat/S — срезы; Prop-дихотомия — срез B=bool, f=negb, c:=dec.
> _Caveat:_ Ловер 1969 классика; именованный беглец — стандартное содержание канторовского доказательства; вклад — лестничная декомпозиция, мост уровней и взаимовыведение, не новые матфакты.

---

## #1871 - `src/cs/RamseyBoundary.v` - score 4 (synthesis+observation)

**Ramsey across the finitization boundary: R(3,3)=6 decided (Element), infinite Ramsey = vein-B choice**

- **Topic.** Proves R(3,3)=6 by closed enumeration (forallb mono15 over all 2^15 K6-colourings => always a mono triangle; the pentagram colouring of K5 avoids one), then localizes the infinite Ramsey theorem: given the construction's output as decidable Rules, the infinite monochromatic set is built deterministically by vein B's dc_chain, 0 axioms.
- **Role.** Singleton experiment placing Ramsey on the exact boundary of cs/DecidableKonig and the no-AC selection thread (vein B). Imports cs.CountableDependentChoiceFree (dc_chain / dc_chain_step); cites settheory/ChoicePriceMap.v, foundation/P4ProhibitsAC.v for the choice price.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List PeanoNat Bool Arith Lia; cs.CountableDependentChoiceFree
- **E/R/R.** _Elements:_ конкретная раскраска c (15 бит K6 / 10 бит K5); конечные вершины; каждая раскраска актуальна (P4); пентаграмма c5 — свидетель нижней границы. _Roles:_ монохромный треугольник = роль; бесконечное монохромное множество = role-limit (незавершённая ветвь); решатель mono15 = роль-оракул. _Rules:_ конечно: pigeonhole форсирует треугольник в K6 (булев разрешитель mono15, перебор 2^15, 0 акс); бесконечно: 'наименьший следующий индекс цвета b' (dc_chain нити B) детерминирует монохромную подпоследовательность. _P4:_ КОНЕЧНЫЙ Рамсей = Element (R(3,3)=6 вычислимо, булев разрешитель, замкнутое вычисление, 0 акс); БЕСКОНЕЧНЫЙ = role-limit (бесконечный pigeonhole = выбор; на разрешимой стороне = dc_chain, 0 акс при данном свидетеле). Та же граница finite=decidable / infinite=choice, что König.
- **Classical counterpart.** Finite Ramsey R(3,3)=6 (party problem) and the infinite Ramsey theorem (every 2-colouring of pairs of N has an infinite monochromatic set) are classical combinatorics; the infinite version is known to need weak choice. NEW is casting them as the SAME Element/role-limit finitization boundary as DecidableKonig, with the infinite-side choice localized to vein B's least-successor selector dc_chain.
- **Tags.** cs, ramsey, finitization-boundary, vein-A, vein-B, no-AC, konig, P4, synthesis
- **Notes.** 15.12.2026 (аудит тома, Часть XVII, 347-а; только шапка): цена бесконечной стороны измерена в `InfinitePigeonholePrice.v`.

**Lemmas (24):**

| name | kind | role |
|---|---|---|
| `tri` | Definition | тройка монохромна: три ребра (позиции i,j,k) равны |
| `mono15` | Definition | ★ булев разрешитель: OR 20 тестов-треугольников K6 |
| `edges6` | Definition | 15-битный список рёбер раскраски K6 |
| `all_vectors` | Fixpoint | перечисление всех битовых векторов длины n |
| `in_all_vectors` | Lemma | ★ всякий вектор есть в перечислении своей длины |
| `enum_forces_triangle` | Lemma | ★ forallb mono15 по всем 2^15 раскраскам = true (vm_compute) |
| `R33_upper` | Theorem | ★★ R(3,3)<=6: всякая 2-раскраска K6 форсирует моно-треугольник (Element, перебор) |
| `c5` | Definition | пентаграмма K5: ребро красное iff циклически смежные |
| `tri_c` | Definition | тест монохромности треугольника по функции-раскраске |
| `hasmono5` | Definition | есть ли моно-треугольник среди 10 треугольников K5 |
| `R33_lower` | Theorem | ★★ R(3,3)>5: пентаграмма K5 БЕЗ моно-треугольника (vm_compute) |
| `ramsey_3_3` | Theorem | ★ R(3,3)=6 точно: K6 форсирует, K5 не обязан |
| `ramsey_decidable` | Corollary | ★ конечное свойство Рамсея дано булевым разрешителем (Element) |
| `Rb` | Definition | поздний индекс цвета b: i<j и actcolor j = b (локализованный выбор) |
| `idx` | Definition | детерминированные индексы = dc_chain нити B (0 акс) |
| `idx_step` | Lemma | шаг цепочки: Rb (idx k) (idx (S k)) |
| `idx_lt_succ` | Lemma | idx k < idx (S k) (строго возрастает на шаг) |
| `idx_inc` | Lemma | ★ цепочка индексов строго возрастает (k<l => idx k<idx l) |
| `idx_color` | Lemma | ★ каждый выбранный индекс несёт цвет b |
| `ramsey_inf_mono` | Theorem | ★★ бесконечный Рамсей (разрешимая сторона): все пары пивотов цвета b, 0 акс |
| `ramsey_inf_increasing` | Theorem | пивоты строго возрастают |
| `ramsey_inf_injective` | Theorem | ★ моно-множество бесконечно (инъекция в N) |
| `ramsey_inf_exists` | Theorem | ★ существует бесконечное возрастающее моно-множество цвета b |
| `ramsey_boundary` | Theorem | ★★ КАПСТОУН: конечный=Element + бесконечный=role-limit (цена = нить B), одна граница |

**Key lemmas (deep):**

- **`R33_upper`** - Element-сторона: R(3,3)<=6 доказано НЕ индукцией-pigeonhole, а ЗАМКНУТЫМ перебором — forallb mono15 по всем 2^15 раскраскам рёбер K6 = true (enum_forces_triangle, vm_compute), и всякая конкретная раскраска лежит в перечислении (in_all_vectors). Это подпись разрешимости/Element: конечная комбинаторика = замкнутое булево вычисление, 0 аксиом. С R33_lower (пентаграмма K5) даёт R(3,3)=6 точно. Классический факт; новизна — постановка как Element-сторона границы финитизации и перебор вместо pigeonhole. _(ramsey, enumeration, decidable, element, vein-A)_
- **`ramsey_inf_mono`** - Role-limit-сторона, локализованная: ДАНО построение как разрешимые Rules (перечисление пивотов, гомогенный цвет actcolor, разрешимый свидетель 'поздний индекс цвета b') — бесконечное монохромное множество строится ДЕТЕРМИНИРОВАННО наименьше-следующей цепочкой dc_chain нити B, 0 аксиом. Остаточный выбор = ровно те гипотезы (бесконечный pigeonhole на цветах пивотов = неразрешимый Pi-предикат). Это та же локализация, что DecidableKonig делает для König: вынести AC в посылку, остальное — детерминированный селектор. Уровень — локализация цены, не устранение AC. _(infinite-ramsey, role-limit, dc-chain, vein-B, no-AC, choice-price)_
- **`ramsey_boundary`** - Капстоун-наблюдение: Рамсей лежит на ТОЙ ЖЕ линии, что König / выбор-без-AC — конечная теорема = разрешимый Element (замкнутое булево вычисление), бесконечная = role-limit, чья цена на разрешимой стороне ЕСТЬ наименьше-следующий селектор нити B. 'Конечная комбинаторика = Element, бесконечный скачок = выбор'. Синтез/наблюдение поверх двух сторон: содержание доказано выше, ценность — помещение Рамсея в общую ось финитизации с честной локализацией AC. _(capstone, boundary, synthesis, konig-parallel)_

**Uniqueness - score 4 (synthesis+observation).** Рамсей помещён на точную границу финитизации: R(3,3)=6 как разрешимый Element (замкнутый перебор 2^15, 0 акс) против бесконечного Рамсея как role-limit, чья choice-content локализована — на разрешимой стороне — к наименьше-следующему селектору нити B (dc_chain), та же линия, что König/выбор-без-AC.
> _Caveat:_ И R(3,3)=6, и бесконечный Рамсей, и его потребность в слабом выборе классичны; конечная сторона тривиально разрешима перебором. Ново — единая ось Element/role-limit и ТОЧНАЯ локализация AC в нить B (не устранение: бесконечный pigeonhole остаётся неразрешимой посылкой-Pi-предикатом). Section-переменные/гипотезы — локальные, НЕ axiom. Заголовок STATUS (15 Qed) совпадает с фактическим.

---

## #2136 - `src/cs/BoundedHalting.v` - score 2 (methods)

**Step-Bounded Halting Decidability and Minimal Halt-Step Extraction via Mu-Recursion**

- **Topic.** Formalizes an abstract deterministic transition system step : State -> option State over an arbitrary State type, proves boolean decidability of halting within N steps (halts_within) and canonical extraction of the smallest halting step via mu_le (first_halt_step), with stability across larger bounds. Relates unbounded halting (eventually_halts) to the N-indexed process of bounded halting queries.
- **Role.** Foundational computability boundary module in src/cs built on cs/MuRecursion.v.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, micromega.Lia; ToS: cs.MuRecursion
- **E/R/R.** _Elements:_ Arbitrary configuration type State, initial state q, and step-count bounds N : nat. _Roles:_ Running configuration (Some q') versus halted configuration (None) and minimal halt step k <= N. _Rules:_ Deterministic transition step : State -> option State with forward propagation of None and bounded mu_le search. _P4:_ Unbounded halting is represented as existence of a stage N in the decidable bounded family first_halt_step rather than a single decision over completed N.
- **Classical counterpart.** Kleene's bounded T-predicate / step-indexed halting decidability vs Turing's unbounded halting predicate.
- **Tags.** cs, computability, bounded-halting, mu-recursion, transition-systems, 0-axioms
- **Notes.** Фактический счёт: 17 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 25 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

**Lemmas (25):**

| name | kind | role |
|---|---|---|
| `state_at` | Fixpoint | состояние абстрактной детерминированной машины после k шагов с распространением остановки None |
| `state_at_halted_monotone` | Lemma | сохранение остановившегося состояния None на всех последующих шагах k' >= k |
| `state_at_running_backward` | Lemma | активность машины на всех предшествующих шагах k <= k', если на шаге k' она ещё работает |
| `halts_within` | Definition | булев предикат остановки машины не позднее шага N |
| `halts_within_monotone` | Lemma | монотонность булева предиката остановки halts_within при увеличении границы шагов N |
| `halts_within_decidable` | Theorem | конструктивная разрешимость sumbool остановки машины за N шагов |
| `is_halted_opt` | Definition | булев индикатор остановленного опционального состояния None |
| `first_halt_step` | Definition | нахождение наименьшего номера шага остановки k <= N через оператор минимизации mu_le |
| `first_halt_step_some_iff` | Theorem | полная характеризация результата Some k как первого шага остановки не позднее N |
| `first_halt_step_none_iff` | Theorem | характеризация результата None как безостановочной работы машины на всех шагах до N включительно |
| `first_halt_step_monotone` | Theorem | стабильность найденного первого шага остановки Some k при увеличении верхней границы N' >= N |
| `halts_within_iff_first_halt_some` | Theorem | эквивалентность истинности halts_within существованию наименьшего шага остановки в first_halt_step |
| `halts_within_false_iff_first_halt_none` | Theorem | эквивалентность ложности halts_within отсутствию остановки first_halt_step = None |
| `eventually_halts` | Definition | пропозициональный предикат конечной остановки при некоторой границе числа шагов N |
| `eventually_halts_iff_some_halt_step` | Theorem | эквивалентность предиката eventually_halts существованию шага k с состоянием state_at = None |
| `bounded_halting_observable` | Theorem | эквивалентность конечной остановки наблюдаемости свидетеля Some k в процессе first_halt_step |
| `immediate_halt_step` | Definition | тестовая функция перехода, останавливающаяся сразу на первом шаге |
| `immediate_halt_witness` | Example | вычислительный пример остановки immediate_halt_step на шаге 1 при границе 5 |
| `never_halt_step` | Definition | тестовая безостановочная функция перехода q \|-> Some (S q) |
| `never_halt_no_witness` | Example | вычислительный пример отсутствия остановки у never_halt_step за 5 шагов |
| `countdown_step` | Definition | тестовая функция обратного отсчёта на nat с остановкой в нуле |
| `countdown_halt_at_3` | Example | вычислительный пример остановки обратного отсчёта из 2 на шаге 3 при границе 5 |
| `countdown_no_witness_low_bound` | Example | отсутствие остановки обратного отсчёта из 2 при недостаточной границе 2 |
| `countdown_witness_high_bound` | Example | сохранение ответа Some 3 для обратного отсчёта из 2 при увеличенной границе 10 |
| `countdown_stable` | Example | стабильность ответа Some 3 для обратного отсчёта из 2 при любой границе N >= 3 |

**Key lemmas (deep):**

- **`first_halt_step_some_iff`** - Для любого типа состояний State, функции перехода step : State -> option State, начального состояния q и границ N, k доказывает first_halt_step step q N = Some k <-> k <= N /\ state_at step q k = None /\ (forall j < k, exists q', state_at step q j = Some q'). _(bounded-halting, mu-recursion, minimal-witness, 0-axioms)_
- **`first_halt_step_monotone`** - При посылках N <= N' и first_halt_step step q N = Some k доказывает first_halt_step step q N' = Some k: как только минимальный шаг остановки обнаружен на горизонте N, все более далёкие горизонты N' возвращают тот же самый шаг k. _(bounded-halting, stability, P4-process, 0-axioms)_
- **`bounded_halting_observable`** - Для произвольной детерминированной машины (step, q) доказывает эквивалентность eventually_halts step q <-> exists N k, first_halt_step step q N = Some k, выражая неограниченную остановку через семейство конечных разрешимых запросов. _(halting-problem, observability, P4-process, 0-axioms)_

**Uniqueness - score 2 (methods).** Полиморфная по пространству состояний State формализация ограниченной проблемы остановки и стабилизации минимального шага остановки через mu_le как точной границы конструктивной разрешимости.
> _Caveat:_ Функция шага step : State -> option State задана как уже готовая тотальная функция Coq (поэтому halts_within_decidable — однострочный разбор булева значения без кодирования машин Тьюринга или гёделевой нумерации), а неразрешимость неограниченной остановки упоминается лишь в философском комментарии со ссылкой на внешний файл.

---

## #2137 - `src/cs/KleeneNF.v` - score 2 (methods)

**Abstract Kleene Normal Form via Bounded Minimization over Sticky Machine Traces**

- **Topic.** Defines an abstract deterministic transition Step := nat -> nat * bool with sticky halting iter_step, trace predicate T_pred, output extractor U_fn, and N-bounded evaluator compute via mu_le. Proves monotonicity, output uniqueness across bounds (kleene_NF, compute_unique), equivalence with finite-step halting, and basic machine examples.
- **Role.** Builds on cs.MuRecursion to supply an abstract single-minimization computation model and trace-uniqueness lemmas in cs.
- **Counts.** Qed 22 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, micromega.Lia; ToS: cs.MuRecursion
- **E/R/R.** _Elements:_ Natural-number configurations q : nat and finite step bounds N, y : nat. _Roles:_ Sticky boolean halt flag halted_at / T_pred separating active steps from frozen outputs U_fn. _Rules:_ Deterministic transition M : Step iterated with sticky halting and queried via smallest-witness mu_le. _P4:_ Unbounded search is modeled by the N-indexed family compute M q N stabilizing once halting occurs.
- **Classical counterpart.** Kleene Normal Form f(x) = U(mu y. T(e,x,y)); here over abstract Step := nat -> nat * bool without Godel numbering, using bounded mu_le.
- **Tags.** cs, computability, kleene-normal-form, bounded-minimization, 0-axioms
- **Notes.** Фактический счёт: 22 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 37 объявлений Closed under the global context. Шапка называет имена объявлений файла (приведена 18.12.2026, слово автора 410-А): config_at_halted_stable, T_pred_monotone, compute_unique, recursion_theorem_identity (эта-тождество); теорема Клини о рекурсии — в UniversalWhileAndInvariance.v. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно. 21.12.2026 (аудит тома, вопрос 470): только комментарий перед `recursion_theorem_identity` — случай тождественного преобразования верен по определению; теорема рекурсии Клини — `cs/UniversalWhileAndInvariance.v`.

**Lemmas (37):**

| name | kind | role |
|---|---|---|
| `Step` | Definition | тип детерминированного шага из конфигурации в пару конфигурации и флага остановки |
| `iter_step` | Fixpoint | итерация шага с залипающим флагом остановки и заморозкой конфигурации |
| `config_at` | Definition | конфигурация машины после y шагов |
| `halted_at` | Definition | булев флаг остановки после y шагов |
| `halted_at_monotone` | Lemma | сохранение флага остановки при росте числа шагов |
| `config_at_halted_stable` | Lemma | неизменность конфигурации после достижения остановки |
| `T_pred` | Definition | разрешимый предикат остановки машины к шагу y |
| `U_fn` | Definition | извлечение выходной конфигурации на шаге y |
| `T_pred_monotone` | Lemma | монотонность предиката T_pred по номеру шага |
| `U_fn_stable` | Lemma | стабильность U_fn после наступления T_pred |
| `compute` | Definition | ограниченное по N вычисление выхода через mu_le |
| `compute_monotone` | Theorem | сохранение результата compute при увеличении границы N |
| `kleene_NF` | Theorem | совпадение выходов U_fn на любых двух минимальных свидетелях остановки |
| `compute_unique` | Theorem | единственность значения compute независимо от границ N1 и N2 |
| `computes_to` | Definition | достижимость выхода v при некоторой конечной границе N |
| `computes_to_unique` | Theorem | однозначность вычисляемого отношения computes_to |
| `computation_observable` | Theorem | тавтологическая развёртка computes_to через существование границы N |
| `computes_to_iff_halts` | Theorem | равносильность computes_to конечной остановке с тем же выходом |
| `total_at` | Definition | остановка машины на конкретном входе q при некоторой границе |
| `total_on` | Definition | тотальность машины на всех входах из области Dom |
| `partial_at` | Definition | существование вычисляемого значения на входе q |
| `total_iff_partial` | Theorem | эквивалентность total_at и partial_at в точке q |
| `recursion_theorem_identity` | Theorem | тривиальная инвариантность computes_to при эта-развёртке M |
| `computes_to_equiv` | Theorem | перенос вычисления между машинами с равными трассами iter_step |
| `computes_to_equiv_iff` | Theorem | двусторонняя эквивалентность computes_to при совпадении трасс |
| `id_machine` | Definition | тождественная машина с мгновенной остановкой |
| `id_computes_5` | Example | возврат пятёрки тождественной машиной при границе 10 |
| `id_computes_to` | Example | вычисление числа 42 тождественной машиной за шаг |
| `succ_machine` | Definition | машина следования с мгновенным возвратом S q |
| `succ_computes_3` | Example | вычисление четвёрки из тройки машиной следования |
| `dec_until_zero` | Definition | машина пошагового декремента до нуля |
| `dec_zero_immediate` | Example | мгновенная остановка декремента на нуле |
| `dec_three_steps` | Example | спуск машины декремента с 3 до 0 при границе 10 |
| `dec_low_bound_none` | Example | возврат None машиной декремента на входе 5 при границе 3 |
| `dec_high_bound_same` | Example | возврат нуля машиной декремента на входе 5 при N >= 6 |
| `loop_machine` | Definition | бесконечно шагающая машина без остановки |
| `loop_never_computes` | Example | равенство None вычисления loop_machine при любой границе N |

**Key lemmas (deep):**

- **`config_at_halted_stable`** - Для любых M : Step, входа q и шагов y <= y' при условии halted_at M q y = true доказывает config_at M q y' = config_at M q y индукцией по y <= y'. _(abstract-machine, sticky-halt, 0-axioms)_
- **`kleene_NF`** - При посылках mu_le (T_pred M q) N1 = Some y1 и mu_le (T_pred M q) N2 = Some y2 выводит равенство U_fn M q y1 = U_fn M q y2 из единственности наименьшего свидетеля y1 = y2. _(kleene-normal-form, bounded-mu, 0-axioms)_
- **`computes_to_iff_halts`** - Для любых M, q, v без внешних посылок доказывает computes_to M q v <-> exists y, T_pred M q y = true /\ U_fn M q y = v через mu_process_finds_smallest и U_fn_stable. _(halting-equivalence, 0-axioms)_

**Uniqueness - score 2 (methods).** Конструктивная упаковка ограниченного поиска наименьшего шага остановки с залипающим состоянием над абстрактной функцией перехода без аксиом.
> _Caveat:_ Гёделева нумерация программ и универсальный интерпретатор отсутствуют (машина задана Coq-функцией Step); computation_observable — буквальная развёртка computes_to, а recursion_theorem_identity доказывается через reflexivity (эта-развёртка M).

---

## #2138 - `src/cs/MuRecursion.v` - score 2 (methods)

**Bounded Minimization and Maximization Operators as Constructive L5 Selection**

- **Topic.** Defines total bounded search operators mu_le (smallest witness in [0, N]) and mu_le_max (largest witness in [0, N]) on nat -> bool, proving exact iff specifications, informative decidability, bound monotonicity, and stabilization equivalence with existential witnesses on nat. Applies mu_le to smallest divisors, first list indices, and function disagreements.
- **Role.** Foundational constructive search module in cs imported by KleeneNF.v, numbertheory/FTA.v, and numbertheory/Bezout.v.
- **Counts.** Qed 25 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, Lists.List, micromega.Lia
- **E/R/R.** _Elements:_ Natural numbers k <= N and finite lists l : list A over bounded ranges. _Roles:_ Boolean predicate P : nat -> bool classifying each index as witness or non-witness. _Rules:_ Forward scan mu_le picks the smallest witness k <= N; backward scan mu_le_max picks the largest. _P4:_ Unbounded search is the monotone N-indexed process {mu_le P N}, avoiding completed infinite search.
- **Classical counterpart.** Kleene unbounded minimization mu k. P(k) and finite argmax; here total bounded operators mu_le and mu_le_max on nat -> bool without LEM or AC.
- **Tags.** cs, mu-recursion, bounded-search, smallest-divisor, 0-axioms
- **Notes.** Фактический счёт: 25 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 33 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно. 21.12.2026 (аудит тома, вопрос 469): только комментарии — шапка и итоговый комментарий сужены до доказанного: поиск наименьшего свидетеля разрешимого свойства в ограниченном диапазоне; слова о всякой классической теореме и о замене ZFC названы чтением; граница финитизации и граница конструктивности — две линии.

**Lemmas (33):**

| name | kind | role |
|---|---|---|
| `mu_le_aux` | Fixpoint | прямой поиск наименьшего свидетеля P на отрезке [cur, cur + steps] |
| `mu_le` | Definition | наименьший свидетель P k = true на отрезке [0, N] |
| `mu_le_first_even` | Example | нахождение нуля как первого чётного числа до 10 |
| `mu_le_first_five` | Example | нахождение пятёрки при поиске k = 5 до 10 |
| `mu_le_no_witness` | Example | возврат None при поиске k = 100 до 10 |
| `mu_le_first_odd` | Example | нахождение единицы как первого нечётного числа до 10 |
| `mu_le_aux_spec` | Theorem | полная спецификация вспомогательного поиска mu_le_aux |
| `mu_le_some_iff` | Corollary | критерий возврата Some k как наименьшего свидетеля на [0, N] |
| `mu_le_none_iff` | Corollary | критерий возврата None как ложности P на всём [0, N] |
| `mu_le_dec` | Theorem | информативная разрешимость наличия свидетеля на [0, N] |
| `mu_le_max_aux` | Fixpoint | обратный поиск наибольшего свидетеля от cur вниз до 0 |
| `mu_le_max` | Definition | наибольший свидетель P k = true на отрезке [0, N] |
| `mu_le_max_ex` | Example | нахождение числа 5 как наибольшего k <= 5 до 10 |
| `mu_le_max_no_witness` | Example | возврат None обратным поиском при отсутствии свидетеля |
| `mu_le_max_aux_spec` | Theorem | спецификация обратного поиска наибольшего свидетеля |
| `mu_le_max_some_iff` | Corollary | критерий возврата Some k как наибольшего свидетеля на [0, N] |
| `mu_le_aux_monotone` | Lemma | стабильность найденного свидетеля mu_le_aux при росте числа шагов |
| `mu_le_monotone` | Theorem | сохранение результата mu_le при расширении границы N1 <= N2 |
| `mu_process_finds_smallest` | Theorem | извлечение наименьшего свидетеля k0 <= k вызовом mu_le P k из P k = true |
| `mu_le_process_stabilizes` | Theorem | равносильность существования свидетеля на nat и стабилизации mu_le |
| `is_divisor` | Definition | булева проверка делимости n на d >= 2 |
| `smallest_divisor` | Definition | наименьший делитель числа n >= 2 через mu_le |
| `sd_4` | Example | равенство двойке наименьшего делителя числа 4 |
| `sd_15` | Example | равенство тройке наименьшего делителя числа 15 |
| `sd_17` | Example | равенство 17 наименьшего делителя простого числа 17 |
| `smallest_divisor_exists` | Theorem | существование и корректность smallest_divisor n при n >= 2 |
| `first_index` | Definition | первый индекс элемента списка с истинным предикатом P |
| `first_index_some_iff` | Theorem | спецификация first_index как наименьшей подходящей позиции списка |
| `smallest_disagreement` | Definition | наименьшая точка несовпадения f k <> k до границы N |
| `disagree_succ` | Example | обнаружение нуля как первой точки сдвига S |
| `disagree_pred` | Example | обнаружение единицы как первой точки сдвига pred |
| `disagree_id` | Example | отсутствие точек несовпадения у тождественной функции |
| `mu_le_strong_induction` | Theorem | вывод Q k0 при mu_le P N = Some k0 из точечной импликации P k = true -> Q k |

**Key lemmas (deep):**

- **`mu_le_some_iff`** - Для любых P : nat -> bool и N, k без доп. посылок доказывает mu_le P N = Some k <-> k <= N /\ P k = true /\ (forall j, j < k -> P j = false). _(bounded-mu, specification, 0-axioms)_
- **`mu_le_max_some_iff`** - Для любых P : nat -> bool и N, k устанавливает двойственный критерий mu_le_max P N = Some k <-> k <= N /\ P k = true /\ (forall j, k < j <= N -> P j = false). _(bounded-argmax, 0-axioms)_
- **`mu_le_process_stabilizes`** - Для любого P : nat -> bool доказывает эквивалентность (exists k, P k = true) <-> (exists N k, mu_le P N = Some k), беря сам свидетель k границей поиска. _(process-stabilization, 0-axioms)_
- **`smallest_divisor_exists`** - При условии 2 <= n конструктивно строит d с smallest_divisor n = Some d, 2 <= d <= n и n mod d = 0, используя самоделимость n mod n = 0. _(smallest-divisor, 0-axioms)_

**Uniqueness - score 2 (methods).** Без-аксиомная реализация ограниченного минимального и максимального линейного поиска на булевых предикатах с теоремами стабилизации и применениями к делимости и спискам.
> _Caveat:_ Работает только для булевых предикатов nat -> bool; кроме того, mu_le_strong_induction вопреки комментарию не выполняет сильную индукцию: вторая посылка в доказательстве не используется, а Q k0 сразу следует из P k0 = true и первой посылки.

---

## #2198 - `src/cs/WhileLanguage.v` - score 2 (methods)

**A loop language whose programs are data: halting, Rice and Berry with no hypothesis**

- **Topic.** Binary trees, seven program constructions, big-step execution, programs coded as trees. No program of the language decides halting, a non-trivial property of behaviour, or the length of the shortest description.
- **Role.** Discharges, for a defined language, the self-reference hypotheses of HaltingRoleLimit, RiceRoleLimit and KolmogorovRoleLimit. Used by WhileComplexity, OneDiagonal, ComputationBoundary.
- **Counts.** Qed 33 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Lia
- **E/R/R.** _Elements:_ двоичные деревья; программы семи видов; код программы — тоже дерево _Roles:_ вход, программа, ответ; одно дерево может стоять и входом, и кодом программы _Rules:_ шаги исполнения в их порядке; решатель — программа языка и обязан останавливаться на всяком входе _P4:_ вычисление — процесс; остановка на данном входе видна на конечной стадии, а решателя для всех входов среди программ нет
- **Classical counterpart.** Jones's WHILE language over trees; Turing's halting theorem, Rice's theorem, the Berry/Chaitin argument — all classical.
- **Tags.** halting, Rice, Kolmogorov, diagonal, P4
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XV, шаг 1, 334-а). Все объявления Closed under the global context.

**Lemmas (52):**

| name | kind | role |
|---|---|---|
| `data/prog/exec/Halts` | Inductive/Definition | язык: данные, программы, исполнение |
| `hd` | Definition |  |
| `tl` | Definition |  |
| `exec_det/code_injective` | Lemma | исполнение однозначно; разные программы имеют разные коды |
| `tt_` | Definition |  |
| `ff_` | Definition |  |
| `code` | Fixpoint |  |
| `Loop` | Definition |  |
| `loop_never` | Lemma |  |
| `loop_diverges` | Lemma |  |
| `seq_inv` | Lemma |  |
| `fork_inv` | Lemma |  |
| `id_inv` | Lemma |  |
| `hd_inv` | Lemma |  |
| `quote_inv` | Lemma |  |
| `decides_halting` | Definition |  |
| `diag/no_program_decides_halting` | Definition/Theorem | ★ ни одна программа не решает остановку: программа удваивает вход, спрашивает решателя и делает наперекор |
| `same` | Definition |  |
| `decides` | Definition |  |
| `after` | Definition |  |
| `after_inv` | Lemma |  |
| `after_halts` | Lemma |  |
| `Never` | Definition |  |
| `never_diverges` | Lemma |  |
| `after_diverges` | Lemma |  |
| `build` | Definition |  |
| `build_ok` | Lemma |  |
| `Not` | Definition |  |
| `not_tt` | Lemma |  |
| `not_ff` | Lemma |  |
| `decides_weakly` | Definition |  |
| `no_program_decides_halting_weakly` | Theorem |  |
| `no_program_decides_semantics` | Theorem | ★ Райс: нетривиальное свойство поведения ни одна программа не решает; сведение к остановке |
| `sz` | Fixpoint |  |
| `num` | Fixpoint |  |
| `sz_num` | Lemma |  |
| `num_injective` | Lemma |  |
| `Complex/no_program_outputs_complex` | Definition/Theorem | ★ Берри: нет программы, выдающей по всякой границе объект с описанием длиннее границы |
| `datas_bounded` | Lemma |  |
| `progs_bounded` | Lemma |  |
| `nn_all_below` | Lemma |  |
| `no_program_decides_complexity` | Theorem | ★ ни одна программа не решает, длиннее ли границы кратчайшее описание |
| `pigeon/not_all_numerals_short` | Lemma | коротких программ конечное число, поэтому объекты с длинным описанием есть |
| `decides_complex` | Definition |  |
| `attach` | Definition |  |
| `body` | Definition |  |
| `search` | Definition |  |
| `attach_found` | Lemma |  |
| `attach_next` | Lemma |  |
| `loop_finds` | Lemma |  |
| `a_complex_numeral` | Lemma |  |
| `search_finds` | Lemma |  |

**Key lemmas (deep):**

- **`no_program_decides_halting`** - Посылок о языке нет: язык определён в файле, квантор стоит по его программам. Диагональная программа построена явно: Seq (Fork Id Id) (Seq r Loop). _(halting, diagonal)_
- **`no_program_decides_complexity`** - Имея решателя, цикл перебирает объекты и выдаёт первый с длинным описанием; границу программа получает удвоением, поэтому сама короче неё. Сложность модель-относительна: инвариантность к машине не заявлена. _(Kolmogorov, Berry)_

**Uniqueness - score 2 (methods).** Остановка, Райс и Колмогоров доказаны для одного определённого языка без единой посылки о нём.
> _Caveat:_ Все три теоремы и приём с языком над деревьями известны; ценность — закрытие посылок, стоявших в трёх файлах ветви.

---

## #2199 - `src/cs/WhileComplexity.v` - score 2 (methods)

**Steps of a run; P and NP with their cost; every problem in NP is decidable**

- **Topic.** Counts steps of a run, gives an interpreter with fuel, and defines in_P and in_NP by polynomial bounds on steps and certificate size. P is inside NP, and every problem in NP is decidable; P_equals_NP is a definition only.
- **Role.** The costed counterpart of PvsNP_Framing. Used by ComputationBoundary.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Lia; ToS: cs.WhileLanguage
- **E/R/R.** _Elements:_ программы языка, входы, сертификаты, число шагов _Roles:_ шаг — единица цены; сертификат — свидетель для проверяющей программы _Rules:_ runs p x y t считает каждый шаг; цена ограничена многочленом от размера входа _P4:_ прогон с бюджетом разрешим; снятие бюджета — объединение всех бюджетов
- **Classical counterpart.** The classes P and NP; NP problems are decidable by exhaustive search — classical.
- **Tags.** P, NP, complexity, fuel
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XV, шаг 1, 334-а). Все объявления Closed under the global context.

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `runs/runs_exec/exec_runs/halts_iff_runs` | Inductive/Lemma/Theorem | исполнение с числом шагов совпадает с исполнением |
| `run/run_complete/run_sound` | Fixpoint/Lemma | интерпретатор с горючим верен в обе стороны |
| `halts_by/halts_by_decided/halts_iff_by` | Definition/Theorem | ★ остановка за n шагов разрешима; остановка = остановка за некоторое n |
| `halts_by_dec` | Definition |  |
| `poly` | Definition |  |
| `in_P/in_NP/P_equals_NP` | Definition | классы с ценой; вопрос назван, ответа нет |
| `P_subset_NP` | Theorem | P внутри NP |
| `datas` | Fixpoint |  |
| `in_datas` | Lemma |  |
| `is_tt` | Definition |  |
| `is_tt_iff` | Lemma |  |
| `NP_decidable` | Theorem | ★ всякая задача из NP разрешима перебором сертификатов |

**Key lemmas (deep):**

- **`NP_decidable`** - Без слова «многочленной» вопрос о P и NP решён: решатель у задачи из NP есть всегда. Содержание вопроса — в цене. _(NP, decidability)_

**Uniqueness - score 2 (methods).** Вопрос P = NP выражен в корпусе точно: с числом шагов и размером сертификата.
> _Caveat:_ Определения и теоремы классические. Сравнение счёта шагов с одноленточной машиной Тьюринга — в TuringWhileEquivalence.v: для счёта с платой за размер создаваемого дерева класс «в P» совпадает в обе стороны, для самого счёта шагов доказано одно вложение, обратное — горизонт. P = NP не доказано и не опровергнуто.

---

## #2200 - `src/cs/ContextFreeLanguages.v` - score 1 (exposition)

**The class of context-free languages; regular languages lie strictly inside; the pumping lemma**

- **Topic.** Defines grammars with finitely many rules, proves that every regular language is context-free and that the inclusion is strict (a^n b^n), closes regular languages under complement, intersection and union with finite state sets, and proves the general pumping lemma.
- **Role.** Completes ChomskyHierarchy, RegularElementFloor and PumpingPigeonhole, which spoke of automata and of one language.
- **Counts.** Qed 15 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Bool, Lia, PeanoNat, Wf_nat; ToS: cs.RegularElementFloor, cs.PumpingRoleLimit, cs.PumpingPigeonhole, cs.ChomskyHierarchy
- **E/R/R.** _Elements:_ слова, правила грамматики, состояния автомата _Roles:_ переменная грамматики — роль для строки; состояние автомата становится переменной _Rules:_ вывод слова по правилам; среднюю часть длинного слова можно повторять _P4:_ язык бесконечен, правил и состояний конечное число
- **Classical counterpart.** Chomsky hierarchy, first step; pumping lemma — classical.
- **Tags.** Chomsky, regular, context-free, pumping
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XV, шаг 1, 334-а). Все объявления Closed under the global context.

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `sym` | Inductive |  |
| `Grammar/gen/context_free` | Record/Inductive/Definition | класс контекстно-свободных языков |
| `language` | Definition |  |
| `gen_nil_inv` | Lemma |  |
| `gen_char_inv` | Lemma |  |
| `gen_rule_inv` | Lemma |  |
| `gen_nt_inv` | Lemma |  |
| `gen_nt` | Lemma |  |
| `state_rules` | Definition |  |
| `automaton_grammar` | Definition |  |
| `rule_iff` | Lemma |  |
| `automaton_grammar_spec` | Lemma |  |
| `regular_is_context_free` | Theorem | ★ всякий регулярный язык контекстно-свободен |
| `anbn_grammar` | Definition |  |
| `anbn_grammar_spec` | Lemma |  |
| `regular_strictly_inside_context_free` | Theorem | ★ включение строгое |
| `regular_complement/regular_intersection/regular_union` | Theorem | регулярные языки замкнуты; число состояний остаётся конечным |
| `prod_dec` | Definition |  |
| `repetition` | Lemma |  |
| `pumping_lemma` | Theorem | ★ лемма о накачке для любого регулярного языка |

**Key lemmas (deep):**

- **`regular_strictly_inside_context_free`** - Первая ступень лестницы Хомского доказана как утверждение о классах: включение и язык, который лежит только в верхнем. _(Chomsky, regular)_

**Uniqueness - score 1 (exposition).** Первая ступень лестницы Хомского доказана как включение двух определённых классов.
> _Caveat:_ Классический учебный материал.

---

## #2201 - `src/cs/OneDiagonal.v` - score 3 (new-framing)

**One lemma about a table; Lawvere, Cantor, Russell, halting and Tarski as its cases**

- **Topic.** In a table over A no row differs from the diagonal in every cell. Lawvere's theorem, Cantor, Russell, halting for a defined language and Tarski's theorem are derived from this lemma; the hypotheses of Tarski's theorem are shown to be satisfiable.
- **Role.** States exactly which results of the branch share one lemma; Rice (by reduction) and Kolmogorov (by doubling the bound) stay outside the table.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Bool; ToS: cs.HaltingRoleLimit, cs.LawvereFixedPoint, cs.WhileLanguage
- **E/R/R.** _Elements:_ клетки таблицы: ответ строки a на столбец b _Roles:_ строка — имя; столбец — то, о чём спрашивают; диагональ — строка, спрошенная о себе _Rules:_ строка a0 не может отвечать на a противоположно тому, что a отвечает о себе: подставим a = a0 _P4:_ таблица задаётся клетка за клеткой; строка с изменённой диагональю в ней не стоит
- **Classical counterpart.** Lawvere 1969; Yanofsky 2003 on diagonal arguments — classical.
- **Tags.** diagonal, Lawvere, Cantor, Russell, Tarski, halting
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XV, шаг 1, 334-а). Все объявления Closed under the global context.

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `twisted_diagonal_is_not_a_row/negated_diagonal_is_not_a_row` | Lemma | ★ изменённая диагональ не есть строка |
| `lawvere_from_the_table` | Theorem | ★ теорема Ловера — случай леммы |
| `cantor_from_the_table` | Theorem | Кантор, поточечно |
| `russell_from_the_table/no_set_of_all_sets` | Theorem/Corollary | Рассел; при выделении нет и множества всех множеств |
| `halting_row/halting_from_the_table` | Lemma/Theorem | остановка для языка с циклом |
| `tarski_from_the_table/tarski_hypothesis_is_satisfiable` | Theorem/Example | язык, умеющий отрицать свои формулы, не выражает своей истины; посылка выполнима |

**Key lemmas (deep):**

- **`negated_diagonal_is_not_a_row`** - Доказательство в одну подстановку, 0 аксиом. Чтение аудита: точная граница слов «одна диагональ» — пять случаев леммы; Райс сводится к остановке, Колмогоров берёт ту же самоссылку удвоением границы. _(diagonal, self-reference)_

**Uniqueness - score 3 (new-framing).** Что именно обще у Ловера, Кантора, Рассела, остановки и Тарского, сказано одной леммой, и каждый случай из неё выведен.
> _Caveat:_ Единство диагональных рассуждений известно (Ловер, Яновский); новое в корпусе — точный список случаев и проверка выполнимости посылок.

---

## #2202 - `src/cs/KonigLemma.v` - score 1 (exposition)

**Konig's lemma with its step proved**

- **Topic.** An infinite node of a finitely branching tree has an infinite child; with a decidable test of infiniteness this gives the infinite path, with no axiom of choice.
- **Role.** Proves the hypothesis konig_step of DecidableKonig for the real notion of an infinite node.
- **Counts.** Qed 4 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, PeanoNat, Lia; ToS: cs.DecidableSelection, cs.DecidableKonig
- **E/R/R.** _Elements:_ узлы дерева и их конечные списки потомков _Roles:_ бесконечный узел — роль: под ним есть пути любой длины _Rules:_ первый бесконечный потомок в порядке списка _P4:_ бесконечность узла — не завершённый объект, а пути всякой конечной длины
- **Classical counterpart.** Konig's lemma — classical.
- **Tags.** Konig, choice, P4
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XV, шаг 1, 334-а). Все объявления Closed under the global context.

**Lemmas (4):**

| name | kind | role |
|---|---|---|
| `reach/Infinite` | Fixpoint/Definition | путь длины n; узел с путями любой длины |
| `reach_mono/common_bound` | Lemma | общая граница для конечного списка потомков |
| `konig_step_proved` | Theorem | ★ у бесконечного узла есть бесконечный потомок |
| `konig_lemma` | Theorem | ★ из бесконечного корня идёт бесконечный путь |

**Key lemmas (deep):**

- **`konig_step_proved`** - Посылка — разрешимость бесконечности узла; она и даёт потомка без аксиомы выбора. Без неё шаг остаётся классическим. _(Konig, choice)_

**Uniqueness - score 1 (exposition).** Шаг леммы Кёнига доказан, посылкой остаётся одна разрешимость.
> _Caveat:_ Классический результат; файл закрывает посылку DecidableKonig.

---

## #2205 - `src/cs/ComputationBoundary.v` - score 3 (new-framing)

**Computation as the boundary of finitization, with no hypothesis**

- **Topic.** One conjunction: bounded runs and the rational spectrum are drawn by terminating criteria; halting is halting within some budget; no program of the defined language decides halting, a non-trivial property of behaviour, or complexity; the negated diagonal of a table is not its row.
- **Role.** Capstone of Part XV. The general form with a hypothesis about the witness is ComputationModel.computation_is_finitization_boundary.
- **Counts.** Qed 2 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Bool; ToS: cs.BoundaryDecidability, cs.WhileLanguage, cs.WhileComplexity, cs.OneDiagonal, foundation.RationalSpectrumDecidable
- **E/R/R.** _Elements:_ прогоны с бюджетом, целочисленные матрицы, программы _Roles:_ терминирующий критерий — роль решателя; решатель остановки — роль, на которую среди программ нет элемента _Rules:_ прогон с бюджетом решается исполнением; снятие бюджета — объединение всех бюджетов _P4:_ граница проходит там, где снимается бюджет
- **Classical counterpart.** Turing, Rice, Chaitin, Cantor — classical; the conjunction is the project's reading.
- **Tags.** capstone, halting, diagonal, spectrum, P4
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XV, шаг 1, 334-а). Все объявления Closed under the global context.

**Lemmas (3):**

| name | kind | role |
|---|---|---|
| `bounded_run` | Definition |  |
| `bounded_run_element_drawn` | Theorem | прогон с бюджетом нарисован терминирующим критерием |
| `computation_boundary` | Theorem | ★ обе стороны границы в одном утверждении, посылок о языке нет |

**Key lemmas (deep):**

- **`computation_boundary`** - Четыре части: разрешимая сторона; снятие бюджета; три неразрешимости для программ языка; корень — лемма о таблице. 0 аксиом. _(capstone, halting, P4)_

**Uniqueness - score 3 (new-framing).** Разрешимая и неразрешимая стороны вычисления стоят в одном утверждении без посылок, и указано место границы — снятие бюджета.
> _Caveat:_ Каждая часть классична; новое в корпусе — их сборка.

---

## #2211 - `src/cs/PremiseCheck.v` - score 2 (methods)

**Which premises 'for every function' can hold**

- **Topic.** The excluded middle and a witness from existence give every boundary a deciding function, so a premise 'for every function dec some d contradicts it' fails together with them. For programs of a defined language the limiting theorem holds without premises.
- **Role.** Explains the notes in BoundaryDecidability, BoundaryDichotomy, HaltingRoleLimit, ScaleFlowUndecidable, SemanticRecursion, ReflectionLadder and LambdaGrounding.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, Lia; ToS: cs.BoundaryDecidability; ToS: cs.LambdaGrounding; ToS: cs.SemanticRecursion; ToS: cs.WhileLanguage; ToS: cs.WhileComplexity
- **E/R/R.** _Elements:_ границы на области; термы; программы языка _Roles:_ решатель-функция и решатель-программа — разные роли _Rules:_ аксиомы проекта дают всякой границе решатель-функцию _P4:_ неразрешимость — о программах: решатель обязан быть дан конечным текстом
- **Classical counterpart.** Classical logic with choice decides every predicate by a function; computability concerns programs, not functions — classical.
- **Tags.** premises, decidability, P4
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVI, 342-а). Все объявления Closed under the global context.

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `decided_by_data` | Definition |  |
| `two_axioms_decide/every_boundary_drawn` | Theorem | ★ две аксиомы вместе дают решатель всякой границе |
| `self_negation_fails` | Theorem | ★ посылка о самоотрицании всякой функции с ними не выполняется |
| `reduces_from_id` | Lemma |  |
| `reduces_from_Omega` | Lemma |  |
| `not_both` | Lemma |  |
| `full_semantic_recursion_fails` | Theorem | ★ полная семантическая рекурсия невозможна |
| `waiting` | Fixpoint |  |
| `waits_without_bound` | Definition |  |
| `halts_by_mono` | Lemma |  |
| `waits_iff_never_halts` | Theorem |  |
| `no_program_decides_growth` | Theorem | ★ ни одна программа не решает, ждёт ли прогон без границы |
| `premise_check_capstone` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`two_axioms_decide`** - Аксиомы входят посылками, поэтому сам файл их не использует. _(classic, L4_witness)_
- **`no_program_decides_growth`** - Сведение к остановке программ языка WhileLanguage. _(undecidability)_

**Uniqueness - score 2 (methods).** Проверка выполнимости посылок записана теоремой: отделены теоремы о программах от следований о функциях.
> _Caveat:_ Факты классические; ценность — методическая.

---

## #2227 - `src/cs/DescriptionLength.v` - score 3 (new-framing)

**The length of the shortest description as a process from above**

- **Topic.** Few strings save c bits under any way of reading descriptions. For the programs of WhileLanguage stage s runs the first programs s steps each and takes the shortest that printed x: every stage is the length of a real description, the stages do not grow, and every description is counted at some stage. 'The shortest is longer than d' is a statement about all stages, and no program decides it.
- **Role.** Gives Chapter 17.6 the process behind 'K from above'.
- **Counts.** Qed 32 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, Compare_dec, List, Lia, Bool, FinFun; ToS: cs.WhileLanguage; ToS: foundation.RoleLimitLadder
- **E/R/R.** _Elements:_ строки; программы языка; стадии перебора _Roles:_ длина кратчайшего описания — предел-роль; описание — Element _Rules:_ описаний короче n меньше, чем строк длины n; ступень учитывает первые программы _P4:_ каждая ступень вычисляется; правило, называющее последнюю, решало бы сложность
- **Classical counterpart.** Kolmogorov complexity: incompressibility by counting, upper semicomputability — classical.
- **Tags.** Kolmogorov, description length, undecidability, role-limit
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (38):**

| name | kind | role |
|---|---|---|
| `strings` | Fixpoint |  |
| `shorter` | Fixpoint |  |
| `strings_in` | Lemma |  |
| `strings_length` | Lemma |  |
| `strings_nodup` | Lemma |  |
| `shorter_in` | Lemma |  |
| `shorter_length` | Lemma |  |
| `described_are_not_more` | Lemma |  |
| `described_strings_are_few` | Theorem |  |
| `few_strings_save_c_bits/not_every_string_is_shortened` | Theorem | ★ счёт: почти все строки почти несжимаемы |
| `same_string` | Definition |  |
| `same_string_spec` | Lemma |  |
| `some_string_is_not_shortened` | Theorem | ★ несжимаемая строка находится перебором |
| `no_code_shortens_every_string` | Theorem |  |
| `run` | Fixpoint |  |
| `run_sound` | Lemma |  |
| `run_more` | Lemma |  |
| `run_complete` | Lemma |  |
| `run_is_exec` | Theorem |  |
| `datas` | Fixpoint |  |
| `progs` | Fixpoint |  |
| `datas_all` | Lemma |  |
| `progs_all` | Lemma |  |
| `data_eq_dec` | Definition |  |
| `gives` | Definition |  |
| `gives_spec` | Lemma |  |
| `least` | Definition |  |
| `least_le` | Lemma |  |
| `least_in` | Lemma |  |
| `least_reached` | Lemma |  |
| `stage/stage_is_a_description/stage_does_not_grow/stage_reaches_every_description` | Fixpoint/Theorem | ★ процесс приближения сверху |
| `complex_iff_every_stage` | Theorem | ★ сложность — утверждение обо всех ступенях |
| `shortest` | Definition |  |
| `settled_is_shortest` | Lemma |  |
| `not_growing_settles` | Lemma |  |
| `shortest_description_settles/shortest_description_not_not` | Theorem | цена последней ступени — LPO; без посылок — двойное отрицание |
| `a_bound_for_settling_decides` | Theorem | ★ правило последней ступени решало бы сложность |
| `description_length_is_a_role_limit` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`a_bound_for_settling_decides`** - Сравнение с мерой информации: у lg погрешность ступени известна наперёд, здесь правило погрешности решает неразрешимое. _(modulus, undecidability)_
- **`description_length_is_a_role_limit`** - Три свойства процесса и WhileLanguage.no_program_decides_complexity. _(role-limit, Kolmogorov)_

**Uniqueness - score 3 (new-framing).** Две меры информации различены по процессу: погрешность энтропии известна, погрешность длины описания назвать нельзя.
> _Caveat:_ Факты классические; независимость от языка не заявлена.

---

## #2249 - `src/cs/UniversalWhileAndInvariance.v` - score 2 (methods)

**Explicit self-interpreter Univ, s-m-n theorem, Kleene's second recursion theorem, internal Tarski undefinability, Post's theorem, and Kolmogorov additive invariance in WhileLanguage**

- **Topic.** Lazy branching IfL, explicit stack-machine self-interpreter Univ : prog (univ_universal : exec Univ (N (code p) x) y <-> exec p x y), total specializer smn : prog (smn_spec), Kleene's second recursion theorem (kleene_second_recursion_univ, kleene_second_recursion_code), an internal Tarski-style theorem with no premises about the language (while_tarski_no_total_truth_prog), RE <> co-RE and Post's theorem via lockstep interleaving (diag_halts_is_re, complement_diag_halts_not_re, post_theorem), and Kolmogorov additive invariance (kolmogorov_invariance_univ, kolmogorov_invariance_code, universal_decoders_bi_invariant).
- **Role.** Closes the Kolmogorov machine-invariance horizon of Part XV Chapters 15.3 and 15.7 and internalizes self-interpretation, s-m-n, Kleene recursion, Tarski undefinability, and Post's theorem inside cs/WhileLanguage.v, with no premises about the language.
- **Counts.** Qed 47 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Lia, Wf_nat; ToS: cs.WhileLanguage
- **E/R/R.** _Elements:_ бинарные деревья data; программы языка WhileLanguage и их коды code p; кадры продолжений FEval, FAfterLeft, FCons и конфигурации стека; пары (декодер, код описания). _Roles:_ универсальный интерпретатор Univ; специализатор кодов smn; неподвижная точка трансформации кода kleene_fix; положительный и отрицательный полуразрешители в чередующем решателе Поста; универсальный декодер описаний. _Rules:_ ленивое ветвление IfL; пошаговый переход стековой машины univ_step; поочерёдная развёртка двух полуразрешителей в post_decider; аддитивная граница длины описания sz c <= sz d + C при переводе на универсальный декодер. _P4:_ самоинтерпретация, теорема Поста, неподвижная точка Клини и инвариантность длины описания построены явными конечными комбинаторами prog над индуктивной операционной семантикой exec за 0 аксиом (все 104 объявления замкнуты по Print Assumptions).
- **Classical counterpart.** Universal register/tree self-interpreters, Kleene's s-m-n parameterization theorem and second recursion theorem, Tarski's undefinability of truth inside a programming language, Post's theorem (decidable <-> RE and co-RE), and Solomonoff-Kolmogorov additive invariance across universal decoders (Kleene 1938/1952; Post 1944; Kolmogorov 1965) are classical computability theory. NEW: 0-axiom constructive formalization with no premises about the language, directly inside the 7-constructor binary-tree language of cs/WhileLanguage.v.
- **Tags.** self-interpreter, s-m-n, Kleene recursion, Post theorem, description length, WhileLanguage, methods
- **Notes.** Создан Carbon (передача «часть-15-второй-проход», заморожена 18.12.2026); принят аудитом 18.12.2026: прочитаны все определения и формулировки, файл пересобран в принятой сборке, все 104 объявлений Closed under the global context, coqchk пройден. При приёмке в шапке файла сужено: строка о теореме Поста дополнена словами о поточечной определённости в её формулировке. Код не менялся. Поля caveat, tags и разборы главных теорем написаны при приёмке (Claude Fable 5.2).

**Lemmas (104):**

| name | kind | role |
|---|---|---|
| `Guard` | Definition | ленивый комбинатор охраны на паре (флаг, состояние) в WhileLanguage |
| `guard_L` | Lemma | выполнение Guard без запуска тела при флаге L |
| `tl_inv` | Lemma | лемма обращения выполнения инструкции Tl |
| `guard_L_inv` | Lemma | обращение выполнения Guard при флаге L |
| `guard_nonL` | Lemma | однократное выполнение тела под Guard при непустом флаге |
| `guard_nonL_inv` | Lemma | обращение выполнения Guard при непустом флаге |
| `IfL` | Definition | ленивое ветвление IfL без преждевременного вычисления невыбранной ветви |
| `ifL_true` | Lemma | семантика IfL при истинном результате селектора (равном L) |
| `ifL_false` | Lemma | семантика IfL при непустом результате селектора |
| `ifL_inv` | Lemma | полное обращение вычисления ленивого ветвления IfL |
| `total_prog` | Definition | предикат тотальности программы WhileLanguage на всех деревьях data |
| `total_id` | Lemma | тотальность тождественной программы Id |
| `total_hd` | Lemma | тотальность проекции головы Hd |
| `total_tl` | Lemma | тотальность проекции хвоста Tl |
| `total_quote` | Lemma | тотальность константной программы Quote d |
| `total_fork` | Lemma | сохранение тотальности бинарным конструктором Fork |
| `total_seq` | Lemma | сохранение тотальности последовательной композицией Seq |
| `total_ifL` | Lemma | сохранение тотальности ленивым ветвлением IfL при тотальных компонентах |
| `f_eval_d` | Definition | код тега кадра вычисления подпрограммы в стеке интерпретатора |
| `f_after_left_d` | Definition | код тега кадра ожидания правой ветви Fork после вычисления левой |
| `f_cons_d` | Definition | код тега кадра сборки пары N vL vR в стеке интерпретатора |
| `p_ktop` | Definition | проектор верхнего кадра стека продолжений в состоянии Univ |
| `p_krest` | Definition | проектор хвоста стека продолжений в состоянии Univ |
| `p_vs` | Definition | проектор стека значений в состоянии Univ |
| `p_v0` | Definition | проектор верхнего значения стека значений Univ |
| `p_vrest` | Definition | проектор хвоста стека значений после снятия верхнего элемента |
| `p_v1` | Definition | проектор второго сверху значения стека значений Univ |
| `p_vrest2` | Definition | проектор остатка стека значений после снятия двух элементов |
| `p_c` | Definition | проектор кода подпрограммы из верхнего кадра стека Univ |
| `p_ctag` | Definition | проектор синтаксического тега инструкции из кода подпрограммы |
| `p_cpay` | Definition | проектор полезной нагрузки инструкции из кода подпрограммы |
| `mk_feval` | Definition | конструктор закодированного кадра вычисления FEval в языке WhileLanguage |
| `mk_fafter` | Definition | конструктор закодированного кадра FAfterLeft в языке WhileLanguage |
| `step_id` | Definition | микрошаг интерпретатора Univ для инструкции Id |
| `step_hd` | Definition | микрошаг интерпретатора Univ для инструкции Hd |
| `step_tl` | Definition | микрошаг интерпретатора Univ для инструкции Tl |
| `step_quote` | Definition | микрошаг интерпретатора Univ для инструкции Quote |
| `step_fork` | Definition | микрошаг интерпретатора Univ для разветвления Fork на два кадра стека |
| `step_seq` | Definition | микрошаг интерпретатора Univ для последовательной композиции Seq |
| `step_while` | Definition | микрошаг интерпретатора Univ для развёртки цикла While |
| `step_eval_leaf` | Definition | обработка листовых инструкций (Id, Hd, Tl) в кадре FEval |
| `p_r` | Definition | проектор второй подпрограммы из полезной нагрузки составной инструкции |
| `step_eval_compound` | Definition | диспетчеризация составных инструкций (Quote, Fork, Seq, While) в кадре FEval |
| `step_eval` | Definition | полный шаг диспетчеризации кадра вычисления FEval |
| `step_after_left` | Definition | микрошаг перехода от вычисленной левой ветви Fork к правой ветви |
| `step_cons` | Definition | микрошаг склейки результатов двух ветвей Fork в узел N |
| `univ_step` | Definition | тотальная программа одного шага стековой виртуальной машины Univ |
| `univ_init` | Definition | программа инициализации стековой конфигурации интерпретатора Univ по паре (code p, x) |
| `Univ` | Definition | самоинтерпретатор WhileLanguage, исполняющий произвольный код программы на входе |
| `univ_step_total` | Lemma | тотальность программы одного шага стековой машины univ_step |
| `frame` | Inductive | индуктивный тип кадров стека продолжений (FEval, FAfterLeft, FCons) |
| `enc_frame` | Definition | кодирование кадра продолжения frame в бинарное дерево data |
| `enc_k` | Fixpoint | кодирование списка кадров стека продолжений и стека значений в конфигурацию data |
| `univ_init_exec` | Lemma | корректность инициализации стековой конфигурации программой univ_init |
| `univ_step_feval` | Lemma | совпадение шага univ_step на кадре FEval с операционной семантикой всех 7 конструкторов prog |
| `univ_step_fafter` | Lemma | корректность шага univ_step на кадре FAfterLeft |
| `univ_step_fcons` | Lemma | корректность шага univ_step на кадре FCons |
| `exec_to_univ_loop` | Lemma | прямая симуляция любого вывода exec p x y конечной цепочкой шагов цикла While univ_step |
| `loop_n` | Inductive | индексированное числом итераций отношение выполнения цикла While |
| `while_iff_loop_n` | Lemma | эквивалентность завершения While p и существования конечного числа итераций loop_n |
| `eval_frame_sound` | Lemma | обратная корректность стекового цикла Univ по индукции по числу шагов loop_n |
| `univ_universal` | Theorem | теорема универсальности: exec Univ (N (code p) x) y <-> exec p x y для всех p, x, y |
| `univ_halts_iff` | Corollary | эквивалентность остановки самоинтерпретатора Univ на (code p, x) и остановки p на x |
| `halts_iff_univ_loop_n` | Lemma | характеризация остановки p на x через конечный номер итерации стека Univ |
| `specialize` | Definition | синтаксическая специализация программы p фиксированным левым аргументом a |
| `specialize_spec` | Lemma | семантическая корректность специализации: exec (specialize p a) x y <-> exec p (N a x) y |
| `smn` | Definition | тотальная программа WhileLanguage, вычисляющая код специализированной программы (теорема s-m-n) |
| `smn_spec` | Theorem | теорема s-m-n для WhileLanguage: тотальная программа smn строит code (specialize p a) |
| `kleene_body` | Definition | вспомогательная программа самоподстановки для второй теоремы Клини о рекурсии |
| `kleene_fix` | Definition | конструкция неподвижной точки программы трансформации кода f |
| `kleene_second_recursion_univ` | Theorem | вторая теорема Клини о рекурсии в универсальной форме через Univ |
| `kleene_second_recursion_code` | Theorem | вторая теорема Клини о рекурсии для любого тотального преобразователя кодов f |
| `ProgTrue` | Definition | семантический предикат истинности кода программы (возврат значения tt_ на пустом входе L) |
| `inst_prog` | Definition | подстановка кода программы в качестве собственного аргумента |
| `self_inst_code` | Definition | тотальная программа построения кода самоприменённой программы |
| `self_inst_code_spec` | Lemma | корректность вычисления code (inst_prog c) программой self_inst_code |
| `is_total_pred_prog` | Definition | предикат тотальной булевой программы-классификатора в WhileLanguage |
| `while_tarski_no_total_truth_prog` | Theorem | внутренняя теорема Тарского для WhileLanguage: ни одна тотальная программа не выражает ProgTrue |
| `re_data` | Definition | определение рекурсивно-перечислимого предиката над деревьями data через остановку программы |
| `decidable_data` | Definition | определение разрешимого предиката над деревьями data через тотальную булеву программу |
| `DiagHalts` | Definition | диагональное множество кодов программ, останавливающихся на собственном входе |
| `diag_halts_on_code` | Lemma | характеризация принадлежности code p диагональному множеству DiagHalts |
| `diag_halts_is_re` | Theorem | рекурсивная перечислимость диагонального множества остановки DiagHalts (через Univ) |
| `complement_diag_halts_not_re` | Theorem | дополнение к DiagHalts не является рекурсивно-перечислимым |
| `re_neq_co_re` | Corollary | строгое отделение класса RE от co-RE внутри WhileLanguage |
| `decidable_implies_re` | Lemma | всякий разрешимый предикат над data рекурсивно-перечислим |
| `decidable_complement` | Lemma | замкнутость разрешимых предикатов над data относительно дополнения |
| `decidable_strictly_inside_re` | Corollary | строгое включение класса разрешимых предикатов в класс рекурсивно-перечислимых |
| `post_s1` | Definition | проектор первой полуразрешающей конфигурации в чередующем решателе Поста |
| `post_s2` | Definition | проектор второй полуразрешающей конфигурации в чередующем решателе Поста |
| `post_body` | Definition | тело цикла пошагового чередования двух стековых машин Univ для теоремы Поста |
| `mk_init_for` | Definition | начальная упаковка кода полуразрешителя и входа в стековую конфигурацию Univ |
| `post_decider` | Definition | программа-решатель Поста, чередующая шаги положительного и отрицательного полуразрешителей |
| `mk_init_for_exec` | Lemma | корректность подготовки начальной конфигурации mk_init_for |
| `post_loop_yes` | Lemma | завершение чередующего цикла Поста с ответом tt_ при остановке положительного полуразрешителя |
| `post_loop_no` | Lemma | завершение чередующего цикла Поста с ответом ff_ при остановке отрицательного полуразрешителя |
| `post_theorem` | Theorem | теорема Поста для WhileLanguage: предикат разрешим тогда и только тогда, когда он и его дополнение лежат в RE |
| `desc_by` | Definition | отношение описания объекта x кодом d относительно программы-декодера D |
| `kolmogorov_invariance_univ` | Theorem | аддитивная инвариантность колмогоровской длины описания относительно универсального декодера Univ |
| `empty_input_desc` | Definition | преобразование пары (код программы, вход) в замкнутую программу без входа |
| `kolmogorov_invariance_code` | Theorem | аддитивная инвариантность длины описания в модели программ на пустом входе L |
| `is_universal_decoder` | Definition | определение универсального декодера, симулирующего любой другой декодер с аддитивной константой |
| `univ_is_universal_decoder` | Theorem | доказательство универсальности самоинтерпретатора Univ как декодера описаний |
| `universal_decoders_bi_invariant` | Theorem | двусторонняя аддитивная эквивалентность длин описаний между любыми двумя универсальными декодерами |

**Key lemmas (deep):**

- **`univ_universal`** - Одна программа Univ на паре (код p, вход x) выдаёт y тогда и только тогда, когда p на x выдаёт y: exec Univ (N (code p) x) y <-> exec p x y. Посылок нет. _(self-interpreter, universal)_
- **`kleene_second_recursion_code`** - Если программа t каждый код программы переводит в код программы, то найдутся e и q: t переводит код e в код q, а e и q ведут себя одинаково (same e q). Форма Роджерса второй теоремы Клини. _(Kleene recursion, fixed point)_
- **`post_theorem`** - Q разрешим тогда и только тогда, когда Q полуразрешим, отрицание Q полуразрешимо и для каждого x верно Q x или его отрицание. Поточечная определённость — часть формулировки. _(Post theorem, decidability)_
- **`while_tarski_no_total_truth_prog`** - Нет тотальной программы-предиката Tr, которая на коде S выдаёт истину ровно тогда, когда S на пустом входе выдаёт истину. Посылок о языке нет. _(Tarski, diagonal)_
- **`universal_decoders_bi_invariant`** - Для двух универсальных декодеров есть одна константа C: описание размера не больше k у одного даёт описание размера не больше k + C у другого, в обе стороны. Утверждение о верхних оценках длины описания. _(description length, invariance)_

**Uniqueness - score 2 (methods).** Новое в корпусе: построен явный самоинтерпретатор Univ (без посылок о языке) внутри семиконструкторного языка бинарных деревьев WhileLanguage.v и на нём за 0 аксиом доказаны теорема s-m-n, вторая теорема Клини о рекурсии, внутренняя неопределимость истины по Тарскому, теорема Поста (при поточечной определённости предиката) и аддитивная инвариантность длины описания между декодерами языка.
> _Caveat:_ Всё содержание классическое (Клини, Пост, Тарский, Соломонов — Колмогоров). В формулировке post_theorem справа стоят три условия: полуразрешимость Q, полуразрешимость отрицания и поточечная определённость (forall x, Q x \/ ~ Q x); третье нужно, чтобы чередование двух полуразрешителей остановилось. while_tarski_no_total_truth_prog — диагональ для предиката ProgTrue S := exec S L tt_ («программа S на пустом входе выдаёт истину»); это вариант теоремы Тарского для программ языка, не теорема о формальной арифметике. Инвариантность доказана для верхних оценок длины описания desc_by D x k («есть описание размера не больше k»); сама наименьшая длина K как функция не определена. Декодеры — программы того же языка. Все 104 объявления замкнуты по Print Assumptions.

---

## #2250 - `src/cs/TypeInferenceDecidable.v` - score 2 (methods)

**Church-style completeness, lambda-capable annotated pipeline termination, Robinson MGU unification, and decidable Curry-style typability and typing for ToS-Lang**

- **Topic.** Bidirectional completeness of Church-style typecheck_ann (expr_has_type_iff_ann) and end-to-end termination of safe_eval_ann including lambdas (safe_eval_ann_terminates_to_finished); verified first-order Robinson unification with occurs-check (unify_sound, unify_mgu, unify_complete); constraint generation and Curry-style type inference and checking for unannotated Expr (infer_type_iff, check_type_iff, typability_decidable, curry_typability_element_drawn).
- **Role.** Clarifies and completes Part XV Chapter 15.5 by bridging TypeChecker.typecheck (which returns None on bare ELam) and TypeChecker.typecheck_ann with decidable Curry-style type inference and checking over unannotated ToS-Lang expressions.
- **Counts.** Qed 48 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Bool, Lia; ToS: TheoryOfSystems_Core_ERR, UniversePolymorphism; ToS: Expressions, Reduction, Typing_Expr, SubjectReduction, Progress, TypeSafety, TypeChecker, Evaluator, TypedTermination; ToS: cs.BoundaryDecidability
- **E/R/R.** _Elements:_ неаннотированные выражения Expr и аннотированные по Чёрчу выражения ExprAnn языка ToS-Lang; схемы типов STy с типовыми переменными; списки уравнений ограничений и подстановки Sub. _Roles:_ конкретный тип Ty как допустимая роль выражения; наиболее общий унификатор (MGU) системы ограничений; выведенный тип infer_type как канонический свидетель типизируемости. _Rules:_ аннотированная проверка typecheck_ann; структурная декомпозиция уравнений и элиминация переменных с проверкой occurs-check в алгоритме унификации unify; генерация ограничений infer_cs по синтаксису Expr. _P4:_ проверка и вывод типов сведены к конечным структурно-рекурсивным процедурам по числу конструкторов и числу активных переменных без аксиом (все 73 объявления замкнуты по Print Assumptions), превращая типизируемость по Чёрчу и по Карри в разрешимые ElementDrawn-критерии.
- **Classical counterpart.** Bidirectional completeness of Church-annotated simply-typed lambda checking, Robinson's first-order unification algorithm with occurs-check and most general unifiers (Robinson 1965), and Hindley-Milner monomorphic principal-type inference deciding Curry-style typability (Hindley 1969) are classical type theory. NEW: 0-axiom constructive formalization over the full 12-constructor ToS-Lang (Expressions.v / Typing_Expr.v / TypeChecker.v / Evaluator.v), closing the bare-ELam limitation of TypeChecker.typecheck.
- **Tags.** type inference, unification, Curry typing, Church typing, decidability, ToS-Lang, methods
- **Notes.** Создан Carbon (передача «часть-15-второй-проход», заморожена 18.12.2026); принят аудитом 18.12.2026: прочитаны все определения и формулировки, файл пересобран в принятой сборке, все 73 объявлений Closed under the global context, coqchk пройден. При приёмке в шапке файла сужено: слова «principal-type» в заголовке и в двух комментариях заменены на «typability» и «completeness»: теорема о главном типе не сформулирована. Код не менялся. Поля caveat, tags и разборы главных теорем написаны при приёмке (Claude Fable 5.2).

**Lemmas (73):**

| name | kind | role |
|---|---|---|
| `safe_eval_rejects_all_lambdas` | Lemma | фиксация ограничения базового safe_eval: всякая неаннотированная лямбда-абстракция отклоняется |
| `typecheck_ann_complete` | Theorem | полнота аннотированной проверки типов по Чёрчу: всякий вывод expr_has_type поднимается до ExprAnn |
| `expr_has_type_iff_ann` | Theorem | двусторонняя характеризация типизируемости Expr через стирание аннотаций и typecheck_ann |
| `church_typability_element_drawn` | Theorem | Element-разрешимость типизируемости аннотированных термов по Чёрчу |
| `safe_eval_ann_terminates_to_finished` | Theorem | полная завершаемость конвейера safe_eval_ann до значения или благонамеренного тупика (включая лямбда-термы) |
| `STy` | Inductive | индуктивный тип схем типов с переменными унификации для вывода типов по Карри |
| `sty_of_ty` | Fixpoint | вложение конкретных типов Ty в схемы типов STy без переменных |
| `eval_sty` | Fixpoint | оценка схемы типа STy при заданной подстановке конкретных типов |
| `eval_sty_of_ty` | Lemma | инвариантность вложенного конкретного типа sty_of_ty относительно оценки подстановкой |
| `occurs` | Fixpoint | проверка вхождения типовой переменной в схему типа (occurs-check алгоритма Робинсона) |
| `occurs_sty_of_ty` | Lemma | отсутствие типовых переменных во вложении конкретного типа sty_of_ty |
| `occurs_size_bound` | Lemma | нижняя оценка размера конкретного типа при вхождении переменной в схему |
| `occurs_strict_impossible` | Lemma | неразрешимость уравнения унификации при строгом собственном вхождении переменной (occurs-check) |
| `apply_one` | Fixpoint | элементарная подстановка схемы типа вместо одной типовой переменной |
| `Sub` | Definition | тип конечных последовательностей элементарных типовых подстановок |
| `apply_sub` | Fixpoint | последовательное применение композиции подстановок Sub к схеме типа |
| `eval_apply_one_comp` | Lemma | композиционный закон оценки схемы после элементарной подстановки apply_one |
| `eval_sub_eq` | Lemma | существование эквивалентного означивания переменных после применения составной подстановки Sub |
| `apply_one_cs` | Definition | применение элементарной подстановки ко всему списку уравнений ограничений |
| `satisfies` | Definition | предикат выполнимости системы типовых уравнений на означивании переменных |
| `eval_apply_one_eq` | Lemma | тождество оценки переменной и подставленной схемы при согласованном означивании |
| `eval_upd_not_occurs` | Lemma | независимость оценки схемы от изменения переменной, не входящей в неё |
| `eval_upd_apply_one` | Lemma | согласование точечного обновления означивания с подстановкой apply_one при отсутствии самовхождения |
| `satisfies_apply_one_fwd` | Lemma | сохранение выполнимости ограничений при элиминации переменной подстановкой |
| `satisfies_apply_one_bwd` | Lemma | восстановление решения исходной системы ограничений из решения после элиминации переменной |
| `vars_sty` | Fixpoint | список всех типовых переменных, встречающихся в схеме STy |
| `vars_cs` | Fixpoint | список всех типовых переменных системы уравнений ограничений |
| `in_vars_iff_occurs` | Lemma | эквивалентность принадлежности списку vars_sty и булевой проверки occurs |
| `vars_apply_one_subset` | Lemma | исключение элиминируемой переменной из множества переменных схемы после apply_one |
| `vars_cs_apply_one_subset` | Lemma | строгое сужение множества активных переменных системы ограничений при шаге элиминации |
| `sty_nodes` | Fixpoint | структурный размер схемы типа по числу конструкторов для меры завершения декомпозиции |
| `decomp_measure` | Fixpoint | суммарный структурный вес списка ограничений для рекурсии декомпозиции |
| `DecompRes` | Inductive | результат фазы структурной декомпозиции ограничений (успех, шаг элиминации переменной или конфликт) |
| `decomp` | Fixpoint | терминирующая структурная декомпозиция конструкторов типов в системе уравнений |
| `decomp_full` | Definition | полный запуск фазы декомпозиции ограничений с достаточным запасом по мере decomp_measure |
| `is_nonvar_false` | Lemma | характеризация схем типов, являющихся чистыми типовыми переменными |
| `decomp_spec` | Lemma | полная спецификация корректности и сохранения множества решений фазы декомпозиции decomp |
| `unify_loop` | Fixpoint | итеративный цикл унификации первого порядка, убывающий по числу различных переменных |
| `unify` | Definition | полный алгоритм унификации Робинсона первого порядка с проверкой occurs-check |
| `remove_nodup_length_lt` | Lemma | строгое убывание длины списка без повторений при удалении присутствующего элемента |
| `remove_NoDup` | Lemma | сохранение инварианта отсутствия дубликатов NoDup при удалении переменной |
| `unify_loop_spec` | Lemma | инвариант корректности, полноты и наиболее общего унификатора для цикла unify_loop |
| `unify_sound` | Theorem | корректность унификации: при unify cs = Some sub всякая оценка после apply_sub решает систему cs |
| `unify_mgu` | Theorem | свойство наиболее общего унификатора (MGU): всякое решение cs факторизуется через найденную подстановку sub |
| `unify_complete` | Theorem | полнота унификации: всякая выполнимая система ограничений cs успешно унифицируется |
| `unify_iff_satisfiable` | Corollary | разрешающая эквивалентность успешности unify и существования решения системы ограничений |
| `infer_cs` | Fixpoint | генератор типовых ограничений и свежих переменных по неаннотированному выражению Expr |
| `satisfies_app` | Lemma | расщепление выполнимости конкатенации двух списков типовых ограничений |
| `infer_cs_sound` | Lemma | корректность генерации ограничений: любое решение системы infer_cs даёт вывод expr_has_type |
| `vars_below` | Definition | инвариант ограниченности индексов всех типовых переменных схемы порогом n |
| `ctx_vars_below` | Definition | инвариант ограниченности индексов типовых переменных контекста порогом n |
| `cs_vars_below` | Definition | инвариант ограниченности индексов переменных системы ограничений порогом n |
| `eval_sty_ext_below` | Lemma | независимость оценки схемы типа от значений переменных выше порога n |
| `satisfies_ext_below` | Lemma | независимость выполнимости ограничений от значений переменных выше порога n |
| `forall_nth_error` | Lemma | перенос списочного инварианта Forall на выборку элемента по индексу nth_error |
| `infer_cs_vars` | Lemma | монотонность счётчика свежих переменных и локализация индексов переменных в infer_cs |
| `map_eval_ext_ctx` | Lemma | совпадение оценённых типовых контекстов на совпадающих ниже порога означиваниях |
| `infer_cs_complete` | Lemma | полнота генерации ограничений: всякий вывод expr_has_type продолжается на свежие переменные infer_cs |
| `default_val` | Definition | каноническое означивание оставшихся свободных типовых переменных базовым типом TyNat |
| `infer_type` | Definition | алгоритм вывода главного (конкретизированного) типа неаннотированного терма Expr в контексте Gamma |
| `check_type` | Definition | алгоритм разрешающей проверки суждения expr_has_type Gamma e T для заданного типа T |
| `sty_of_ty_no_vars` | Lemma | нулевой порог типовых переменных для схемы конкретного типа sty_of_ty |
| `ctx_sty_of_ty_below_0` | Lemma | нулевой порог типовых переменных для контекста из конкретных типов |
| `map_eval_sty_of_ty` | Lemma | восстановление исходного контекста Gamma при оценке вложенных конкретных типов |
| `infer_type_sound` | Theorem | корректность вывода типов: infer_type Gamma e = Some T влечёт expr_has_type Gamma e T |
| `infer_type_iff` | Theorem | полная характеризация типизируемости неаннотированного терма через успех infer_type |
| `check_type_iff` | Theorem | эквивалентность булевой проверки check_type Gamma e T = true и выводимости expr_has_type Gamma e T |
| `typability_decidable` | Theorem | конструктивная разрешимость типизируемости произвольного неаннотированного выражения ToS-Lang |
| `curry_typability_element_drawn` | Theorem | Element-нарисованность предиката типизируемости по Карри в смысле BoundaryDecidability |
| `curry_typing_element_drawn` | Theorem | Element-нарисованность трёхместного отношения типизации expr_has_type Gamma e T |
| `infer_unannotated_id` | Example | вычислительный пример: автоматический вывод типа для неаннотированного тождественного лямбда-терма |
| `infer_self_apply_rejected` | Example | вычислительный пример: отбраковка самоприменения x x проверкой occurs-check |
| `infer_omega_rejected` | Example | вычислительный пример: отбраковка расходящегося терма Омега алгоритмом вывода типов |

**Key lemmas (deep):**

- **`expr_has_type_iff_ann`** - Выражение e имеет тип T в контексте Gamma тогда и только тогда, когда есть аннотированное выражение, стирание которого даёт e и которое проверка typecheck_ann принимает с типом T. _(Church typing, completeness)_
- **`safe_eval_ann_terminates_to_finished`** - Если typecheck_ann принимает замкнутое аннотированное выражение с типом T, то есть законченное значение r типа T и бюджет n, начиная с которого safe_eval_ann выдаёт r при любом большем бюджете. Лямбда-абстракции включены. _(termination, fuel)_
- **`unify_mgu`** - Если unify вернул подстановку sub, то всякое решение g системы уравнений не меняет значение схемы после применения sub: всякое решение проходит через найденный унификатор. _(unification, MGU)_
- **`infer_type_iff`** - Вывод типа успешен тогда и только тогда, когда у неаннотированного выражения есть тип. Это типизируемость, не теорема о главном типе. _(type inference, typability)_
- **`check_type_iff`** - check_type Gamma e T = true тогда и только тогда, когда e имеет тип T в Gamma: решается каждое суждение о типе по Карри. _(Curry typing, decidability)_

**Uniqueness - score 2 (methods).** Новое в корпусе: для двенадцатиконструкторного языка ToS-Lang (включающего системные операторы ESystem, EElem, EObserve, EResolve, ELayerProject) доказана полнота аннотированной проверки по Чёрчу и построен верифицированный за 0 аксиом алгоритм унификации Робинсона и вывода типов по Карри, разрешающий expr_has_type на неаннотированных лямбда-термах.
> _Caveat:_ Унификация Робинсона и вывод типов Хиндли классические. Теорема о главном типе («всякий тип терма — пример выведенной схемы») отдельным утверждением не сформулирована: доказано, что вывод успешен тогда и только тогда, когда терм типизируем (infer_type_iff), и что check_type решает каждое суждение Gamma |- e : T (check_type_iff). infer_type возвращает один конкретный тип: оставшиеся типовые переменные замещены типом TyNat. Типы простые, схем с кванторами нет. Все 73 объявления замкнуты по Print Assumptions.

---

## #2251 - `src/cs/KleeneRegexChomskyFull.v` - score 2 (methods)

**Rabin-Scott subset construction, full Kleene theorem, CNF and Bar-Hillel CFL pumping lemma, decidability of noncontracting grammars and their compilation to WhileLanguage, and the strict four-rung Chomsky hierarchy**

- **Topic.** Correctness of Automata.dfa_complement (dfa_complement_accepts) and NFA <-> DFA subset construction (nfa_to_dfa_accepts, nfa_iff_regular_recognized); bidirectional Kleene theorem (regex_iff_regular_recognized); epsilon/unit elimination, CNF parse trees, and Bar-Hillel pumping (cfl_pumping_lemma); noncontracting CSGs, ElementDrawn decidability (csg_decide_iff, context_sensitive_element_drawn), witness {0^n 1 0^n 1 0^n} separating CF from CS, compilation of every CSG into a total WhileLanguage decider (context_sensitive_is_while_decidable_bool), and strict 4-rung hierarchy (chomsky_four_rungs_strict).
- **Role.** Closes the explicit formalization horizons of Part XV Chapter 15.2 (NFA semantics, Kleene equivalence RegExp <-> DFA, and the upper Chomsky rungs CF < CS < RE) as a single 0-axiom memory gradient ending at WhileLanguage halting.
- **Counts.** Qed 163 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Bool, Lia; ToS: stdlib.Automata; ToS: cs.BoundaryDecidability, cs.RegularElementFloor, cs.PumpingRoleLimit, cs.PumpingPigeonhole, cs.ChomskyHierarchy, cs.ContextFreeLanguages; ToS: cs.WhileLanguage, cs.UniversalWhileAndInvariance
- **E/R/R.** _Elements:_ булевы векторы подмножеств BVec k; регулярные выражения RegExp; конечные КС-грамматики NatCFG и бинарные деревья разбора PTree в нормальной форме Хомского; неукорачивающие грамматики CSGrammar и сентенциальные формы длины <= \|w\|; битовые коды программ WhileLanguage. _Roles:_ конечная память 2^k в конструкции подмножеств; магазинная рекурсия дерева разбора CNF; линейно ограниченное пространство конфигураций длины <= \|w\| (Element-разрешимый КЗ-ярус); неограниченный поиск остановки в классе re_bool_lang (role-limit-верх лестницы). _Rules:_ детерминизация НКА nfa_to_dfa; динамическое программирование путей Мак-Нотона — Ямады kleene_re; нормализация КС-грамматик в CNF и хирургия древесных контекстов PTCtx; поиск в ширину по формам длины <= \|w\| и его компиляция в программу csg_decider_prog. _P4:_ все четыре ступени иерархии Хомского и три строгих разделения между ними доказаны конструктивно за 0 аксиом (все 314 объявлений замкнуты по Print Assumptions): первые три яруса финитизируемы конечной памятью, стеком и линейной границей длины, тогда как четвёртый отделён диагональным языком остановки DiagHaltsBits.
- **Classical counterpart.** Rabin-Scott NFA-to-DFA subset construction (1959), Kleene's equivalence between regular expressions and finite automata via McNaughton-Yamada dynamic programming (Kleene 1956; McNaughton-Yamada 1960), Chomsky normal form and the Bar-Hillel uvwxy pumping lemma for context-free languages (1961), Kuroda/Chomsky decidability of noncontracting context-sensitive grammars, and the strict four-level Chomsky hierarchy Reg < CF < CS < RE (Chomsky 1959) are classical formal language theory. NEW: one 0-axiom constructive formalization connecting Automata.v, RegularElementFloor.v, ContextFreeLanguages.v, and WhileLanguage.v.
- **Tags.** automata, subset construction, Kleene theorem, pumping lemma, Chomsky hierarchy, context-sensitive, methods
- **Notes.** Создан Carbon (передача «часть-15-второй-проход», заморожена 18.12.2026); принят аудитом 18.12.2026: прочитаны все определения и формулировки, файл пересобран в принятой сборке, все 314 объявлений Closed under the global context, coqchk пройден. Поля caveat, tags и разборы главных теорем написаны при приёмке (Claude Fable 5.2).

**Lemmas (314):**

| name | kind | role |
|---|---|---|
| `in_bool` | Definition | булева проверка принадлежности элемента списку по разрешимому равенству |
| `in_bool_iff` | Lemma | эквивалентность in_bool = true и предиката принадлежности In |
| `add_unique_gen` | Definition | добавление новых кандидатов в список без создания дубликатов |
| `add_unique_gen_spec` | Lemma | сохранение NoDup, объединения элементов и неубывания длины в add_unique_gen |
| `fin_closure_loop` | Fixpoint | итеративный поиск наименьшей неподвижной точки в конечном универсуме по запасу мощности |
| `fin_closure` | Definition | конструктивное транзитивное замыкание в конечном универсуме |
| `fin_closure_spec` | Lemma | корректность, индуктивная замкнутость и стационарность конечного замыкания fin_closure |
| `in_accept_iff` | Lemma | характеризация принимающих состояний конечного автомата |
| `dfa_complement_accepts` | Theorem | корректность дополнения ДКА dfa_complement из Automata.v на всех достижимых в пределах границы словах |
| `dfa_run_bounded` | Lemma | сохранение границы номеров состояний вдоль прогона корректного ДКА |
| `BVec` | Fixpoint | тип булевых векторов фиксированной длины k (подмножеств {0..k-1}) |
| `bvec_eq_dec` | Lemma | разрешимость равенства булевых векторов фиксированной длины |
| `all_bvecs` | Fixpoint | полный перечень всех 2^k булевых векторов длины k |
| `all_bvecs_complete` | Lemma | полнота перечисления all_bvecs для любого вектора из BVec k |
| `subset_of_list` | Fixpoint | характеристический булев вектор подмножества состояний НКА по списку |
| `list_of_subset` | Fixpoint | восстановление отсортированного списка состояний по булеву вектору BVec k |
| `subset_to_in` | Lemma | корректность чтения бита характеристического вектора подмножества |
| `in_to_subset` | Lemma | полнота записи элемента списка в характеристический булев вектор |
| `subset_roundtrip_iff` | Lemma | эквивалентность принадлежности списку состояний и восстановленному подмножеству list_of_subset |
| `index_bvec` | Fixpoint | биективное двоичное кодирование булева вектора BVec k натуральным числом < 2^k |
| `bvec_of_nat` | Fixpoint | обратное декодирование натурального номера < 2^k в булев вектор BVec k |
| `pow2_pos` | Lemma | строгая положительность степени двойки 2^k |
| `index_bvec_lt` | Lemma | оценка кода булева вектора сверху величиной 2^k |
| `bvec_of_index` | Lemma | левая обратимость двоичного кодирования булевых векторов |
| `nfa_enum` | Definition | перечисление всех состояний НКА в диапазоне 0..k-1 |
| `encode_nat_subset` | Definition | кодирование списка состояний НКА номером подмножества < 2^k |
| `decode_nat_subset` | Definition | декодирование номера подмножества в список активных состояний НКА |
| `decode_encode_nat_subset` | Lemma | сохранение множества состояний < k при кодировании и декодировании подмножества |
| `decode_nat_subset_bounded` | Lemma | ограниченность всех декодированных состояний границей k |
| `nfa_to_dfa` | Definition | конструкция подмножеств Рабина — Скотта, переводящая НКА с k состояниями в ДКА с 2^k состояниями |
| `nfa_well_formed` | Definition | условие корректности переходов и стартовых состояний НКА внутри диапазона 0..k-1 |
| `nfa_to_dfa_run_inv` | Lemma | инвариант совпадения состояния построенного ДКА с множеством достижимых состояний НКА вдоль слова |
| `nfa_to_dfa_accepts` | Theorem | теорема Рабина — Скотта: построенный ДКА nfa_to_dfa принимает те и только те слова, что и исходный НКА |
| `nfa_fold` | Definition | итеративный шаг перехода множества активных состояний абстрактного конечного НКА |
| `nfa_fold_app` | Lemma | композиционность множества достижимых состояний НКА на конкатенации слов |
| `nfa_recognized` | Definition | класс языков, распознаваемых недетерминированным конечным автоматом над конечным типом состояний |
| `nfa_to_regular_recognized` | Lemma | включение языков конечных НКА в класс regular_recognized через конструкцию подмножеств |
| `regular_to_nfa_recognized` | Lemma | вложение всякого ДКА-распознаваемого языка в класс языков конечных НКА |
| `nfa_iff_regular_recognized` | Theorem | полная двусторонняя эквивалентность распознаваемости конечным НКА и ДКА (nfa_recognized <-> regular_recognized) |
| `RegExp` | Inductive | индуктивный синтаксис регулярных выражений над произвольным алфавитом |
| `re_matches` | Inductive | индуктивная семантика сопоставления слова регулярному выражению |
| `unit_eq_dec` | Lemma | разрешимость равенства на одноэлементном типе unit |
| `opt_eq_dec` | Lemma | перенос разрешимого равенства с типа Q на option Q |
| `sum_eq_dec` | Lemma | перенос разрешимого равенства на дизъюнктную сумму типов Q1 + Q2 |
| `regular_empty` | Lemma | регулярность пустого языка (конструкция ДКА для RE_Empty) |
| `regular_eps` | Lemma | регулярность языка из пустого слова (конструкция ДКА для RE_Eps) |
| `regular_char` | Lemma | регулярность однобуквенного языка (конструкция ДКА для RE_Char) |
| `regular_concat` | Lemma | замкнутость regular_recognized относительно конкатенации языков (через НКА-склейку и подмножества) |
| `star_pred` | Inductive | индуктивный предикат итерации Клини произвольного языкового предиката |
| `star_pred_app` | Lemma | замкнутость итерации Клини star_pred относительно конкатенации слов |
| `star_pred_last` | Lemma | разложение непустого слова из star_pred с выделением последнего непустого множителя |
| `regular_star` | Lemma | замкнутость regular_recognized относительно звезды Клини |
| `regular_ext` | Lemma | экстенсиональная инвариантность класса regular_recognized при поточечной эквивалентности языков |
| `regex_to_regular_recognized` | Theorem | первая половина теоремы Клини: всякое регулярное выражение распознаётся конечным автоматом |
| `kleene_path` | Fixpoint | предикат пути в ДКА с промежуточными состояниями, ограниченными индексом < k (динамическое программирование Мак-Нотона — Ямады) |
| `kleene_path_mono` | Lemma | монотонность допустимых путей kleene_path по верхней границе промежуточных состояний |
| `kleene_path_join` | Lemma | склейка двух путей ДКА через промежуточное состояние индекса k |
| `kleene_path_star` | Lemma | сборка многократного цикла через вершину k в путь уровня S k |
| `kleene_path_step_iff` | Lemma | рекуррентное разложение пути уровня S k на обход вершины k и циклы через вершину k |
| `kleene_re` | Fixpoint | построение регулярного выражения Мак-Нотона — Ямады — Клини для переходов ДКА уровня k |
| `re_matches_star_iff_pred` | Lemma | совпадение семантики конструктора RE_Star с предикатом итерации star_pred |
| `kleene_re_spec` | Lemma | точное совпадение языка выражения kleene_re k i j с путями ДКА kleene_path k |
| `kleene_path_full` | Lemma | исчерпание всех прогонов конечного ДКА путями уровня мощности списка состояний |
| `re_union_list` | Fixpoint | свёртка конечного списка регулярных выражений операцией объединения RE_Union |
| `re_union_list_spec` | Lemma | характеризация сопоставления объединению списка регулярных выражений |
| `find_index` | Fixpoint | поиск позиции состояния в полном перечне состояний конечного ДКА |
| `find_index_lt` | Lemma | строгая ограниченность индекса состояния длиной перечня состояний ДКА |
| `nth_find_index` | Lemma | обратимость индексации состояния ДКА функцией nth по найденному номеру |
| `regular_recognized_to_regex` | Theorem | вторая половина теоремы Клини: язык всякого конечного ДКА задаётся регулярным выражением |
| `regex_iff_regular_recognized` | Theorem | полная двусторонняя теорема Клини: язык задаётся регулярным выражением тогда и только тогда, когда он регулярен |
| `fin_context_free` | Definition | класс контекстно-свободных языков, порождаемых грамматикой с конечным списком правил |
| `fin_context_free_is_context_free` | Lemma | вложение конечно-порождённых КС-языков в предикатный класс context_free |
| `regular_is_fin_context_free` | Lemma | включение всякого регулярного языка в класс fin_context_free с конечным списком правил |
| `anbn_is_fin_context_free` | Lemma | принадлежность языка {a^n b^n} классу fin_context_free |
| `regular_strictly_inside_fin_context_free` | Theorem | строгое включение регулярных языков в класс конечно-порождённых КС-языков |
| `NatCFG` | Record | запись контекстно-свободной грамматики с пронумерованными нетерминалами 0..V-1 и конечным списком правил |
| `sym_ok` | Definition | проверка допустимости индексов нетерминалов в символе грамматики |
| `ncfg_to_grammar` | Definition | перевод конечной записи NatCFG в предикатную грамматику ContextFreeLanguages.Grammar |
| `ncfg_valid` | Definition | инвариант корректности стартового символа и всех правых частей правил NatCFG |
| `sym_vars` | Definition | извлечение индекса нетерминала из символа грамматики |
| `grammar_all_vars` | Definition | сбор конечного перечня всех нетерминалов, участвующих в правилах грамматики |
| `grammar_all_vars_start` | Lemma | присутствие стартового нетерминала в перечне grammar_all_vars |
| `not_in_remove_self` | Lemma | отсутствие удалённого элемента в результате List.remove |
| `grammar_all_vars_in` | Lemma | принадлежность любого нетерминала из правил грамматики перечню grammar_all_vars |
| `map_sym` | Definition | перенумерация нетерминалов символа по конечному списку переменных |
| `grammar_to_ncfg` | Definition | нормализация произвольного конечного списка КС-правил в компактную запись NatCFG |
| `grammar_to_ncfg_valid` | Lemma | корректность диапазона нетерминалов построенной грамматики grammar_to_ncfg |
| `gen_app_iff` | Lemma | разложение вывода конкатенации двух сентенциальных форм в КС-грамматике |
| `grammar_to_ncfg_spec` | Lemma | сохранение порождаемого языка при перенумерации правил в NatCFG |
| `sym_nullable` | Definition | булева проверка принадлежности нетерминала вычисленному списку обнуляемых символов |
| `nullable_cands` | Definition | одношаговый генератор новых обнуляемых нетерминалов КС-грамматики |
| `compute_nullables` | Definition | вычисление полного множества обнуляемых нетерминалов через fin_closure |
| `gen_nullable_rhs` | Lemma | выводимость пустого слова из правой части, составленной из обнуляемых нетерминалов |
| `compute_nullables_iff` | Lemma | точная эквивалентность принадлежности compute_nullables и выводимости пустого слова |
| `expand_nullable` | Fixpoint | генерация всех непустых подпоследовательностей правой части с вычёркиванием обнуляемых символов |
| `eps_elim_ncfg` | Definition | конструктивное устранение эпсилон-правил из контекстно-свободной грамматики |
| `expand_nullable_ok` | Lemma | сохранение корректности номеров нетерминалов и непустоты при раскрытии обнуляемых символов |
| `eps_elim_valid_nonempty` | Lemma | отсутствие пустых правых частей после элиминации эпсилон-правил |
| `eps_elim_spec` | Lemma | сохранение всех непустых слов языка при устранении эпсилон-правил eps_elim_ncfg |
| `lift_term_sym` | Definition | выделение выделенного нетерминала для терминала в смешанных правых частях длины >= 2 |
| `lift_terms_rule` | Definition | замена терминалов вспомогательными нетерминалами в длинных правилах КС-грамматики |
| `lift_terms_ncfg` | Definition | фаза изоляции терминалов на пути к нормальной форме Хомского |
| `no_mixed_terms` | Definition | инвариант отсутствия терминалов в правых частях длины >= 2 |
| `lift_terms_valid` | Lemma | корректность и выполнение no_mixed_terms после фазы lift_terms_ncfg |
| `lift_terms_spec` | Lemma | сохранение порождаемого языка на фазе изоляции терминалов lift_terms_ncfg |
| `split_first_long` | Fixpoint | поиск первого правила с правой частью длины >= 3 для шага бинаризации |
| `rules_excess` | Fixpoint | суммарный избыток длин правых частей правил над бинарным порогом 2 |
| `split_first_long_decomp` | Lemma | разложение списка правил вокруг первого длинного правила с убыванием rules_excess |
| `split_first_long_none` | Lemma | ограниченность всех правых частей длиной <= 2 при отсутствии длинных правил |
| `rules_excess_app` | Lemma | аддитивность меры избытка длины правил на конкатенации списков правил |
| `split_step_ncfg` | Definition | элементарный шаг введения свежего нетерминала для сокращения правила длины >= 3 |
| `sym_ok_mono` | Lemma | монотонность допустимости символов при расширении числа нетерминалов |
| `split_step_ncfg_spec` | Lemma | сохранение языка и строгое убывание меры rules_excess на шаге бинаризации |
| `split_all_loop` | Fixpoint | итеративная бинаризация всех длинных правил по запасу rules_excess |
| `binarize_all_ncfg` | Definition | полная бинаризация правых частей правил КС-грамматики до длины <= 2 |
| `binarize_all_ncfg_spec` | Lemma | сохранение языка и достижение бинарного формата правил в binarize_all_ncfg |
| `unit_cands` | Definition | одношаговый поиск цепных переходов A -> B между нетерминалами |
| `unit_reach` | Definition | вычисление транзитивного замыкания цепных правил A =>* B через fin_closure |
| `unit_derives` | Inductive | индуктивное отношение вывода одного нетерминала из другого по цепным правилам |
| `unit_derives_prepend` | Lemma | присоединение одного цепного шага слева к выводу unit_derives |
| `unit_reach_iff` | Lemma | совпадение вычислимого списка unit_reach с отношением цепной выводимости unit_derives |
| `CNFGrammar` | Record | запись грамматики в нормальной форме Хомского (бинарные правила A -> B C и терминальные A -> a) |
| `build_cnf_from_bin` | Definition | элиминация цепных правил и сборка грамматики в нормальной форме Хомского CNFGrammar |
| `PTree` | Inductive | индуктивный тип бинарных деревьев разбора для грамматики в нормальной форме Хомского |
| `pt_root` | Definition | корневой нетерминал дерева разбора PTree |
| `pt_yield` | Fixpoint | крона (порождённое терминальное слово) дерева разбора PTree |
| `pt_height` | Fixpoint | высота бинарного дерева разбора в нормальной форме Хомского |
| `pt_valid` | Fixpoint | проверка соответствия всех узлов дерева разбора правилам CNFGrammar |
| `build_cnf_ptree_iff` | Lemma | теорема о нормальной форме Хомского: непустое слово выводимо тогда и только тогда, когда оно есть крона корректного дерева PTree |
| `ptree_yield_bounds` | Lemma | оценка длины кроны бинарного дерева разбора величиной 2^(высота - 1) и её непустота |
| `PTCtx` | Inductive | однодырочный контекст бинарного дерева разбора для хирургии вставки и итерации поддеревьев |
| `ctx_root` | Definition | корневой нетерминал древесного контекста PTCtx |
| `ctx_hole` | Fixpoint | нетерминал в дыре древесного контекста PTCtx |
| `ctx_plug` | Fixpoint | подстановка поддерева PTree в дыру контекста PTCtx |
| `ctx_left` | Fixpoint | левая боковая часть кроны древесного контекста вокруг дыры |
| `ctx_right` | Fixpoint | правая боковая часть кроны древесного контекста вокруг дыры |
| `ctx_valid` | Fixpoint | согласованность всех бинарных шагов контекста PTCtx с правилами CNFGrammar |
| `ctx_plug_root` | Lemma | сохранение корневого нетерминала контекста при подстановке поддерева в дыру |
| `ctx_plug_valid` | Lemma | сохранение корректности дерева разбора при подстановке согласованного поддерева в контекст |
| `ctx_plug_yield` | Lemma | разложение кроны собранного дерева на ctx_left ++ pt_yield t ++ ctx_right |
| `spine_cut_at_height` | Lemma | вырезание вдоль самого длинного пути дерева разбора поддерева заданной ограниченной высоты |
| `ctx_nonempty_step_L` | Lemma | непустота правого бокового слова при шаге контекста в левое поддерево CNF |
| `ctx_nonempty_step_R` | Lemma | непустота левого бокового слова при шаге контекста в правое поддерево CNF |
| `spine_roots` | Fixpoint | последовательность нетерминалов вдоль максимального по высоте хребта дерева разбора |
| `spine_roots_len` | Lemma | совпадение длины хребта нетерминалов с высотой дерева разбора |
| `nth_skipn_add` | Lemma | индексация элемента в суффиксе списка skipn |
| `spine_nth_split` | Lemma | разрезание дерева разбора в любой позиции хребта на внешний контекст и внутреннее поддерево |
| `spine_roots_bounded` | Lemma | ограниченность всех нетерминалов хребта числом нетерминалов CNF-грамматики |
| `list_pigeonhole_nat` | Lemma | конструктивный принцип Дирихле для списков натуральных чисел длины > V со значениями < V |
| `ctx_iter` | Fixpoint | k-кратная итерация самовложенного древесного контекста с одним и тем же нетерминалом в корне и дыре |
| `ctx_iter_spec` | Lemma | формула кроны u v^k x y^k z и корректность дерева разбора при любом числе накачек k |
| `cfl_pumping_lemma` | Theorem | лемма Бар-Хиллела о накачке (uvwxy) для всякого конечно-порождённого контекстно-свободного языка |
| `CSGrammar` | Record | запись неукорачивающей (контекстно-зависимой по длине) грамматики с правилами 1 <= \|lhs\| <= \|rhs\| |
| `csg_valid` | Definition | условие корректности символов и неукорачиваемости всех правил CSGrammar |
| `csg_step` | Inductive | одношаговая контекстная перезапись u ++ lhs ++ v => u ++ rhs ++ v в CSGrammar |
| `csg_derives` | Inductive | рефлексивно-транзитивное замыкание шагов вывода неукорачивающей грамматики |
| `csg_language` | Definition | язык терминальных слов, выводимых из стартового нетерминала CSGrammar (с отдельным флагом пустого слова) |
| `context_sensitive` | Definition | класс контекстно-зависимых языков, задаваемых корректной неукорачивающей грамматикой CSGrammar |
| `csg_derives_trans` | Lemma | транзитивность отношения вывода csg_derives |
| `csg_derives_cong` | Lemma | конгруэнтность вывода csg_derives относительно обрамления префиксом и суффиксом |
| `csg_step_monotone` | Lemma | неубывание длины сентенциальной формы на каждом шаге неукорачивающей грамматики |
| `csg_derives_monotone` | Lemma | монотонность длины сентенциальных форм вдоль любого вывода csg_derives |
| `fin_context_free_is_context_sensitive` | Theorem | включение всякого конечно-порождённого КС-языка в класс контекстно-зависимых (через эпсилон-свободную форму) |
| `sym_nat_eq_dec` | Lemma | разрешимость равенства символов алфавита и нетерминалов КЗ-грамматики |
| `str_eq_dec` | Definition | разрешимость равенства сентенциальных строк КЗ-грамматики |
| `sym_univ` | Definition | конечный алфавит всех допустимых терминалов и нетерминалов данной CSGrammar |
| `sym_univ_iff` | Lemma | полнота конечного перечня допустимых символов sym_univ |
| `all_strs_exact` | Fixpoint | перечисление всех сентенциальных форм фиксированной длины L над конечным алфавитом символов |
| `all_strs_exact_iff` | Lemma | полнота и точность перечисления сентенциальных форм фиксированной длины |
| `all_strs_le` | Fixpoint | конечное пространство всех сентенциальных форм длины <= N (конфигураций линейно ограниченного автомата) |
| `all_strs_le_iff` | Lemma | характеризация принадлежности конечному пространству конфигураций длины <= N |
| `splits_of` | Fixpoint | перечисление всех разбиений сентенциальной строки на префикс и суффикс |
| `splits_of_iff` | Lemma | полнота перечисления всех разбиений строки splits_of |
| `strip_prefix_sym` | Fixpoint | проверка и отсечение заданного префикса lhs от сентенциальной строки |
| `strip_prefix_sym_iff` | Lemma | корректность сопоставления левой части правила префиксу подстроки |
| `csg_step_bounded_list` | Definition | вычисление всех одношаговых потомков сентенциальной формы длины <= N |
| `csg_step_bounded_list_iff` | Lemma | совпадение списка одношаговых потомков с отношением csg_step в пределах длины N |
| `csg_reach_bounded` | Definition | конечный поиск в ширину (через fin_closure) всех выводимых форм длины <= \|w\| |
| `csg_reach_bounded_iff` | Lemma | эквивалентность выводимости терминального слова w и его достижимости в пространстве форм длины <= \|w\| |
| `csg_decide` | Definition | конструктивный булев решатель проблемы принадлежности слова контекстно-зависимому языку |
| `csg_decide_iff` | Theorem | полная корректность и полнота булева решателя csg_decide для любой корректной CSGrammar |
| `context_sensitive_element_drawn` | Theorem | Element-разрешимость всякого контекстно-зависимого языка (ввиду монотонности длины вывода) |
| `word_three_blocks` | Definition | слово вида 0^n 1 0^n 1 0^n с тремя синхронными блоками нулей |
| `L_three_blocks` | Definition | свидетельствующий язык {0^n 1 0^n 1 0^n \| n >= 1}, разделяющий КС- и КЗ-ступени лестницы Хомского |
| `three_blocks_csg` | Definition | явная неукорачивающая грамматика с курьерскими нетерминалами R и Q для языка {0^n 1 0^n 1 0^n} |
| `three_blocks_csg_valid` | Lemma | проверка неукорачиваемости и допустимости символов грамматики three_blocks_csg |
| `pair_0R` | Fixpoint | хребет пар символов (0, R) на стадии генерации числа блоков в three_blocks_csg |
| `csg_one_rule` | Lemma | применение одиночного правила грамматики внутри произвольного контекста |
| `tb_gen_spine` | Lemma | порождение n пар (0, R) перед разделителями зон в грамматике three_blocks_csg |
| `tb_move_R_zeros` | Lemma | пронос курьера R вправо сквозь блок терминальных нулей первой зоны |
| `tb_move_Q_zeros` | Lemma | пронос курьера Q вправо сквозь блок терминальных нулей второй зоны |
| `tb_sweep_all_R` | Lemma | последовательная доставка всех n курьеров во вторую и третью зоны с удвоением нулей |
| `tb_forward` | Lemma | выводимость каждого слова 0^n 1 0^n 1 0^n (n >= 1) в грамматике three_blocks_csg |
| `sym_nat_eqb` | Definition | булево сравнение символов грамматики для подсчёта зональных инвариантов |
| `sym_nat_eqb_eq` | Lemma | отражение равенства символов булевой функцией sym_nat_eqb |
| `count_sym` | Fixpoint | подсчёт числа вхождений заданного символа в сентенциальную форму |
| `count_sym_app` | Lemma | аддитивность счётчика символов count_sym на конкатенации строк |
| `count_sym_zero_not_in` | Lemma | эквивалентность нулевого счёта символа его отсутствию в строке |
| `zone1_ok` | Definition | допустимые символы первой зоны сентенциальной формы three_blocks_csg |
| `zone2_ok` | Definition | допустимые символы второй зоны сентенциальной формы three_blocks_csg |
| `zone3_ok` | Definition | допустимые символы третьей зоны сентенциальной формы three_blocks_csg |
| `skip_prefix_not_in` | Lemma | локализация позиции переписываемого образца при отсутствии его маркера в префиксе |
| `match2_in_prefix` | Lemma | анализ пересечения двухсимвольной левой части правила с границей между зонами |
| `tb_inv` | Definition | трёхзонный числовой инвариант баланса нулей и курьеров для всех сентенциальных форм three_blocks_csg |
| `tb_inv_step` | Lemma | сохранение трёхзонного инварианта баланса каждым из восьми правил грамматики three_blocks_csg |
| `all_T_false_repeat` | Lemma | восстановление степени 0^k из чисто терминальной зоны без единиц |
| `map_T_inj` | Lemma | инъективность отображения булевых букв в терминальные символы грамматики |
| `three_blocks_is_context_sensitive` | Theorem | доказательство принадлежности языка {0^n 1 0^n 1 0^n} классу context_sensitive (в обе стороны) |
| `count_bool` | Fixpoint | подсчёт числа вхождений буквы b в двоичное слово |
| `count_bool_app` | Lemma | аддитивность счётчика букв на конкатенации двоичных слов |
| `count_bool_repeat` | Lemma | число букв в однородном блоке repeat b n |
| `count_bool_rev` | Lemma | сохранение числа букв при обращении слова rev |
| `leading_zeros` | Fixpoint | длина начального блока нулей двоичного слова до первой единицы |
| `leading_zeros_app_has_one` | Lemma | фиксация длины начального блока нулей при дописывании суффикса после единицы |
| `leading_zeros_three_blocks` | Lemma | равенство числа ведущих нулей слова 0^n 1 0^n 1 0^n параметру n |
| `rev_repeat` | Lemma | обращение однородного повтора символа repeat x n |
| `rev_three_blocks` | Lemma | симметрия слова 0^n 1 0^n 1 0^n относительно обращения rev |
| `three_blocks_counts` | Lemma | баланс ровно двух единиц и 3n нулей в каждом слове из L_three_blocks |
| `two_ones_distance_three_blocks` | Lemma | ограничение ширины подслова накачки: при длине <= p оно задевает не более двух из трёх блоков нулей |
| `three_blocks_not_fin_context_free` | Theorem | непринадлежность языка {0^n 1 0^n 1 0^n} классу fin_context_free по лемме Бар-Хиллела о накачке |
| `fin_context_free_strictly_inside_context_sensitive` | Theorem | вторая строгая ступень лестницы Хомского: fin_context_free строго содержится в context_sensitive |
| `enc_bool` | Definition | кодирование булева бита бинарным деревом data в WhileLanguage |
| `enc_list` | Fixpoint | кодирование списка элементов правоассоциативным списком-деревом в WhileLanguage |
| `enc_bits` | Definition | кодирование двоичного слова list bool в дерево входа программ WhileLanguage |
| `while_decidable_bool` | Definition | класс языков над {0,1}*, разрешимых тотальной булевой программой WhileLanguage |
| `re_bool_lang` | Definition | класс рекурсивно-перечислимых языков над {0,1}*, полуразрешимых остановкой программы WhileLanguage |
| `while_decidable_bool_implies_re` | Lemma | включение всякого While-разрешимого языка в класс рекурсивно-перечислимых языков re_bool_lang |
| `IfB` | Definition | ветвление по булеву дереву tt_ / ff_ в языке WhileLanguage |
| `ifB_spec` | Lemma | операционная спецификация булева ветвления IfB |
| `data_eqb` | Fixpoint | структурное булево равенство бинарных деревьев data |
| `data_eqb_eq` | Lemma | эквивалентность data_eqb u v = true и пропозиционального равенства деревьев u = v |
| `eq_p_u` | Definition | проектор первого сравниваемого дерева на вершине рабочего стека eq_tree |
| `eq_p_v` | Definition | проектор второго сравниваемого дерева на вершине рабочего стека eq_tree |
| `eq_p_rest` | Definition | проектор хвоста списка пар для сравнения в программе eq_tree |
| `eq_step` | Definition | итеративный шаг обхода пары деревьев в программе проверки равенства eq_tree |
| `eq_tree` | Definition | тотальная программа WhileLanguage, проверяющая равенство двух произвольных деревьев data |
| `eq_one_pair` | Lemma | инвариант одного шага разбора пары деревьев в рабочем стеке eq_tree |
| `eq_tree_exec` | Lemma | полная корректность программы eq_tree относительно булева равенства data_eqb |
| `mem_step` | Definition | шаг линейного поиска дерева в закодированном списке деревьев с помощью eq_tree |
| `mem_list` | Definition | программа проверки принадлежности дерева списку посещённых конфигураций |
| `mem_list_exec` | Lemma | корректность программы поиска в списке mem_list |
| `len_le_step` | Definition | шаг синхронного укорачивания двух закодированных списков для сравнения их длин |
| `len_le` | Definition | программа WhileLanguage, проверяющая неравенство длин двух закодированных строк \|a\| <= \|b\| |
| `len_le_exec` | Lemma | корректность программы сравнения длин списков len_le |
| `rev_step` | Definition | шаг перекладывания головы списка в аккумулятор обращения rev_app |
| `rev_app` | Definition | программа обращения с конкатенацией rev_append на закодированных списках |
| `rev_app_exec` | Lemma | корректность программы обращения списков rev_app |
| `enc_nat` | Fixpoint | унарное кодирование натурального числа деревом в WhileLanguage |
| `enc_nat_inj` | Lemma | инъективность унарного кодирования натуральных чисел enc_nat |
| `enc_sym` | Definition | кодирование терминалов и нетерминалов КЗ-грамматики деревьями data |
| `enc_sym_inj` | Lemma | инъективность кодирования символов грамматики enc_sym |
| `enc_str` | Definition | кодирование сентенциальной формы КЗ-грамматики списком-деревом в WhileLanguage |
| `enc_str_inj` | Lemma | инъективность кодирования сентенциальных строк enc_str |
| `existsb_enc_str` | Lemma | связь поиска закодированной строки по data_eqb с принадлежностью In списку строк |
| `map_T_step` | Definition | шаг перевода букв входного булева слова в закодированные терминалы грамматики |
| `map_T_prog` | Definition | программа WhileLanguage, переводящая enc_bits w в терминальную сентенциальную строку |
| `map_T_prog_exec` | Lemma | корректность входного транслятора терминальной строки map_T_prog |
| `prepend_rhs` | Fixpoint | программа приписывания фиксированной правой части правила перед суффиксом строки |
| `prepend_rhs_exec` | Lemma | корректность подстановки правой части правила программой prepend_rhs |
| `strip_lhs` | Fixpoint | программа сопоставления и снятия фиксированной левой части правила с начала подстроки |
| `strip_lhs_exec` | Lemma | корректность сопоставления левой части правила программой strip_lhs |
| `rule_cands_walk` | Fixpoint | функциональный эталон порождения всех одношаговых применений одного правила вдоль строки |
| `rule_cands_walk_iff` | Lemma | эквивалентность принадлежности списку rule_cands_walk и применения правила в некоторой позиции |
| `rc_rev_pre` | Definition | проектор обращённого пройденного префикса в цикле сканирования строки правилом |
| `rc_suf` | Definition | проектор непройденного суффикса строки в цикле сканирования правилом |
| `rc_out` | Definition | проектор накопленного списка одношаговых потомков правила |
| `rule_cands_step` | Definition | шаг сканирования сентенциальной строки вдоль всех позиций применения правила в WhileLanguage |
| `rule_cands_prog` | Definition | программа порождения всех одношаговых применений данного правила CSGrammar |
| `rule_cands_prog_exec` | Lemma | совпадение выхода программы rule_cands_prog с функциональным эталоном rule_cands_walk |
| `flag_data` | Definition | кодирование булева флага обнаружения новой достижимой строки в поиске в ширину |
| `add_bounded_coq` | Fixpoint | функциональная фильтрация новых кандидатов длины <= \|w\| с отсечением уже посещённых форм |
| `ab_c` | Definition | проектор текущего проверяемого кандидата в цикле фильтрации add_bounded_prog |
| `ab_rest` | Definition | проектор хвоста списка кандидатов в цикле фильтрации |
| `ab_target` | Definition | проектор целевой строки w (задающей верхнюю границу длины ЛБА) |
| `ab_flag` | Definition | проектор флага добавления нового узла на текущей фазе обхода |
| `ab_vis` | Definition | проектор текущего множества посещённых сентенциальных форм |
| `add_bounded_step` | Definition | шаг проверки ограничения длины <= \|w\| и новизны кандидата в WhileLanguage |
| `add_bounded_prog` | Definition | программа добавления новых допустимых сентенциальных форм в список посещённых |
| `add_bounded_prog_exec` | Lemma | совпадение выхода программы add_bounded_prog с эталоном add_bounded_coq |
| `expand_rules_coq` | Fixpoint | применение всех правил грамматики к одной сентенциальной форме с ограниченной фильтрацией |
| `expand_rules_prog` | Fixpoint | программа раскрытия одной сентенциальной формы по всем правилам CSGrammar |
| `expand_rules_prog_exec` | Lemma | корректность программы раскрытия правил expand_rules_prog |
| `expand_vis_coq` | Fixpoint | один полный раунд расширения фронта посещённых сентенциальных форм всеми правилами |
| `expand_vis_step` | Definition | шаг обхода списка посещённых форм в раунде поиска в ширину |
| `expand_vis_prog` | Definition | программа одного раунда расширения достижимых форм длины <= \|w\| |
| `expand_vis_prog_exec` | Lemma | совпадение раунда программы expand_vis_prog с эталоном expand_vis_coq |
| `add_bounded_coq_spec` | Lemma | инвариант сохранения NoDup, границы длины и флага строгого роста для add_bounded_coq |
| `expand_rules_coq_spec` | Lemma | инвариант полноты одношаговых переходов одного узла в expand_rules_coq |
| `expand_vis_coq_spec` | Lemma | инвариант раунда поиска в ширину: при сброшенном флаге достигнута замкнутая неподвижная точка |
| `csg_nonempty_prog` | Definition | программа WhileLanguage, решающая выводимость непустого слова w в CSGrammar поиском в ширину |
| `csg_decider_prog` | Definition | скомпилированная тотальная программа-решатель произвольной неукорачивающей грамматики в WhileLanguage |
| `csg_decider_prog_spec` | Lemma | полная корректность и тотальность скомпилированного решателя csg_decider_prog на всех словах w |
| `context_sensitive_is_while_decidable_bool` | Theorem | теорема компиляции ЛБА/КЗГ: всякий контекстно-зависимый язык разрешим программой WhileLanguage |
| `context_sensitive_is_re_bool` | Corollary | включение класса контекстно-зависимых языков в класс рекурсивно-перечислимых языков re_bool_lang |
| `ser_data` | Fixpoint | префиксная битовая сериализация произвольного дерева data в список булевых битов |
| `ser_step` | Definition | шаг стековой сериализации списка деревьев в поток битов внутри WhileLanguage |
| `ser_prog` | Definition | программа WhileLanguage, вычисляющая битовую сериализацию ser_data входного дерева |
| `ser_one_exec` | Lemma | инвариант сериализации одного дерева на вершине рабочего стека ser_prog |
| `ser_prog_exec` | Lemma | корректность программы сериализации деревьев ser_prog |
| `parse_bits` | Fixpoint | обратный десериализатор префиксного потока битов со стеком собранных поддеревьев |
| `parse_bits_ser` | Lemma | левая обратимость префиксной сериализации дерева функцией parse_bits |
| `parse_bits_roundtrip` | Lemma | однозначное восстановление дерева data из его битовой записи ser_data |
| `ps_bit` | Definition | проектор очередного входного бита в стековом парсере parse_prog |
| `ps_rest` | Definition | проектор остатка битового потока в парсере parse_prog |
| `ps_ok` | Definition | проектор флага синтаксической корректности префиксного кода в parse_prog |
| `ps_stk` | Definition | проектор стека частично собранных деревьев в parse_prog |
| `parse_step` | Definition | шаг стекового восстановления дерева из обращённого битового кода в WhileLanguage |
| `parse_prog` | Definition | тотальная программа-десериализатор битовых слов в деревья data внутри WhileLanguage |
| `parse_prog_exec` | Lemma | полная корректность программы десериализации parse_prog |
| `DiagHaltsBits` | Definition | битовая кодировка диагонального языка самоприменимой остановки программ WhileLanguage |
| `diag_halts_bits_is_re` | Lemma | принадлежность диагонального языка DiagHaltsBits классу re_bool_lang (через парсер и Univ) |
| `diag_halts_bits_not_while_decidable` | Lemma | неразрешимость языка DiagHaltsBits никакой программой WhileLanguage (сведение к no_program_decides_halting) |
| `context_sensitive_strictly_inside_re_bool` | Theorem | третья строгая ступень лестницы Хомского: context_sensitive строго содержится в re_bool_lang |
| `chomsky_four_rungs_strict` | Theorem | капстоун полной четырёхступенчатой строгой иерархии Хомского за 0 аксиом: Reg ⊊ CF ⊊ CS ⊊ RE |

**Key lemmas (deep):**

- **`nfa_to_dfa_accepts`** - Для правильно построенного недетерминированного автомата детерминированный автомат подмножеств принимает те же слова: dfa_accepts (nfa_to_dfa n) w = nfa_accepts n w. _(automata, subset construction)_
- **`regex_iff_regular_recognized`** - Две стороны теоремы Клини одной конъюнкцией: язык каждого регулярного выражения распознаётся конечным автоматом, и для каждого распознаваемого языка есть регулярное выражение с тем же языком. _(Kleene theorem, regular)_
- **`cfl_pumping_lemma`** - Для языка КС-грамматики с разрешимым равенством переменных есть порог p: всякое слово языка длины не меньше p разбивается на u v x y z с непустым vy и \|vxy\| <= p так, что все накачки остаются в языке. _(pumping lemma, context-free)_
- **`context_sensitive_is_while_decidable_bool`** - Язык всякой неукорачивающей грамматики решает тотальная программа WhileLanguage на коде слова. _(context-sensitive, decidability)_
- **`chomsky_four_rungs_strict`** - Три вложения и три свидетеля строгости: распознаваемые автоматом — в КС, КС — в неукорачивающие, неукорачивающие — в полуразрешимые программой WhileLanguage; последний свидетель — диагональный язык остановки. _(Chomsky hierarchy, strictness)_

**Uniqueness - score 2 (methods).** Новое в корпусе: поверх существующих модулей Automata.v, RegularElementFloor.v, ContextFreeLanguages.v и WhileLanguage.v за 0 аксиом замкнуты конструкция подмножеств НКА <-> ДКА, двусторонняя теорема Клини для регулярных выражений, приведение к нормальной форме Хомского с леммой Бар-Хиллела о накачке, компиляция всякой неукорачивающей КЗ-грамматики в тотальную программу WhileLanguage и строгая четырёхступенчатая лестница Хомского Reg ⊊ CF ⊊ CS ⊊ RE.
> _Caveat:_ Каждая теорема классическая (Рабин — Скотт, Клини, Бар-Хиллел, Курода, Хомский). Ступени лестницы названы определениями файла, алфавит верхних ступеней — bool: КС — грамматики Grammar с разрешимым равенством переменных (fin_context_free); КЗ — неукорачивающие грамматики (csg_valid: левая часть правила не длиннее правой); верх — языки, полуразрешимые программой WhileLanguage на коде слова (re_bool_lang). Равносильность этих ступеней грамматикам типа 0, магазинным и линейно ограниченным автоматам не формализована. dfa_complement_accepts требует, чтобы прогон оставался внутри состояний; nfa_to_dfa_accepts — посылки nfa_well_formed. Все 314 объявлений замкнуты по Print Assumptions.

---

## #2252 - `src/cs/TuringWhileEquivalence.v` - score 2 (methods)

**Single-tape Turing machines, pointer-sharing vs bit-cost diagnosis, bidirectional compilers TM <-> WhileLanguage, and polynomial-time invariance**

- **Topic.** Exponential tree growth under unit-cost Fork (fork_exponential_tree_growth, iter_dup_exponential_bitcost) motivating honest allocation-cost semantics runs_bitcost; compiler TM -> WhileLanguage in O(T+|w|) runs steps and O((T+|w|+1)^2) runs_bitcost steps (compile_tm_dec_runs_and_bc); structured single-tape compiler WhileLanguage -> TM over Polish prefix stacks running in O((|w|+tb)^5) TM steps with reverse soundness (compile_while_to_tm_forward_bc, compile_while_to_tm_reverse); equivalences re_tm_iff_while, decidable_tm_iff_while, in_P_tm_iff_while_bitcost, and inclusion in_P_tm_to_while_P.
- **Role.** Answers the explicit horizon of cs/WhileComplexity.v and Part XV Chapters 15.6-15.7 ("The agreement of this count with the time of a Turing machine is not formalized") by separating pointer-DAG step count from bit-allocation cost and proving bidirectional polynomial-time equivalence with single-tape deterministic Turing machines for the bit-cost count, and a one-way inclusion for the unit-cost count runs.
- **Counts.** Qed 156 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, List, Bool, Lia; ToS: cs.WhileLanguage, cs.WhileComplexity, cs.BoundaryDecidability; ToS: cs.UniversalWhileAndInvariance, cs.KleeneRegexChomskyFull
- **E/R/R.** _Elements:_ конфигурации одноленточной детерминированной машины Тьюринга (состояние, левый луч, головка, правый луч); деревья data и программы WhileLanguage; бесскобочные польские префиксные коды деревьев и кадров стека на ленте; структурированные ленточные программы TMProg. _Roles:_ таблица переходов машины Тьюринга; древесный счётчик элементарных операций WhileComplexity.runs (допускающий разделение указателей в Fork) против честного битово-аллокационного счётчика runs_bitcost; одноленточный стек продолжений. _Rules:_ линейная по runs и квадратичная по runs_bitcost симуляция МТ в WhileLanguage (compile_tm_dec); компиляция структурных ленточных программ tmp_to_tm и полиномиальная симуляция пятой степени WhileLanguage на одноленточной МТ (compile_while_to_tm). _P4:_ связь между ценой прогона программ корпуса и тактами одноленточной машины Тьюринга установлена конструктивно с явными многочленными константами за 0 аксиом (все 262 объявления замкнуты по Print Assumptions), точно разделяя древесную модель разделения указателей и побитовую ленточную материализацию.
- **Classical counterpart.** Turing-equivalence of structured tree/register programs and single-tape deterministic Turing machines, the exponential gap between unit-cost pointer/tree sharing and bit-level cost, and the Cobham-Edmonds polynomial-time invariance thesis between single-tape Turing time and honest bit/allocation-cost program semantics (Turing 1936; Cobham 1965; Slot-van Emde Boas 1988) are classical computability and complexity theory. NEW: explicit bidirectional 0-axiom compilers with concrete polynomial bounds between single-tape Turing machines and cs/WhileLanguage.v.
- **Tags.** Turing machine, compiler, bit cost, polynomial time, complexity, WhileLanguage, methods
- **Notes.** Создан Carbon (передача «часть-15-второй-проход», заморожена 18.12.2026); принят аудитом 18.12.2026: прочитаны все определения и формулировки, файл пересобран в принятой сборке, все 262 объявлений Closed under the global context, coqchk пройден. При приёмке в шапке файла сужено: вместо «closing the horizon» сказано, что доказано: равносильность для runs_bitcost и одно вложение для runs; обратное вложение для runs не доказано. Код не менялся. Поля caveat, tags и разборы главных теорем написаны при приёмке (Claude Fable 5.2).

**Lemmas (262):**

| name | kind | role |
|---|---|---|
| `iter_dup` | Fixpoint | программа k-кратного дублирования дерева инструкцией Fork Id Id |
| `full_tree` | Fixpoint | полное сбалансированное бинарное дерево глубины k размера 2^(k+1) - 1 |
| `sz_pos` | Lemma | строгая положительность размера любого дерева data |
| `sz_full_tree` | Lemma | формула размера полного бинарного дерева: sz (full_tree k) + 1 = 2^(k+1) |
| `fork_exponential_tree_growth` | Theorem | экспоненциальный разрыв древесной модели: iter_dup k делает 4k+1 шагов runs, порождая дерево размера 2^(k+1)-1 |
| `runs_bitcost` | Inductive | операционная семантика WhileLanguage с честным битовым/аллокационным счётом стоимости материализации узлов |
| `runs_bitcost_pos` | Lemma | положительность битовой стоимости любого завершающегося вычисления runs_bitcost |
| `runs_bitcost_exec` | Lemma | звучность битово-стоимостного прогона runs_bitcost относительно стандартной семантики exec |
| `exec_runs_bitcost` | Lemma | полнота runs_bitcost: всякое завершающееся вычисление exec имеет конечную битовую цену |
| `runs_bitcost_det` | Lemma | детерминированность результата и битовой цены в семантике runs_bitcost |
| `runs_le_bitcost` | Lemma | мажорирование числа элементарных шагов WhileComplexity.runs битовой стоимостью runs_bitcost |
| `sz_hd_le` | Lemma | невозрастание размера дерева при взятии левого поддерева hd |
| `sz_tl_le` | Lemma | невозрастание размера дерева при взятии правого поддерева tl |
| `bitcost_bounds_output_size` | Lemma | линейная оценка размера выходного дерева суммой размера входа и битовой цены прогона |
| `iter_dup_exponential_bitcost` | Corollary | экспоненциальная нижняя оценка >= 2^(k+1) - 2 на битовую цену программы iter_dup k |
| `in_P_While_bitcost` | Definition | класс языков над {0,1}*, разрешимых в WhileLanguage за полиномиальную битовую стоимость runs_bitcost |
| `Dir` | Inductive | направление сдвига головки машины Тьюринга (влево, вправо, на месте) |
| `TM` | Record | запись детерминированной одноленточной машины Тьюринга с конечными состояниями и алфавитом |
| `tm_valid` | Definition | инвариант замкнутости таблицы переходов, алфавита и различимости состояний accept и reject машины Тьюринга |
| `TMConfig` | Record | мгновенная конфигурация одноленточной машины Тьюринга (состояние, обращённый левый луч, головка, правый луч) |
| `tape_move` | Definition | элементарный сдвиг головки по бесконечной в обе стороны ленте с подстановкой пустого символа 0 |
| `tm_is_halted` | Definition | булев признак попадания машины Тьюринга в принимающее или отвергающее состояние |
| `tm_step` | Definition | один детерминированный такт работы машины Тьюринга (неподвижный на остановленных состояниях) |
| `tm_run` | Fixpoint | развёртка работы машины Тьюринга на конечный бюджет T тактов |
| `tm_run_add` | Lemma | аддитивность итерации шагов машины Тьюринга tm_run по сумме бюджетов времени |
| `tm_run_halted` | Lemma | поглощающее свойство остановленных конфигураций при дальнейшем прогоне tm_run |
| `bit_sym` | Definition | кодирование входного бита 0/1 непустыми ленточными символами 1 и 2 (0 зарезервирован под пустую клетку) |
| `tm_init` | Definition | начальная конфигурация машины Тьюринга на входном двоичном слове w |
| `tm_halts_in` | Definition | предикат принятия или отвержения слова w машиной Тьюринга за T шагов |
| `re_TM` | Definition | класс рекурсивно-перечислимых языков, принимаемых корректной одноленточной машиной Тьюринга |
| `decidable_TM` | Definition | класс разрешимых языков, распознаваемых тотальной одноленточной машиной Тьюринга |
| `in_P_TM` | Definition | стандартный класс P языков, разрешимых детерминированной одноленточной машиной Тьюринга за полиномиальное время |
| `tm_cfg_valid_step` | Lemma | сохранение границ состояний и ленточных символов на одном шаге корректной машины Тьюринга |
| `tm_init_valid` | Lemma | выполнение инвариантов допустимости и длины ленты для начальной конфигурации tm_init |
| `tm_run_valid_bounds` | Lemma | оценка сверху длины активной части ленты величиной T + \|w\| после T шагов машины Тьюринга |
| `prog_cost` | Fixpoint | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (prog_cost) |
| `prog_cost_pos` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (prog_cost_pos) |
| `guard_L_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора guard_L |
| `guard_nonL_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора guard_nonL |
| `ifL_bitcost_true` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (ifL_bitcost_true) |
| `ifL_bitcost_false` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (ifL_bitcost_false) |
| `enc_unat` | Fixpoint | кодирование структуры данных (enc_unat) на ленте или в дереве WhileLanguage |
| `enc_tmsym` | Definition | кодирование структуры данных (enc_tmsym) на ленте или в дереве WhileLanguage |
| `enc_tmtape` | Definition | кодирование структуры данных (enc_tmtape) на ленте или в дереве WhileLanguage |
| `enc_tmcfg` | Definition | кодирование структуры данных (enc_tmcfg) на ленте или в дереве WhileLanguage |
| `sz_enc_unat` | Lemma | верхняя оценка размера дерева кодирования (sz_enc_unat) |
| `sz_enc_tmsym` | Lemma | верхняя оценка размера дерева кодирования (sz_enc_tmsym) |
| `sz_enc_tmtape_bound` | Lemma | верхняя оценка размера дерева кодирования (sz_enc_tmtape_bound) |
| `sz_enc_tmcfg_bound` | Lemma | верхняя оценка размера дерева кодирования (sz_enc_tmcfg_bound) |
| `tmc_p_q` | Definition | проектор компоненты закодированной конфигурации машины Тьюринга (tmc_p_q) |
| `tmc_p_l` | Definition | проектор компоненты закодированной конфигурации машины Тьюринга (tmc_p_l) |
| `tmc_p_h` | Definition | проектор компоненты закодированной конфигурации машины Тьюринга (tmc_p_h) |
| `tmc_p_r` | Definition | проектор компоненты закодированной конфигурации машины Тьюринга (tmc_p_r) |
| `prog_tm_move` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (prog_tm_move) |
| `run_proj_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора run_proj |
| `prog_tm_move_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора prog_tm_move |
| `dispatch_unat` | Fixpoint | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (dispatch_unat) |
| `dispatch_unat_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора dispatch_unat |
| `guard_L_runs` | Lemma | оценка числа шагов древесной модели runs для программы guard_L |
| `guard_nonL_runs` | Lemma | оценка числа шагов древесной модели runs для программы guard_nonL |
| `ifL_runs_true` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (ifL_runs_true) |
| `ifL_runs_false` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (ifL_runs_false) |
| `prog_tm_move_runs_const` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (prog_tm_move_runs_const) |
| `dispatch_unat_runs_const` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (dispatch_unat_runs_const) |
| `compile_tm_step` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (compile_tm_step) |
| `compile_tm_step_runs_and_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора compile_tm_step_runs_and |
| `map_bitsym_step` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (map_bitsym_step) |
| `map_bitsym_prog` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (map_bitsym_prog) |
| `step_quad_bound_k` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (step_quad_bound_k) |
| `mul3_mono` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (mul3_mono) |
| `rev_app_runs_bc_20` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (rev_app_runs_bc_20) |
| `map_bitsym_runs_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора map_bitsym_runs |
| `compile_tm_init` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (compile_tm_init) |
| `compile_tm_init_runs_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора compile_tm_init_runs |
| `tm_first_halt_step` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (tm_first_halt_step) |
| `compile_tm_check_acc` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (compile_tm_check_acc) |
| `compile_tm_dec` | Definition | компилятор произвольной машины Тьюринга M в программу-решатель языка WhileLanguage |
| `compile_tm_semi` | Definition | компилятор машины Тьюринга M в полуразрешающую программу WhileLanguage (уходящую в цикл при reject) |
| `compile_tm_loop_runs_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора compile_tm_loop_runs |
| `compile_tm_dec_runs_and_bc` | Theorem | теорема симуляции МТ -> While: T тактов МТ симулируются за O(T+\|w\|) шагов runs и O((T+\|w\|+1)^2) битовой цены |
| `compile_tm_while_inv` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (compile_tm_while_inv) |
| `compile_tm_semi_iff` | Theorem | точная эквивалентность остановки полуразрешителя compile_tm_semi и принятия слова машиной Тьюринга |
| `nat_le_sq` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (nat_le_sq) |
| `pow_le_succ_pow` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (pow_le_succ_pow) |
| `pow_sq_eq` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (pow_sq_eq) |
| `poly_sq_bound` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (poly_sq_bound) |
| `in_P_tm_to_while_bitcost` | Theorem | вложение полиномиального времени машины Тьюринга in_P_TM в класс in_P_While_bitcost (с квадратичной оценкой) |
| `lift_bits_lang` | Definition | поднятие языка двоичных слов list bool -> Prop на деревья data -> Prop для стыковки с WhileComplexity.in_P |
| `is_bool_tree_b` | Definition | булев предикат классификации ленточных разделителей или битовых деревьев (is_bool_tree_b) |
| `is_bool_tree_prog` | Definition | булев предикат классификации ленточных разделителей или битовых деревьев (is_bool_tree_prog) |
| `is_bool_tree_prog_runs` | Lemma | оценка числа шагов древесной модели runs для программы is_bool_tree_prog |
| `is_enc_bits_b` | Fixpoint | булев предикат классификации ленточных разделителей или битовых деревьев (is_enc_bits_b) |
| `is_enc_bits_b_iff` | Lemma | булев предикат классификации ленточных разделителей или битовых деревьев (is_enc_bits_b_iff) |
| `check_bits_step` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (check_bits_step) |
| `check_bits_prog` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (check_bits_prog) |
| `check_bits_prog_runs` | Lemma | оценка числа шагов древесной модели runs для программы check_bits_prog |
| `length_le_sz_enc_bits` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (length_le_sz_enc_bits) |
| `in_P_while_bitcost_to_while_P` | Theorem | включение полиномиальной битовой сложности in_P_While_bitcost в древесный класс WhileComplexity.in_P |
| `in_P_tm_to_while_P` | Corollary | следствие: всякий язык из стандартного класса P машин Тьюринга лежит в WhileComplexity.in_P |
| `Tape` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (Tape) |
| `TMProg` | Inductive | структурный язык композиционных одноленточных программ машины Тьюринга с ветвлениями и циклами |
| `tmp_size` | Fixpoint | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_size) |
| `tmp_size_pos` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_size_pos) |
| `tmp_wf_b` | Fixpoint | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_wf_b) |
| `tmp_gen` | Fixpoint | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_gen) |
| `tmp_gen_valid` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_gen_valid) |
| `tmp_runs` | Inductive | оценка числа шагов древесной модели runs для программы tmp |
| `tmp_runs_pos` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_runs_pos) |
| `tmp_runs_to_tm_run` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_runs_to_tm_run) |
| `tmp_to_tm` | Definition | компилятор структурной ленточной программы TMProg в конкретную таблицу переходов одноленточной МТ |
| `tmp_to_tm_valid` | Lemma | автоматическая корректность (tm_valid) всякой скомпилированной машины Тьюринга tmp_to_tm |
| `tmp_to_tm_agrees` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_to_tm_agrees) |
| `tmp_switch` | Fixpoint | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_switch) |
| `tmp_switch_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы tmp_switch |
| `tmp_switch_runs` | Lemma | оценка числа шагов древесной модели runs для программы tmp_switch |
| `tmp_move` | Definition | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_move) |
| `tmp_move_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы tmp_move |
| `tmp_move_runs` | Lemma | оценка числа шагов древесной модели runs для программы tmp_move |
| `is_blanks` | Definition | булев предикат классификации ленточных разделителей или битовых деревьев (is_blanks) |
| `is_blanks_nil` | Lemma | булев предикат классификации ленточных разделителей или битовых деревьев (is_blanks_nil) |
| `is_blanks_cons0` | Lemma | булев предикат классификации ленточных разделителей или битовых деревьев (is_blanks_cons0) |
| `tape_represents` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (tape_represents) |
| `tape_represents_init` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (tape_represents_init) |
| `tape_represents_head` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (tape_represents_head) |
| `tmp_set_head_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры tmp_set_head |
| `tmp_step_R_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры tmp_step_R |
| `tmp_step_L_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры tmp_step_L |
| `push_head_1` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (push_head_1) |
| `push_head_1_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы push_head_1 |
| `scan_right_to_0_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры scan_right_to_0 |
| `push_head_1_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры push_head_1 |
| `drop_head_1` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (drop_head_1) |
| `drop_head_1_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы drop_head_1 |
| `drop_head_1_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры drop_head_1 |
| `push_left_1` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (push_left_1) |
| `pop_left_1` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (pop_left_1) |
| `push_left_1_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы push_left_1 |
| `pop_left_1_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы pop_left_1 |
| `push_left_1_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры push_left_1 |
| `pop_left_1_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры pop_left_1 |
| `tmp_runs_le` | Definition | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_runs_le) |
| `tmp_runs_le_weaken` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_runs_le_weaken) |
| `tmp_runs_le_seq` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_runs_le_seq) |
| `tmp_runs_le_if_true` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_runs_le_if_true) |
| `tmp_runs_le_if_false` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_runs_le_if_false) |
| `tmp_runs_le_switch` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_runs_le_switch) |
| `prog_eqb` | Fixpoint | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (prog_eqb) |
| `prog_eqb_eq` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (prog_eqb_eq) |
| `subprogs` | Fixpoint | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (subprogs) |
| `subprogs_self` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (subprogs_self) |
| `subprogs_closed` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (subprogs_closed) |
| `find_prog` | Fixpoint | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (find_prog) |
| `find_prog_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры find_prog |
| `find_prog_head` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (find_prog_head) |
| `max_quote_sz` | Fixpoint | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (max_quote_sz) |
| `max_quote_sz_ge5` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (max_quote_sz_ge5) |
| `max_quote_sz_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры max_quote_sz |
| `Frame` | Inductive | индуктивное отношение или запись состояния симуляции МТ и WhileLanguage (Frame) |
| `MachState` | Inductive | индуктивное отношение или запись состояния симуляции МТ и WhileLanguage (MachState) |
| `ms_stack` | Definition | свойство абстрактной стековой машины вычисления WhileLanguage (ms_stack) |
| `ms_curr_sz` | Definition | свойство абстрактной стековой машины вычисления WhileLanguage (ms_curr_sz) |
| `frame_wf` | Definition | доказательство структурной корректности алфавита ленточной подпрограммы frame |
| `ms_wf` | Definition | доказательство структурной корректности алфавита ленточной подпрограммы ms |
| `ms_step` | Definition | свойство абстрактной стековой машины вычисления WhileLanguage (ms_step) |
| `ms_step_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы ms_step |
| `ms_bsteps` | Inductive | свойство абстрактной стековой машины вычисления WhileLanguage (ms_bsteps) |
| `ms_bsteps_mono` | Lemma | свойство абстрактной стековой машины вычисления WhileLanguage (ms_bsteps_mono) |
| `ms_bsteps_trans` | Lemma | свойство абстрактной стековой машины вычисления WhileLanguage (ms_bsteps_trans) |
| `ms_eval_runs_bc` | Lemma | оценка битовой стоимости runs_bitcost для комбинатора ms_eval_runs |
| `stack_exec` | Inductive | индуктивное отношение или запись состояния симуляции МТ и WhileLanguage (stack_exec) |
| `ms_denotes` | Definition | свойство абстрактной стековой машины вычисления WhileLanguage (ms_denotes) |
| `ms_sound_step` | Lemma | свойство абстрактной стековой машины вычисления WhileLanguage (ms_sound_step) |
| `pre_data` | Fixpoint | свойство бесскобочной польской префиксной записи дерева на ленте МТ (pre_data) |
| `pre_data_len` | Lemma | свойство бесскобочной польской префиксной записи дерева на ленте МТ (pre_data_len) |
| `pre_data_syms` | Lemma | свойство бесскобочной польской префиксной записи дерева на ленте МТ (pre_data_syms) |
| `pre_data_nonempty` | Lemma | свойство бесскобочной польской префиксной записи дерева на ленте МТ (pre_data_nonempty) |
| `pre_data_prefix_inj` | Lemma | свойство бесскобочной польской префиксной записи дерева на ленте МТ (pre_data_prefix_inj) |
| `pre_data_inj` | Lemma | свойство бесскобочной польской префиксной записи дерева на ленте МТ (pre_data_inj) |
| `marked_pre` | Definition | свойство бесскобочной польской префиксной записи дерева на ленте МТ (marked_pre) |
| `marked_pre_len` | Lemma | свойство бесскобочной польской префиксной записи дерева на ленте МТ (marked_pre_len) |
| `marked_pre_syms` | Lemma | свойство бесскобочной польской префиксной записи дерева на ленте МТ (marked_pre_syms) |
| `push_R_pred` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (push_R_pred) |
| `push_R_pred_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы push_R_pred |
| `push_R_pred_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры push_R_pred |
| `pull_L_pred` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (pull_L_pred) |
| `pull_L_pred_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы pull_L_pred |
| `pull_L_pred_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры pull_L_pred |
| `drop_while_pred` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (drop_while_pred) |
| `drop_while_pred_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы drop_while_pred |
| `drop_while_pred_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры drop_while_pred |
| `clear_right` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (clear_right) |
| `clear_right_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы clear_right |
| `clear_right_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры clear_right |
| `push_word` | Fixpoint | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (push_word) |
| `push_word_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы push_word |
| `push_word_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры push_word |
| `is_12` | Definition | булев предикат классификации ленточных разделителей или битовых деревьев (is_12) |
| `is_34` | Definition | булев предикат классификации ленточных разделителей или битовых деревьев (is_34) |
| `is_10_11` | Definition | булев предикат классификации ленточных разделителей или битовых деревьев (is_10_11) |
| `is_8_10_11` | Definition | булев предикат классификации ленточных разделителей или битовых деревьев (is_8_10_11) |
| `is_34_10` | Definition | булев предикат классификации ленточных разделителей или битовых деревьев (is_34_10) |
| `init_enc_bits` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (init_enc_bits) |
| `init_enc_bits_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы init_enc_bits |
| `tmpr_seq_inv` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (tmpr_seq_inv) |
| `init_enc_bits_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры init_enc_bits |
| `mark_step_body` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (mark_step_body) |
| `mark_first_tree` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (mark_first_tree) |
| `mark_first_tree_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы mark_first_tree |
| `tmp_while_chain` | Inductive | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_while_chain) |
| `tmp_while_chain_trans` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_while_chain_trans) |
| `tmp_while_chain_finish` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_while_chain_finish) |
| `mark_first_tree_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры mark_first_tree |
| `unmark_step_R` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (unmark_step_R) |
| `unmark_step_R_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы unmark_step_R |
| `unmark_step_R_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры unmark_step_R |
| `dup_step_body` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (dup_step_body) |
| `dup_to_left` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (dup_to_left) |
| `dup_to_left_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы dup_to_left |
| `dup_to_left_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры dup_to_left |
| `swap_xy_step` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (swap_xy_step) |
| `swap_xy_prog` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (swap_xy_prog) |
| `swap_xy_prog_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы swap_xy_prog |
| `swap_xy_prog_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры swap_xy_prog |
| `check_exact_word` | Fixpoint | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (check_exact_word) |
| `check_tt_prog` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (check_tt_prog) |
| `check_tt_prog_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы check_tt_prog |
| `check_exact_word_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры check_exact_word |
| `check_tt_prog_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры check_tt_prog |
| `enc_frame` | Definition | кодирование кадра продолжения frame в бинарное дерево data |
| `enc_stack` | Definition | кодирование структуры данных (enc_stack) на ленте или в дереве WhileLanguage |
| `enc_stack_top_not_34` | Lemma | кодирование структуры данных (enc_stack_top_not_34) на ленте или в дереве WhileLanguage |
| `enc_stack_syms` | Lemma | кодирование структуры данных (enc_stack_syms) на ленте или в дереве WhileLanguage |
| `ms_step_stack_grow` | Lemma | свойство абстрактной стековой машины вычисления WhileLanguage (ms_step_stack_grow) |
| `ms_right` | Definition | свойство абстрактной стековой машины вычисления WhileLanguage (ms_right) |
| `ms_rep` | Definition | свойство абстрактной стековой машины вычисления WhileLanguage (ms_rep) |
| `eval_branch_prog` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (eval_branch_prog) |
| `ret_top_branch` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (ret_top_branch) |
| `interp_step` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (interp_step) |
| `interp_head_branch` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (interp_head_branch) |
| `interp_step_fast` | Definition | вспомогательная конструкция взаимной симуляции машин Тьюринга и WhileLanguage (interp_step_fast) |
| `even_2m` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (even_2m) |
| `odd_2m1` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (odd_2m1) |
| `eval_branch_prog_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы eval_branch_prog |
| `interp_step_fast_wf` | Lemma | доказательство структурной корректности алфавита ленточной подпрограммы interp_step_fast |
| `interp_step_nonterm_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры interp_step_nonterm |
| `interp_step_term_spec` | Lemma | функциональная и полиномиальная временная спецификация ленточной процедуры interp_step_term |
| `compile_while_prog` | Definition | полная одноленточная программа-интерпретатор фиксированной программы WhileLanguage над польской записью деревьев |
| `compile_while_to_tm` | Definition | компилятор произвольной программы WhileLanguage в корректную одноленточную машину Тьюринга |
| `compile_while_to_tm_valid` | Theorem | доказательство tm_valid для скомпилированной машины compile_while_to_tm p0 |
| `tmp_to_tm_final_step` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_to_tm_final_step) |
| `tmp_to_tm_seq_forward` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_to_tm_seq_forward) |
| `tmp_to_tm_seq_while_agrees` | Lemma | лемма операционной семантики и компиляции структурных программ машины Тьюринга (tmp_to_tm_seq_while_agrees) |
| `compile_while_to_tm_forward_bc` | Theorem | прямая полиномиальная симуляция While -> МТ: прогон битовой цены tb исполняется на одноленточной МТ за O((\|w\|+tb)^5) тактов |
| `tm_not_halted_before_nonhalted` | Lemma | вспомогательная лемма корректности и полиномиальной оценки симуляции (tm_not_halted_before_nonhalted) |
| `compile_while_to_tm_reverse` | Theorem | обратная звучность компилятора While -> МТ: всякая остановка compile_while_to_tm p0 соответствует истинному выводу exec p0 |
| `compile_while_to_tm_accept_iff` | Theorem | двусторонняя эквивалентность вычисления tt_ в WhileLanguage и принятия слова скомпилированной машиной Тьюринга |
| `compile_while_to_tm_reject_iff` | Theorem | двусторонняя эквивалентность возврата отличного от tt_ дерева и отвержения слова машиной Тьюринга |
| `re_tm_iff_while` | Theorem | эквивалентность Чёрча — Тьюринга для полуразрешимых языков: re_TM Lang <-> re_bool_lang Lang |
| `decidable_tm_iff_while` | Theorem | эквивалентность разрешимости на одноленточных машинах Тьюринга и в WhileLanguage |
| `poly_pow5_bound` | Lemma | замкнутость полиномиальных оценок при возведении линейной границы в пятую степень |
| `in_P_while_bitcost_to_tm` | Theorem | вложение класса in_P_While_bitcost в стандартный полиномиальный класс одноленточных машин Тьюринга in_P_TM |
| `in_P_tm_iff_while_bitcost` | Theorem | теорема полиномиальной инвариантности тезиса сложной вычислимости: in_P_TM Lang <-> in_P_While_bitcost Lang |

**Key lemmas (deep):**

- **`fork_exponential_tree_growth`** - Программа iter_dup k за 4k + 1 шагов счёта runs строит дерево, размер которого плюс один равен 2^(k+1): единичная цена Fork не платит за размер. _(unit cost, sharing)_
- **`compile_tm_dec_runs_and_bc`** - Машина, останавливающаяся на слове w за T тактов, моделируется программой compile_tm_dec M с числом шагов runs, линейным по T + \|w\|, и ценой runs_bitcost, квадратичной по T + \|w\|; константы выписаны. _(compiler, simulation)_
- **`compile_while_to_tm_forward_bc`** - Прогон программы p0 на коде слова w с ценой tb моделируется машиной compile_while_to_tm p0 за число тактов, ограниченное пятой степенью от \|w\| + tb с выписанной константой; ответ машины — равен ли результат tt_. _(compiler, polynomial time)_
- **`re_tm_iff_while`** - Язык полуразрешим машиной Тьюринга тогда и только тогда, когда он полуразрешим программой WhileLanguage на коде слова. Рядом decidable_tm_iff_while — то же для разрешимости. _(Turing machine, equivalence)_
- **`in_P_tm_iff_while_bitcost`** - Язык решается машиной за полиномиальное число тактов тогда и только тогда, когда он решается программой за полиномиальную цену runs_bitcost. Для счёта runs доказано одно вложение (in_P_tm_to_while_P). _(polynomial time, bit cost)_

**Uniqueness - score 2 (methods).** Новое в корпусе: формализована калибровка счёта шагов WhileComplexity.v относительно одноленточных детерминированных машин Тьюринга — доказан экспоненциальный рост дерева за линейное число шагов Fork в модели разделения указателей runs, введена битово-аллокационная семантика runs_bitcost и построены двусторонние 0-аксиомные компиляторы МТ <-> WhileLanguage с доказательством эквивалентности классов RE, Decidable и полиномиального класса P (in_P_TM <-> in_P_While_bitcost, с вложением в WhileComplexity.in_P).
> _Caveat:_ Равносильность моделей классическая (Тьюринг; тезис Кобэма — Эдмондса). Двусторонняя полиномиальная равносильность доказана для счёта runs_bitcost, где создание дерева оплачивается его размером. Для счёта runs из WhileComplexity.v (цена Fork — единица) доказано одно вложение: in_P_TM Lang -> in_P (lift_bits_lang Lang); обратное вложение для runs не доказано — горизонт. Оценка компилятора из WhileLanguage в машину — пятая степень от длины слова и цены прогона. Машина одноленточная детерминированная, вход — слово из bool. Вопрос о P и NP остаётся открытой постановкой. Все 262 объявления замкнуты по Print Assumptions.

