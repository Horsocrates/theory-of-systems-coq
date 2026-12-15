# Database - cluster `cs`

_Generated from `cs.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**37 files / 389 Qed.** Score distribution: s5=3 / s4=13 / s3=11 / s2=8 / s1=2 / s0=0

---

## #97 - `src/cs/BoundaryDecidability.v` - score 5 (synthesis+observation)

**Element-drawn vs role-limit-drawn: the decidable finitization boundary; one diagonal, three faces**

- **Topic.** Defines the second-order predicates ElementDrawn (a decision-criterion IS decidable) and RoleLimitDrawn (no total decider — a self-negating diagonal exists), then instantiates them on the discriminant-perfect-square test (number), halting (program) and Cantor (set).
- **Role.** FLAGSHIP of vein A (decidable finitization boundary) + vein E (one diagonal). Imports cs.HaltingRoleLimit; reused by KolmogorovRoleLimit, ScaleFlowUndecidable, RecursionTheorem, ComputationModel.
- **Counts.** Qed 9 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool Arith; cs.HaltingRoleLimit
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
- **Role.** Vein B foundation (finite level). Reused by CountableSelectionFree, DecidableKonig, SelectionWithoutChoiceSynthesis. Generalises the EVT_idx argmax-by-index idea.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List PeanoNat Bool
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
- **Role.** Vein-E/grounding: realises recursion in the actual machine (the constructive counterpart to Kleene/Lawvere recursion). Imports cs.LambdaGrounding.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib; cs.LambdaGrounding (Term/step/lift/subst)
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
- **Role.** ROOT of vein E. Imports cs.HaltingRoleLimit. Feeds RecursionTheorem (Kleene=Lawvere), TarskiUndefinability, RussellViaLawvere.
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib; cs.HaltingRoleLimit (negb_no_fixpoint)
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
- **Imports.** Stdlib: List PeanoNat; cs.RegularElementFloor; cs.PumpingRoleLimit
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
- **Imports.** Stdlib: List PeanoNat; cs.RegularElementFloor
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
- **Imports.** Stdlib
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

**Lemmas (13):**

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
- **Imports.** Stdlib; cs.BoundaryDecidability (Element/RoleLimit)
- **E/R/R.** _Elements:_ программы Prog; семантическое свойство P; решатели dec. _Roles:_ тривиальное свойство = Element-роль (разрешимо); нетривиальное семантическое = роль-ПРЕДЕЛ. _Rules:_ P_extensional; против каждого dec есть Rice-диагональ ⟹ RoleLimitDrawn. _P4:_ семантика программы — role-limit (зависит от поведения, не текста); тотальный семантический решатель = реификация = категориальная ошибка.
- **Classical counterpart.** Rice's theorem is classical; NEW is casting it as a precise Element(trivial)/role-limit(nontrivial-semantic) dichotomy with the diagonal as an instance of the shared engine.
- **Tags.** rice, semantic, role-limit, decidable, diagonal, vein-E
- **Notes.** 15.12.2026 (аудит тома, Часть XV, 336-а): добавлен второй тривиальный случай. Свидетель против всякого решателя здесь — посылка; для определённого языка без посылок — WhileLanguage.no_program_decides_semantics.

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
- **Role.** Cross-branch BRIDGE to «Иерархии и Каскады» (InterLevelCalculus). Replicates flow predicates locally (stale-vo avoidance). Reuses HaltingRoleLimit + BoundaryDecidability.
- **Counts.** Qed 17 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith; cs.HaltingRoleLimit; cs.BoundaryDecidability (replicated flow predicates)
- **E/R/R.** _Elements:_ масштаб-поток ScaleFlow=nat→Q; счётчик не-остановленных шагов nh_count. _Roles:_ flow_element = ограниченный монотонный поток (Element); flow_role_limit = неограниченный (role-limit). _Rules:_ g(c) считает не-halted шаги; ограничен ⟺ останавливается, неограничен ⟺ расходится. _P4:_ та же граница Element/role-limit, что и halting, но в форме ограниченности масштаб-потока иерархии: bounded/unbounded НЕразрешимо, ибо эквивалентно halting.
- **Classical counterpart.** Undecidability of boundedness of a computable monotone sequence (reducible to halting) is classical; NEW is the cross-branch bridge identifying it with the InterLevelCalculus scale-flow Element/role-limit boundary.
- **Tags.** bridge, undecidable, scale-flow, hierarchy, halting, InterLevelCalculus, P4
- **Notes.** 15.12.2026 (342-а): шапка говорит «при посылке»; без посылки — `PremiseCheck.no_program_decides_growth`.

**Lemmas (19):**

| name | kind | role |
|---|---|---|
| `ScaleFlow` | Definition | поток масштаба nat→Q |
| `nondecreasing/bounded_above/unbounded` | Definition | монотонность и (не)ограниченность потока |
| `flow_element` | Definition | монотонный + ограниченный = Element |
| `flow_role_limit` | Definition | монотонный + неограниченный = role-limit |
| `arch_nat` | Lemma | архимедовость: любой Q превзойдён inject_Z натурального |
| `Qle_of_nat_le` | Lemma | перенос ≤ с nat на Q (через Zle_Qle) |
| `RoleLimitDrawn_iff` | Lemma | перенос RoleLimitDrawn по эквивалентности предикатов |
| `nh_count` | Fixpoint | число не-остановленных шагов до n |
| `g` | Definition | масштаб-поток-счётчик inject_Z(nh_count) |
| `nh_count_step/mono` | Lemma | монотонность счётчика |
| `g_nondecreasing` | Lemma | поток g не убывает |
| `nh_count_diverges` | Lemma | при расходимости счётчик растёт неограниченно |
| `g_diverges_unbounded` | Lemma | расходимость ⟹ g неограничен |
| `not_halts_diverges/diverges_iff_not_halts` | Lemma | связь halts/diverges |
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

**Lemmas (17):**

| name | kind | role |
|---|---|---|
| `M2 / m_tr / m_det / m_disc` | Definition | 2x2 целочисленная матрица; след, определитель, дискриминант Δ=tr²−4·det |
| `integer_eigenvalue` | Definition | граница: есть ли ЦЕЛОЕ собственное значение (корень хар. полинома; по моничности = рациональное) |
| `eigenvalue_gives_square` | Lemma | λ ⟹ (2λ−tr)² = Δ — прямое направление |
| `square_gives_eigenvalue` | Lemma | Δ=s² ⟹ λ=(t+s)/2 ∈ Z — чётностный аргумент (s≡t mod 2 автоматически) |
| `integer_eigenvalue_iff_disc_square_Z` | Theorem | ★ целочисленная eigenvalue-эквивалентность (Z-сестра Q-теоремы foundation/DiscriminantCompleteEigenvalue) |
| `is_squareZ / is_squareZ_iff` | Definition | Z-тест полного квадрата поверх nat-решателя is_square (#97); отрицательные — никогда не квадраты |
| `matrix_boundary_element_drawn` | Theorem | ★ числовая грань на НАСТОЯЩЕМ объекте: ElementDrawn integer_eigenvalue |
| `golden_role_limit / boost345_element / boost345_eigenvalue_nine / hadamard_role_limit` | Example | атлас: Δ=5 (φ) и Δ=8 (√2) — role-limit; Δ=64 — Element (собственные 9 и 1, ось 3-4-5) |
| `SelfReflective` | Definition | Форма-2: для каждого dec есть d с Side d <-> dec d = false (расселовская форма) |
| `self_reflective_role_limit` | Theorem | Форма-2 ⟹ RoleLimitDrawn (наименование гипотезы движка #97) |
| `element_drawn_excludes_self_reflective` | Theorem | ★★ ДИХОТОМИЯ: две формы несовместимы (одно negb-семя) |
| `diagonal_side / diagonal_boundary_element_drawn` | Lemma | диагональная граница ВСЕГДА Element-drawn (negb∘diag — её решатель) |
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
- **Notes.** Фактический счёт: 22 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 37 объявлений Closed under the global context. В шапке (строки 33–42) упомянуты имена [iter_step_halted_stable], [T_predicate_monotone], [compute_correct], [recursion_theorem_abstract], которым в коде отвечают config_at_halted_stable, T_pred_monotone, compute_unique и эта-тождество recursion_theorem_identity. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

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
- **Notes.** Фактический счёт: 25 Qed (0 Admitted, 0 собственных аксиом). По pa-all.tsv все 33 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 09, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора; разборы ключевых теорем сверены выборочно.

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

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `data/prog/exec/Halts` | Inductive/Definition | язык: данные, программы, исполнение |
| `exec_det/code_injective` | Lemma | исполнение однозначно; разные программы имеют разные коды |
| `diag/no_program_decides_halting` | Definition/Theorem | ★ ни одна программа не решает остановку: программа удваивает вход, спрашивает решателя и делает наперекор |
| `no_program_decides_semantics` | Theorem | ★ Райс: нетривиальное свойство поведения ни одна программа не решает; сведение к остановке |
| `Complex/no_program_outputs_complex` | Definition/Theorem | ★ Берри: нет программы, выдающей по всякой границе объект с описанием длиннее границы |
| `no_program_decides_complexity` | Theorem | ★ ни одна программа не решает, длиннее ли границы кратчайшее описание |
| `pigeon/not_all_numerals_short` | Lemma | коротких программ конечное число, поэтому объекты с длинным описанием есть |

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

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `runs/runs_exec/exec_runs/halts_iff_runs` | Inductive/Lemma/Theorem | исполнение с числом шагов совпадает с исполнением |
| `run/run_complete/run_sound` | Fixpoint/Lemma | интерпретатор с горючим верен в обе стороны |
| `halts_by/halts_by_decided/halts_iff_by` | Definition/Theorem | ★ остановка за n шагов разрешима; остановка = остановка за некоторое n |
| `in_P/in_NP/P_equals_NP` | Definition | классы с ценой; вопрос назван, ответа нет |
| `P_subset_NP` | Theorem | P внутри NP |
| `NP_decidable` | Theorem | ★ всякая задача из NP разрешима перебором сертификатов |

**Key lemmas (deep):**

- **`NP_decidable`** - Без слова «многочленной» вопрос о P и NP решён: решатель у задачи из NP есть всегда. Содержание вопроса — в цене. _(NP, decidability)_

**Uniqueness - score 2 (methods).** Вопрос P = NP выражен в корпусе точно: с числом шагов и размером сертификата.
> _Caveat:_ Определения и теоремы классические. Совпадение счёта шагов с временем машины Тьюринга не формализовано; P = NP не доказано и не опровергнуто.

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

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `Grammar/gen/context_free` | Record/Inductive/Definition | класс контекстно-свободных языков |
| `regular_is_context_free` | Theorem | ★ всякий регулярный язык контекстно-свободен |
| `regular_strictly_inside_context_free` | Theorem | ★ включение строгое |
| `regular_complement/regular_intersection/regular_union` | Theorem | регулярные языки замкнуты; число состояний остаётся конечным |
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

**Lemmas (2):**

| name | kind | role |
|---|---|---|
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

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `two_axioms_decide/every_boundary_drawn` | Theorem | ★ две аксиомы вместе дают решатель всякой границе |
| `self_negation_fails` | Theorem | ★ посылка о самоотрицании всякой функции с ними не выполняется |
| `full_semantic_recursion_fails` | Theorem | ★ полная семантическая рекурсия невозможна |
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
- **Imports.** Stdlib: PeanoNat, Compare_dec, List, Lia, Bool, FinFun; ToS: cs.WhileLanguage; From ToS Require foundation.RoleLimitLadder.
- **E/R/R.** _Elements:_ строки; программы языка; стадии перебора _Roles:_ длина кратчайшего описания — предел-роль; описание — Element _Rules:_ описаний короче n меньше, чем строк длины n; ступень учитывает первые программы _P4:_ каждая ступень вычисляется; правило, называющее последнюю, решало бы сложность
- **Classical counterpart.** Kolmogorov complexity: incompressibility by counting, upper semicomputability — classical.
- **Tags.** Kolmogorov, description length, undecidability, role-limit
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `few_strings_save_c_bits/not_every_string_is_shortened` | Theorem | ★ счёт: почти все строки почти несжимаемы |
| `some_string_is_not_shortened` | Theorem | ★ несжимаемая строка находится перебором |
| `stage/stage_is_a_description/stage_does_not_grow/stage_reaches_every_description` | Fixpoint/Theorem | ★ процесс приближения сверху |
| `complex_iff_every_stage` | Theorem | ★ сложность — утверждение обо всех ступенях |
| `shortest_description_settles/shortest_description_not_not` | Theorem | цена последней ступени — LPO; без посылок — двойное отрицание |
| `a_bound_for_settling_decides` | Theorem | ★ правило последней ступени решало бы сложность |
| `description_length_is_a_role_limit` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`a_bound_for_settling_decides`** - Сравнение с мерой информации: у lg погрешность ступени известна наперёд, здесь правило погрешности решает неразрешимое. _(modulus, undecidability)_
- **`description_length_is_a_role_limit`** - Три свойства процесса и WhileLanguage.no_program_decides_complexity. _(role-limit, Kolmogorov)_

**Uniqueness - score 3 (new-framing).** Две меры информации различены по процессу: погрешность энтропии известна, погрешность длины описания назвать нельзя.
> _Caveat:_ Факты классические; независимость от языка не заявлена.

