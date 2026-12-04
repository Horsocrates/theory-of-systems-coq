# Database - cluster `combinatorics`

_Generated from `combinatorics.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**9 files / 100 Qed.** Score distribution: s5=0 / s4=0 / s3=5 / s2=4 / s1=0 / s0=0

---

## #1862 - `src/combinatorics/ErdosSzekeres.v` - score 2 (methods)

**Erdős-Szekeres via L5/μ: monotone subsequence existence by pigeonhole**

- **Topic.** Pigeonhole-via-mu_le finds the smallest j with a previous collision; abstract Erdős-Szekeres via length-pair encoding gives monotone subsequence existence.
- **Role.** Foundation of combinatorics cluster (vein C/B applications of L5). Reused conceptually by M2/M5 cycle pigeonhole.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool List Lia; cs.MuRecursion
- **E/R/R.** _Elements:_ конечная последовательность; пары индексов; длины подпоследовательностей. _Roles:_ роль монотонности; роль свидетеля коллизии (наименьший j через mu_le). _Rules:_ pair_encode инъективен; pigeon: \|dom\|>\|cod\| ⟹ коллизия; формула n²+1. _P4:_ вся комбинаторика ограничена n; L5 извлекает наименьший свидетель — без classical existence.
- **Classical counterpart.** Erdős–Szekeres (1935): any sequence of n²+1 distinct numbers contains a monotone subsequence of length n+1. Classical proof uses pigeonhole on length-pair encoding; NEW is recasting pigeon-via-mu_le as a CONSTRUCTIVE WITNESS EXTRACTION (smallest colliding j) rather than a classical existence.
- **Tags.** erdos-szekeres, pigeon, mu_le, vein-C, combinatorics
- **Notes.** Placeholder num: TBD on _files.tsv reconciliation (append-exception convention).

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `NoDup_map_seq/injective_bound/incl_bounded_seq` | Lemma | инъективные отображения ограничены |
| `has_prev_collision/first_collision_j` | Definition | поиск наименьшего j с предыдущей коллизией через mu_le |
| `pigeonhole_via_L5` | Theorem | ★ pigeon как L5-извлечение |
| `pair_encode/pair_encode_bound/pair_encode_inj` | Definition | 0-based пары и инъективность |
| `abstract_erdos_szekeres` | Theorem | ★ длина последовательности > n² ⟹ существует монотонная подпоследовательность длины n+1 |
| `erdos_szekeres_contrapositive` | Theorem | контрапозитивный вариант |

**Key lemmas (deep):**

- **`pigeonhole_via_L5`** - Pigeonhole как μ-извлечение: наименьший j с предыдущей коллизией находится mu_le-поиском. КЛАССИЧЕСКОЕ pigeon = «существует коллизия»; ЗДЕСЬ — конкретный наименьший свидетель. Уровень не theorem-new (Эрдёш-Секереш классичен), но methods: способ замены classical existence на L5-конструктив. _(pigeon, mu_le, witness, no-classical-existence)_
- **`abstract_erdos_szekeres`** - Главная теорема: pigeon на (i,j)-парах через pair_encode (биективен на бок-bounded пары). При длине > n² есть коллизия пар (длина-возр, длина-убыв), что даёт монотонную подпоследовательность длины n+1. Классична; новизна в конструктивной реализации pigeon-engine. _(erdos-szekeres, pigeon, vein-C)_

**Uniqueness - score 2 (methods).** Конструктивная реализация Эрдёша-Секереша через L5/μ pigeonhole (наименьший j извлекается mu_le, не классическим существованием).
> _Caveat:_ Сама теорема классична (1935); ново только формализационное обрамление — L5-извлечение наименьшего свидетеля как замена classical existence.

---

## #1863 - `src/combinatorics/HallsMarriage.v` - score 2 (methods)

**Strong Hall's marriage via greedy-with-μ: constructive SDR**

- **Topic.** System of distinct representatives via greedy algorithm: at each step, find smallest unused element of current set via mu_le. Strong Hall hypothesis (|U_i| free) suffices.
- **Role.** Combinatorics-cluster matching infrastructure. Demonstrates L5/μ matching the existence pattern. Building block for graph matching extensions (König, Gale-Shapley).
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool List Lia; cs.MuRecursion
- **E/R/R.** _Elements:_ семейство множеств U_0,...,U_{n-1}; SDR = инъективное представительство. _Roles:_ роль представителя; роль использованных vs свободных элементов; роль pigeon-избытка. _Rules:_ find_unused через mu_le; greedy_sdr_aux строит SDR пошагово; strong_hall: \|U_i\| > i после i шагов. _P4:_ вся комбинаторика финитна; greedy ограничен n шагами; mu_le детерминистичен.
- **Classical counterpart.** Hall's marriage theorem (1935): a system of distinct representatives exists iff \|N(S)\| ≥ \|S\| for every S. Classical proofs use augmenting paths or induction; NEW is the constructive greedy-with-mu_le that builds the SDR DIRECTLY when 'strong Hall' (each set has \|U_i\| free elements after i steps) holds.
- **Tags.** hall, sdr, matching, greedy, mu_le, combinatorics
- **Notes.** Placeholder num: TBD on _files.tsv reconciliation.

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `is_sdr/in_list` | Definition | SDR-предикат и список-членство |
| `find_unused/find_unused_some_iff/find_unused_none_iff` | Definition/Lemma | mu_le-поиск наименьшего неиспользованного |
| `remove_NoDup_length/remove_NoDup_preserves` | Lemma | remove сохраняет NoDup, длина-1 |
| `greedy_sdr_aux/greedy_sdr` | Definition | greedy-конструкция SDR |
| `greedy_sdr_aux_correct/greedy_sdr_correct` | Theorem | корректность greedy |
| `find_unused_exists_long` | Lemma | pigeon-хелпер: длинный список + достаточно много свободных ⟹ find_unused успешен |
| `strong_hall/strong_hall_sdr_exists` | Definition/Theorem | ★ strong Hall ⟹ существует SDR (constructively) |

**Key lemmas (deep):**

- **`strong_hall_sdr_exists`** - Конструктивное SDR-существование: strong Hall (\|U_i\| > i после i шагов = pigeon-избыток) даёт явный greedy-алгоритм. Не классический Hall (требующий \|N(S)\| ≥ \|S\|), а УСИЛЕННАЯ форма с pigeon-избытком — конструктивно сильнее, классически слабее. Уровень methods: формализация greedy через mu_le. _(hall, sdr, greedy, mu_le, constructive)_
- **`find_unused_exists_long`** - Pigeon-pattern: если множество длиной > k содержит > k уникальных элементов, mu_le находит свободный. Ядро greedy-аргумента. Кооперируется с remove-машинерией. _(pigeon, find-unused, mu_le)_

**Uniqueness - score 2 (methods).** Конструктивный SDR через greedy-with-mu_le под strong Hall (pigeon-избыток). Альтернатива классическому Hall'у с augmenting paths.
> _Caveat:_ Strong Hall классически тривиален (классический Hall сильнее: при |N(S)| ≥ |S| доказать SDR через теорему о расширении). Ново — формализация greedy через mu_le, не сама теорема.

---

## #1864 - `src/combinatorics/GreedyColoring.v` - score 3 (new-framing)

**Greedy graph coloring: χ(G) ≤ Δ⁻(G) + 1 via L5/μ**

- **Topic.** Greedy assigns to vertex x the smallest color k ≤ K not used by backward neighbors. mu_le extracts smallest color deterministically. Pigeonhole guarantees k exists.
- **Role.** Deep combinatorics M1 (this session). Foundation file for graph coloring pillar. Reused conceptually by future Brooks/Vizing/Bipartite/Planar extensions.
- **Counts.** Qed 18 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool List Lia
- **E/R/R.** _Elements:_ вершины [0..n-1]; цвета [0..K]; список-prev накопленных цветов. _Roles:_ роль backward-соседа; роль forbidden-цвета; роль наименьшего разрешённого. _Rules:_ color_ok prev i k = forallb (для всех y<i с adj y i: prev[y] ≠ k); build_colors добавляет mu_le-выбор; pigeon: K+1 ≥ Δ⁻+1. _P4:_ вся рекурсия ограничена n; mu_le-поиск bound K; pigeon-via-remove_one конструктивен.
- **Classical counterpart.** Folklore: χ(G) ≤ Δ(G) + 1 by greedy coloring in any vertex order. NEW is the stronger statement χ(G) ≤ Δ⁻(G) + 1 (backward degree only) plus full L5/μ formalization with pigeon-via-remove_one.
- **Tags.** greedy, coloring, L5, mu_le, pigeon, remove-one, M1, combinatorics
- **Notes.** M1 of deep combinatorics pyramid. Placeholder num: TBD on _files.tsv reconciliation.

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `mu_le/mu_le_sound/mu_le_none_all_false/mu_le_complete` | Fixpoint/Lemma | L5/μ инфраструктура |
| `remove_one/remove_one_length/remove_one_preserves` | Fixpoint/Lemma | remove-one элемент из списка |
| `exists_color_outside_K` | Lemma | ★ pigeon: длина ≤ K ⟹ некоторый k ≤ K не в списке |
| `adj_rel/forbidden_colors/color_ok` | Definition | граф + проверка корректности цвета |
| `color_ok_from_not_in/color_ok_correct` | Lemma | soundness color_ok |
| `build_colors/build_colors_length/build_colors_step/build_colors_nth_stable` | Fixpoint/Lemma | ★ greedy-конструкция списка цветов |
| `back_degree/forbidden_colors_length_eq/greedy_step_succeeds` | Definition/Lemma | оценка через backward-степень |
| `back_deg_bounded/build_colors_proper/build_colors_bounded` | Definition/Theorem | ★ greedy даёт правильную раскраску с цветами ≤ K |
| `is_proper_coloring/greedy_coloring/greedy_proper_symmetric/greedy_uses_at_most_K_plus_1_colors` | Definition/Theorem | ★ финальная теорема: χ(G) ≤ Δ⁻+1 для симметричных irreflexive графов |
| `empty_graph_back_deg_0/empty_graph_chromatic` | Example/Corollary | пример: пустой граф — 1 цвет |

**Key lemmas (deep):**

- **`build_colors_proper`** - Правильность greedy: для любого ребра x<y с adj x y, цвета различны. ДОКАЗАТЕЛЬСТВО опирается на (1) stability nth (раннее не меняется) + (2) mu_le возвращает k с color_ok = true ⟹ k ≠ prev[x]. Класс standard greedy proof, ново — формализация через L5/μ-минимум + pigeon-via-remove_one (не через классический pigeon). _(greedy, coloring, mu_le, proper)_
- **`exists_color_outside_K`** - ★ ЯДРО pigeonhole в L5-форме: список длиной ≤ K имеет некоторый k ≤ K вне его. ДОКАЗАТЕЛЬСТВО индукцией на K с remove_one (если K ∈ L, удалить и применить IH на K-1; иначе K — свободный). КОНСТРУКТИВНО даёт свидетеля. Это сам L5-pigeon-engine. _(pigeon, remove-one, constructive, L5)_
- **`greedy_proper_symmetric`** - Капстоун: симметричный irreflexive граф ⟹ greedy даёт proper coloring. Объединяет build_colors_proper с симметрией: для x<y используем proper напрямую; для y<x — переход через сим. Бонус: каждый цвет ≤ K. _(greedy, symmetric, irreflexive, capstone)_

**Uniqueness - score 3 (new-framing).** χ(G) ≤ Δ⁻(G)+1 через L5/μ: greedy = build_colors_step с mu_le, pigeon = exists_color_outside_K через remove_one. Усиленная форма bound (backward degree, не полная Δ) + полная axiom-free формализация.
> _Caveat:_ Folklore-результат (greedy coloring), сама теорема не нова. Уровень — переосмысление через L5/μ оператор + конструктивный pigeon. Brooks (χ ≤ Δ кроме K_n/odd cycles) — открыто.

---

## #1865 - `src/combinatorics/CycleInPermutation.v` - score 3 (new-framing)

**Cycle existence in finite permutations via L5/μ + constructive pigeonhole**

- **Topic.** For permutation σ of [0..n-1] and x<n: exists k, 1 ≤ k ≤ n, σ^k(x) = x. Proof: NoDup-bounded-length pigeon on iterates list, find collision indices, derive cycle via iter_inj.
- **Role.** Deep combinatorics M2 (this session). Foundation for orbit/cycle theory. Reused by M3-M7.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool List Lia
- **E/R/R.** _Elements:_ перестановка σ : nat→nat; итерации iter_sigma σ k x; список [iter 0..n]. _Roles:_ роль перестановки (инъективна); роль pigeon (n+1 значений в n слотах); роль cycle_length (наименьший положительный период). _Rules:_ iter_inj: σ^k инъективна; pigeon: NoDup + values < n ⟹ length ≤ n; cycle_length = mu_le. _P4:_ ВСЁ финитно: список длины S n, ограничен < n; cycle_length ≤ n; mu_le extract smallest.
- **Classical counterpart.** Folklore: every finite permutation has cycles. Classical proof uses pigeon on iterates {σ^0(x), σ^1(x), ..., σ^n(x)} (n+1 values in n slots). NEW is the full L5/μ formalization with constructive NoDup-bounded-length pigeon (via remove_one) plus mu_le-canonical cycle_length.
- **Tags.** cycle, permutation, pigeon, mu_le, NoDup, M2, combinatorics
- **Notes.** M2 of deep combinatorics pyramid. Foundation for M3-M7.

**Lemmas (11):**

| name | kind | role |
|---|---|---|
| `mu_le/mu_le_sound/mu_le_none_all_false` | Fixpoint/Lemma | L5/μ инфраструктура |
| `remove_one/remove_one_in/remove_one_length_in/NoDup_remove_one/remove_one_in_neq` | Fixpoint/Lemma | NoDup-сохраняющий remove |
| `nodup_bounded_length` | Lemma | ★ NoDup + values < n ⟹ length ≤ n (constructive pigeon ядро) |
| `is_perm` | Definition | перестановка [0..n-1] = bounded + injective |
| `iter_sigma/iter_bound/iter_inj/iter_compose` | Fixpoint/Lemma | итерации σ + ограниченность + инъективность + композиция |
| `iterates_list/iterates_list_length/iterates_list_bound` | Definition/Lemma | список iter 0..n + длина S n + bound |
| `iterates_have_dup` | Lemma | ★ iterates_list НЕ NoDup (pigeon на n+1 значений) |
| `first_repeat/not_nodup_dup_indices` | Definition/Lemma | извлечение пары коллизирующих индексов из not-NoDup |
| `iterates_collision_indices` | Lemma | ★ существует i<j≤n с iter i x = iter j x |
| `cycle_exists` | Theorem | ★★ главная теорема: ∃ k, 1 ≤ k ≤ n, iter k x = x |
| `cycle_length/cycle_length_some/cycle_length_minimal` | Definition/Theorem | ★ канонический наименьший период через mu_le |

**Key lemmas (deep):**

- **`cycle_exists`** - Главная теорема: всякая конечная перестановка имеет цикл через любой элемент. ДОКАЗАТЕЛЬСТВО: 3 шага — (1) iterates [iter 0..n] x содержат коллизию (pigeon), (2) от пары i<j с iter i = iter j через iter_inj получаем iter (j-i) x = x, (3) k = j-i в [1..n]. Уровень — methods (теорема классична, formalization L5/μ-aligned). _(cycle, permutation, pigeon, iter_inj)_
- **`nodup_bounded_length`** - ★★ Сердце pigeon в L5-форме: NoDup-список с values < n имеет length ≤ n. ДОКАЗАТЕЛЬСТВО индукцией на n с remove_one (для S n': если n' ∈ L удалить и применить IH с bound n'; иначе все < n' и IH применяется). КОНСТРУКТИВНО, без classical, ядро pigeon-arithmetic. _(pigeon, NoDup, remove-one, constructive, L5-core)_
- **`cycle_length_minimal`** - ★ L5-минимальность: cycle_length возвращает НАИМЕНЬШИЙ положительный период через mu_le_minimal. Никакой k' < k не даёт iter k' x = x. Это L5/μ-каноничность периода — ключ для M4 (PermutationOrder), M5 (FixedPoints), M6 (Involutions). _(cycle_length, minimal, mu_le, canonical)_

**Uniqueness - score 3 (new-framing).** Существование цикла перестановки через NoDup-bounded-length pigeon (constructive remove_one) + cycle_length как L5/μ-канонический наименьший период. Фундамент для M3-M7 (orbit/order/fixed/involutions).
> _Caveat:_ Сама теорема (всякая перестановка распадается на циклы) классична. Ново — формализация pigeon через remove_one (constructive) + cycle_length как mu_le-extraction.

---

## #1866 - `src/combinatorics/CycleDecomposition.v` - score 3 (new-framing)

**Orbit structure: partition via orbit_same / disjoint**

- **Topic.** orbit(x) = list of iter 0..(cycle_length-1) x. Theorems: x ∈ orbit(x), closed under σ, symmetric (y ∈ orbit(x) ⟹ x ∈ orbit(y) via mod-reduction), orbit_same as sets, orbit_partition.
- **Role.** Deep combinatorics M3 (this session). Provides equivalence-relation structure on permutation domain. Foundation for M7 (OrbitMin).
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool List Lia; combinatorics.CycleInPermutation
- **E/R/R.** _Elements:_ орбита = list nat = [x, σx, σ²x, ..., σ^(k-1)x]. _Roles:_ роль представителя цикла; роль закрытости (σ переводит орбиту в себя); роль симметричности (orbit_same). _Rules:_ orbit_wraps: iter k x = x; orbit_closed_sigma: σ перебрасывает внутри; mod-редукция: iter (m mod k) y = iter m y. _P4:_ финитная орбита длины ≤ n; mod-редукция конечна; partition децидабельна.
- **Classical counterpart.** Folklore: orbits of a permutation partition the domain. NEW is the constructive orbit_same theorem via mod-reduction (Nat.Div0.div_mod) + orbit_partition (either same or disjoint).
- **Tags.** orbit, partition, symmetric, mod-reduction, equivalence, M3, combinatorics
- **Notes.** M3 of deep combinatorics pyramid.

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `orbit/orbit_length/x_in_orbit/orbit_bound/orbit_in_iff` | Definition/Theorem | базовая структура орбиты |
| `orbit_wraps/orbit_closed_sigma/orbit_closed_iter` | Lemma | ★ закрытость под σ и iter |
| `orbit_symmetric` | Theorem | ★ y ∈ orbit(x) ⟹ x ∈ orbit(y) через mod-редукцию |
| `iter_in_orbit_any` | Theorem | ★ любая iter m x в orbit (через mod cycle_length) |
| `orbit_same` | Theorem | ★★ orbit x = orbit y как множества |
| `orbit_partition` | Theorem | ★★ orbits либо равны либо непересекаются |

**Key lemmas (deep):**

- **`orbit_symmetric`** - ★★ y ∈ orbit(x) ⟹ x ∈ orbit(y). ТЕХНИКА: если y = iter i x, то iter (k-i) y = iter k x = x. Но (k-i) может быть > k_y (длина цикла y), поэтому нужна mod-редукция: iter ((k-i) mod k_y) y = iter (k-i) y = x. Использует Nat.Div0.div_mod для (k-i) = k_y*q + r и Hround для iter (k_y*q) y = y. Не тривиально. _(orbit, symmetric, mod-reduction, div_mod)_
- **`orbit_same`** - ★★ Если y ∈ orbit(x), то orbit(x) = orbit(y) как множества (forall z, In z orbit_x ↔ In z orbit_y). ДОКАЗАТЕЛЬСТВО через orbit_symmetric + orbit_closed_iter: z = iter i x ⟹ iter i x ∈ orbit y (закрытость орбиты y под iter, поскольку x ∈ orbit y). _(orbit, set-equality, closure)_
- **`orbit_partition`** - ★★ Любые два orbits либо РАВНЫ как множества, либо НЕПЕРЕСЕКАЮТСЯ. ТРАНЗИТИВНОСТЬ-аргумент: если z ∈ orbit x ∩ orbit y, то orbit z = orbit x и orbit z = orbit y ⟹ orbit x = orbit y. Это даёт partition-структуру (equivalence relation). _(partition, equivalence, disjoint-or-equal)_

**Uniqueness - score 3 (new-framing).** Orbit-структура с явным orbit_same и orbit_partition через mod-редукцию. Конструктивная equivalence relation на [0..n-1] = orbit-разбиение.
> _Caveat:_ Структурная теория орбит классична. Ново — формализация через mod-редукцию + явный orbit_partition. Mirsky/Dilworth-style chain/antichain декомпозиция — открыто.

---

## #1867 - `src/combinatorics/PermutationOrder.v` - score 3 (new-framing)

**Order characterization: σ^m = id iff cycle_length divides m**

- **Topic.** iter σ^m(x) = x ⟺ cycle_length(x) | m. Direction: (⟹) via cycle_length_minimal (no smaller r < k has iter r x = x). (⟸) via Hround (iter (k*q) x = x). Plus factorial bound for existence.
- **Role.** Deep combinatorics M4 (this session). Bridge from cycle structure to group order. Specialized in M5 (m=1, fixed points), M6 (m=2, involutions).
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool List Lia; combinatorics.CycleInPermutation
- **E/R/R.** _Elements:_ перестановка σ; экспонента m; cycle_length k = период. _Roles:_ роль идентификатора (σ^m = id); роль делимости (k \| m). _Rules:_ iter (k*q) x = x; iter_eq_x ⟹ k \| m через minimality; factorial n кратно каждому k ≤ n. _P4:_ ВСЁ финитно; m свободно но cycle_length ≤ n; factorial-bound = явный универсальный m.
- **Classical counterpart.** Group theory of S_n: order(σ) = LCM of cycle lengths; σ^m = id iff m divisible by every cycle length. NEW is the constructive characterization via cycle_length_minimal + mod arithmetic, with order_exists via factorial bound.
- **Tags.** order, permutation, divisibility, cycle_length, factorial, M4, combinatorics
- **Notes.** M4 of deep combinatorics pyramid. Generalizes M5/M6 (specializations m=1, m=2).

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `iter_round` | Lemma | ★ iter (k*q) x = x (multiples of cycle length) |
| `iter_eq_x_implies_div` | Lemma | ★ iter m x = x ⟹ k \| m (через cycle_length_minimal) |
| `iter_id_iff_div` | Theorem | ★★ ГЛАВНАЯ: iter m x = x ⟺ m mod k = 0 |
| `perm_identity_iff` | Theorem | ★ σ^m = id (pointwise) ⟺ ∀ x, cycle_length(x) \| m |
| `factorial/factorial_pos/divides_factorial` | Fixpoint/Lemma | n! и k \| n! для k ∈ [1..n] |
| `order_exists` | Theorem | ★ ∃ m ≥ 1 такое что σ^m = id (через factorial) |

**Key lemmas (deep):**

- **`iter_id_iff_div`** - ★★ ГЛАВНАЯ характеризация: iter σ^m x = x ⟺ cycle_length(x) \| m. (⟹) ЯДРО: предположим k ∤ m, разделим m = k*q + r с r ∈ (0, k). Тогда iter m x = iter r (iter (k*q) x) = iter r x (через Hround). Это даёт iter r x = x с r ∈ (0, k), что противоречит cycle_length_minimal. (⟸) ТРИВИАЛЬНО: m = k*q ⟹ iter m x = x через iter_round. _(order, divisibility, cycle_length_minimal, mod)_
- **`perm_identity_iff`** - ★ Глобальная характеризация: σ^m = id поточечно на [0..n-1] ⟺ для каждой орбиты её длина делит m. Объединяет iter_id_iff_div через все элементы. Корень для order(σ) = LCM cycle_lengths (которое доказуемо через эту теорему). _(identity, global, lcm-implicit)_
- **`order_exists`** - ★ ЯВНОЕ свидетельство существования: m = n! работает (поскольку n! кратно каждому cycle_length ≤ n). Не оптимально (оптимально = LCM), но конструктивно показывает, что order существует. divides_factorial доказывается индукцией с mod_mul. _(existence, factorial, constructive-witness)_

**Uniqueness - score 3 (new-framing).** σ^m = id характеризация через cycle_length (минимальный период) + явное existence через факториал. Связь cycle_length_minimal с групповым порядком.
> _Caveat:_ Сама теорема (order = LCM cycle lengths) классична. Ново — формализация через mu_le-минимальность + factorial-existence (не LCM-extraction).

---

## #1868 - `src/combinatorics/PermutationFixedPoints.v` - score 2 (methods)

**Fixed points = cycles of length 1**

- **Topic.** σ(x) = x ⟺ cycle_length(x) = Some 1. Bidirectional through cycle_length_minimal (forward) and orbit_wraps (backward).
- **Role.** Deep combinatorics M5 (this session). Specialization of M4 at m=1. Foundation for derangement count theory.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool List Lia; combinatorics.CycleInPermutation
- **E/R/R.** _Elements:_ перестановка σ; неподвижная точка x с σ(x) = x; цикл длины 1. _Roles:_ роль fixed (σ x = x); роль minimal period (cycle_length = 1). _Rules:_ iter_sigma σ 1 x = σ x; cycle_length 1 ⟺ iter 1 x = x ⟺ σ x = x. _P4:_ финитно; cycle_length_minimal даёт L5-связь.
- **Classical counterpart.** Trivial: σ(x) = x iff x is a fixed point iff cycle length is 1. NEW is bidirectional formalization via cycle_length_minimal (the L5/μ-link).
- **Tags.** fixed, cycle_length, minimality, identity, M5, combinatorics
- **Notes.** M5 of deep combinatorics pyramid. Specialization of M4 at m=1.

**Lemmas (6):**

| name | kind | role |
|---|---|---|
| `iter_sigma_1` | Lemma | iter σ 1 x = σ x |
| `fixed_iff_cycle_length_1` | Theorem | ★★ ГЛАВНАЯ: σ x = x ⟺ cycle_length = Some 1 |
| `fixed_point_iter` | Theorem | σ x = x ⟹ iter k x = x для всех k |
| `non_fixed_cycle_length_ge_2` | Theorem | σ x ≠ x ⟹ cycle_length ≥ 2 |
| `cycle_length_1_implies_fixed` | Corollary | обратное направление как corollary |
| `identity_is_perm/identity_cycle_length_1` | Lemma/Theorem | ★ тождество — перестановка с cycle_length везде = 1 |

**Key lemmas (deep):**

- **`fixed_iff_cycle_length_1`** - ★★ Связь fixed ↔ cycle_length=1 через cycle_length_minimal. (⟹) Если σx=x, то iter 1 x = x. По cycle_length_minimal, нет k' < cycle_length с iter k' x = x; но 1 — кандидат, значит cycle_length ≤ 1. Поскольку cycle_length ≥ 1, она = 1. (⟸) cycle_length=1 ⟹ iter 1 x = x = σ x. L5-минимальность — ядро. _(fixed, cycle_length, minimality, L5)_
- **`identity_cycle_length_1`** - Капстоун-пример: тождественная перестановка — every cycle_length = 1. ПРЯМОЕ применение fixed_iff_cycle_length_1: idenitity_fixes даёт σx=x, поэтому cycle_length = 1. _(identity, capstone-example)_

**Uniqueness - score 2 (methods).** Bidirectional fixed-point characterization через L5/μ-минимальность cycle_length. Простое следствие M4 (m=1 case), но изолирует ключевой механизм минимальности.
> _Caveat:_ Тривиальная теорема (fixed point ⟺ cycle of length 1). Уровень methods: показывает, как cycle_length_minimal даёт bidirectional связь.

---

## #1869 - `src/combinatorics/PermutationInvolution.v` - score 2 (methods)

**Involutions: σ² = id iff cycles are length 1 or 2**

- **Topic.** σ² = id pointwise ⟺ every cycle_length ∈ {1, 2}. Proof via M4 (iter_id_iff_div) with m=2 + divides_2_iff (divisors of 2 are 1 and 2). Transposition property follows.
- **Role.** Deep combinatorics M6 (this session). Specialization of M4 at m=2. Foundation for involution-count theory (telephone numbers).
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool List Lia; combinatorics.CycleInPermutation; combinatorics.PermutationOrder
- **E/R/R.** _Elements:_ перестановка σ; инволюция σ² = id; цикл длины 1 (fixed) или 2 (transposition). _Roles:_ роль involution; роль divisor of 2 = {1, 2}. _Rules:_ divides_2_iff: 2 mod k = 0 ⟺ k ∈ {1, 2}; iter_id_iff_div специализирован m=2. _P4:_ финитно; делители 2 явно перечислены.
- **Classical counterpart.** Group theory: an involution is σ with σ² = id; equivalent to cycles being length 1 or 2 (fixed points and transpositions). NEW is the formalization as specialization of M4 (PermutationOrder iter_id_iff_div) at m=2 + the divides_2_iff lemma.
- **Tags.** involution, transposition, cycle_length, M6, specialization, combinatorics
- **Notes.** M6 of deep combinatorics pyramid. Specialization of M4 at m=2.

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `divides_2_iff` | Lemma | ★ k \| 2 ⟺ k = 1 ∨ k = 2 |
| `involution_iff_cycle_12` | Theorem | ★★ ГЛАВНАЯ: σ² = id ⟺ ∀ x, cycle_length ∈ {1, 2} |
| `involution_cycle_length_bound` | Theorem | инволюция ⟹ length ≤ 2 |
| `cycle_length_2_transposition` | Theorem | ★ cycle_length = 2 ⟹ σ x ≠ x И σ(σ x) = x |
| `identity_is_involution` | Theorem | id² = id |

**Key lemmas (deep):**

- **`involution_iff_cycle_12`** - ★★ ГЛАВНАЯ инволюция-характеризация: специализация M4's iter_id_iff_div при m=2. (⟹) σ²=id ⟹ cycle_length \| 2 ⟹ ∈ {1, 2}. (⟸) cycle_length ∈ {1, 2} ⟹ k \| 2 ⟹ σ²=id. ДВЕРЬ — divides_2_iff характеризует делители 2. _(involution, specialization, M4-corollary)_
- **`cycle_length_2_transposition`** - ★ Если cycle_length=2, то цикл — транспозиция: σ x ≠ x И σ(σ x) = x. (1) σx≠x: иначе cycle_length=1<2, противоречие cycle_length_minimal. (2) σ(σx)=x: iter 2 x = x по cycle_length_some. _(transposition, cycle_length_2)_

**Uniqueness - score 2 (methods).** Инволюции характеризованы как σ² = id ⟺ cycle_lengths ⊆ {1,2}. Прямая специализация M4 (iter_id_iff_div m=2) + явные divisor-of-2 свойства + transposition property.
> _Caveat:_ Классическая характеризация (involution = product of disjoint transpositions). Ново — формализация как тривиальная специализация M4.

---

## #1870 - `src/combinatorics/OrbitMin.v` - score 3 (new-framing)

**Canonical orbit representatives via mu_le; orbit_count**

- **Topic.** orbit_min sigma n x := mu_le (in_orbit_b sigma n x) n — smallest y ≤ n in orbit. Properties: in_orbit, smallest, ≤ x, < n. Invariant under orbit equivalence (orbit_min_same). orbit_count = # x with orbit_min x = x.
- **Role.** Deep combinatorics M7 (this session). Provides canonical representatives → orbit counting infrastructure. Bridge to Burnside-style theorems.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat Bool List Lia; combinatorics.CycleInPermutation; combinatorics.CycleDecomposition
- **E/R/R.** _Elements:_ перестановка σ; orbit как list; orbit_min = наименьший элемент. _Roles:_ роль представителя (orbit_min); роль orbit-invariant (orbit_min_same). _Rules:_ in_orbit_b — булева decidability; mu_le — L5-извлечение; mu_le_ext — extensionality. _P4:_ финитно; orbit_min ≤ x ≤ n; orbit_count ≤ n.
- **Classical counterpart.** Folklore: each orbit has a canonical representative (the smallest element). NEW is the constructive orbit_min via mu_le over orbit membership + orbit_min_same invariance through orbit_same (via mu_le extensionality).
- **Tags.** orbit_min, canonical, mu_le, orbit_count, Burnside-adjacent, M7, combinatorics
- **Notes.** M7 of deep combinatorics pyramid. Canonical representatives + orbit_count.

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `mu_le_complete` | Lemma | локальное доказательство witness extraction |
| `in_orbit_b/in_orbit_b_iff` | Definition/Lemma | булевый тест ↔ In z (orbit x) |
| `orbit_min` | Definition | ★ orbit_min := mu_le (in_orbit_b) n |
| `orbit_min_in_orbit/orbit_min_smallest` | Theorem | ★ представитель ∈ orbit + smallest |
| `orbit_min_le_x/orbit_min_bound` | Theorem | orbit_min ≤ x < n |
| `mu_le_ext/in_orbit_b_ext` | Lemma | ★ extensionality для mu_le под orbit_same |
| `orbit_min_same` | Theorem | ★★ orbit_min invariant под orbit equivalence |
| `orbit_count/orbit_count_le_n` | Definition/Theorem | ★ orbit_count = # x с orbit_min x = x |

**Key lemmas (deep):**

- **`orbit_min_same`** - ★★ ИНВАРИАНТНОСТЬ orbit_min: y ∈ orbit(x) ⟹ orbit_min(y) = orbit_min(x). ТЕХНИКА: (1) orbit_same даёт extensionally равные in_orbit_b sigma n x и in_orbit_b sigma n y (через 4-разветвление с обоими iff). (2) mu_le_ext — pointwise-равные предикаты ⟹ равные mu_le. (3) Match-Some/None разрешается через x_in_orbit (x всегда в orbit x, mu_le даёт Some, не None). _(orbit_min, invariant, extensionality, mu_le)_
- **`orbit_min_smallest`** - ★ Наименьший: orbit_min(x) ≤ y для каждого y ∈ orbit(x), y ≤ n. ДОКАЗАТЕЛЬСТВО: mu_le_complete с y как кандидатом даёт Some j ≤ y. j = orbit_min, поэтому orbit_min ≤ y. _(mu_le, minimality, smallest)_
- **`orbit_count`** - ★ Счётчик орбит: orbit_count = # x ∈ [0..n-1] с orbit_min x = x. Поскольку orbit_min canonical per-orbit (через orbit_min_same), это = # различных орбит. Корень для Burnside-стиля подсчёта. _(orbit_count, canonical, Burnside-cousin)_

**Uniqueness - score 3 (new-framing).** Канонические представители орбит через mu_le-extraction (наименьший элемент) + invariance под orbit_same (через mu_le extensionality). orbit_count infrastructure для подсчёта орбит.
> _Caveat:_ Концепция канонического представителя классична (любой выбор работает). Ново — L5/μ-extraction + явный orbit_count + чистая extensionality-инфраструктура (mu_le_ext).

