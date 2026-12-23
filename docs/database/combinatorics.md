# Database - cluster `combinatorics`

_Generated from `combinatorics.json` by `generate.ps1` - do not edit by hand; edit the JSON._

**13 files / 203 Qed.** Score distribution: s5=0 / s4=0 / s3=2 / s2=9 / s1=2 / s0=0

---

## #2155 - `src/combinatorics/ErdosSzekeres.v` - score 2 (methods)

**Constructive L5/mu pigeonhole collision witness and abstract Erdos-Szekeres pair-labeling bound, 0 axioms**

- **Topic.** Proves injective_bound (f : [0..n) -> [0..m) injective => n <= m), constructs the canonical earliest-collision extractor first_collision_j via mu_le for m < n (pigeonhole_via_L5), encodes pairs in [0..r)x[0..s) into [0..r*s) via pair_encode, and derives abstract_erdos_szekeres (distinct pairs (a_i, d_i) in [1..r]x[1..s] imply n <= r*s) together with constructive witness-extracting erdos_szekeres_contrapositive (n > r*s => exists i < n, a_i > r \/ d_i > s).
- **Role.** Showcases two distinct constructive uses of mu_le in finite combinatorics: canonical earliest pigeonhole collision and LEM-free contrapositive witness extraction.
- **Counts.** Qed 12 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, Lists.List, micromega.Lia; ToS: cs.MuRecursion
- **E/R/R.** _Elements:_ Functions f : nat -> nat on [0..n), pair labelings (a, d) : (nat -> nat) * (nat -> nat), encoded values pair_encode s (a i - 1) (d i - 1). _Roles:_ first_collision_j as L5 earliest-collision witness for pigeonhole; mu_le on (a i >? r) and (d i >? s) as constructive contrapositive witness extractor. _Rules:_ Injective map [0..n) -> [0..m) forces n <= m; distinct pair labels in [1..r]x[1..s] inject into [0..r*s), forcing n <= r*s; boolean search over i < n decides whether any label exceeds r or s without LEM. _P4:_ Replaces classical proof-by-contradiction / excluded middle in Erdos-Szekeres with bounded boolean search mu_le over the finite domain [0..n-1].
- **Classical counterpart.** Erdos-Szekeres monotone subsequence theorem (1935), pigeonhole pair-labeling core: any injective pair-labeling i \|-> (a_i, d_i) into {1..r} x {1..s} on [0..n-1] forces n <= r*s; contrapositively, for n > r*s some index i violates a_i <= r or d_i <= s. Caveat: proves the abstract distinct-pair theorem; the concrete longest-increasing/decreasing subsequence DP on a sequence is left outside the file.
- **Tags.** combinatorics, pigeonhole, erdos-szekeres, L5-mu, constructive-witness, 0-axioms
- **Notes.** В шапке файла число Qed не указано (CONTENT: 0 Admitted, 0 axioms); фактический счёт — 12 Qed. По pa-all.tsv все 15 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора. Заменила прежнюю черновую запись № 1862 (номер был занят дважды; решение автора 33-а, 04.12.2026); прежняя оценка — 2, прежний счёт — 12 Qed.

**Lemmas (15):**

| name | kind | role |
|---|---|---|
| `incl_bounded_seq` | Lemma | всякий список натуральных чисел, ограниченных сверху числом m, вложен в seq 0 m |
| `NoDup_map_seq` | Lemma | образ seq 0 n под инъективным на [0..n) отображением не содержит повторов (NoDup) |
| `injective_bound` | Theorem | ★ если f отображает [0..n) в [0..m) инъективно, то n <= m |
| `has_prev_collision` | Definition | булева проверка наличия более раннего индекса i < j с совпадением f i = f j (через mu_le) |
| `has_prev_collision_iff` | Lemma | равносильность has_prev_collision f j = true существованию индекса i < j с f i = f j |
| `first_collision_j` | Definition | наименьший индекс j < n, на котором значение f j повторяет одно из предыдущих |
| `first_collision_j_some` | Theorem | ★ конструктивный принцип Дирихле: при m < n и f([0..n)) ⊆ [0..m) функция first_collision_j выдаёт каноническое столкновение |
| `pigeonhole_via_L5` | Theorem | принцип Дирихле с явной парой индексов 0 <= i < j < n и f i = f j, извлечённой через L5/mu_le |
| `pair_encode` | Definition | кодирование пары (a, b) ∈ [0..r) × [0..s) числом a·s + b |
| `pair_encode_bound` | Lemma | оценка кодирования пары: при a < r и b < s код a·s + b строго меньше r·s |
| `pair_encode_inj` | Lemma | инъективность кодирования пар pair_encode при фиксированном основании s |
| `abstract_erdos_szekeres` | Theorem | ★ абстрактная теорема Эрдёша — Секереша: попарно различные метки (a i, d i) ∈ [1..r]×[1..s] на [0..n) вынуждают n <= r·s |
| `erdos_szekeres_contrapositive` | Theorem | ★ конструктивная контрапозиция: при n > r·s и попарно различных метках (a i, d i) с a i, d i >= 1 существует i < n с a i > r или d i > s |
| `abstract_es_22` | Example | частный случай r = s = 2: не более 4 позиций при попарно различных метках в [1..2]×[1..2] |
| `es_22_contrapositive` | Example | частный случай контрапозиции при n > 4 и r = s = 2 |

**Key lemmas (deep):**

- **`first_collision_j_some`** - При m < n и условии forall i < n, f i < m доказывает, что вычисление first_collision_j f n возвращает конкретный наименьший индекс столкновения Some j (иначе инъективность на [0..n) дала бы по injective_bound противоречие n <= m). _(pigeonhole, L5-mu, canonical-collision, 0-axioms)_
- **`erdos_szekeres_contrapositive`** - При n > r * s, попарной различности пар (a i, d i) и положительности a i >= 1, d i >= 1 конструктивно проверяет через mu_le наличие индекса с a i > r или d i > s; если оба поиска дают None, все метки лежат в [1..r]×[1..s] и abstract_erdos_szekeres даёт противоречие n <= r * s — без применения классического закона исключённого третьего. _(erdos-szekeres, constructive-contrapositive, pair-encoding, 0-axioms)_

**Uniqueness - score 2 (methods).** Конструктивное извлечение канонического первого столкновения в принципе Дирихле и без-LEM доказательство абстрактного ядра теоремы Эрдёша — Секереша о попарно различных парах меток через mu_le.
> _Caveat:_ Имя файла ErdosSzekeres.v шире доказанного утверждения: в файле формализовано только абстрактное комбинаторное ядро для уже заданных функций меток a, d : nat -> nat с посылкой попарной различности пар (a i, d i). Сами монотонные подпоследовательности, вычисление длин наибольшей возрастающей / убывающей подпоследовательности, оканчивающейся в позиции i, и доказательство различности пар для конкретной числовой последовательности в файл не включены (что прямо отмечено в комментарии PART V).

---

## #2156 - `src/combinatorics/HallsMarriage.v` - score 2 (methods)

**Greedy L5/mu System of Distinct Representatives (SDR) under the strong condition |S_i| > i, 0 axioms**

- **Topic.** Defines Systems of Distinct Representatives is_sdr sets rep, builds the L5/mu selector find_unused s used picking the smallest element of s outside used (bounded by max(s)), and iterates it in greedy_sdr. Proves soundness greedy_sdr_correct whenever greedy_sdr returns Some rep, and proves completeness strong_hall_sdr_exists under strong_hall (each S_i is NoDup and satisfies |S_i| > i).
- **Role.** Illustrates canonical smallest-unused L5/mu selection on set families in src/combinatorics/; serves as the greedy stepping stone toward full augmenting-path bipartite matching.
- **Counts.** Qed 14 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat, Arith.PeanoNat, Lists.List, micromega.Lia; ToS: cs.MuRecursion
- **E/R/R.** _Elements:_ Family of finite nat-lists sets : list (list nat), list of already chosen elements used : list nat, candidate representative list rep : list nat. _Roles:_ find_unused s used as L5 smallest-available representative selector; strong_hall as step-by-step size margin guaranteeing a fresh witness. _Rules:_ At step i, \|used\| = i while NoDup S_i and \|S_i\| > i force an unused element in S_i (find_unused_exists_long); mu_le up to fold_right max 0 S_i deterministically selects the smallest such element. _P4:_ Matching proceeds by bounded search up to max(S_i) over finite lists, with no choice principles.
- **Classical counterpart.** Greedy System of Distinct Representatives (SDR) under the strong degree/size condition \|S_i\| > i (a direct pigeonhole special case of Hall's marriage theorem, sometimes called the triangular / Marshall Hall junior greedy bound). Caveat: does NOT prove classical Hall's marriage theorem \|Union_{i in I} S_i\| >= \|I\| via augmenting paths.
- **Tags.** combinatorics, SDR, strong-hall, greedy-algorithm, pigeonhole, L5-mu, 0-axioms
- **Notes.** В шапке файла число Qed не указано (CONTENT: 0 Admitted, 0 axioms); фактический счёт — 14 Qed (в прежней черновой записи с коллизией номера 1866 стояло устаревшее число 11). По pa-all.tsv все 20 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора. Заменила прежнюю черновую запись № 1863 (номер был занят дважды; решение автора 33-а, 04.12.2026); прежняя оценка — 2, прежний счёт — 11 Qed.

**Lemmas (20):**

| name | kind | role |
|---|---|---|
| `is_sdr` | Definition | предикат системы различных представителей (SDR): совпадение длины, NoDup и принадлежность rep[i] ∈ sets[i] |
| `in_list` | Fixpoint | булева проверка принадлежности натурального числа списку |
| `in_list_iff` | Lemma | равносильность булевой проверки in_list x l = true пропозициональному предикату In x l |
| `fold_right_max_le` | Lemma | верхняя оценка любого элемента списка числом fold_right Nat.max 0 l |
| `remove_NoDup_length` | Lemma | удаление входящего элемента из списка NoDup уменьшает его длину ровно на 1 |
| `remove_NoDup_preserves` | Lemma | сохранение свойства NoDup при удалении элемента стандартной функцией remove |
| `find_unused` | Definition | поиск наименьшего элемента списка s, не входящего в used, через mu_le до максимума списка s |
| `find_unused_some_iff` | Lemma | характеризация find_unused s used = Some x как наименьшего элемента x ∈ s \ used |
| `find_unused_none_iff` | Lemma | равенство find_unused s used = None равносильно включению всего списка s в used |
| `greedy_sdr_aux` | Fixpoint | вспомогательный рекурсивный обход семейства множеств с накоплением списка использованных представителей used |
| `greedy_sdr` | Definition | жадный алгоритм построения системы различных представителей, стартующий с used = [] |
| `greedy_sdr_simple` | Example | вычислительный пример успешного нахождения SDR для [[1;2]; [2;3]; [1;3]] |
| `greedy_sdr_fail_when_too_few` | Example | вычислительный пример отказа greedy_sdr на семействе [[1]; [1]] без SDR |
| `greedy_sdr_aux_correct` | Theorem | корректность greedy_sdr_aux относительно произвольного начального списка запрещённых элементов used |
| `greedy_sdr_correct` | Theorem | ★ корректность жадного алгоритма: если greedy_sdr sets = Some rep, то rep есть настоящая SDR (is_sdr) |
| `find_unused_exists_long` | Lemma | принцип Дирихле для множеств: в списке NoDup длины > \|used\| существует элемент, не лежащий в used |
| `strong_hall` | Definition | сильное условие Холла: каждое множество S_i не имеет повторов (NoDup) и имеет длину \|S_i\| > i |
| `strong_hall_sdr_exists` | Theorem | ★ главная теорема файла: при выполнении strong_hall жадный алгоритм greedy_sdr всегда находит корректную SDR |
| `sdr_3x3` | Example | вычислительный пример проверки is_sdr на семействе из трёх трёхэлементных множеств |
| `strong_hall_sdr_compute` | Example | вычислительный пример работы greedy_sdr при выполнении сильного условия \|S_i\| > i |

**Key lemmas (deep):**

- **`greedy_sdr_correct`** - Доказывает безусловную частичную корректность жадного алгоритма: для любого семейства списков sets (даже без условия strong_hall), если greedy_sdr sets возвращает Some rep, то rep имеет ту же длину, не содержит повторов и выбирает по элементу из каждого S_i. _(SDR, soundness, greedy-algorithm, 0-axioms)_
- **`strong_hall_sdr_exists`** - При посылке strong_hall sets (для каждого i < \|sets\| список S_i удовлетворяет NoDup и \|S_i\| > i) обобщением индуктивной гипотезы на произвольный список уже занятых элементов used (с \|S_i\| > \|used\| + i) доказывает тотальность и корректность greedy_sdr. _(strong-hall, pigeonhole, L5-mu, 0-axioms)_

**Uniqueness - score 2 (methods).** Конструктивный жадный выбор наименьшего незанятого представителя через mu_le с доказательством частичной корректности на всех входах и тотальности при сильном условии |S_i| > i.
> _Caveat:_ Имя файла HallsMarriage.v обещает больше доказанного утверждения: в файле доказана разрешимость жадного алгоритма при сильном условии strong_hall (|S_i| > i и NoDup S_i, где на шаге i срабатывает прямой принцип Дирихле), а НЕ классическая теорема Холла о свадьбах (|⋃_{i∈I} S_i| >= |I| для всех подсемейств I, где жадный алгоритм без увеличивающих цепей отказывает — например, уже на [[1;2]; [1]; [2]], о чём честно сказано в комментарии PART VIII).

---

## #2157 - `src/combinatorics/GreedyColoring.v` - score 2 (methods)

**Constructive L5/mu greedy graph coloring in at most Delta^- + 1 colors, 0 axioms**

- **Topic.** Represents graphs on [0..n-1] via boolean adjacency adj : nat -> nat -> bool, defines backward degree back_degree adj i (count of neighbors y < i), and builds greedy coloring build_colors adj K n by choosing at each vertex i the smallest permitted color k <= K via mu_le. Proves pigeonhole availability exists_color_outside_K (any list of length <= K misses some k in [0..K]), edge properness build_colors_proper, color bound <= K, and properness greedy_proper_symmetric on symmetric irreflexive graphs.
- **Role.** Self-contained graph-coloring module in src/combinatorics/ demonstrating nested P4 + L5 recursion (outer vertex induction + inner mu_le color search).
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat List Bool Lia
- **E/R/R.** _Elements:_ Vertices 0..n-1, boolean adjacency adj : adj_rel, forbidden color list forbidden_colors adj prev i, and color assignment list build_colors adj K n. _Roles:_ back_degree adj i as local conflict count; mu_le (color_ok ...) K as canonical first-fit color selector. _Rules:_ length(forbidden_colors) = back_degree <= K < K+1 = \|[0..K]\| => exists_color_outside_K supplies an available color k <= K => mu_le picks the minimal valid color without ever hitting the fallback. _P4:_ Finite graph coloring is a double-bounded computable process (n vertices x (K+1) candidate colors), requiring neither De Bruijn-Erdos compactness nor choice.
- **Classical counterpart.** Greedy vertex coloring bound chi(G) <= Delta^-(G) + 1 <= Delta(G) + 1 (degeneracy / Welsh-Powell / easy half of Brooks's theorem): ordering vertices 0..n-1 with backward degree at most K guarantees a proper coloring using at most K + 1 colors {0..K}.
- **Tags.** combinatorics, graph-coloring, greedy-algorithm, degeneracy, L5-mu, P4, 0-axioms
- **Notes.** В шапке файла число Qed не указано (CONTENT: 0 Admitted, 0 axioms); фактический счёт — 19 Qed (в прежней черновой записи с коллизией номера 1865 стояло устаревшее число 18). По pa-all.tsv все 29 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора. Заменила прежнюю черновую запись № 1864 (номер был занят дважды; решение автора 33-а, 04.12.2026); прежняя оценка — 3, прежний счёт — 18 Qed.

**Lemmas (29):**

| name | kind | role |
|---|---|---|
| `mu_le` | Fixpoint | ограниченный поиск наименьшего k <= K с P k = true |
| `mu_le_sound` | Lemma | корректность свидетеля, найденного ограниченным поиском mu_le |
| `mu_le_none_all_false` | Lemma | равенство mu_le P K = None означает ложность P на всём отрезке 0..K |
| `mu_le_complete` | Lemma | полнота mu_le: наличие свидетеля k <= K гарантирует возврат Some j с j <= k |
| `remove_one` | Fixpoint | удаление первого вхождения элемента x из списка натуральных чисел |
| `remove_one_length` | Lemma | уменьшение длины списка на 1 при удалении входящего элемента |
| `remove_one_preserves` | Lemma | сохранение в списке всех элементов y ≠ x при вызове remove_one x L |
| `exists_color_outside_K` | Lemma | конструктивный принцип Дирихле для цветов: вне любого списка длины <= K найдётся число k <= K |
| `adj_rel` | Definition | тип булева отношения смежности вершин nat -> nat -> bool |
| `forbidden_colors` | Definition | список цветов, уже назначенных меньшим соседям y < i вершины i |
| `color_ok` | Definition | булева допустимость цвета k для вершины i относительно уже раскрашенных соседей y < i |
| `color_ok_from_not_in` | Lemma | отсутствие цвета k в списке forbidden_colors гарантирует color_ok = true |
| `color_ok_correct` | Lemma | при color_ok = true цвет k отличен от цвета каждого меньшего соседа y < i |
| `build_colors` | Fixpoint | пошаговое построение списка жадной раскраски вершин 0..i-1 через mu_le |
| `build_colors_length` | Lemma | длина списка build_colors adj K i равна числу обработанных вершин i |
| `build_colors_step` | Lemma | уравнение одного шага дописывания цвета вершины i в build_colors |
| `build_colors_nth_stable` | Lemma | стабильность префикса раскраски: добавление старших вершин не меняет цвета уже окрашенных x < i |
| `back_degree` | Definition | обратная степень вершины i — число соседей y < i |
| `forbidden_colors_length_eq` | Lemma | равенство числа запрещённых цветов на шаге i обратной степени back_degree adj i |
| `greedy_step_succeeds` | Lemma | при back_degree adj i <= K всегда существует допустимый цвет k <= K |
| `back_deg_bounded` | Definition | условие ограниченности обратных степеней всех вершин i < n числом K |
| `build_colors_proper` | Theorem | ★ правильность жадной раскраски на ориентированных назад рёбрах x < y < n |
| `build_colors_bounded` | Theorem | ★ оценка палитры: при back_deg_bounded все назначенные цвета лежат в диапазоне 0..K |
| `is_proper_coloring` | Definition | определение правильной раскраски графа на вершинах 0..n-1 |
| `greedy_coloring` | Definition | итоговая функция жадной раскраски вершин greedy_coloring : nat -> nat |
| `greedy_proper_symmetric` | Theorem | ★ для симметричного иррефлексивного графа с back_deg_bounded n K функция greedy_coloring даёт правильную раскраску |
| `greedy_uses_at_most_K_plus_1_colors` | Theorem | ★ жадная раскраска использует не более K + 1 цветов (значения в 0..K) |
| `empty_graph_back_deg_0` | Example | пример: пустой граф без рёбер имеет обратную степень 0 во всех вершинах |
| `empty_graph_chromatic` | Corollary | следствие: пустой граф правильно красится жадным алгоритмом в один цвет 0 |

**Key lemmas (deep):**

- **`exists_color_outside_K`** - Индукцией по K с вычёркиванием числа K через remove_one (если K ∈ L) конструктивно предъявляет цвет k <= K, не входящий в список запрещённых цветов L длины <= K. _(pigeonhole, first-fit, constructive-witness, 0-axioms)_
- **`greedy_proper_symmetric`** - Соединяет ориентированную правильность build_colors_proper (для x < y) со стабильностью префикса build_colors_nth_stable, симметричностью adj x y = adj y x и отсутствием петель adj x x = false, доказывая правильность раскраски в <= K + 1 цветов для всякого неориентированного простого графа с обратными степенями <= K. _(graph-coloring, degeneracy-bound, greedy-algorithm, 0-axioms)_

**Uniqueness - score 2 (methods).** Полностью конструктивная верификация жадной раскраски графа в <= Delta^- + 1 цветов через вложенную схему индукции по вершинам и ограниченного поиска наименьшего допустимого цвета mu_le.
> _Caveat:_ Жадная оценка chi(G) <= Delta^-(G) + 1 <= Delta(G) + 1 — классическое базовое утверждение теории графов; более тонкая теорема Брукса (chi <= Delta кроме K_n и нечётных циклов) в этом файле не рассматривается.

---

## #2158 - `src/combinatorics/CycleInPermutation.v` - score 3 (new-framing)

**Constructive cycle existence and canonical L5/mu cycle length in finite permutations, 0 axioms**

- **Topic.** Defines bounded minimal search mu_le P K, list-removal constructive pigeonhole nodup_bounded_length, and finite permutations is_perm sigma n (bounded + injective on [0..n-1]). Extracts colliding indices 0 <= i < j <= n among the n+1 iterates of x, cancels iter_sigma^i by injectivity to prove cycle_exists (1 <= j-i <= n), and defines cycle_length via mu_le, proving total witness extraction cycle_length_some and minimality cycle_length_minimal.
- **Role.** Root module of the finite-permutation subcluster in src/combinatorics/, imported by CycleDecomposition.v, OrbitMin.v, PermutationFixedPoints.v, PermutationOrder.v, PermutationInvolution.v, and HallsMarriage.v.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat List Bool Lia
- **E/R/R.** _Elements:_ Bounded predicates P : nat -> bool, permutations sigma : nat -> nat on [0..n-1], iterate lists iterates_list sigma n x of length n+1. _Roles:_ mu_le as L5 canonical smallest-witness operator; remove_one as constructive pigeonhole induction step; cycle_length as minimal positive period. _Rules:_ n+1 iterates in [0..n-1] cannot be NoDup (iterates_have_dup) => explicit collision i < j <= n => iter_inj cancels i steps to give sigma^(j-i)(x) = x => mu_le extracts the minimal period k. _P4:_ Periodicity holds without Axiom of Infinity or classical double negation because all iterates stay < n and mu_le searches the finite interval 0..n.
- **Classical counterpart.** Every element x of a finite permutation sigma on {0, ..., n-1} lies on a cycle of positive length k <= n (pigeonhole collision on the n+1 iterates x, sigma(x), ..., sigma^n(x) followed by cancellation via injectivity), with a unique smallest positive period.
- **Tags.** combinatorics, permutations, pigeonhole, cycle-length, L5-mu, P4, 0-axioms
- **Notes.** В шапке файла число Qed не указано (CONTENT: 0 Admitted, 0 axioms); фактический счёт — 19 Qed. По pa-all.tsv все 26 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора. Заменила прежнюю черновую запись № 1865 (номер был занят дважды; решение автора 33-а, 04.12.2026); прежняя оценка — 3, прежний счёт — 19 Qed.

**Lemmas (26):**

| name | kind | role |
|---|---|---|
| `mu_le` | Fixpoint | ограниченный оператор наименьшего свидетеля k <= K для булева предиката P |
| `mu_le_sound` | Lemma | корректность mu_le: возвращённый индекс k удовлетворяет P k = true и k <= K |
| `mu_le_none_all_false` | Lemma | полнота отказа mu_le: значение None означает P j = false на всём отрезке 0..K |
| `mu_le_minimal` | Lemma | минимальность свидетеля mu_le: для всех j < k выполнено P j = false |
| `remove_one` | Fixpoint | удаление первого вхождения числа x из списка натуральных чисел |
| `remove_one_in` | Lemma | сохранение принадлежности элементов подсписка remove_one исходному списку |
| `remove_one_length_in` | Lemma | уменьшение длины списка ровно на 1 при удалении входящего элемента |
| `NoDup_remove_one` | Lemma | сохранение отсутствия повторов NoDup при удалении элемента remove_one |
| `remove_one_in_neq` | Lemma | в списке без повторов удалённый элемент x более не встречается в remove_one x L |
| `nodup_bounded_length` | Lemma | конструктивная оценка Дирихле: список без повторов со значениями < n имеет длину <= n |
| `is_perm` | Definition | определение конечной перестановки на [0..n-1] через сохранение границ и инъективность |
| `iter_sigma` | Fixpoint | k-кратная итерация отображения sigma в точке x |
| `iter_bound` | Lemma | сохранение границы iter_sigma sigma k x < n для перестановки |
| `iter_inj` | Lemma | инъективность k-кратной итерации перестановки на [0..n-1] |
| `iter_compose` | Lemma | закон сложения показателей итерации iter_sigma sigma (a + b) x |
| `iterates_list` | Definition | список первых n + 1 итераций [x, sigma x, ..., sigma^n x] |
| `iterates_list_length` | Lemma | длина списка iterates_list равна n + 1 |
| `iterates_list_bound` | Lemma | все элементы списка iterates_list для x < n лежат в [0..n-1] |
| `iterates_have_dup` | Lemma | принцип Дирихле для итераций: список из n + 1 значений в [0..n-1] не может быть NoDup |
| `first_repeat` | Definition | вычислимая функция поиска первой пары индексов совпадения итераций через mu_le |
| `not_nodup_dup_indices` | Lemma | конструктивное извлечение пары индексов i < j совпадающих элементов из ~ NoDup L |
| `iterates_collision_indices` | Lemma | существование индексов 0 <= i < j <= n с совпадением iter_sigma sigma i x = iter_sigma sigma j x |
| `cycle_exists` | Theorem | ★ всякая точка x < n конечной перестановки лежит на цикле положительной длины k <= n |
| `cycle_length` | Definition | каноническая длина цикла точки x как наименьшее 1 <= k <= n с sigma^k(x) = x через mu_le |
| `cycle_length_some` | Theorem | ★ тотальность длины цикла: для x < n функция cycle_length возвращает Some k с 1 <= k <= n и sigma^k(x) = x |
| `cycle_length_minimal` | Theorem | ★ минимальность периода: ни для какого 1 <= k' < k не выполнено sigma^k'(x) = x |

**Key lemmas (deep):**

- **`nodup_bounded_length`** - Конструктивное ядро принципа Дирихле: индукцией по n с вычёркиванием элемента n - 1 через remove_one доказывает, что любой список NoDup со значениями < n имеет длину <= n. _(pigeonhole, NoDup, constructive-combinatorics, 0-axioms)_
- **`cycle_exists`** - Извлекает из ~ NoDup списка длины n + 1 конкретную пару индексов 0 <= i < j <= n с iter_sigma i x = iter_sigma j x и сокращает внешнюю итерацию iter_sigma i по инъективности iter_inj, получая положительный период j - i <= n. _(permutations, cycle-existence, injectivity, 0-axioms)_
- **`cycle_length_some`** - Переводит экзистенциальное существование периода cycle_exists в детерминированное вычисление cycle_length sigma n x = Some k с минимальным положительным периодом (cycle_length_minimal) при помощи ограниченного поиска mu_le. _(L5-mu, minimal-period, canonical-witness, 0-axioms)_

**Uniqueness - score 3 (new-framing).** Оформление конечной теории периодов перестановок в схеме P4 + L5/mu_le: инъективность на [0..n-1] и конструктивный принцип Дирихле дают детерминированно вычислимый наименьший период cycle_length без аксиом.
> _Caveat:_ Существование цикла длины <= n у перестановки конечного множества и принцип Дирихле — элементарная классическая комбинаторика. Сюръективность конечной инъекции и обратная перестановка в этом файле отдельно не выводятся, так как для периодов достаточно инъективности iter_inj.

---

## #2159 - `src/combinatorics/CycleDecomposition.v` - score 2 (methods)

**Orbit lists of finite permutations and set-level orbit partition (equal or disjoint), 0 axioms**

- **Topic.** Builds on CycleInPermutation.v by defining orbit sigma n x as the list of first k iterates where k is the L5-minimal period cycle_length sigma n x. Proves x in orbit(x), range bound < n, sigma-closure and iteration-closure, modular reduction iter_in_orbit_any, symmetry of orbit membership, set-equality orbit_same, and dichotomy orbit_partition (any two orbits are equal as sets or disjoint).
- **Role.** Orbit equivalence layer between CycleInPermutation.v and OrbitMin.v in the finite-combinatorics L5/mu cluster.
- **Counts.** Qed 11 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat List Bool Lia; ToS: combinatorics.CycleInPermutation
- **E/R/R.** _Elements:_ Vertices x, y, z < n, permutation sigma : nat -> nat satisfying is_perm sigma n, and finite lists orbit sigma n x. _Roles:_ cycle_length sigma n x as exact orbit horizon; orbit sigma n x as the finite carrier of x's cycle. _Rules:_ iter_sigma sigma m x = iter_sigma sigma (m mod k) x lands inside orbit(x); shared element z between orbit(x) and orbit(y) forces set-equality of the two orbits. _P4:_ Each orbit is computed in bounded time as map (iter_sigma sigma _ x) (seq 0 k) with k <= n; equivalence and disjointness are decidable via List.in_dec.
- **Classical counterpart.** Orbit partition of a finite set [0..n-1] under a permutation sigma: the orbit [x, sigma(x), ..., sigma^(k-1)(x)] of length k = cycle_length(x) is closed under sigma, and any two orbits are either equal as sets or disjoint. Note: proves set-level partition of vertices into orbits rather than product factorization of sigma into disjoint cycle permutations.
- **Tags.** combinatorics, permutations, orbits, cycle-decomposition, L5-mu, 0-axioms
- **Notes.** В шапке файла число Qed не указано (CONTENT: 0 Admitted, 0 axioms); фактический счёт — 11 Qed. По pa-all.tsv все 12 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора. Заменила прежнюю черновую запись № 1866 (номер был занят дважды; решение автора 33-а, 04.12.2026); прежняя оценка — 3, прежний счёт — 11 Qed.

**Lemmas (12):**

| name | kind | role |
|---|---|---|
| `orbit` | Definition | список элементов цикла [x, sigma x, ..., sigma^(k-1) x] длины k = cycle_length sigma n x |
| `orbit_length` | Lemma | длина списка orbit равна периоду k при cycle_length sigma n x = Some k |
| `x_in_orbit` | Lemma | всякая точка x < n перестановки принадлежит собственной орбите orbit sigma n x |
| `orbit_bound` | Lemma | все элементы орбиты точки x < n строго меньше n |
| `orbit_in_iff` | Lemma | принадлежность y орбите точки x равносильна представлению y = iter_sigma sigma i x при i < k |
| `orbit_wraps` | Lemma | замыкание цикла: k-я итерация iter_sigma sigma k x возвращает точку x |
| `orbit_closed_sigma` | Lemma | замкнутость орбиты относительно однократного применения перестановки sigma |
| `orbit_closed_iter` | Lemma | замкнутость орбиты относительно произвольной итерации iter_sigma sigma k |
| `orbit_symmetric` | Lemma | симметричность отношения принадлежности орбите: y ∈ orbit x влечёт x ∈ orbit y |
| `iter_in_orbit_any` | Theorem | ★ любая итерация iter_sigma sigma m x попадает в конечный список orbit sigma n x (редукция по модулю длины цикла) |
| `orbit_same` | Theorem | ★ совпадение орбит как множеств при попадании y в орбиту точки x |
| `orbit_partition` | Theorem | ★ разбиение на орбиты: для любых x, y < n их орбиты либо совпадают по составу элементов, либо не пересекаются |

**Key lemmas (deep):**

- **`iter_in_orbit_any`** - Сводит произвольную итерацию iter_sigma sigma m x (для любого m : nat) к остатку idx = m mod k < k через деление с остатком и периодичность iter_sigma sigma (k * q) x = x, доказывая полноту конечного списка orbit sigma n x. _(orbit, modular-reduction, finite-permutation, 0-axioms)_
- **`orbit_partition`** - По разрешимости вхождения y в список orbit sigma n x конструктивно разветвляет: либо orbit x и orbit y имеют один и тот же запас элементов (orbit_same), либо не имеют ни одного общего элемента z. _(orbit-partition, equivalence-classes, constructive-dichotomy, 0-axioms)_

**Uniqueness - score 2 (methods).** Конструктивное построение списков орбит конечной перестановки через L5-минимальный период cycle_length и доказательство альтернативы «орбиты совпадают как множества или не пересекаются».
> _Caveat:_ Разбиение конечного множества на орбиты перестановки — базовая классическая комбинаторика. Вопреки широкому имени файла CycleDecomposition.v, здесь доказано разбиение множества точек [0..n-1] на непересекающиеся орбиты (orbit_partition), а не разложение самой перестановки sigma в композицию независимых циклических перестановок и не отсутствие повторов NoDup внутри списка orbit.

---

## #2160 - `src/combinatorics/PermutationOrder.v` - score 2 (methods)

**Divisibility characterization sigma^m = id iff all cycle lengths divide m, and factorial order bound, 0 axioms**

- **Topic.** Proves pointwise period divisibility iter_id_iff_div (iter_sigma sigma m x = x <-> m mod k = 0 where k is cycle_length sigma n x) using Euclidean division and cycle_length_minimal, lifts it to global identity characterization perm_identity_iff, proves every 1 <= k <= n divides n! (divides_factorial), and concludes order_exists (sigma^(n!) = id on [0..n-1]).
- **Role.** Connects cycle_length from CycleInPermutation.v to group-exponent arithmetic on permutations; reused by PermutationInvolution.v.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat List Bool Lia; ToS: combinatorics.CycleInPermutation
- **E/R/R.** _Elements:_ Permutation sigma on [0..n-1], exponent m : nat, canonical period k = cycle_length(x), and factorial bound factorial n. _Roles:_ cycle_length_minimal as Euclidean remainder killer forcing m mod k = 0; factorial n as universal common multiple of 1..n. _Rules:_ Writing m = k*q + r with 0 <= r < k reduces sigma^m(x) = x to sigma^r(x) = x, which contradicts cycle_length_minimal unless r = 0; since k <= n implies k \| n!, sigma^(n!) fixes every x < n. _P4:_ Order existence is witnessed constructively by the explicit bound m = n! without group-theoretic Lagrange coset partitioning of all n! permutations.
- **Classical counterpart.** In S_n, sigma^m(x) = x iff the cycle length of x divides m, so sigma^m = id on {0..n-1} iff every cycle length divides m; in particular sigma^(n!) = id since every k in {1..n} divides n!.
- **Tags.** combinatorics, permutations, permutation-order, divisibility, factorial, L5-mu, 0-axioms
- **Notes.** В шапке файла число Qed не указано (CONTENT: 0 Admitted, 0 axioms); фактический счёт — 7 Qed. По pa-all.tsv все 8 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора. Заменила прежнюю черновую запись № 1867 (номер был занят дважды; решение автора 33-а, 04.12.2026); прежняя оценка — 3, прежний счёт — 7 Qed.

**Lemmas (8):**

| name | kind | role |
|---|---|---|
| `iter_round` | Lemma | итерация перестановки кратное длине цикла число раз (k · q) возвращает точку x на место |
| `iter_eq_x_implies_div` | Lemma | если sigma^m(x) = x, то длина цикла k точки x делит показатель m (m mod k = 0) |
| `iter_id_iff_div` | Theorem | ★ поточечный критерий: sigma^m(x) = x тогда и только тогда, когда длина цикла точки x делит m |
| `perm_identity_iff` | Theorem | ★ глобальный критерий: sigma^m тождественна на [0..n-1] тогда и только тогда, когда все длины циклов делят m |
| `factorial` | Fixpoint | рекурсивное определение факториала n! |
| `factorial_pos` | Lemma | строгая положительность факториала: 1 <= n! для всякого n |
| `divides_factorial` | Lemma | всякое число k из диапазона 1..n делит факториал n! (factorial n mod k = 0) |
| `order_exists` | Theorem | ★ существование положительного показателя m >= 1 (а именно n!), при котором sigma^m тождественна на [0..n-1] |

**Key lemmas (deep):**

- **`iter_id_iff_div`** - Доказывает для любой точки x < n перестановки sigma с cycle_length sigma n x = Some k равносильность iter_sigma sigma m x = x <-> m mod k = 0: ненулевой остаток r = m mod k дал бы меньший положительный период 1 <= r < k вопреки cycle_length_minimal. _(permutation-order, divisibility, euclidean-division, 0-axioms)_
- **`perm_identity_iff`** - Поднимает поточечную делимость до всей области [0..n-1]: степень sigma^m действует тождественно тогда и только тогда, когда m делится на длину цикла каждой точки, откуда с divides_factorial сразу следует sigma^(n!) = id (order_exists). _(group-exponent, factorial-bound, permutations, 0-axioms)_

**Uniqueness - score 2 (methods).** Прямое конструктивное доказательство равносильности sigma^m = id делимости m на все длины циклов через деление с остатком и минимальность L5-периода, с явным показателем m = n!.
> _Caveat:_ Делимость показателя m на длины циклов и тождество sigma^(n!) = id — стандартные факты начальной теории групп подстановок. Наименьший положительный порядок перестановки как НОК длин циклов в этом файле не вычисляется (показатель в order_exists взят равным n!).

---

## #2161 - `src/combinatorics/PermutationFixedPoints.v` - score 1 (exposition)

**Fixed points of finite permutations characterized as cycles of length 1, 0 axioms**

- **Topic.** Derives directly from CycleInPermutation.v that for x < n (with 1 <= n), sigma x = x iff cycle_length sigma n x = Some 1 (fixed_iff_cycle_length_1), all iterates of a fixed point remain fixed, non-fixed points have cycle length >= 2, and the identity map is a permutation whose cycle lengths are all 1.
- **Role.** Clean corollary sheet of CycleInPermutation.v used to illustrate cycle-length classification of fixed points and the identity permutation.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat List Bool Lia; ToS: combinatorics.CycleInPermutation
- **E/R/R.** _Elements:_ Permutation sigma on [0..n-1], points x < n, and period option cycle_length sigma n x. _Roles:_ cycle_length = Some 1 as canonical period test for fixedness. _Rules:_ Minimality of cycle_length forces k = 1 whenever sigma(x) = iter_sigma 1 x = x; conversely k = 1 implies sigma(x) = x. _P4:_ Fixedness and cycle-length-1 equivalence hold constructively by bounded period minimality on [0..n-1].
- **Classical counterpart.** Elementary characterization of fixed points of a permutation: sigma(x) = x iff the cycle through x has length 1, and non-fixed points lie on cycles of length >= 2.
- **Tags.** combinatorics, permutations, fixed-points, exposition, 0-axioms
- **Notes.** В шапке файла число Qed не указано (CONTENT: 0 Admitted, 0 axioms); фактический счёт — 7 Qed. По pa-all.tsv все 7 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора. Заменила прежнюю черновую запись № 1868 (номер был занят дважды; решение автора 33-а, 04.12.2026); прежняя оценка — 2, прежний счёт — 7 Qed.

**Lemmas (7):**

| name | kind | role |
|---|---|---|
| `iter_sigma_1` | Lemma | однократная итерация iter_sigma sigma 1 x совпадает с sigma x |
| `fixed_iff_cycle_length_1` | Theorem | ★ точка x < n неподвижна (sigma x = x) тогда и только тогда, когда cycle_length sigma n x = Some 1 |
| `fixed_point_iter` | Theorem | всякая k-кратная итерация неподвижной точки оставляет её на месте |
| `non_fixed_cycle_length_ge_2` | Theorem | если точка x < n сдвигается перестановкой (sigma x ≠ x), длина её цикла не меньше 2 |
| `cycle_length_1_implies_fixed` | Corollary | следствие: равенство cycle_length sigma n x = Some 1 влечёт sigma x = x |
| `identity_is_perm` | Lemma | тождественное отображение удовлетворяет предикату перестановки is_perm на [0..n-1] |
| `identity_cycle_length_1` | Theorem | у тождественной перестановки длина цикла каждой точки x < n равна 1 |

**Key lemmas (deep):**

- **`fixed_iff_cycle_length_1`** - При посылках is_perm sigma n, x < n и 1 <= n выводит двустороннюю равносильность sigma x = x <-> cycle_length sigma n x = Some 1 из существования периода cycle_length_some и его минимальности cycle_length_minimal. _(fixed-points, cycle-length, permutations, 0-axioms)_
- **`non_fixed_cycle_length_ge_2`** - Показывает, что для всякой сдвигаемой точки sigma x <> x её каноническая длина цикла k >= 1 не может равняться 1, откуда 2 <= k. _(non-fixed-points, cycle-bound, 0-axioms)_

**Uniqueness - score 1 (exposition).** Короткий и аккуратный вывод характеризации неподвижных точек перестановки (sigma x = x <=> cycle_length = Some 1) из минимальности L5-периода.
> _Caveat:_ Элементарные следствия определения длины цикла перестановки (7 Qed). В шапке файла упомянута разрешимость is_fixed_decidable, но отдельного объявления с таким именем в файле нет.

---

## #2162 - `src/combinatorics/PermutationInvolution.v` - score 1 (exposition)

**Involutions characterized by cycle lengths in {1, 2} as the m=2 specialization of PermutationOrder, 0 axioms**

- **Topic.** Specializes PermutationOrder.v's general divisibility theorem (sigma^m = id iff every cycle length divides m) to m = 2 via divides_2_iff (1 <= k -> 2 mod k = 0 <-> k = 1 \/ k = 2). Proves involution_iff_cycle_12, cycle length bound k <= 2, 2-cycle partner property cycle_length_2_transposition, and identity_is_involution.
- **Role.** Concise m = 2 corollary module atop PermutationOrder.v in src/combinatorics/.
- **Counts.** Qed 5 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat List Bool Lia; ToS: combinatorics.CycleInPermutation combinatorics.PermutationOrder
- **E/R/R.** _Elements:_ Permutations sigma on [0..n-1] satisfying iter_sigma sigma 2 x = x and cycle lengths k in {1, 2}. _Roles:_ m = 2 exponent as involution constraint; k = 1 as fixed point and k = 2 as 2-cycle partner. _Rules:_ iter_id_iff_div at m = 2 reduces sigma^2(x) = x to 2 mod k = 0, which for k >= 1 is equivalent to k = 1 \/ k = 2. _P4:_ Cycle-type characterization of involutions reduces directly to bounded modular arithmetic on cycle_length.
- **Classical counterpart.** A finite permutation sigma is an involution (sigma^2 = id) iff every cycle of sigma has length 1 or 2 (fixed points and disjoint transpositions).
- **Tags.** combinatorics, permutations, involutions, transpositions, exposition, 0-axioms
- **Notes.** В шапке файла число Qed не указано (CONTENT: 0 Admitted, 0 axioms); фактический счёт — 5 Qed. По pa-all.tsv все 5 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора. Заменила прежнюю черновую запись № 1869 (номер был занят дважды; решение автора 33-а, 04.12.2026); прежняя оценка — 2, прежний счёт — 5 Qed.

**Lemmas (5):**

| name | kind | role |
|---|---|---|
| `divides_2_iff` | Lemma | положительное число k >= 1 делит 2 (2 mod k = 0) тогда и только тогда, когда k = 1 или k = 2 |
| `involution_iff_cycle_12` | Theorem | ★ перестановка sigma на [0..n-1] является инволюцией (sigma^2 = id) тогда и только тогда, когда каждая длина цикла равна 1 или 2 |
| `involution_cycle_length_bound` | Theorem | у инволюции длина цикла любой точки x < n не превосходит 2 |
| `cycle_length_2_transposition` | Theorem | точка с cycle_length = Some 2 сдвигается перестановкой и возвращается на место за два шага |
| `identity_is_involution` | Theorem | тождественное отображение является инволюцией на [0..n-1] |

**Key lemmas (deep):**

- **`involution_iff_cycle_12`** - Подставляет m = 2 в общую теорему PermutationOrder.iter_id_iff_div и комбинирует её с разбором делителей двойки divides_2_iff, получая двусторонний критерий инволютивности на [0..n-1]. _(involutions, cycle-length, permutations, 0-axioms)_
- **`cycle_length_2_transposition`** - Из cycle_length sigma n x = Some 2 и минимальности периода cycle_length_minimal выводит одновременно нетривиальность шага sigma x <> x и двухшаговое замыкание sigma (sigma x) = x. _(transpositions, 2-cycles, 0-axioms)_

**Uniqueness - score 1 (exposition).** Чистая специализация общей теоремы о делимости показателей перестановки к случаю m = 2 (инволюции суть перестановки с циклами длины 1 и 2).
> _Caveat:_ Непосредственное следствие из PermutationOrder.v (5 Qed). В шапке файла третья теорема названа cycle_length_2_means_pair, а в самом коде она носит имя cycle_length_2_transposition; подсчёт телефонных чисел I(n) оставлен в комментарии как направление развития.

---

## #2163 - `src/combinatorics/OrbitMin.v` - score 2 (methods)

**Canonical minimum orbit representative orbit_min via L5/mu and orbit counting bound, 0 axioms**

- **Topic.** Defines boolean orbit membership in_orbit_b and extracts the smallest element of x's orbit as orbit_min sigma n x via mu_le. Proves orbit_min belongs to the orbit, is <= every element of the orbit (and < n), is invariant across elements of the same orbit (orbit_min_same via extensionality of mu_le and CycleDecomposition.orbit_same), and defines orbit_count with upper bound orbit_count <= n.
- **Role.** Canonical quotient-representative and orbit-counting layer atop CycleDecomposition.v in src/combinatorics/.
- **Counts.** Qed 10 / Admitted 0 / axioms 0
- **Imports.** Stdlib: Init.Nat PeanoNat List Bool Lia; ToS: combinatorics.CycleInPermutation combinatorics.CycleDecomposition
- **E/R/R.** _Elements:_ Vertices x, y < n, boolean predicate in_orbit_b sigma n x, canonical representatives orbit_min sigma n x, and count orbit_count sigma n. _Roles:_ orbit_min as canonical L5 quotient-set selector mapping equivalent elements to the identical nat representative; orbit_count as fixed-point count of orbit_min. _Rules:_ orbit_same => pointwise equality of in_orbit_b => mu_le_ext yields orbit_min(y) = orbit_min(x); filtering seq 0 n by orbit_min(x) =? x gives <= n orbits. _P4:_ Quotienting [0..n-1] by orbit equivalence requires no setoid quotient type: L5 minimal-element selection assigns each equivalence class a unique concrete natural number < n.
- **Classical counterpart.** Canonical minimum representative of each equivalence class / permutation orbit on {0, ..., n-1}, enabling direct orbit counting as \|{x < n : min(orbit(x)) = x}\|.
- **Tags.** combinatorics, permutations, orbits, canonical-representative, L5-mu, 0-axioms
- **Notes.** В шапке файла число Qed не указано (CONTENT: 0 Admitted, 0 axioms); фактический счёт — 10 Qed. По pa-all.tsv все 13 объявлений Closed under the global context. Карточка Carbon (этап 1, порция 01, сдача 04.12.2026), принята при сверке 04.12.2026: перечень объявлений, счётчики и цена сверены машинно с файлом и с таблицей компилятора. Заменила прежнюю черновую запись № 1870 (номер был занят дважды; решение автора 33-а, 04.12.2026); прежняя оценка — 3, прежний счёт — 10 Qed.

**Lemmas (13):**

| name | kind | role |
|---|---|---|
| `mu_le_complete` | Lemma | полнота ограниченного поиска: из k <= K и P k = true следует mu_le P K = Some j при j <= k |
| `in_orbit_b` | Definition | булева проверка принадлежности точки y списку орбиты orbit sigma n x |
| `in_orbit_b_iff` | Lemma | равносильность in_orbit_b sigma n x y = true вхождению In y (orbit sigma n x) |
| `orbit_min` | Definition | канонический наименьший элемент орбиты точки x, извлекаемый через mu_le (in_orbit_b sigma n x) n |
| `orbit_min_in_orbit` | Theorem | ★ канонический минимум orbit_min sigma n x принадлежит самой орбите точки x |
| `orbit_min_smallest` | Theorem | ★ минимальность: orbit_min sigma n x не превосходит любого элемента y <= n из орбиты точки x |
| `orbit_min_le_x` | Theorem | неравенство orbit_min sigma n x <= x для всякого x < n |
| `orbit_min_bound` | Theorem | строгая граница orbit_min sigma n x < n для всякого x < n |
| `mu_le_ext` | Lemma | поточечная экстенсиональность ограниченного поиска mu_le по булеву предикату |
| `in_orbit_b_ext` | Lemma | совпадение булевых характеристических функций орбит двух точек одной орбиты |
| `orbit_min_same` | Theorem | ★ инвариантность канонического представителя: при y ∈ orbit x выполнено orbit_min y = orbit_min x |
| `orbit_count` | Definition | число орбит перестановки как количество точек x < n, совпадающих со своим orbit_min |
| `orbit_count_le_n` | Theorem | тривиальная верхняя оценка числа орбит: orbit_count sigma n <= n |

**Key lemmas (deep):**

- **`orbit_min_same`** - Выводит из теоремы совпадения орбит CycleDecomposition.orbit_same поточечное равенство булевых предикатов in_orbit_b sigma n y = in_orbit_b sigma n x и по экстенсиональности mu_le_ext доказывает точное равенство представителей orbit_min sigma n y = orbit_min sigma n x. _(canonical-representative, orbit-invariance, quotient-by-min, 0-axioms)_
- **`orbit_min_smallest`** - Сочетает полноту ограниченного поиска mu_le_complete с непустотой орбиты x_in_orbit, гарантируя одновременно принадлежность orbit_min орбите (orbit_min_in_orbit) и его минимальность среди всех элементов орбиты. _(L5-mu, minimality, orbits, 0-axioms)_

**Uniqueness - score 2 (methods).** Безаксиомная реализация канонических представителей классов эквивалентности орбит конечной перестановки через минимум mu_le без фактор-типов.
> _Caveat:_ Выбор минимального элемента в каждом конечном классе эквивалентности на {0..n-1} — стандартный конструктивный приём (используемый, например, в finType / MathComp). Лемма Бёрнсайда и равенство суммы длин различных орбит числу n в этом файле не доказываются.

---

## #2213 - `src/combinatorics/FiniteRamsey.v` - score 2 (methods)

**Finite Ramsey theorem as a search with a bound**

- **Topic.** For every s and t and every two-colouring of pairs, a list longer than ramsey_bound s t yields s vertices joined by the first colour or t by the second; the proof returns the vertices.
- **Role.** General finite side of Chapter 17.1; the case R(3,3)=6 is RamseyBoundary.v.
- **Counts.** Qed 16 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Arith, Lia, Bool
- **E/R/R.** _Elements:_ список вершин без повторений; раскраска пар _Roles:_ одноцветный набор; граница поиска _Rules:_ граница складывается из двух меньших; вершина делит остаток по цвету _P4:_ поиск кончается: длина списка известна наперёд
- **Classical counterpart.** Ramsey's theorem for pairs and two colours with the bound R(s,t) <= R(s-1,t)+R(s,t-1) — classical (Ramsey 1930, Erdos-Szekeres 1935).
- **Tags.** Ramsey, finite, search, Element
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (18):**

| name | kind | role |
|---|---|---|
| `one_colour/ramsey_bound/found` | Definition/Fixpoint | набор одного цвета; граница; выдача |
| `selected` | Inductive |  |
| `selected_nil` | Lemma |  |
| `selected_in` | Lemma |  |
| `selected_trans` | Lemma |  |
| `selected_filter` | Lemma |  |
| `selected_NoDup` | Lemma |  |
| `ramsey_bound_step` | Lemma |  |
| `ramsey_bound_0_r` | Lemma |  |
| `ramsey_bound_1_r` | Lemma |  |
| `ramsey_bound_3_3` | Lemma |  |
| `ramsey_bound_3_4` | Lemma |  |
| `ramsey_bound_pos` | Lemma |  |
| `one_colour_cons` | Lemma |  |
| `filter_colour_length` | Lemma |  |
| `ramsey_search` | Theorem | ★ поиск возвращает набор вершин |
| `finite_ramsey` | Theorem | ★ конечная теорема Рамсея |
| `ramsey_on_numbers` | Corollary | то же на первых числах |

**Key lemmas (deep):**

- **`ramsey_search`** - Вершина выбирается, остаток делится на соседей первого и второго цвета; одна из частей достаточно длинна. Итог — сам набор, а не только его существование. _(Ramsey, search)_

**Uniqueness - score 2 (methods).** Конечная теорема Рамсея записана как поиск, возвращающий набор, без аксиом.
> _Caveat:_ Классический факт; граница при больших s, t выше точного числа Рамсея.

---

## #2214 - `src/combinatorics/InfinitePigeonholePrice.v` - score 3 (new-framing)

**The price of the infinite pigeonhole principle and of the infinite Ramsey theorem**

- **Topic.** In every finite stage the leading colour is read off by counting. 'One of the colours returns without end' for every sequence gives LPO and, with the rule that writes yes/no answers into one sequence, equals it. Infinite Ramsey gives the infinite pigeonhole principle and is proved from the excluded middle with a choice of a witness.
- **Role.** Measures the infinite side of Chapter 17.1.
- **Counts.** Qed 19 / Admitted 0 / axioms 0
- **Imports.** Stdlib: List, Arith, Lia, Bool; ToS: foundation.RoleLimitLadder; ToS: cs.RamseyBoundary
- **E/R/R.** _Elements:_ двуцветная последовательность; счёт цветов на стадиях _Roles:_ цвет, который возвращается без конца, — предел-роль _Rules:_ на стадии 2k+1 один цвет встретился больше k раз _P4:_ конечная стадия решается счётом; приговор о всём процессе стоит LPO
- **Classical counterpart.** Constructive reverse mathematics: the infinite pigeonhole principle and LPO; Ramsey's theorem for pairs — classical.
- **Tags.** pigeonhole, Ramsey, LPO, price, P4
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (36):**

| name | kind | role |
|---|---|---|
| `times` | Fixpoint |  |
| `times_split` | Lemma |  |
| `leader` | Definition |  |
| `finite_pigeonhole_two_colours` | Theorem | ★ на каждой стадии перевес вычисляется |
| `infinitely_often` | Definition |  |
| `InfinitePigeonhole` | Definition |  |
| `already` | Fixpoint |  |
| `already_spec` | Lemma |  |
| `infinite_pigeonhole_gives_LPO` | Theorem | ★ бесконечный Дирихле даёт LPO |
| `both_colours_cannot_stop` | Lemma |  |
| `YesNoChoice` | Definition |  |
| `infinite_pigeonhole_is_LPO` | Theorem | ★ при правиле записи ответов — равносильность |
| `LPO_omega_gives_infinite_pigeonhole` | Theorem | без этого правила хватает следующей ступени |
| `excluded_middle_gives_infinite_pigeonhole` | Corollary |  |
| `InfiniteRamsey` | Definition |  |
| `increasing_ge` | Lemma |  |
| `infinite_ramsey_gives_pigeonhole` | Theorem |  |
| `infinite_ramsey_gives_LPO` | Corollary | ★ бесконечный Рамсей даёт LPO |
| `Witness` | Definition |  |
| `unbounded` | Definition |  |
| `stage` | Definition |  |
| `pick_sig` | Definition |  |
| `pick` | Definition |  |
| `pick_in` | Lemma |  |
| `part` | Definition |  |
| `one_part_unbounded` | Lemma |  |
| `colour_sig` | Definition |  |
| `colour` | Definition |  |
| `next` | Definition |  |
| `run` | Fixpoint |  |
| `run_later` | Lemma |  |
| `pivots_increase` | Lemma |  |
| `pivots_homogeneous` | Lemma |  |
| `ramsey_for_one_colouring` | Theorem |  |
| `infinite_ramsey_from_premises` | Theorem | ★ бесконечный Рамсей из двух названных посылок |
| `pigeonhole_and_ramsey_across_the_boundary` | Theorem | ★ КАПСТОУН |

**Key lemmas (deep):**

- **`infinite_pigeonhole_is_LPO`** - Посылка YesNoChoice: если на каждый номер есть ответ «да» или «нет», ответы можно записать одной последовательностью. _(LPO, pigeonhole)_
- **`infinite_ramsey_from_premises`** - Исключённое третье и выбор свидетеля стоят посылками в утверждении; аксиомы проекта файл не использует. _(Ramsey, premises)_

**Uniqueness - score 3 (new-framing).** Обе стороны одной теоремы измерены в одном файле: конечная — счётом, бесконечная — ценой LPO.
> _Caveat:_ Равносильность известна в конструктивной обратной математике; точная цена Рамсея для пар выше LPO и здесь не установлена.

---

## #2215 - `src/combinatorics/CatalanSeries.v` - score 2 (methods)

**The generating equation of the Catalan numbers and the uniqueness of its solution**

- **Topic.** The series of the Catalan numbers satisfies C = 1 + x C^2 in the ring of formal series, is the only series that does, and (1-2xC)^2 = 1-4x.
- **Role.** Gives Chapter 17.1 its generating equation; built on Catalan_recurrence and FormalSeriesRing.
- **Counts.** Qed 7 / Admitted 0 / axioms 0
- **Imports.** Stdlib: QArith, Lqa, Lia, ZArith, List, Setoid, Morphisms, Ring; ToS: SeriesConvergence; ToS: CauchyProduct; ToS: FormalPowerSeries; ToS: algebra.FormalSeriesRing; ToS: Catalan; ToS: Catalan_recurrence
- **E/R/R.** _Elements:_ числа Каталана; ряд их коэффициентов _Roles:_ производящая функция — процесс коэффициентов _Rules:_ рекуррентность есть уравнение в рядах; коэффициент n+1 определён предыдущими _P4:_ равенство рядов покоэффициентно; вопроса о сходимости нет
- **Classical counterpart.** Generating function of the Catalan numbers — classical (Segner, Euler).
- **Tags.** Catalan, generating function, formal series
- **Notes.** Создан 15.12.2026 (аудит тома «Математика», Часть XVII, 346-а). Все объявления Closed under the global context.

**Lemmas (10):**

| name | kind | role |
|---|---|---|
| `q_of` | Definition |  |
| `catalan_series` | Definition | ряд чисел Каталана |
| `q_of_sum` | Lemma |  |
| `catalan_square` | Lemma |  |
| `catalan_generating_equation` | Theorem | ★ C = 1 + x·C² |
| `solution_coefficients` | Lemma |  |
| `catalan_series_is_the_only_solution` | Theorem | ★ решение одно |
| `fps_two` | Definition |  |
| `catalan_discriminant` | Theorem | ★ (1−2xC)² = 1−4x |
| `catalan_series_values` | Example |  |

**Key lemmas (deep):**

- **`catalan_series_is_the_only_solution`** - Полная индукция по номеру коэффициента: произведение читает только предыдущие. _(uniqueness, generating function)_

**Uniqueness - score 2 (methods).** Производящее уравнение и единственность решения — в кольце рядов корпуса, без аксиом.
> _Caveat:_ Классический факт.

---

## #2260 - `src/combinatorics/HallMarriageGeneralAndRamsey34.v` - score 2 (methods)

**General Hall marriage theorem with a decider returning representatives or a Hall violator, exact Ramsey number R(3, 4) = 9, the handshaking lemma, and the edge-component count for forests and trees**

- **Topic.** Constructive augmenting-path decider decide_sdr_or_hall_violator and bidirectional theorem hall_marriage_iff, handshaking lemma handshaking_degree_sum_even and parity corollary no_odd_regular_on_odd_vertices, K_9 degree pivot K9_has_high_degree_pivot, upper bound R34_upper via R33_upper, 8-vertex Wagner witness c8_wagner and R34_lower, exact synthesis ramsey_3_4_exact, edge-addition reachability formula undir_reachable_add_edge, component step num_components_add_edge, Euler rank lower bound euler_components_edges_lower_bound, forest characterization undir_acyclic_iff_euler, and tree_three_way_equivalence.
- **Role.** For Chapters 17.1 and 17.2: the general Hall theorem with a certified decider (representatives or a violating index set), the exact Ramsey number R(3, 4) = 9 beside R(3, 3) = 6 of RamseyBoundary.v, the handshaking lemma, the bound |V| <= |E| + c(G), the characterization of forests by equality, and the three equivalent definitions of a tree on stdlib.Graph.
- **Counts.** Qed 57 / Admitted 0 / axioms 0
- **Imports.** Stdlib: PeanoNat, Arith, Lia, List, Bool, Sorting.Permutation; ToS: combinatorics.HallsMarriage; ToS: cs.RamseyBoundary; ToS: combinatorics.FiniteRamsey; ToS: stdlib.Graph; ToS: stdlib.graph.GraphReachability
- **E/R/R.** _Elements:_ конечные семейства конечных списков множеств S_0..S_{n-1}; 2-раскраски полных графов K_8 (граф Вагнера) и K_9; конечные списочные графы stdlib.Graph. _Roles:_ система различных представителей is_sdr против узкого места Холла (\|U_{i in I} S_i\| < \|I\|); одноцветные клики (красный K_3 / синий K_4); число связных компонент num_components и мостовые рёбра леса undir_acyclic. _Rules:_ чередующееся расширение пула Бержа — Кёнига; чётность суммы степеней (9 * 3 = 27 нечётно) + сведение 6 синих соседей к R(3,3)=6; изменение числа компонент на 0 или -1 при добавлении одного ребра. _P4:_ всякая альтернатива на конечной стороне (трансверсаль или препятствие Холла, одноцветная клика в K_9, контрпример на K_8, число компонент связности) предъявляется конечным завершающимся алгоритмом за 0 аксиом без классического выбора (90/90 Closed).
- **Classical counterpart.** Hall marriage theorem with Berge-Konig alternating-path witness/obstruction extraction (Hall 1935), Euler handshaking lemma sum deg(v) = 2\|E\|, exact Ramsey number R(3, 4) = 9 via degree-parity on K_9 + R(3, 3) = 6 and the 8-vertex 3-regular Wagner graph (Greenwood & Gleason 1955), and Euler cycle rank beta_1(G) = \|E\| + c(G) - \|V\| >= 0 with the three-way equivalence of finite tree definitions (Diestel, Graph Theory, Ch. 1-2) are classical combinatorics and graph theory. NEW in the corpus: 0-axiom formalization — the general Hall theorem with a decider (the file promised in HallsMarriage.v as [HallFull.v]), the exact value R(3, 4) = 9 in place of the bound FiniteRamsey.ramsey_bound 3 4 = 10, proved without enumerating the 2^36 colourings of K_9, and the count \|E\| + c(G) against \|V\| on stdlib.Graph with the three characterizations of a tree.
- **Tags.** Hall marriage theorem, system of distinct representatives, Ramsey number, handshaking lemma, forest, tree, Part XVII, methods
- **Notes.** Создан Carbon (передача «часть-17-второй-проход», заморожена 18.12.2026); принят аудитом 19.12.2026: прочитаны формулировки всех теорем и определения, на которых они стоят, файл пересобран в принятой сборке, все 90 объявлений Closed under the global context, coqchk пройден. При приёмке в шапку дописана область действия теорем (комментарий, код не менялся): лес определён условием «каждое ребро — мост»; R(3, 4) = 9 — это пара «всякая раскраска K_9 и одна раскраска K_8». Тексты карточки — в редакции аудита.

**Lemmas (90):**

| name | kind | role |
|---|---|---|
| `nodup_nat` | Fixpoint | удаление дубликатов из списка натуральных чисел с сохранением множества элементов |
| `nodup_nat_in` | Lemma | совпадение принадлежности элементов списку до и после удаления дубликатов nodup_nat |
| `nodup_nat_NoDup` | Lemma | гарантия отсутствия повторений NoDup у результата nodup_nat |
| `union_over` | Definition | объединение без повторений подсемейства множеств S_i по списку индексов I |
| `union_over_in` | Lemma | характеризация принадлежности объединению union_over через существование индекса i из I |
| `union_over_NoDup` | Lemma | отсутствие повторений в списке union_over для точного подсчёта мощности объединения |
| `hall_condition` | Definition | общее условие Холла: для всякого списка различных индексов I мощность объединения S_i не меньше \|I\| |
| `sdr_implies_hall` | Lemma | необходимость условия Холла для существования системы различных представителей is_sdr |
| `set_nth` | Fixpoint | точечное обновление i-го элемента списка значением v |
| `set_nth_length` | Lemma | сохранение длины списка при точечном обновлении set_nth |
| `nth_set_nth_eq` | Lemma | чтение обновлённого значения в позиции i после set_nth |
| `nth_set_nth_neq` | Lemma | неизменность всех позиций j <> i при обновлении set_nth |
| `partial_sdr_except` | Definition | инвариант частичной трансверсали на первых m множествах с одной выделенной незаполненной позицией hole |
| `complete_partial_sdr` | Lemma | замыкание частичной трансверсали свободным элементом в полную систему различных представителей на m+1 множествах |
| `rotate_partial_sdr` | Lemma | сдвиг незаполненной позиции вдоль звена чередующейся цепи Бержа — Кёнига |
| `find_owner_slot` | Fixpoint | поиск индекса множества, удерживающего данный элемент x в текущей частичной трансверсали |
| `find_owner_slot_some` | Lemma | точное соответствие найденного владельца find_owner_slot занятому представителю |
| `partial_sdr_hits_every_M` | Lemma | принадлежность всех занятых представителей частичной трансверсали множеству запрещённых элементов M |
| `scan_elements_for_hole` | Fixpoint | просмотр элементов незаполненного множества S_hole: либо найден свободный представитель, либо добавляется новый узел чередующегося дерева |
| `step_augment_pool` | Fixpoint | один шаг расширения достижимого чередующегося пула индексов или завершение увеличивающей цепи |
| `run_augment_loop` | Fixpoint | ограниченный числом m цикл поиска увеличивающей цепи Холла — Кёнига |
| `augment_sdr_or_violator` | Definition | конструктивное расширение СРП размера m до m+1 либо предъявление нарушающего условие Холла подмножества I |
| `pool_valid` | Definition | полный инвариант чередующегося пула индексов, запрещённых представителей и частичных трансверсалей |
| `scan_elements_for_hole_spec` | Lemma | лемма корректности просмотра S_hole: свободный элемент замыкает СРП, занятый элемент расширяет пул, исчерпание доказывает включение S_hole в M |
| `step_augment_pool_spec` | Lemma | сохранение инварианта pool_valid либо остановка с готовой СРП или замкнутым препятствием Холла \|U_{i in I} S_i\| < \|I\| |
| `augment_sdr_or_violator_spec` | Lemma | полная спецификация шага индукции m -> m+1 алгоритма увеличивающих цепей |
| `decide_sdr_or_hall_violator` | Fixpoint | конструктивный разрешающий алгоритм Холла: возвращает либо явную СРП (inl rep), либо явное нарушающее подмножество индексов (inr I) |
| `decide_sdr_or_hall_violator_spec` | Theorem | двусторонняя верификация выдачи decide_sdr_or_hall_violator (корректная СРП либо подмножество с \|U S_i\| < \|I\|) |
| `hall_marriage_iff` | Theorem | общая теорема Холла о свадьбах (<->): система различных представителей существует тогда и только тогда, когда выполнено условие Холла |
| `deg_on` | Definition | степень вершины u в неориентированном графе на вершинах 0..n-1 по булеву предикату смежности |
| `sum_nat_upto` | Fixpoint | конечная сумма натуральнозначной функции по вершинам 0..n-1 |
| `undirected_edge_count` | Fixpoint | число неориентированных рёбер {u < v} на n вершинах |
| `handshaking_degree_sum_even` | Theorem | лемма Эйлера о рукопожатиях: сумма степеней всех вершин равна удвоенному числу неориентированных рёбер |
| `no_odd_regular_on_odd_vertices` | Corollary | следствие чётности рукопожатий: не существует регулярного графа нечётной степени на нечётном числе вершин |
| `sym_color` | Definition | каноническая симметризация 2-раскраски пар вершин по упорядоченным парам u < v |
| `sym_color_lt` | Lemma | совпадение симметризованной раскраски sym_color с исходной на возрастающих парах u < v |
| `sym_color_comm` | Lemma | симметричность функции раскраски рёбер sym_color |
| `red_adj` | Definition | симметричное отношение красной смежности без петель для 2-раскраски полного графа |
| `blue_adj` | Definition | симметричное отношение синей смежности без петель для 2-раскраски полного графа |
| `red_plus_blue_deg_9` | Lemma | разбиение восьми соседей любой вершины K_9 на красную и синюю степени: deg_red + deg_blue = 8 |
| `K9_has_high_degree_pivot` | Lemma | ключевая лемма чётности для R(3,4): в любой 2-раскраске K_9 найдётся вершина с >= 4 красными или >= 6 синими соседями (так как 9 * 3 = 27 нечётно) |
| `StrictlyInc` | Inductive | индуктивный предикат строгого возрастания списка вершин |
| `seq_strictly_inc` | Lemma | строгое возрастание стандартного списка вершин seq start len |
| `filter_strictly_inc` | Lemma | сохранение строгого возрастания списка вершин при фильтрации соседей |
| `strictly_inc_head_lt` | Lemma | строгое неравенство между головой и любым элементом хвоста строго возрастающего списка |
| `strictly_inc_selected_seq` | Lemma | вложение любого строго возрастающего списка вершин < n как подсписка selected в seq 0 n |
| `insert_inc` | Fixpoint | вставка новой вершины в строго возрастающий список с сохранением порядка |
| `insert_inc_spec` | Lemma | сохранение строгого возрастания и увеличение длины на 1 при вставке неповторяющейся вершины insert_inc |
| `strictly_inc_nth_lt` | Lemma | строгая монотонность индексации nth на строго возрастающем списке вершин |
| `strictly_inc_all_pairs_one_colour` | Lemma | критерий одноцветности клики one_colour на строго возрастающем списке через симметризованный цвет пар |
| `mono15_extract_triple` | Lemma | конструктивное извлечение индексов i < j < k < 6 одноцветного треугольника из свидетеля R33_upper |
| `R34_upper` | Theorem | верхняя оценка Рамсея R(3, 4) <= 9: всякая 2-раскраска K_9 содержит красный треугольник K_3 либо синюю клику K_4 (строго точнее ramsey_bound 3 4 = 10) |
| `c8_wagner` | Definition | 3-регулярная циркулянтная раскраска графа Вагнера на 8 вершинах (красные хорды расстояний 1, 4, 7 по модулю 8) |
| `subsets_of_size` | Fixpoint | генератор всех возрастающих k-элементных подсписков заданного списка вершин |
| `selected_in_subsets_of_size` | Lemma | полнота перечня subsets_of_size для всех выбранных подсписков selected длины k |
| `all_pairs_color_b` | Fixpoint | булев проверяющий предикат одноцветности всех упорядоченных пар списка вершин |
| `one_colour_to_bool` | Lemma | перевод пропозициональной одноцветности one_colour в булеву проверку all_pairs_color_b = true |
| `has_red3_or_blue4_on_8` | Definition | разрешимая проверка наличия красного K_3 (56 троек) или синего K_4 (70 четвёрок) на K_8 |
| `wagner_8_no_red3_or_blue4_bool` | Lemma | вычислительная проверка того, что раскраска Вагнера c8_wagner на 8 вершинах не содержит ни красного K_3, ни синего K_4 |
| `R34_lower` | Theorem | нижняя оценка Рамсея R(3, 4) > 8 на явной раскраске пар из 8 вершин (граф Вагнера) |
| `ramsey_3_4_exact` | Theorem | точное число Рамсея R(3, 4) = 9 (верхняя граница на 9 вершинах и контрпример на 8 вершинах, 0 аксиом) |
| `canon_edge` | Definition | каноническое упорядочение концов неориентированного ребра (min, max) |
| `canon_edge_eq_iff` | Lemma | совпадение канонических форм двух пар тогда и только тогда, когда они задают одно неориентированное ребро |
| `simple_undirected_graph` | Definition | предикат простого неориентированного графа над stdlib.Graph (корректность вершин, NoDup узлов, отсутствие петель и кратных рёбер) |
| `sym_graph` | Definition | симметризованный ориентированный граф для сведения неориентированной достижимости к GraphReachability.is_reachable |
| `undir_reachable` | Definition | разрешимая неориентированная достижимость между двумя вершинами с ограничением по топливу |
| `sym_graph_wf` | Lemma | сохранение корректности графа well_formed при симметризации рёбер sym_graph |
| `sym_edge_rev` | Lemma | обратимость каждого ориентированного ребра в симметризованном графе sym_graph |
| `walk_snoc_local` | Lemma | продолжение ориентированного маршрута walk одним ребром в конец пути |
| `walk_app_local` | Lemma | склейка двух последовательных маршрутов walk в единый маршрут |
| `sym_walk_rev` | Lemma | обращение любого маршрута в симметризованном графе sym_graph |
| `undir_reachable_refl` | Lemma | рефлексивность неориентированной достижимости undir_reachable |
| `undir_reachable_sym` | Lemma | симметричность неориентированной достижимости undir_reachable |
| `undir_reachable_trans` | Lemma | транзитивность неориентированной достижимости undir_reachable |
| `undir_reachable_perm_edges` | Lemma | инвариантность неориентированной достижимости относительно любой перестановки списка рёбер |
| `undir_reachable_add_edge` | Theorem | точная булева формула пересчёта неориентированной достижимости при добавлении одного ребра (a, b) |
| `comp_reps_acc` | Fixpoint | аккумулирующее выделение по одному представителю из каждой компоненты связности |
| `comp_reps` | Definition | список канонических представителей всех связных компонент графа |
| `num_components` | Definition | вычислимое число компонент связности c(G) конечного графа |
| `comp_reps_acc_spec` | Lemma | полная спецификация трансверсали классов эквивалентности comp_reps_acc (инъективность классов и покрытие всех вершин) |
| `equiv_transversal_unique_length` | Lemma | инвариантность числа представителей для любых двух полных трансверсалей одного разрешимого отношения эквивалентности |
| `num_components_add_edge` | Theorem | ключевая теорема шага компонент: добавление ребра внутри компоненты сохраняет c(G), между разными компонентами уменьшает c(G) ровно на 1 |
| `num_components_perm_edges` | Lemma | инвариантность числа компонент связности c(G) при перестановке списка рёбер |
| `num_components_edgeless` | Lemma | равенство числа компонент связности пустого по рёбрам графа числу его различных вершин \|V\| |
| `undir_connected` | Definition | предикат неориентированной связности графа на множестве его вершин |
| `undir_acyclic` | Definition | предикат неориентированной ацикличности (леса): каждое ребро списка является мостом между своими концами |
| `undir_connected_iff_one_component` | Lemma | равносильность связности непустого графа условию num_components g = 1 |
| `euler_components_edges_lower_bound` | Theorem | неравенство \|V\| <= \|E\| + c(G) для всякого корректного графа без повторов вершин (цикломатическое число неотрицательно) |
| `undir_acyclic_iff_euler` | Theorem | характеристика леса (<->): корректный граф без повторов вершин есть лес тогда и только тогда, когда \|E\| + c(G) = \|V\|; лес определён условием «каждое ребро — мост» |
| `tree_three_way_equivalence` | Theorem | классическая тройная эквивалентность определений дерева на n >= 1 вершинах: любые два из условий (связность, ацикличность, \|E\| + 1 = \|V\|) равносильны паре с третьим |

**Key lemmas (deep):**

- **`decide_sdr_or_hall_violator_spec`** - Функция decide_sdr_or_hall_violator на всяком семействе выдаёт либо список представителей (is_sdr), либо список различных индексов I, у которого объединение множеств содержит меньше \|I\| элементов. Строится добавлением множеств по одному с чередующимся перебором. _(Hall, decider)_
- **`hall_marriage_iff`** - Система различных представителей существует тогда и только тогда, когда для всякого списка различных индексов I объединение множеств содержит не меньше \|I\| элементов. Обратное направление — из решающей функции: при условии Холла нарушителя быть не может. _(Hall, equivalence)_
- **`handshaking_degree_sum_even`** - Для симметричного отношения без петель на n вершинах сумма степеней равна удвоенному числу рёбер. Следствие: на нечётном числе вершин все степени не могут быть одним и тем же нечётным числом. _(handshaking, parity)_
- **`ramsey_3_4_exact`** - Во всякой раскраске пар из 9 вершин есть красная тройка или синяя четвёрка; есть раскраска пар из 8 вершин, где нет ни той, ни другой. Верх: 9·3 нечётно, поэтому у какой-то вершины не меньше 4 красных или не меньше 6 синих соседей; дальше работает R(3, 3) = 6. _(Ramsey, R(3,4))_
- **`undir_acyclic_iff_euler`** - Корректный граф без повторов вершин есть лес тогда и только тогда, когда \|E\| + c(G) = \|V\|. Опора — num_components_add_edge: ребро внутри компоненты сохраняет число компонент, ребро между компонентами уменьшает его на единицу. _(forest, components)_
- **`tree_three_way_equivalence`** - Для простого графа с хотя бы одной вершиной пары «связен и лес», «связен и \|E\| + 1 = \|V\|», «лес и \|E\| + 1 = \|V\|» попарно равносильны. _(tree, equivalence)_

**Uniqueness - score 2 (methods).** Новое в корпусе: без аксиом доказана общая теорема Холла для конечных семейств конечных множеств — вместе с алгоритмом, который выдаёт либо систему различных представителей, либо набор индексов, нарушающий условие Холла; доказано точное число Рамсея R(3, 4) = 9 — всякая раскраска K_9 и одна раскраска K_8, прежняя граница корпуса была 10; на графах stdlib.Graph доказаны неравенство |V| ≤ |E| + c(G), характеристика леса равенством и равносильность трёх определений дерева.
> _Caveat:_ Всё содержание классическое (Холл 1935; Гринвуд — Глисон 1955; Дистель, главы 1–2). Множества — списки натуральных чисел. Лес определён так: после удаления любого ребра его концы не соединены («каждое ребро — мост»); определение через замкнутые маршруты и его равносильность этому здесь не доказаны. Граф в теоремах о компонентах — корректный, без повторов вершин; в теореме о дереве — простой (без петель и кратных рёбер). Верхняя оценка R(3, 4) опирается на RamseyBoundary.R33_upper; нижняя проверена вычислением на одной раскраске.

