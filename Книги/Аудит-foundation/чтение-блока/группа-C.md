# Группа C («Порядок») — чтение 11 файлов `src/foundation`: что обещано и что доказано

Чтение 2026-12-07. Все одиннадцать файлов прочитаны целиком (шапка, определения, каждое утверждение, доказательства).
Ничего не менялось и не собиралось. Цена — по `pa-all.tsv`: во всех файлах группы утверждения «Closed under the
global context», кроме двух теорем `L5_as_Theorem.v` (`preservation_pair_any_history` — `classic`;
`any_history_has_monotone_subsequence` — `classic` и `L4_witness`). Для сверки смысла заглядывал в файлы, на которые
группа опирается (`settheory/FiniteTreeEmbedding.v`, `KruskalTree.v`, `KruskalFull.v`, `KruskalTheorem.v`,
`TheoryOfSystems_Core_ERR.v`, `Roles.v`, `L5Resolution.v`, `foundation/ERRProcess.v`, `StatusFromERR.v`,
`ProcessP4Synthesis.v`, `L5_NatFromHierarchy.v`) — только определения и формулировки.

Всего находок: 35 (существенно — 8, умеренно — 18, мелко — 9).

---

## L5_Arrow.v

Что файл доказывает на деле. «Стрела» определена как следующий номер (`Definition arrow_forward (K : stage) : stage := S K`,
`stage := nat`), и о ней доказаны свойства натурального ряда: `K < S K`, `S K <> K`, `arrow_iter n K = (K + n)%nat`,
фундированность `<`. Содержательное утверждение одно — `cannot_unmake_distinction`: при посылке пошагового сохранения
`L5_pres D` различение, имеющееся на стадии K, имеется на всех стадиях K' ≥ K (индукция). Цена: без аксиом.

Подпись на сайте: «стрела стадий идёт только вперёд; сделанное различение остаётся на всех поздних стадиях» —
расходится частично: первая половина верна по определению стрелы (стрела и есть «плюс один»); вторая верна лишь при
посылке `L5_pres D` (сохранение на каждом шаге), которую подпись не называет.

Находки:
1. [ИМЯ] строка 99, `no_universal_backward`: обещано — «Irreversibility: no function f such that f(S K) = K for all K»;
   формула — `forall f : stage -> stage, (forall K, f (S K) = K) -> (forall K, (f (S K) < S K)%nat)`. Формула не
   отрицает существование обратной функции: она говорит, что у такой функции `f (S K) < S K`, то есть `K < S K`.
   Обещанное словами утверждение неверно: такая функция есть (`Nat.pred`).
   вес: существенно; уверенность: высокая.
2. [ФОРМУЛА][ОПОРА] строка 108, `arrow_preserves_info`: обещано — «L5 + arrow => entropy non-decrease»; формула —
   `L5_pres D -> (entropy' (D K) <= entropy' (D (arrow_forward K)))%nat -> (entropy' (D K) <= entropy' (D (S K)))%nat`.
   Заключение совпадает со второй посылкой после раскрытия `arrow_forward`; посылку `L5_pres D` доказательство не
   читает. Неубывание из L5 здесь не выводится, а для определений файла оно в общем виде и неверно: `entropy'` — длина
   списка с повторами, `dist_subset'` — включение по принадлежности (D K = `[1;1]`, D (S K) = `[1]`: включение есть,
   длина убыла). вес: существенно; уверенность: высокая.
3. [ФОРМУЛА] строки 32, 36, 56, 62, 93: обещано — «Roles = arrow/irreversibility, Rules = forward-only», «Arrow is
   strictly forward», «Arrow never returns to origin»; формулы — `(K < arrow_forward K)%nat`, `arrow_forward K <> K`,
   `~ exists K : stage, (arrow_forward K < undifferentiated)%nat`, `~ exists s : stage, (s < undifferentiated)%nat`
   при `arrow_forward K := S K`, `undifferentiated := 0`. «Только вперёд» вписано в определение стрелы; утверждения —
   свойства следующего числа в nat, верные без какого-либо закона. вес: умеренно; уверенность: высокая.
4. [ИМЯ][ПОДПИСЬ] строка 42, `cannot_unmake_distinction`: обещано — «cannot unmake distinction», в подписи — «сделанное
   различение остаётся на всех поздних стадиях»; формула — `L5_pres D -> has_dist' (D K) d = true -> forall K',
   (K <= K')%nat -> has_dist' (D K') d = true`. Невозможность «разделать» различение — посылка `L5_pres D` (сохранение
   на каждом шаге), протянутая индукцией на поздние стадии; имя и подпись посылку опускают. Та же формула —
   `distinction_permanent` в L5_Preservation.v (здесь честно помечено «re-defined standalone»).
   вес: умеренно; уверенность: высокая.
5. [ИМЯ] строки 77 и 80, `start_minimal`, `entropy_start_minimal`: обещано — «minimal»; формулы —
   `length D_start = 1%nat`, `entropy_start == 1#1` при `D_start := [1]`. Это вычисление длины одного списка;
   минимальность (сравнение с другими начальными наборами) не утверждается. вес: мелко; уверенность: высокая.

Отметки пробы: `arrow_preserves_info` (TAUT, UNUSED) — существенно: находка 2; `stage_well_founded` (ALIAS) —
безобидно: честная ссылка на `Nat.lt_wf_0`, стадии и есть nat.

---

## L5_Preservation.v

Что файл доказывает на деле. При посылке `L5_preservation D` (`forall K, dist_subset (D K) (D (S K))`) различение,
имеющееся на шаге K, имеется на всех шагах K' ≥ K (`distinction_permanent`, индукция) — единственное общее следствие
файла. Остальное: включение рефлексивно и транзитивно, пустой список включён во всё; один пример из пяти списков
D0…D4 и сравнение их длин вычислением. Цена: без аксиом.

Подпись на сайте: «из пошагового сохранения следует постоянство каждого различения» — соответствует
(`distinction_permanent`).

Находки:
1. [ИМЯ][ОПОРА] строка 123, `second_law_from_L5` (с ним строки 91–121, 157, 206: `count_nondecr_*`,
   `entropy_nondecr_*`, `info_conservation`, `count_chain`): обещано — «Consequence 2: Count Non-Decrease»,
   «Consequence 3: Second Law (Q-valued entropy)», «Consequence 5: Information Conservation», имя «second law from L5»;
   формула — `entropy D0 <= entropy D1 /\ entropy D1 <= entropy D2 /\ entropy D2 <= entropy D3 /\ entropy D3 <= entropy D4`
   для пяти заданных списков `[]`, `[1]`, `[1; 3]`, `[1; 3; 5]`, `[1; 3; 5; 7]`, где `entropy` — длина списка. Это
   0 ≤ 1 ≤ 2 ≤ 3 ≤ 4, доказано вычислением; `L5_preservation` нет ни в формуле, ни в доказательстве. Общего
   утверждения «из сохранения следует неубывание счёта» в файле нет, и для определений файла оно неверно
   (`dist_count` — длина с повторами, `dist_subset` — включение по принадлежности: D K = `[1;1]`, D (S K) = `[1]`).
   вес: существенно; уверенность: высокая.
2. [ДУБЛЬ][ФОРМУЛА] строки 34, 139, 146, 165, 189: одна формула `L5_preservation D -> has_dist (D K) d = true ->
   forall K', (K <= K')%nat -> has_dist (D K') d = true` стоит под тремя именами и тремя заголовками —
   `distinction_permanent` («Consequence 1: Distinction Permanence»), `L5_implies_reliable_forever` («Consequence 4:
   Reliability»), `L5_all_conserved` («Consequence 5: Information Conservation»); `L5_multi_step` — она же в записи
   через `dist_subset`. Второй член «Consequence 4», `L5_implies_reliable`: `L5_preservation D -> dist_subset (D K)
   (D (S K))` — заключение есть раскрытая посылка. Из пяти «Consequence» общее следствие одно — первое: четвёртое и
   пятое его повторяют, второе и третье — пример (находка 1).
   вес: умеренно; уверенность: высокая.
3. [ШАПКА] строки 4–8 (NOTE): обещано — «Derived (settheory/KruskalTheorem.v, 2026-12-06): every history of finite
   trees preserves along a sub-history — Kruskal's theorem»; формула теоремы Крускала — о `tree_embed` на типе `FTree`
   (непомеченные деревья), а посылка этого файла — `dist_subset` на `list nat` (номера различений). Моста между двумя
   записями нет ни в одном файле `src` (файл «Standalone — only Stdlib imports»). Для записи этого файла утверждение о
   под-истории неверно: при `D K := [K]` нет i < j с `dist_subset (D i) (D j)`. Заметка верна буквально (она говорит о
   деревьях), но к `L5_preservation` этого файла вывод не относится. вес: умеренно; уверенность: высокая (факты),
   средняя (как заметку прочтёт читатель).

Отметки пробы: `distinction_permanent` (DUP), `L5_implies_reliable_forever` (DUP, ALIAS), `L5_all_conserved` (DUP) —
существенно: один факт подан как три разных следствия (находка 2).

---

## L5_ResolutionGeneral.v

Что файл доказывает на деле. Определение `L5_resolve` — голова списка `list nat` (`[] => None`, `x :: _ => Some x`) —
и двенадцать его разворотов: все доказательства — `reflexivity` / `simpl` / `discriminate`. Цена: без аксиом.

Подпись на сайте: «статус получает первый подходящий кандидат: назначение определено для непустого списка и
однозначно» — соответствует по букве, расходится по содержанию: «определено для непустого» — само определение
(`L5_total`), «однозначно» держится формулой `L5_resolve l = L5_resolve l`; слов «подходящий» и «статус» в формулах
нет (ни проверки пригодности, ни типа статуса — берётся голова данного списка).

Находки:
1. [ФОРМУЛА] строки 25, 31, 35 — оба правила шапки («Rules = totality + determinism»): `L5_total` —
   `L5_resolve (x :: xs) = Some x` (вторая строка определения, `reflexivity`); `L5_deterministic` —
   `forall l, L5_resolve l = L5_resolve l` (равенство вещи самой себе); `L5_deterministic_eq` —
   `l1 = l2 -> L5_resolve l1 = L5_resolve l2` (верно для любой функции). Тотальность — определение, детерминизм пуст
   по форме. вес: существенно; уверенность: высокая.
2. [ИМЯ] строка 63, `no_banach_tarski`: обещано — «No Banach-Tarski: resolution cannot create from nothing»; формула —
   `L5_resolve [] <> Some 0%nat`, то есть `None <> Some 0` (и только для нуля, не для всякого x). К парадоксу
   Банаха—Тарского формула отношения не имеет. вес: существенно; уверенность: высокая.
3. [ШАПКА] строки 1–2, 13–15: обещано — имя файла «…General», «Roles = L5 status assignment», «L5 order defines which
   position carries each role. The first position in L5 sequence is not "chosen" — it IS the role-bearer by virtue of
   L5 constituting the order»; в файле — одна функция на `list nat`, без отношения порядка, без ролей и статусов:
   порядок — тот, в котором список подан. вес: умеренно; уверенность: высокая.
4. [ДУБЛЬ] строки 25, 68, 74, 80 (и примеры 52–58): `L5_total` и `L5_resolve_cons` — одна формула дословно;
   `L5_prepend`, `L5_singleton_idem`, три примера — её частные случаи. Из двенадцати утверждений семь — один факт
   определения. вес: умеренно; уверенность: высокая.
5. [ИМЯ] строки 68 и 74: `L5_prepend` — «Prepending changes resolution», формула `L5_resolve (y :: x :: xs) = Some y`
   не сравнивает «до» и «после»; `L5_singleton_idem` — «idempotent on singletons», формула `L5_resolve [x] = Some x`
   идемпотентности не выражает. вес: мелко; уверенность: высокая.

Отметки пробы: `L5_deterministic` (EMPTY) — существенно: находка 1; `L5_total` (DUP) и `L5_resolve_cons` (UNUSEDV,
DUP) — существенно: один факт определения под двумя именами (находка 4); `L5_prepend` (UNUSEDV) — существенно
(в малом): из-за неиспользуемых `x`, `xs` формула не говорит обещанного «changes» (находка 5).

---

## L5_as_Theorem.v

Что файл доказывает на деле. (а) При посылке роста `forall k, tree_embed (D k) (D (S k))` — тождественная
под-последовательность и пара шагов 0, 1 (без аксиом; шапка прямо говорит: «these theorems return what they take»).
(б) Без посылки роста: в любой истории цепей, вилок, деревьев глубины ≤ 1 есть i < j с `tree_embed (D i) (D j)`
(без аксиом, через `wqo_nat_le`). (в) Общий случай: `preservation_pair_any_history` — `exact (kruskal_full D)`, цена
`classic`; `any_history_has_monotone_subsequence` — `exact (kruskal_monotone_subseq D)`, цена `classic` и
`L4_witness`. Шапка после правки описывает это точно, включая «NOT derived: preservation at EVERY step».

Подпись на сайте: «история различений с пошаговым вложением; общая теорема Крускала здесь не задействована» —
расходится: файл теперь импортирует `settheory.KruskalTheorem` и две его теоремы (строки 222 и 229) — прямые ссылки
на `kruskal_full` и `kruskal_monotone_subseq`. Подпись описывает состояние до правки.

Находки:
1. [ПОДПИСЬ] строки 75, 222, 229: подпись — «общая теорема Крускала здесь не задействована»; в файле —
   `Theorem preservation_pair_any_history : forall D : DistinctionHistory, exists i j : nat, (i < j)%nat /\
   tree_embed (D i) (D j)` с доказательством `exact (kruskal_full D)`. Подпись утверждает обратное тому, что в файле;
   главный результат файла в ней не назван. вес: умеренно; уверенность: высокая.
2. [ФОРМУЛА] строки 22–32 шапки и 222: обещано — «L5-PRESERVATION: "D(K) ⊆ D(K+1). Distinctions persist." — What has
   been distinguished does not un-distinguish», «Kruskal: an earlier tree embeds into a later one → L5-PRESERVATION
   along a subsequence»; формула — `tree_embed (D i) (D j)` на непомеченных деревьях (`FTree := FLeaf | FNode (list
   FTree)`). Вложение сравнивает форму деревьев: меток различений в типе нет, `tree_embed FLeaf s` верно для любого
   `s`. Формула говорит «форма более раннего дерева вкладывается в более позднее», слова — «сделанные различения
   остаются». В L5_Preservation.v то же слово записано как включение списков номеров, и там утверждение о под-истории
   неверно (см. там находку 3). вес: умеренно; уверенность: средняя.
3. [ШАПКА] строки 342–348 (заключительный комментарий, «SUBTLETY»): обещано — «The gap: L5-Resolution (status
   assignment) selects WHICH subsequence. L5-PRESERVATION = Kruskal (existence) + L5-Resolution (selection). Both are
   theorems/principles WITHIN L5-ORDER»; в файле нет ни одного утверждения, связывающего выбор под-последовательности
   с сохранением на каждом шаге, и нет ничего о L5-Resolution. Равенство расходится с пунктом (c) шапки того же
   файла: «NOT derived: preservation at EVERY step». вес: умеренно; уверенность: высокая.
4. [ИМЯ] строки 99, 114, 127, 238, 284 — `L5_from_consecutive`, `L5_from_chains`, `L5_from_forks`, `L5_constant`,
   `l5_as_theorem_synthesis`: имена обещают «L5 из…» и «L5 как теорема — синтез»; формулы — случаи с посылкой роста:
   первая возвращает посылку (тождественная под-последовательность), `L5_from_chains` и `L5_from_forks` — об одной
   заданной истории каждая (`forall k, D k = chain k`; `forall k, D k = fork k`), `L5_constant` — о постоянной
   истории. «Синтез» собирает только эти три случая; теоремы без посылки роста и общий случай в него не входят
   (комментарий перед ним это честно говорит, имя — нет). вес: умеренно; уверенность: высокая.
5. [ИМЯ][ДУБЛЬ] строка 263, `L5_resolution_exists`: обещано — «L5 resolution exists for any growing history»; формула
   дословно совпадает с `growing_history_has_pair` (строка 161): `(forall k, tree_embed (D k) (D (S k))) -> exists i j
   : nat, (i < j)%nat /\ tree_embed (D i) (D j)`. О «resolution» (назначении статуса, выборе) формула не говорит.
   Шапка перечисляет её среди теорем, «возвращающих посылку», — имя осталось прежним. вес: мелко; уверенность: высокая.

Отметки пробы: `L5_from_consecutive` (DUP) и `growing_history_has_monotone_subsequence` (DUP, ALIAS) — безобидно:
повтор объявлен в комментарии и в пункте (a) шапки; `growing_history_has_pair` (DUP) — безобидно: формула честно
названа; `L5_resolution_exists` (DUP) — существенно (в малом): та же формула под именем, обещающим иное (находка 5);
`preservation_pair_depth_le1` (ALIAS) — безобидно: законная ссылка на `depth_le1_wqo`.

---

## LandauerFromP4.v

Что файл доказывает на деле. Определения: `branches := 2`, `committed := 1`,
`retained_inaccessible (permanent : bool) := if permanent then branches - committed else 0`,
`entropy_cost := retained_inaccessible`. Теоремы: `entropy_cost true = 1`, `entropy_cost false = 0`,
`0 < entropy_cost p <-> p = true` — развороты этого `if`. Цена: без аксиом. P4, L2 и «постоянство» в формулах не
участвуют: есть булев флаг с именем `permanent`.

Подпись на сайте: «в модели порог Ландауера: положительность — из постоянства прошлого, величина — один бит двоичного
выбора» — расходится с поправкой в шапке самого файла (строки 41–48): там сказано, что положительность держится на
записи, а не на P4-определённости («only the "positivity <= P4" claim is corrected to "positivity <= recording"»).
Подпись повторяет исходное, отозванное чтение.

Находки:
1. [ФОРМУЛА] строки 68, 95, 100, 120 — `floor_positive_from_permanence`, `floor_iff_permanent`,
   `landauer_floor_reduced`: обещано — «The floor is POSITIVE for a permanent (P4) past -- the Landauer floor's
   positivity comes from P4», «the floor EXISTS exactly because of P4, not as an imported postulate»; формулы —
   `0 < entropy_cost true`, `forall p, 0 < entropy_cost p <-> p = true`. Вывод вписан в определение заранее:
   `if permanent then branches - committed else 0` — это и есть «положительно тогда и только тогда, когда permanent».
   Теоремы раскрывают `if` (2 − 1 > 0; 0 не > 0); P4 в формулах нет. Итоговая теорема из пяти конъюнктов: три —
   `reflexivity`, третий следует из второго, пятый покрывает третий и четвёртый.
   вес: существенно; уверенность: высокая.
2. [ШАПКА][ПОДПИСЬ] строки 1–8, 41–48 против 94–99 и 111–119: шапка в поправке говорит «Landauer does NOT reduce to
   P4 -- its positivity rests on RECORDING (a separate principle: information physically encoded), NOT on
   P4-determinacy», а имя файла, заголовок, имена и комментарии теорем и итоговый комментарий («its POSITIVITY is P4»)
   оставлены прежними и утверждают отозванное. Файл противоречит сам себе; подпись на сайте взята из неисправленной
   части. Сверх того поправка называет запись «a separate principle», а шапка соседнего по блоку RecordingFromP4.v —
   «not a separate bedrock import»: две шапки одного блока сайта говорят противоположное.
   вес: существенно; уверенность: высокая.
3. [ИМЯ] строки 79 и 83, `cost_value_from_binarity`, `binary_retains_one_bit`: обещано — «The floor VALUE comes from
   binarity (L2)», «= log2(2)»; формулы — `entropy_cost true = branches - committed`, `entropy_cost true = 1`, обе
   `reflexivity` по определению при `branches := 2`. Закон L2 и логарифм в формулах не участвуют: «1 бит» — это
   2 − 1 = 1 из двух определений-чисел. вес: умеренно; уверенность: высокая.

Отметки пробы: отметок по файлу нет (проба определение-`if` не распознала; находка 1 — того же рода, что её код
EMPTY/TAUT).

---

## RecordingFromP4.v

Что файл доказывает на деле. Определение `actualize (a : actual) (choice : bool) : actual := a ++ [choice]`
(`actual := list bool`) и его свойства: результат начинается с `a` (свидетель `[c]`, `reflexivity`); голова непустого
списка не меняется при дописывании; `[false]` не начинается с `[true]`. Цена: без аксиом. P4 в формулах нет:
«P4 = дописывание» — выбор определения, названный в шапке «append-only reading» и «model».

Подпись на сайте: «в модели запись только дописывается: прошлое остаётся началом настоящего» — соответствует
(точно называет и модель, и доказанное).

Находки:
1. [ФОРМУЛА][ИМЯ] строки 65, 72, 95, 110 — `actualize_conserves_past`, `actualize_only_appends`, `recording_from_p4`:
   обещано — «the user's challenge, confirmed: irreversibility DOES generate conservation of the made distinction»,
   «RECORDING FOLLOWS», «recording is NOT bedrock; it reduces to P4»; формулы — `forall a c, exists s, actualize a c =
   a ++ s` и `forall a c, actualize a c = a ++ [c]` (вторая — определение дословно, первая — её ослабление).
   Сохранение прошлого вписано в определение `actualize`; теоремы его раскрывают. Что именно это чтение P4 верно
   («WHY THE STRONG READING IS THE CORRECT ONE», «This CORRECTS RecordingIsBedrock.v») — довод прозой, формулы два
   чтения не сравнивают. Смягчает: шапка сама говорит «under the append-only reading», «append-only model» и называет
   остаток (1). вес: умеренно; уверенность: высокая.
2. [ИМЯ] строка 91, `forgetting_not_actualization`: обещано — «A "forgetful" step that CHANGES a past entry is NOT a
   P4-actualization … = a P4-violation»; формула — `~ (exists s, [false] = [true] ++ s)`. Это факт о двух заданных
   списках; `actualize` в формуле не участвует, общего утверждения о всяком шаге, меняющем прошлую запись, нет
   (комментарий честно говорит «Witness»). вес: умеренно; уверенность: высокая.

Отметки пробы: отметок по файлу нет (`actualize_only_appends` — равенство по определению, проба его не отметила; см.
находку 1).

---

## LevelNatIso.v

Что файл доказывает на деле. На типе `Level` из ядра (`L1 | LS`): взаимно обратные `level_to_nat` и `nat_to_level`;
`level_lt l1 l2 <-> (level_to_nat l1 < level_to_nat l2)%nat` в обе стороны (индукция, содержательно);
иррефлексивность и транзитивность через nat; `level_depth l = S (level_to_nat l)`; взаимно обратные переходы к типу
`L5_NatFromHierarchy.Level`. Цена: без аксиом. Шапка прямо говорит, что «LS is S» — по определению и что
`hierarchy_irrefl`, `level_lt_trans_via_nat` — переименованные факты ядра.

Подпись на сайте: «иерархия уровней изоморфна натуральному ряду» — соответствует (биекция и изоморфизм порядка;
изоморфизм следует из вида объявления типа — база и один конструктор следующего, о чём шапка говорит сама).

Находки:
1. [ШАПКА] строки 14–21 и 128–144: обещано — «the iso is FORCED by the constructor shape», «could the iso be
   otherwise? NO», «the two types are machine-identified by an explicit isomorphism»; утверждения о единственности
   изоморфизма в файле нет, а связь с типом `L5_NatFromHierarchy.Level` дана только взаимной обратностью
   (`core_hier_core`, `hier_core_hier`) — что переход сохраняет `LS`/`LSucc` и порядок, отдельной леммой не записано
   (это вычисляется, но не утверждено). вес: мелко; уверенность: высокая.

Отметки пробы: отметок по файлу нет.

---

## P4_Eliminates_AC.v

Что файл доказывает на деле. Голова непустого списка `list nat` принадлежит списку (`L5_choose_in_nonempty`); отсюда
функция выбора для семейства `nat -> list nat` непустых списков (`AC_is_L5`). Наибольшее число непустого списка nat
(`finite_zorn`). Конечная лемма Цорна в настоящем виде — максимальный элемент непустого списка над любым типом при
разрешимом транзитивном отношении (`finite_zorn_general`, содержательная индукция) и её частный случай для nat.
Цена: без аксиом.

Подпись на сайте: «функция выбора из непустых списков — первый элемент: выбор задан порядком, без аксиомы выбора» —
соответствует (точно и скромнее имён файла).

Находки:
1. [ИМЯ] строки 139 и 201, `AC_is_L5`, `P4_eliminates_AC`: обещано — заголовок «Axiom of Choice = L5 resolution
   (first element)», «THEOREM: P4 eliminates AC as an axiom … Therefore AC is not an axiom but a THEOREM of finite
   combinatorics»; формула — `forall (family : nat -> list nat), (forall i, family i <> nil) -> exists f, forall i,
   In (f i) (family i)`. Это выбор головы из списков натуральных чисел — случай, где выбор задан самой записью
   списка. Аксиома выбора (для произвольных семейств непустых множеств) не сформулирована, не выведена и не
   опровергнута; P4 и L5 в формуле не участвуют («всякое множество — конечный список» — рамка прозой). Примечание
   в строках 191–195 оговаривает чтение, имя остаётся. вес: существенно; уверенность: высокая.
2. [ШАПКА][ИМЯ] строки 148–171, раздел «PATHOLOGICAL CONSEQUENCES BLOCKED»: обещано — «Banach-Tarski requires
   non-measurable sets … With L5 choice on finite lists, every subset is measurable», «No Vitali-type pathology»;
   формулы — `length (l1 ++ l2) = (length l1 + length l2)%nat` (ссылка на `List.app_length`) и
   `exists l', forall x, In x l' <-> (In x l /\ f x = true)` (свидетель `filter f l`). Ни измеримости, ни разбиений
   шара, ни множества Витали в формулах нет; «блокировано» — слова. вес: умеренно; уверенность: высокая.
3. [ФОРМУЛА] строка 71, `L5_choice_deterministic`: обещано — «L5 choice is deterministic»; формула —
   `forall l d, L5_choose l d = L5_choose l d`. Равенство вещи самой себе. вес: умеренно; уверенность: высокая.
4. [ДУБЛЬ] строки 47, 83, 139, 201, 217: `finite_choice_fn` и `process_choice` — одна функция
   (`L5_choose (family n) 0`), поданная как «FINITE CHOICE» и «PROCESS CHOICE (stage-by-stage)»; `finite_choice` и
   `process_choice_valid` — одна лемма; `AC_is_L5` и `P4_eliminates_AC` — одна формула дословно;
   `P4_eliminates_AC_finite` — та же поточечная лемма, где граница `N` ничего не добавляет (утверждение о каждом
   `i < N` по отдельности). Пять имён — один факт `L5_choose_in_nonempty`. вес: умеренно; уверенность: высокая.
5. [ИМЯ] строка 124, `finite_zorn` («FINITE ZORN'S LEMMA»): формула — наибольшее число непустого списка nat
   (`exists m, In m l /\ forall n, In n l -> (n <= m)%nat`), а не максимальный элемент частичного порядка. Файл сам
   это оговаривает и исправляет в разделе ноября 2026 (`finite_zorn_general`); прежнее имя осталось.
   вес: мелко; уверенность: высокая.

Отметки пробы: `finite_choice` (EQV) и `process_choice_valid` (EQV) — существенно: «процессный выбор» объявлен
отдельным понятием, а это та же функция (находка 4); `L5_choice_deterministic` (EMPTY) — существенно: находка 3;
`AC_is_L5` (DUP) и `P4_eliminates_AC` (DUP, ALIAS) — существенно: одна формула подана как лемма и как итоговая
«THEOREM» (находки 1, 4); `choice_cons` (UNUSEDV) — безобидно: `xs` и `d` не читаются потому, что берётся голова, —
это и есть содержание определения.

---

## StatusMechanism.v

Что файл доказывает на деле. Автомат статуса максимума над `p : nat -> nat`: инвариант `status_run_inv` (значение
держателя — наибольшее из пройденных; держит первая позиция, где оно достигнуто; повторы — в точности более поздние
позиции с тем же значением) — содержательная индукция; сброс повторов при новом максимуме; смена держателя только при
строгом превышении; пример главы вычислением (стадии 0–8). Плюс два утверждения о `GenProcess`. Цена: без аксиом.
Пункты (1)–(6) шапки держатся утверждениями файла.

Подпись на сайте: «статус максимума держит первая позиция, где он достигнут; держатель единствен и сменяется лишь при
строгом превышении» — соответствует (`status_max_is_maximum`, `status_maximum_unique`,
`status_holder_changes_only_on_strict_excess`).

Находки:
1. [ФОРМУЛА] строки 258 и 265, `gen_process_stage_extends`, `gen_process_never_completed`: обещано — «a process of
   general form is never completed … no finite list holds all the stages», «"Infinity is a process, not an object" as
   a theorem about [GenProcess]»; формулы — `gp_prefix p (S n) = gp_prefix p n ++ [gp_observe p n]` (строка
   определения, `reflexivity`) и `forall (A : Type) (p : GenProcess A) (l : list A), exists n, length l < length
   (gp_prefix p n)`. Так как `length (gp_prefix p n) = n`, вторая формула равносильна `exists n, length l < n`: это
   неограниченность номеров в nat; значения процесса `p` в ней не участвуют, она верна и для постоянного процесса.
   Формула честно говорит «для всякого списка есть стадия длиннее»; тезис «бесконечность — процесс, а не объект» она
   не выражает (`GenProcess A := nat -> A` — сама функция целиком). вес: умеренно; уверенность: средняя.
2. [ФОРМУЛА] строка 213, `status_maximum_unique`: обещано — пункт (5) «the status of the maximum has exactly one
   holder at every stage», в диагностике «Forced: uniqueness of the holder»; формула — `forall st j, status_of st j =
   RoleMaximum <-> j = st_max_pos st` для любого `st`, без `status_run`. Единственность — свойство определения
   `status_of` и записи состояния с одним полем держателя, а не следствие правил автомата (содержательная часть — в
   инварианте). вес: мелко; уверенность: высокая.

Отметки пробы: отметок по файлу нет.

---

## StructuralPath.v

Что файл доказывает на деле. Пункты (1)–(5) шапки держатся утверждениями: существование и единственность первой
занятой позиции непустой структурированной системы (поиск наименьшего, содержательно), её номер 1 при нормализации и
пример с номером 6 без неё; когда `resolve_role` возвращает первого кандидата и когда промахивается (с примером
промаха); статус `process_entity` решает ворота, при номере домена ≥ 1 допуск равносилен положительному весу; роль с
числовым порогом; спецификация `find_primary` (допущенный, наибольший вес, при равенстве — раньше созданный) и его
существование; вариант без значения по умолчанию. Шапка честно перечисляет, что НЕ утверждается. Цена: без аксиом.

Подпись на сайте: «у непустой структурированной системы ровно одна первая занятая позиция» — соответствует
(`nonempty_has_first_position`, `first_occupied_position_unique`); покрывает первый из пяти разделов файла.

Находки:
1. [ФОРМУЛА] строка 93, `one_position_one_element`: обещано — «The second side of uniqueness: a position carries at
   most one element»; формула — `ss_assignment L S p = Some e1 -> ss_assignment L S p = Some e2 -> e1 = e2`. Верно
   для любой функции со значениями в `option` (переписывание и `injection`); «вторая сторона единственности» — то,
   что назначение записано функцией. вес: мелко; уверенность: высокая.

Отметки пробы: `process_entity_status_by_gate` (UNUSEDV) — безобидно: то, что `id`, `lg`, `sc` не читаются, и есть
утверждение («the weight does not enter it»).

---

## TransfiniteInductionLevel.v

Что файл доказывает на деле. `level_lt` фундирован (через ранг `level_depth`), сильная индукция по уровням; для
всякого уровня его следующий — не ниже и не равен ему, наибольшего уровня нет; метка уровня критерия не равна его
собственному уровню; нет собирателя Рассела; форма «фундирования»: в непустом наборе уровней не у каждого есть
строго меньший (из сильной индукции, содержательно). Цена: без аксиом.

Подпись на сайте: «порядок уровней фундирован: индукция по уровням, верхнего уровня нет, собиратель Рассела блокирован
на каждом уровне» — соответствует по букве; в третьей части расходится по смыслу: блокирует не иерархия уровней, а
диагональ, верная на любом типе (находка 1).

Находки:
1. [ИМЯ][ПОДПИСЬ] строка 109, `russell_blocked_every_level`: обещано — «on NO level is there a system that collects
   exactly those systems of the level which are not members of themselves», в подписи (группа «Уровни и иерархия») —
   «блокирован на каждом уровне»; формула — `forall (L : Level) (mem : System L -> System L -> Prop), ~ exists R :
   System L, forall X : System L, mem X R <-> ~ mem X X`. Уровень `L` входит только как индекс типа; доказательство —
   чистая диагональ, верная для любого типа и любого отношения. Комментарий в файле говорит это сам («The diagonal
   does not use the level: the same holds on any carrier»); имя и подпись читаются так, будто блокирует иерархия.
   вес: умеренно; уверенность: высокая.
2. [ИМЯ][ШАПКА] имя файла и строки 16–18, 81–82: обещано — «TransfiniteInduction…», «the "set of all ordinals" /
   Burali-Forti paradox dissolves structurally», «(Burali-Forti, dissolved)»; формулы — `forall M : Level, exists L :
   Level, ~ (L << M \/ L = M)` и `~ exists Top : Level, forall L : Level, L << Top \/ L = Top`. Тип `Level`
   изоморфен nat (LevelNatIso.v), так что индукция — обычная сильная индукция порядка ω, а «нет верхнего уровня» —
   «у каждого числа есть следующее». Заголовок раздела говорит честнее: «Burali-Forti analogue».
   вес: мелко; уверенность: высокая.
3. [ФОРМУЛА] строка 96, `criterion_label_never_own_level`: обещано — «the label never plays "own level"»; формула —
   `forall (L : Level) (C : Criterion L), crit_level_witness L C <> L`. Следует из поля записи `crit_level_valid :
   crit_level_witness << L` и иррефлексивности: требование «метка ниже» вписано в определение `Criterion` заранее, а
   метка — свободное поле, с областью `crit_domain` не связанное. Комментарий честно называет опору («P2 +
   irreflexivity») и то, что речь о метке. вес: мелко; уверенность: высокая.

Отметки пробы: отметок по файлу нет.

---

## Итог группы

1. **LandauerFromP4.v** — вывод вписан в определение (`if permanent then branches - committed else 0`), теоремы его
   раскрывают; поправка в шапке сама отзывает «положительность из P4», а имена теорем, итоговый комментарий и подпись
   на сайте продолжают это утверждать; с шапкой RecordingFromP4.v поправка расходится (существенно, две находки).
2. **L5_Arrow.v** — `no_universal_backward`: слова «нет функции с f(S K) = K», формула — `K < S K`, а такая функция
   есть (`Nat.pred`); `arrow_preserves_info`: «L5 + стрела ⇒ неубывание энтропии» записано как A → A с непрочитанной
   посылкой L5 (существенно, две находки).
3. **L5_Preservation.v** — `second_law_from_L5`: «второй закон из L5» есть 0 ≤ 1 ≤ 2 ≤ 3 ≤ 4 на одном примере, L5 в
   формуле нет; общее утверждение для определений файла неверно (длина списка с повторами) (существенно).
4. **P4_Eliminates_AC.v** — `P4_eliminates_AC` / `AC_is_L5`: «аксиома выбора — теорема» есть «голова непустого списка
   натуральных чисел принадлежит списку»; пять имён — один факт (существенно). Подпись на сайте при этом точна.
5. **L5_ResolutionGeneral.v** — весь файл: голова списка и двенадцать разворотов определения; «детерминизм» —
   `L5_resolve l = L5_resolve l`; `no_banach_tarski` — `None <> Some 0` (существенно, две находки).
6. **L5_as_Theorem.v** — подпись на сайте устарела («общая теорема Крускала здесь не задействована» — теперь
   задействована, строки 222 и 229); заключительный комментарий «L5-PRESERVATION = Kruskal + L5-Resolution» не держится
   ни одной формулой и расходится с пунктом (c) шапки; «сохранение» записано вложением формы непомеченных деревьев, а
   в L5_Preservation.v — включением списков номеров, моста между ними нет (умеренно, три находки).
7. **TransfiniteInductionLevel.v**, **StatusMechanism.v**, **RecordingFromP4.v** — по одной умеренной находке одного
   рода: слова шире формулы (`russell_blocked_every_level` не использует уровень; `gen_process_never_completed` —
   неограниченность nat; «запись следует из P4» — определение `actualize := a ++ [choice]`). Содержательное ядро этих
   файлов (инвариант автомата, фундированность уровней) доказано честно. **StructuralPath.v** и **LevelNatIso.v** —
   обещанное доказано, находки только мелкие.
