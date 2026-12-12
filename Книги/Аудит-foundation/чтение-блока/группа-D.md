# Группа D «Знание» — что обещано и что доказано

Прочитаны целиком восемь файлов `src/foundation/Knowledge*.v` (шапка, определения, каждое утверждение,
доказательства). Сверено с отметками пробы (`механический-слой.tsv`), таблицей допущений (`pa-all.tsv`) и
подписями сайта (`block-files.json`). Для проверки опоры прочитаны места импортов: `KnowledgeInquiry.v`
(`well_founded_question`), `L5_Arrow.v` (`cannot_unmake_distinction`, `L5_pres`), `GroundedOrderedStructure.v`
(`meta_pair_demands`), `stdlib/DyadicBits.v` (`log2_3_irrational`). Файлы хранилища не менялись, компилятор и git
не запускались.

Цена по таблице допущений: три утверждения `KnowledgeAnswerExists.v` стоят на `Classical_Prop.classic`; все
остальные утверждения восьми файлов — «Closed under the global context». Строки STATUS об аксиомах верны.

---

## KnowledgeAnswerExists.v

Что файл доказывает на деле. `answer_exists : forall t, has_answer t`, где
`has_answer (t : T) : Prop := content t \/ ~ content t` для произвольного `content : T -> Prop`, — аксиома
`classic`, применённая к `content t` (цена: `classic`). `valid_question_has_answer` — то же с посылкой, которую
доказательство не читает. `answer_road_but_not_totality` — конъюнкция этого факта с импортированным
`process_not_wall_epistemic` для произвольного процесса (цена `classic` — из первой части). `road_is_concrete :
witnessed p (S m) m` — без аксиом; по `witnessed_iff` это `m < S m`.

Подпись на сайте: «у правильного вопроса ответ есть (через допущение `classic`); путь к каждому ответу есть,
целого свода как объекта нет» — расходится в двух местах: правильность вопроса в выводе не участвует; «путь к
каждому ответу» в формуле — стадии произвольного процесса, с вопросом и ответом не связанные. Цена названа верно.

Находки:
1. [ОПОРА] строка 78, `valid_question_has_answer`: обещано — «★★★ In particular, every VALID (well-founded)
   question has an answer», в шапке — «A VALID (well-founded) question points at a DIFFERENTIATED target; a
   differentiated target is determinate, so the answer exists»; формула —
   `forall t, well_founded_question resolved delineable t -> has_answer t`, доказательство —
   `intros t _. apply answer_exists.` Посылка о правильности отброшена (`_`); `content` с `resolved` и
   `delineable` ничем не связан; та же формула верна для всякого `t`, в том числе вне поля вопроса. «Ответ
   существует» записано как `content t \/ ~ content t` — частный случай аксиомы для любого предиката; звена
   «правильный вопрос → различённый предмет → определённость» в файле нет. Файл сам оговаривает: «The validity
   hypothesis marks the SCOPE … the determinacy itself is L3». вес: существенно; уверенность: высокая.
2. [ШАПКА] строка 85, `answer_road_but_not_totality`: обещано — «a ROAD to it exists (R1)», «Every individual
   answer is reachable ALONG THE WAY»; формула (вторая часть) —
   `forall (A : Type) (p : GenProcess A), known_along_the_way p /\ ~ known_as_object p`. Процесс `p` и тип `A`
   произвольны; с `t`, `content` и вопросом эта часть не связана. По `witnessed_iff`
   (`witnessed p n m <-> (m < n)%nat`) она говорит: для всякого `m` есть `N > m`, и нет `N`, большего всех `m`.
   Об ответе и о дороге к нему формула не говорит. В импортированном `KnowledgeInquiry.v` стоит
   `question_without_road` (`c_accessible 2 = false` у правильного вопроса); «дорога» этого файла — другая
   формула, с `accessible` не связана. вес: существенно; уверенность: высокая.
3. [ДУБЛЬ] строка 102, `road_is_concrete`: обещано — «★ The road is concrete: stage m is witnessed at budget
   (S m)»; формула — `witnessed p (S m) m`, доказательство — `exact (every_stage_knowable A p m)`. Та же формула,
   что `KnowledgeProcess.every_stage_knowable`, под новым именем. вес: мелко; уверенность: высокая.

Отметки пробы: `valid_question_has_answer` (UNUSED) — существенно: непрочитанная посылка несёт слово
«правильный» из названия, шапки и подписи (находка 1).

---

## KnowledgeFinitization.v

Что файл доказывает на деле. Капстоун `learnability_is_finitization` — конъюнкция четырёх фактов: (1) ограниченное
поле и `forall n, n <= known n` дают `exists N, field N <= known N`; (2) `role_limit_side` и `known 0 <= field 0`
дают `forall B, exists n, known n + B < field n`; (3) `~ known_as_object p` для любого процесса;
(4) `~ exists n, 2 ^ n = 3`. Отдельно `sides_exclusive`: ограниченное поле и `role_limit_side` несовместны. Без
аксиом. Первые три факта — пересказ лемм `KnowledgeGap` и `KnowledgeProcess`; шапка это говорит («SYNTHESIS … NOT
a new theorem», «CITED»).

Подпись на сайте: «граница обучаемости совпадает с границей финитизации: ограниченное поле завершается,
опережающее остаётся роль-пределом» — вторая половина соответствует (две импликации); первая расходится:
совпадение границ не доказано, а в определениях файла неверно.

Находки:
1. [ИМЯ] строка 124, `learnability_is_finitization`: обещано — «The learnability boundary IS the finitization
   boundary (H1)», «Here they are identified», «Learnability = finitization = constructivity»; формула —
   `(forall field known, element_side field -> (forall n, n <= known n) -> learnable field known) /\ (forall field
   known r g, role_limit_side field known r g -> known 0 <= field 0 -> unlearnable_as_totality field known) /\ …` —
   две импликации в одну сторону. Обратных нет, и в определениях файла они неверны: при `field n = n`,
   `known n = n` выполнено `learnable` (`exists N, field N <= known N`), а `element_side` нет. Сверх того
   `learnable` и `unlearnable_as_totality` совместны: при `field n = n`, `known n = 0`, `r = 0`, `g = 1`
   выполнены `role_limit_side`, `known 0 <= field 0`, вывод `unlearnable_as_totality` — и `learnable` (`N = 0`).
   Границы между «обучаемым» и «необучаемым» в формулах нет; исключают друг друга только посылки
   (`sides_exclusive`). У слов «finitization», «constructivity» формального объекта в файле нет. Шапка
   оговаривает: «No claim beyond the proven implications»; её довод «a full Element-XOR-role-limit dichotomy
   would need L3» неточен: дихотомия опровергается примером (`field n = n / 2` не ограничено и не даёт
   `role_limit_side` ни при каких `known`, `r`, `g`). вес: существенно; уверенность: высокая.
2. [ФОРМУЛА] строки 104 и 110, `totality_is_role_limit`, `trit_is_role_limit`: обещано — «The completed TOTALITY
   of knowledge of an unbounded process is a role-limit», «the concrete role-limit anchor … (=
   DyadicBits.log2_3_irrational)»; формулы — `forall (A : Type) (p : GenProcess A), ~ known_as_object p` и
   `~ (exists n, (2 ^ n)%nat = 3%nat)`. Первая верна для любого процесса, в том числе постоянного: слова
   «unbounded» в формуле нет (см. `KnowledgeProcess.v`, находка 1). Вторая — «3 не степень двойки», частный
   случай (`b = 1`) леммы `log2_3_irrational`, а не она сама. С `field`, `known`, `learnable` обе не связаны:
   «роль-предел» стоит только в именах, в капстоуне это два посторонних конъюнкта. вес: умеренно; уверенность:
   высокая.
3. [ДУБЛЬ] строки 75, 84, 104: `element_side_learnable` = `knowledge_completes_when_bounded`,
   `role_limit_unlearnable` = `deficit_diverges`, `totality_is_role_limit` = `as_object_fails` — те же формулы с
   посылками, свёрнутыми в определения. Файл это говорит («= KnowledgeGap.…»). вес: мелко; уверенность: высокая.

Отметки пробы: нет.

---

## KnowledgeGap.v

Что файл доказывает на деле. `deficit_never_vanishes` (при `r <= g`, `known 0 <= field 0`:
`forall n, known n <= field n`), `deficit_diverges` (при `r < g`: `forall B, exists n, known n + B < field n`),
`knowledge_completes_when_bounded` (ограниченное поле и `forall n, n <= known n`:
`exists N, field N <= known N`), `self_deepening_gap_nondecreasing`. Арифметика `nat` (`lia`/`nia`), без аксиом.
Утверждения простые, но содержательные, посылки выписаны честно; шапка это говорит («every proof is elementary
nat arithmetic»).

Подпись на сайте: «гонка знания с полем познаваемого: ограниченное поле догоняется, поле, растущее быстрее
приобретения, даёт расходящийся зазор» — соответствует.

Находки:
1. [ИМЯ] строка 173, `knowledge_race_phase_transition`: обещано — «there is a PHASE TRANSITION at the threshold
   g = r», «★★★ The phase transition at the threshold g = r»; формула — две части: при `r < g` —
   `(forall n, known n <= field n) /\ (forall B, exists n, known n + B < field n)`; при
   `(forall n, field n <= Fcap) -> (forall n, n <= known n)` — `exists N, field N <= known N`. Во второй части
   нет ни `g`, ни `r`: докритическая ветвь — другой режим (ограниченное поле); случай `g < r` при растущем поле в
   файле не рассмотрен, порог `g = r` снизу не установлен. Вывод «COMPLETES» записан как
   `exists N, field N <= known N` — в один момент — и совместен с расходимостью (`field n = n`, `known n = 0`:
   `N = 0`), так что по выводам два режима друг друга не исключают. вес: умеренно; уверенность: высокая.
2. [ИМЯ] строка 85, `deficit_never_vanishes`: обещано — «the deficit NEVER vanishes», «there is a permanent
   deficit. (If field 0 > known 0, the deficit is strictly positive forever.)»; формула —
   `forall n, known n <= field n`. Формула говорит «знание не обгоняет поле»; нулевой зазор она допускает
   (`known = field` при `r = g`). Утверждение из скобок о строго положительном зазоре в файле не доказано. вес:
   умеренно; уверенность: высокая.
3. [ИМЯ] строка 155, `self_deepening_gap_nondecreasing`: обещано — «the gap is NON-DECREASING — for ANY
   acquisition rate … the race cannot be won»; формула — `forall n, field 0 - known 0 <= field n - known n`. Это
   «зазор не меньше начального», а не «не убывает от шага к шагу» (второе тоже следует из посылок, но не
   записано). При `field 0 = known 0` формула пуста; `known = field` удовлетворяет всем посылкам, так что «гонку
   нельзя выиграть» из формулы не следует. вес: мелко; уверенность: высокая.
4. [ШАПКА] строки 36–42, «Cross-links»: обещано — «known monotone here = R5 =
   KnowledgeProcess.knowledge_irrevocable = L5_Arrow.cannot_unmake_distinction», «the Species I / Species II
   split is exactly foundation/RoleLimitSpecies.v …, here instantiated for KNOWLEDGE»; в файле импорт один —
   `From Stdlib Require Import PeanoNat Lia`, подстановки в `RoleLimitSpecies` нет, монотонность `known` —
   посылка одной теоремы. Шапка оговаривает: «in prose». вес: мелко; уверенность: высокая.

Отметки пробы: нет.

---

## KnowledgeIdentityRoles.v

Что файл доказывает на деле. Малая конечная модель: `Constitution := nat -> RoleStatus`,
`Filling := nat -> option nat`; «тот же А» — `same_A c1 c2 := forall r, c1 r = c2 r`. Содержательны примеры:
`human_full_wm`, `human_sparse_wm` (определение `well_manifested` выполнимо двумя разными наполнениями),
`permitted_may_be_empty`, `permitted_may_be_filled`, `change_necessary_is_other_A`, `verdict_depends_on_criterion`.
Остальные утверждения читают определения (`reflexivity`, проекции). Без аксиом, без импортов ToS.

Подпись на сайте: «характеристики — роли, формы — элементы; суть всегда проявлена; смена необходимой роли даёт
не-А» — по букве соответствует; по существу «суть всегда проявлена» есть проекция определения `well_manifested`,
а «смена необходимой роли даёт не-А» — свойство поточечного равенства, одинаково верное для роли любого статуса.

Находки:
1. [ФОРМУЛА] строка 61, `essence_always_manifest` (и строка 171, `forbidden_never_manifest`): обещано — «The
   essence is always manifest while A exists: a necessary role cannot stand empty (TZh-V3)»; формула —
   `well_manifested c f -> c r = RNecessary -> exists e, f r = Some e` при
   `well_manifested c f := forall r, (c r = RNecessary -> exists e, f r = Some e) /\ (c r = RForbidden -> f r =
   None)`. Теорема — первая проекция определения (доказательство: `destruct (W r) as [Hn _]. exact (Hn H).`),
   `forbidden_never_manifest` — вторая. Закон вписан в определение и из него же «выведен». Шапка числит его
   среди Rules, подпись подаёт как содержание файла. вес: существенно; уверенность: высокая.
2. [ИМЯ] строка 142, `critical_mutable_impossible`: обещано — «a critical characteristic mutable in its essence
   is impossible — changing the status of a necessary role yields ANOTHER A, never an altered same A (TZh-V2)»;
   формула — `c1 r = RNecessary -> c2 r <> RNecessary -> ~ same_A c1 c2`. Это свойство поточечного равенства
   функций: с `RPermitted` или `RForbidden` на месте `RNecessary` утверждение верно тем же доказательством.
   Необходимая роль в формуле ничем не выделена: смена статуса любой роли даёт `~ same_A`. вес: умеренно;
   уверенность: высокая.
3. [ФОРМУЛА] строка 116, `manifestation_varies_identity_stands`: обещано — «elements change (10 -> 11), the
   permitted role empties, the constitution is untouched — identity stands»; формула — первый конъюнкт
   `same_A human_c human_c` (рефлексивность, `same_A_refl`), далее вычисленные `f_full 0 = Some 10`,
   `f_sparse 0 = Some 11` и две леммы о `well_manifested`. `same_A` наполнений не принимает вовсе:
   «тождество стоит при смене проявления» заложено в тип определения, а конъюнкт о тождестве пуст. вес:
   умеренно; уверенность: высокая.
4. [ФОРМУЛА] строка 211, `hobbes_table`, и строка 236, `process_identity`: обещано — «machine-checked Hobbes
   table: no contradiction, different answers to different questions», «identity of a process held by its
   constitution while elements flow»; формула — восемь равенств вида
   `functional_same original rebuilt = false`, где `functional_same a b := Bool.eqb (continuous a) (continuous
   b)`, а `continuous`, `recognized` — булевы поля, вписанные рукой (`rebuilt := mkShip [1; 2; 3] 0 false
   false`). Таблица вычисляется из данных, в которые она вписана. `process_identity` верно по определению
   `ship_at t := mkShip [t + 1; t + 2; t + 3] 0 true true` (сравниваемые поля — константы). Раздел о кораблях с
   `Constitution`, ролями и `same_A` формально не связан: «constitution» корабля — поля `shape` и `continuous`.
   вес: умеренно; уверенность: высокая.
5. [ФОРМУЛА] строка 163, `square_covered`, и строка 176, `essence_layer_stable`: обещано — «All four layers
   realized on the constitution of one system», «The essence sits in the necessary layer whatever its form»;
   формулы — `layer_of RNecessary (Some 0) = LNecessary /\ …` и `layer_of RNecessary fill = LNecessary` — ветви
   определения `layer_of`, прочитанные обратно. Конституции и системы в `square_covered` нет; у `human_c` одна
   разрешённая роль, и в одном наполнении слои `LActual` и `LPotential` вместе не встречаются. вес: мелко;
   уверенность: высокая.
6. [ДУБЛЬ] строка 251, `essence_change_is_other_A`: формула —
   `~ same_A human_c other_c /\ (exists r, human_c r <> other_c r)`; первый конъюнкт дословно
   `change_necessary_is_other_A` (строка 136), второй — тот же факт со свидетелем `0`. Подан отдельным разделом
   «Registry entry». вес: мелко; уверенность: высокая.

Отметки пробы: нет (находки 1 и 3 проба не отметила).

---

## KnowledgeMutability.v

Что файл доказывает на деле. При посылке постоянства (`invariant_fixed inv_of := forall t, observe inv_of t =
observe inv_of 0`): любые две стадии равны, есть одно значение на всех стадиях. Простые индукции:
`essence_transfers` (пошаговое равенство даёт постоянство), `stable_window_keeps_identity` (то же на отрезке),
`isolated_keeps_variant_fixed`. `variant_not_an_object`: процесс, сменивший значение, не постоянен.
`interaction_opens_the_variant` — контрапозиция посылки `variant_driven`. Три утверждения — пересказ
`KnowledgeProcess` и `KnowledgeGap`. Без аксиом.

Подпись на сайте: «система — суть и проявление: смена проявления сохраняет А, смена сути даёт не-А» — по букве
соответствует; обе половины верны по определению (находка 1).

Находки:
1. [ФОРМУЛА] строки 109, 115, 121 — `variant_change_keeps_identity`, `essence_change_breaks_identity`,
   `change_kinds_exclusive`: обещано — «★ Variant change keeps identity: A1->A2 is still A=A», «★ Essence change
   breaks identity: a critical change is the destruction of A (A->not-A)»; формулы —
   `variant_change inv_of var_of t -> same_system inv_of t (S t)` и
   `essence_change inv_of t -> ~ same_system inv_of t (S t)`. По определениям
   `variant_change … := observe inv_of t = observe inv_of (S t) /\ observe var_of t <> observe var_of (S t)`,
   `essence_change … := observe inv_of t <> observe inv_of (S t)`,
   `same_system inv_of t1 t2 := observe inv_of t1 = observe inv_of t2`: первая теорема — проекция первого
   конъюнкта, вторая доказана `exact H` (посылка и заключение — одна формула), третья — «из `P /\ Q` следует
   `~ ~ P`». Обе половины подписи держатся на этих двух теоремах. вес: существенно; уверенность: высокая.
2. [ОПОРА] шапка, строки 8–9 и 47–51, и строка 132, `essence_known_as_object`: обещано — «By A=A (L1) a system
   is itself THROUGH its critical-and-fixed core», «A=A forces the essence to be a SINGLE value at every stage =>
   a completed object», «The split is FORCED»; формула —
   `invariant_fixed inv_of -> exists v, forall t, observe inv_of t = v`. Закон тождества формальным объектом в
   файле не является и ни в одном доказательстве не участвует; постоянство сути — посылка каждой теоремы, а не
   вывод. В `essence_known_as_object` посылка и заключение — одно утверждение в двух записях («постоянна» и
   «есть значение, равное всем»). Шапка частично оговаривает: «the formal shadow is "the invariant component is
   constant under A=A"». вес: умеренно; уверенность: высокая.
3. [ИМЯ] строки 164 и 172, `variant_underdetermined`, `essence_variant_is_that_how`: обещано — «the variant does
   NOT transfer — any finite record of it is underdetermined», «essence transfers as a completed value, variant
   does not»; формула — `forall (var_of : GenProcess bool) (N : nat), exists var', knowledge_how var_of N =
   knowledge_how var' N /\ observe var_of N <> observe var' N`, доказательство —
   `apply record_underdetermines_bool`. Посылки «`var_of` — проявление» или «`var_of` меняется» нет: формула
   верна для всякого булева процесса, в том числе постоянного, то есть и для «сути». Асимметрии суть/проявление
   в этой части формул нет; «variant» стоит только в имени переменной. То же с `as_object_fails` из
   `KnowledgeProcess`: по той формуле и неизменная суть «не объект». вес: умеренно; уверенность: высокая.
4. [ИМЯ] строки 192 и 204, `constant_essence_completes`, `variant_diverges`: обещано — «GENUINE BRIDGE (Species
   I): the essence is a BOUNDED knowable … Knowledge of the essence is Element-learnable», «GENUINE BRIDGE
   (Species II) … Knowledge of an open variant never completes»; формулы —
   `forall (c : nat) (eknown : nat -> nat), (forall n, n <= eknown n) -> exists N, c <= eknown N` и дословно
   `deficit_diverges` с переименованными переменными (`Proof. exact deficit_diverges. Qed.`). Ни `inv_of`, ни
   `var_of`, ни `GenProcess` в формулах нет: «суть» и «проявление» — в именах. Мост — переименование. Шапка
   оговаривает, что машинерия «CITED … NOT re-proved». вес: умеренно; уверенность: высокая.
5. [ШАПКА] строка 272, `interaction_opens_the_variant`: обещано — «the SAME interaction that grows the knowable
   field (gate 3) is what branches A (3b). One cause, two effects», в шапке среди «genuinely new content» — «the
   interaction-unification (one cause grows the field AND branches A)»; формула —
   `variant_driven iota var_of -> (exists t, observe var_of (S t) <> observe var_of t) -> exists t, iota t =
   true` при `variant_driven iota var_of := forall t, iota t = false -> observe var_of (S t) = observe var_of t`.
   Это контрапозиция посылки на одном шаге. Поля познаваемого в формуле нет; `iota` встречается только в
   `variant_driven` и `isolated`; второго следствия («растит поле») в файле нет. вес: умеренно; уверенность:
   высокая.
6. [ШАПКА] строка 224, `stable_window_keeps_identity`: обещано — «★★ The stability window is DERIVED, not
   postulated»; формула — `stable_window inv_of W -> forall t, t <= W -> same_system inv_of 0 t`. `W` — переменная
   под посылкой «до `W` смен нет»; функции «окно системы» или первого момента смены сути в файле нет. Выведено
   тождество внутри заданного окна (ограниченный вариант `essence_transfers`), само окно задано. вес: мелко;
   уверенность: высокая.
7. [ИМЯ] строка 258, `isolated_system_fully_learnable`: обещано — «★★ ISOLATED A IS FULLY LEARNABLE»; формула —
   `(exists vi, forall t, observe inv_of t = vi) /\ (exists vv, forall t, observe var_of t = vv)`. «Познаваема
   целиком» записано как «оба процесса постоянны»; приобретения знания и `learnable` из
   `KnowledgeFinitization` здесь нет. «Completed object» этого файла (`exists v, forall t, …`) — другая формула,
   чем `known_as_object` в `KnowledgeProcess`. вес: мелко; уверенность: средняя.

Отметки пробы: `variant_diverges` (ALIAS) — существенно: под именем «variant» и словами «GENUINE BRIDGE» стоит
`deficit_diverges` без связи с `var_of` (находка 4; вес умеренный). Теорему с `exact H` (строка 115) проба не
отметила.

---

## KnowledgeProcess.v

Что файл доказывает на деле. Леммы о списке-префиксе: `prefix_length`, `prefix_nth`, `prefix_ext`,
`stage_in_record` (стадия `m < n` стоит на месте `m` записи), `record_is_prefix` (поздняя запись продолжает
раннюю). `finite_record_underdetermines`: для процесса `p`, бюджета `N` и значения `a <> observe p N` есть
процесс с той же записью и другим значением на шаге `N`. Блок «свидетельствования» (`every_stage_knowable`,
`witnessing_monotone`, `budget_incomplete`, `as_object_fails`, капстоун) по `witnessed_iff` равносилен фактам о
порядке на `nat`. `founded_testimony_chain` — три из пяти конъюнктов импортированного `meta_pair_demands`. Без
аксиом.

Подпись на сайте: «знание процесса — путь: каждая стадия достижима и записана необратимо; завершённого целого как
объекта нет» — по букве соответствует (`along_the_way_holds`, `record_is_prefix`, `as_object_fails`); «достижима»
и «целого нет» от процесса не зависят (находка 1).

Находки:
1. [ФОРМУЛА] строки 150, 184, 325 — `witnessed`, `as_object_fails`, `knowledge_process_capstone`: обещано —
   «anti-omniscience as a theorem», «COMPLETE knowledge of an unbounded process does not exist as a completed
   object»; формула — `witnessed p n m := (m < length (knowledge_how p n))%nat`, по `witnessed_iff` —
   `witnessed p n m <-> (m < n)%nat`; `as_object_fails : forall (A : Type) (p : GenProcess A), ~ known_as_object
   p`. Все четыре конъюнкта капстоуна — факты о порядке на `nat` (`m < S m`; `m < n -> n <= n' -> m < n'`;
   `~ n < n`; нет `N`, большего всех `m`); от `p` и `A` они не зависят и верны для постоянного процесса и для
   `A = unit`. Слова «unbounded» в формуле нет. Шапка это говорит сама: «the anti-omniscience SKELETON is the
   unboundedness of nat in epistemic dress … no heavy new theorem»; подпись сайта этой оговорки не несёт. вес:
   умеренно; уверенность: высокая.
2. [ИМЯ] строка 307, `transfer_asymmetry` (с ним строки 280 и 293): обещано — «★ The TYPE ASYMMETRY (§6):
   knowledge-THAT transfers (a completed value copies along a founded chain), knowledge-HOW does NOT …, and the
   transfer chain itself is founded (no cycle)»; формула — три конъюнкта без общих переменных:
   `(forall n, val (S n) = val n) -> val 0%nat = v -> forall n, val n = v`;
   `forall (p : GenProcess bool) (N : nat), exists q, knowledge_how p N = knowledge_how q N /\ observe p N <>
   observe q N`; `well_founded t -> forall r, ~ clos_trans R t r r`. Второй верен для всякого булева процесса, в
   том числе постоянного, удовлетворяющего правилу копирования из первого: асимметрии «знание-о / знание-как» в
   формулах нет. «Along a founded chain»: первый конъюнкт — о последовательности по `nat`, третий — общее
   свойство фундированных отношений любого типа, где фундированность — посылка; `testifies` — имя переменной.
   Комментарий «a root exists» формулой не покрыт (доказано отсутствие бесконечного спуска). вес: умеренно;
   уверенность: высокая.
3. [ШАПКА] строки 36–38 и 256–271, `negb_no_fixpoint`, `record_underdetermines_bool`: обещано — «one diagonal
   generator negb b <> b (= circular_dep_is_paradox, Roles.v §XII) … The same diagonal as uncountability and
   halting», «the connections to the existing bricks made REAL (imported), not asserted»; формула —
   `forall b : bool, b <> negb b`, доказана на месте и служит одному: дать значение, отличное от `observe p N`.
   Построение в `finite_record_underdetermines` меняет одно значение (`fun m => if Nat.eq_dec m N then a else p
   m`); перечисления и самоприменения в нём нет. Равенство с леммами `Roles.v` и `HaltingRoleLimit` заявлено
   комментарием, импорта нет. вес: умеренно; уверенность: средняя.
4. [ДУБЛЬ] строки 163 и 221, `witnessing_monotone`, `knowledge_irrevocable` (и строка 121, `knowledge_grows`):
   обещано — «Irrevocability of knowledge, exhibited AS an instance of L5_Arrow.cannot_unmake_distinction … the
   bridge is real»; формула у обеих одна —
   `witnessed p n m -> forall n', (n <= n')%nat -> witnessed p n' m`. Второе доказательство действительно
   применяет `cannot_unmake_distinction`, но его посылка `L5_pres (known_indices p)` снята `lia` из
   `m < n -> m < S n`, а `known_indices p n := seq 0 n` от `p` не зависит: «стрела L5» здесь — имя монотонности
   отрезка. Файл говорит «same content as witnessing_monotone»; `knowledge_grows` помечена «Definitional». вес:
   мелко; уверенность: высокая.

Отметки пробы: `witnessing_monotone` / `knowledge_irrevocable` (DUP) — безобидно: файл сам называет их одним
содержанием, второе имя — тот же факт, проведённый через лемму `L5_Arrow` (находка 4).

---

## KnowledgeQuestionPath.v

Что файл доказывает на деле. Набор малых моделей-перечислений. Иерархия: тип `Sys` с функцией `parent`, заданной
рукой как линейная цепочка `SLogic ← SSource ← SLight ← SNest 0 ← SNest 1 ← …`; `chain_to_root`,
`self_grounded_unique`, `path_via_common_meta` — свойства этой цепочки; `no_svod_of_systems` — конечный список не
исчерпывает `Sys` (в типе есть копия `nat`). Списки: `walk_length`, `no_skip`. Отрезки: `within_refl`,
`within_trans`. Остальное (`Provenance`, `Defect1A`, `Intent`, `Motion`, `cycle`, `legal_move`) — определения-
таблицы и теоремы, читающие их обратно. Без аксиом.

Подпись на сайте: «в модели путь вверх по основаниям конечен и приходит к Логике — единственному самообоснованному
основанию» — соответствует (`chain_to_root`, `self_grounded_unique`); слово «в модели» стоит. Модель — цепочка,
заданная определением `parent`; закон достаточного основания в формулах не участвует.

Находки:
1. [ФОРМУЛА] строки 210–237 — `intent_of`, `all_defects_distort`, `truth_moves_on_root`, `defect_leaves_root`:
   обещано — «every defect of the entrance distorts the intent away from truth (V31)», «the five defects of 1.A
   are volitional distortions of the intent», «truth-intent moves ON the root … distorted intent leaves the
   root»; формула — `Definition intent_of (d : Defect1A) : Intent := ToOther.`,
   `Theorem all_defects_distort : forall d, intent_of d = ToOther.`,
   `Theorem defect_leaves_root : forall d, motion_of (intent_of d) = OffRoot.`,
   `Theorem truth_moves_on_root : motion_of ToTruth = OnRoot.` `intent_of` — постоянная функция, `d` не читается;
   теоремы повторяют строки определений (образец 1 задания: определение-константа и «теорема» о нём). вес:
   существенно; уверенность: высокая.
2. [ШАПКА] шапка, строки 10–29, и строка 51, `Tier`: обещано — «since good = logic = order, the honest entrance
   is good and the sophistic one is evil at the entrance of reasoning», «the motion along the root IS the motion
   along logic», «the target question holds the whole action», «domain questions live inside the cycle of every
   step», «every question bounds its own field and runs its own cycle»; в файле нет ни типа, ни утверждения о
   добре и зле; `OnRoot` — конструктор `Motion`, с `Sys`, `parent`, `up`, `walk` не связанный («корень» в
   четырёх разделах — четыре несвязанных объекта: `chain_to_root`, `ShownRoot`, `OnRoot`, `walk`); типа вопроса
   нет; `Tier` объявлен и нигде не используется. Шапка говорит «five defects», в `Defect1A` шесть конструкторов.
   вес: умеренно; уверенность: высокая.
3. [ФОРМУЛА] строки 96, 100, 136 и 104, 113, 126 — `source_inside_logic`, `logic_self_grounded`, `inward_open`,
   `self_grounded_unique`, `chain_to_root`, `path_via_common_meta`: обещано — «every system stands inside Logic»,
   «the top grounds itself: the first ground is the law of ground itself», «hence between any two systems a
   logical chain exists»; формулы — `parent SSource = SLogic`, `parent SLogic = SLogic`,
   `child_of (SNest n) (SNest (S n))` (все три — строки определения `parent`, `reflexivity`) и свойства цепочки,
   заданной этим определением. «Логика наверху, самообоснованна и единственна» вписано в `Sys` и `parent` и
   затем прочитано. Подпись оговаривает это словом «в модели». вес: умеренно; уверенность: высокая.
4. [ФОРМУЛА] строки 175–195 — `answer_has_root`, `rootless_not_answer`, `sophistry_conceals`,
   `verifiable_shows_root`: обещано — «whatever is an answer carries its root question (V30)», «the sophist
   conceals an existing root»; формула — `is_answer p = true -> p = ShownRoot \/ p = HiddenRoot` при
   `is_answer p := match p with NoRoot => false | _ => true end`. Правило вписано в определение `is_answer`;
   `rootless_not_answer` и `sophistry_conceals` — строки определений, первая — контрапозиция `answer_has_root`.
   Вопроса как объекта нет: «root question» — имя конструктора. вес: умеренно; уверенность: высокая.
5. [ФОРМУЛА] строки 62, 264, 299, 302 — `aside_illegal`, `deep_beyond_slice`, `cycle_opens_with_ask`,
   `cycle_closes`: `legal_move MAside = false` — строка определения; в
   `forall slice, exists n, slice < n /\ length (walk n) = S n` второй конъюнкт верен для всякого `n`
   (`walk_length`), остаётся `forall slice, exists n, slice < n`, слова «legal» в формуле нет;
   `exists post, cycle = CAsk :: post` и `exists pre, cycle = pre ++ [CClose]` — первый и последний элемент
   выписанного списка `[CAsk; CWork; CClose]`. вес: мелко; уверенность: высокая.

Отметки пробы: нет (находку 1 проба не отметила, хотя по форме это UNUSEDV и константа).

---

## KnowledgeTruthLadder.v

Что файл доказывает на деле. Малые конечные модели: `Representation` (вид связи и булев флаг соответствия),
`Claim`, `Construction`, `Witness`, `UntruthPath`; определения-таблицы `earns`, `is_knowledge`, `truth_open`,
`available` и теоремы, читающие их обратно. Содержательны леммы о `forallb` по отрезку:
`distortion_needs_every_moment`, `distortion_falls_at_first_gap`, `substitution_falls_at_own_meeting`,
`substitution_stands_unasked`. Без аксиом, без импортов ToS.

Подпись на сайте: «лестница представлений: титул знания требует соответствия с тем, что есть; Геттиер и Менон — в
её терминах» — соответствует как описание определений: требование соответствия вписано в `earns`, «то, что есть»
в модели — булево поле `r_matches`.

Находки:
1. [ФОРМУЛА] строки 362–365 и 287–292 — `truth_stands`, `truth_stands_free`, `Result`, `result_of`,
   `one_meaning`: обещано — «Truth stands by itself; illusion is held by effort», «One meaning: either path
   yields the same result»; формула — `Definition truth_stands (t : nat) : bool := true.`,
   `Theorem truth_stands_free : forall t, truth_stands t = true.`; `Inductive Result : Type := ROverlay.`,
   `Definition result_of (p : UntruthPath) : Result := ROverlay.`,
   `Theorem one_meaning : forall p q : UntruthPath, result_of p = result_of q.` Оба определения — константы,
   обе теоремы — `reflexivity`; в тип с одним элементом любые две функции дают равные значения (образец 1
   задания). вес: существенно; уверенность: высокая.
2. [ИМЯ] строки 57 и 168, `matches_binary`, `tuning_no_third`: обещано — «Law of Non-Contradiction anchors the
   status axis» и «Law of Excluded Middle: no third tuning»; формулы —
   `r_matches r = true \/ r_matches r = false` и `t = TuTruth \/ t = TuOther`. Одна форма («либо то, либо
   другое» — исчерпанность двухэлементного типа) стоит под именами двух разных законов; формы «не оба сразу» в
   файле нет. Оба факта — разбор случаев типа, выбранного автором; закон посылкой не служит (`classic` не
   используется). «Every act HAS a tuning» формулы не имеет: типа акта нет. `tuning_decidable` равносильна
   `tuning_no_third`. вес: умеренно; уверенность: высокая.
3. [ФОРМУЛА] строки 85, 91, 130, 134 — `know_that_never_wrong`, `understanding_never_wrong`,
   `gettier_dissolved`, `meno_binding`: обещано — «Know-that never is wrong», «Gettier dissolved: correctness
   without a chain (orthe doxa) is not knowledge»; формулы — `earns r TKnowThat = true -> r_matches r = true`
   (определение `earns` требует `true` в этой ветви) и
   `r_link r = LNone -> r_matches r = true -> is_knowledge r = false` (ветвь `LNone => false` определения
   `is_knowledge`; посылка `r_matches r = true` не читается — `intros r H _`). Правила вписаны в определения и
   прочитаны обратно. О выразимости модели (тезис автора не оценивается): запись с цепью и соответствием
   (`mkRep LInfo true`) всегда даёт `is_knowledge = true`; случай «цепь есть, содержание верно, цепь ведёт не к
   тому» типом `Representation` не выражается. вес: умеренно; уверенность: высокая (о выразимости — средняя).
4. [ФОРМУЛА] строки 217 и 223, `consistency_not_truth`, `possibility_not_guarantee`: обещано — «inside a true
   system one can build constructions that obey the rules yet fail the real», «Work inside a true system gives
   the possibility of a true result, not a guarantee»; формула —
   `exists c, obeys_rules c = true /\ corresponds c = false`, свидетель `mkCon true false`. Системы и правил в
   формуле нет: утверждается, что запись с двумя свободными булевыми полями принимает значение `(true, false)`,
   — верно для любой такой записи. Второй конъюнкт `possibility_not_guarantee` дословно повторяет
   `consistency_not_truth`. вес: умеренно; уверенность: высокая.
5. [ДУБЛЬ] строки 301–358 — `distortion_stands`, `substitution_stands`, `distortion_falls_at_first_gap`,
   `substitution_falls_at_own_meeting`, `distortion_burden_grows`: обещано — «Maintenance effort: two kinds, two
   falls», «Distortion holds a DOUBLE record … Substitution holds ONE record», «The burden of distortion grows
   with every moment»; формулы — `forallb covered (seq 0 (S t))` и
   `forallb (fun i => negb (met i)) (seq 0 (S t))`: второе определение есть первое при
   `covered := fun i => negb (met i)`, и две теоремы о «падении» — одна теорема при этой подстановке. Двойной и
   одинарной записи, чужой и своей встречи в формулах нет — различие в именах переменных.
   `distortion_burden_grows : length (seq 0 (S t)) < length (seq 0 (S (S t)))` — это `S t < S (S t)`; искажения
   в формуле нет, тот же список стоит и в `substitution_stands`. вес: умеренно; уверенность: высокая.
6. [ФОРМУЛА] строки 194, 202, 206, 256, 260 — `structure_always_open`, `no_meeting_only_projection`,
   `meeting_ends_projection`, `substitution_always_available`, `distortion_needs_knowledge`: обещано —
   «structure truth opens to reasoning, filling truth requires a meeting», «distortion requires prior knowledge
   of truth, substitution does not»; формулы — ветви определений `truth_open` и `available`, прочитанные обратно;
   `distortion_needs_knowledge : available w PDistort = true -> knows_truth w = true` доказана `exact H`
   (посылка и заключение — одна формула после раскрытия). Поле `intends_to_know` записи `Witness` объявлено и не
   используется. вес: умеренно; уверенность: высокая.
7. [ИМЯ] строка 151, `true_knowledge_is_understanding` (и строка 147, `understanding_deepest`): обещано — «True
   knowledge is understanding: the deepest link, corresponding»; формула —
   `earns r TUnderstanding = true -> is_knowledge r = true /\ link_depth (r_link r) = 2` — одна сторона
   («понимание есть знание»); обратное в модели неверно (`mkRep LInfo true`). «Глубочайшая» — по числам
   `0, 1, 2`, приписанным в `link_depth`. вес: мелко; уверенность: средняя.

Отметки пробы: `gettier_dissolved` (UNUSED) — существенно: непрочитанная посылка — та, что делает случай «правым
мнением»; вывод верен и без неё (находка 3; вес умеренный). `structure_always_open` (UNUSEDV) — безобидно:
независимость от `b` и есть содержание («при любой встрече»); само равенство — строка определения (находка 6).
`substitution_always_available` (UNUSEDV) — безобидно: по той же причине («для любого свидетеля»). `one_meaning`
(UNUSEDV) — существенно: константа в одноэлементный тип (находка 1). `truth_stands_free` (UNUSEDV) —
существенно: определение равно `true` (находка 1).

---

## Итог группы

Счёт находок: всего 39; существенно — 7, умеренно — 21, мелко — 11.

Самые весомые:
1. `KnowledgeAnswerExists.v`, строка 78: «у правильного вопроса ответ есть» — это `classic` для произвольного
   предиката; посылка о правильности вопроса в доказательстве отброшена (`intros t _`).
2. `KnowledgeAnswerExists.v`, строка 85: «путь к ответу есть» — формула `m < S m` о произвольном процессе, с
   вопросом и ответом не связанная.
3. `KnowledgeMutability.v`, строки 109 и 115: обе половины подписи на странице «Тождество» верны по определению
   (`essence_change_breaks_identity` доказана `exact H`, `variant_change_keeps_identity` — проекция); закон
   тождества в формулах не участвует, постоянство сути — посылка.
4. `KnowledgeFinitization.v`, строка 124: «граница обучаемости совпадает с границей финитизации» — доказаны две
   импликации в одну сторону; `learnable` и `unlearnable_as_totality` в определениях файла совместны.
5. `KnowledgeQuestionPath.v`, строки 210–237: этика входа стоит на константе `intent_of d := ToOther`; вывода
   «честный вход — добро, софистический — зло» в файле нет.
6. `KnowledgeTruthLadder.v`, строки 362 и 287: `truth_stands t := true` и тип `Result` с одним конструктором —
   «истина стоит сама» и «одна неправда» пусты по форме.
7. `KnowledgeIdentityRoles.v`, строки 61 и 142: «суть всегда проявлена» — проекция определения
   `well_manifested`; «смена необходимой роли даёт не-А» верно для роли любого статуса.

Сквозные наблюдения (в счёт не входят):
- `KnowledgeProcess.witnessed p n m` равносильно `m < n` и от процесса не зависит (шапка файла это говорит). На
  этом стоят `as_object_fails`, вторая часть `answer_road_but_not_totality`, третий конъюнкт
  `learnability_is_finitization`; в двух последних файлах оговорки уже нет.
- «Завершённый объект» записан в группе тремя разными формулами: `known_as_object` (`exists N, forall m,
  witnessed p N m` — ложно для всякого процесса), `exists v, forall t, observe p t = v` в `KnowledgeMutability`
  (верно для постоянного), `exists N, field N <= known N` в `KnowledgeGap` и `KnowledgeFinitization`. По первой
  формуле и неизменная суть «не объект», по второй — «объект».
- На странице «Достаточное основание»: в `KnowledgeQuestionPath` вершина самообоснованна
  (`parent SLogic = SLogic`), а в файлах на фундированных отношениях (`meta_pair_demands`, в группе —
  `founded_testimony_chain`: `forall r, ~ testifies r r`) самообоснование исключено. Формального противоречия
  нет (отношения разные), слова об основании расходятся.
- Проба не отметила три пустые по форме места: `KnowledgeQuestionPath.all_defects_distort` (константа),
  `KnowledgeMutability.essence_change_breaks_identity` и `KnowledgeTruthLadder.distortion_needs_knowledge` (обе
  — `exact H` после раскрытия определений).
