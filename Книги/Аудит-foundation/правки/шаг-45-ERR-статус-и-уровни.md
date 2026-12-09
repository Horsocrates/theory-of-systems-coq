# Шаг 45. Пункт 9 очереди второго чтения, первая часть: E/R/R — статус и уровни (три файла)

**Внесено 09.12.2026.** Слово автора: «Все А - делай» — 240-а (`ERRKnowledgeBase.v`, вариант А: 46 утверждений),
241-а (`StatusFromERR.v`, вариант А: 17), 242-а (`ERRBeingAndStatus.v`, вариант А: 14), 243-а (названия трёх
карточек базы).
Строка ниже («Ничего не внесено») описывает состояние на момент вопроса.

Записано 09.12.2026. **Ничего не внесено**: файлы `.v` лежат как были; ниже — готовые «было — стало», проверенные компилятором вне хранилища в обоих вариантах (все три файла в варианте А и в варианте Б собраны; каждое утверждение — «Closed under the global context», то есть без аксиом). Файл `StructuralPath.v`, который опирается на второй файл шага, с вариантом А собирается.

## Что это за шаг

Шаг 44 (квантовая теория) внесён и отправлен: коммит `9c4ad32`. Пункт 9 очереди — пять файлов; он делится на два шага. Шаг 45: `ERRKnowledgeBase.v` (36 утверждений), `StatusFromERR.v` (11), `ERRBeingAndStatus.v` (11). Шаг 46: `KnowledgeInteraction.v`, `KnowledgeDistinctionGrounding.v`.
Правило прежнее: слова приводятся к формулам, имена прежних утверждений не меняются, прежние строки остаются на своих номерах, новое встаёт в конец файла (раздел новых утверждений и итоговая заметка). Тезисы шапок и цитаты из Базы знаний остаются дословно; тезисы названы чтением. Русские блоки «E/R/R разбор» не трогаются.
Новые утверждения сверены по всему `src/` и по имени, и по содержанию. Существенное: файл `StructuralPath.v` (ноябрь 2026, аудит Части II тома) уже доказывает общие теоремы о `process_entity` и `find_primary`; они не повторяются, а названы.
**Что называет эти файлы вне `src/`** (сверено по ведомости тома `docs/database/tom-links.json`): глава II.5 тома («Структурный путь») называет `StatusFromERR.v` — функции `assign_status` и `find_primary`, с отсылкой к общим теоремам `StructuralPath.v`; глава I.4 называет `ERRBeingAndStatus.v` в перечне файлов сноски. Обе записи шаг не задевает: они говорят о функциях и о существовании файлов, а имена и определения не меняются. После внесения ведомости этих глав перемёрживаются (обновляется отпечаток файла). `ERRKnowledgeBase.v` том не называет. Свод `HIGHLIGHTS.md` и блок «Код формализации» три файла не называют.

**Суть находки простыми словами.** Заголовки обещают: «закрыты десять расхождений между Базой знаний и формализацией»; «статусная машина: не более одного PrimaryMax, три инварианта доказаны»; «три уровня бытия — лестница вынуждена; статус производен». По формулам:
1. В первом файле «закрытие расхождений» — чтение вписанных таблиц и чисел. Уровни 0, 1, 2 и их «конституции» 0, 0, 1 вписаны; леммы читают эти числа (равенства 0 = 0 и 1 = 1 под несколькими именами). «Сохранение статуса» — спецификация булева «строго меньше». «Число содержит предыдущие» и «порядок из порождения» — одно и то же утверждение «n < m влечёт n ≤ m».
2. «L2 разделяет категории» доказано формулой, которая верна в любом типе и о категориях ничего не читает; «L3» — разбор трёх случаев. Законы L2 и L3 в формулы не входят. Строка комментария «нарушения L2/L3 = парадоксы» расходится с Вашим каноном (законы логики нарушить нельзя) — в обоих вариантах она заменяется.
3. Во втором файле теорема `uniqueness` своих посылок о списке и о `find_primary` не использует: она говорит «сущность с другим номером не PrimaryMax». «Не более одного PrimaryMax» верно при различных номерах — этого в файле не было; при равных номерах PrimaryMax получают две сущности (вариант А доказывает оба факта).
4. В венце второго файла конъюнкт с пометкой «Uniqueness» — на деле теорема `stability`; «закон нулевых ворот» здесь говорит о статусе, а о весе — в `ERRProcess.v`. Слова «зеркалит Python-файл в точности» формулами не проверяются.
5. В третьем файле «функционирование предполагает принадлежность» — это посылка раздела, прочитанная новыми именами; «принадлежность предполагает существование» верно потому, что «существование» определено как истина. Лестница определениями не вынуждена: без посылки она не выполняется (вариант А это доказывает). В ядре эта посылка — поле `wf_L4` условия правильности в `Roles.v`; комментарий файла называет её «порядком L5».
6. Метка `three_levels_of_being := True` в файле ядра стоит на месте (строка 485): третий файл её не «заменяет», а стоит рядом. Строку `CLAUDE.md` «0 заглушек True» по Вашему решению 97-б не трогаю.
7. Законы L1, L4, L5, P4 в формулы трёх файлов не входят.

## Вопрос 240. `ERRKnowledgeBase.v` — «закрыты десять расхождений с Базой знаний»

**Что нашло чтение.**
1. Fix 1: два факта о `process_entity` при непройденных воротах (статус Invalid, вес 0), при номерах 0, 0. Общие факты — в `StructuralPath.v`. «Ворота — Правило, статус — Роль, сущность — Элемент» — чтение.
2. Fix 2: `role_type_of` — вписанная таблица; `only_primary_is_unique` читает её.
3. Fix 3: `has_sufficient_reason_to_update` — булево «строго меньше»; `status_preservation` — его спецификация. С `compare_entities` (о котором говорит комментарий) формулой не связано.
4. Fix 4: три вписанные записи уровней; леммы читают числа 0, 0, 1. Три поля `sl_has_*` не читает ни одно утверждение.
5. Fix 5: `L2_exclusive` верно для любых двух различных вещей любого типа; `L3_exhaustive` — разбор случаев типа с тремя конструкторами. Комментарий: «L2/L3 violations = paradoxes».
6. Fix 6 и Fix 10: числа 0, 1, 2 под именами; леммы Fix 10 — леммы Fix 4 и Fix 6 под новыми именами. Fix 7: две таблицы, переименовывающие три конструктора.
7. Fix 8: `order_from_generation` и `number_contains_predecessors` — одно утверждение; `successor_is_application` — «S n = n + 1». Определения `nat_rules_count`, `nat_roles_for` не читает ни одно утверждение.
8. Fix 9: `has_common_function` — «есть компонент категории Роль»; два примера.

**Что меняется в словах** (строк: 37). Цитаты из Базы знаний (русские строки в рамках) не трогаются.

Было (строка 1):

```coq
(** * ERRKnowledgeBase.v — Closes 6 divergences between Knowledge Base and formalization
```

Стало:

```coq
(** * ERRKnowledgeBase.v — Ten places of the Knowledge Base, each set next to a formula
```

Было (строка 3):

```coq
    Roles:    each section resolves one specific divergence
```

Стало:

```coq
    Roles:    each section sets one place of the Knowledge Base next to a formula
```

Было (строка 5):

```coq
    STATUS:   36 Qed, 0 Admitted, 0 new axioms
```

Стало в варианте А:

```coq
    STATUS:   46 Qed, 0 Admitted, 0 new axioms (what the formulas hold: the last sections)
```

Стало в варианте Б:

```coq
    STATUS:   36 Qed, 0 Admitted, 0 new axioms (what the formulas hold: the closing note)
```

Было (строка 8):

```coq
    SIX DIVERGENCES RESOLVED:
```

Стало:

```coq
    THE FIRST SIX PLACES (the reading: six divergences resolved; fixes 7-10 follow below):
```

Было (строки 32–34):

```coq
(** The generative chain: Rules determine Roles, Roles establish Elements.
    Formalized: compute_gate IS the Rule, Status IS the Role,
    Entity IS the Element. The chain is: gate → weight → status → entity. *)
```

Стало:

```coq
(** The reading: the generative chain — Rules determine Roles, Roles establish Elements.
    In the formulas: compute_gate is read as the Rule, Status as the Role,
    Entity as the Element; gate → weight → status is the order inside process_entity. *)
```

Было (строка 36):

```coq
(** Without Rules (gate), no Roles (status) can be assigned *)
```

Стало:

```coq
(** If the gate fails, process_entity gives the status Invalid (the reading: no Rules, no Roles) *)
```

Было (строка 42):

```coq
(** Without Roles (valid status), Element is indistinguishable from nothing *)
```

Стало:

```coq
(** If the gate fails, the weight is 0 (weight 0 with a passed gate: StructuralPath.v) *)
```

Было (строка 50):

```coq
(** Rules precede Roles precede Elements — the chain is NECESSARY *)
```

Стало:

```coq
(** The two facts above side by side (the reading: Rules precede Roles precede Elements) *)
```

Было (строка 93):

```coq
(** KEY: PrimaryMax is the ONLY unique status *)
```

Стало:

```coq
(** In the written-in table role_type_of, PrimaryMax is the only status marked UniqueStatus *)
```

Было (строка 112):

```coq
(** In our compare_entities: weight uses strict < for comparison.
```

Стало:

```coq
(** In compare_entities (StatusFromERR.v): the weights are compared by strict <.
```

Было (строка 117):

```coq
    This IS the status preservation principle. *)
```

Стало в варианте А:

```coq
    The reading: this IS the status preservation principle (the tie as a formula: last sections). *)
```

Стало в варианте Б:

```coq
    The reading: this IS the status preservation principle (no formula of this file ties them). *)
```

Было (строка 134):

```coq
(** The principle: status changes iff strictly better *)
```

Стало:

```coq
(** The specification of the boolean test: true iff strictly greater (the reading: the principle) *)
```

Было (строка 170):

```coq
(** Constitution = Rules of previous level *)
```

Стало:

```coq
(** Written-in numbers: 0 at level 1, 1 at level 2 (the reading: Constitution = previous Rules) *)
```

Было (строка 181):

```coq
(** Constitution is NOT a 4th component — it IS the same triple at meta-level *)
```

Стало:

```coq
(** The three written-in numbers again (the reading: Constitution is NOT a 4th component) *)
```

Было (строки 197–198):

```coq
(** L2 (Non-contradiction): an entity CANNOT occupy two categories — its
    category is UNIQUE (June 2026: was `cat1 <> cat2 -> True`, vacuous). *)
```

Стало:

```coq
(** The reading: L2 (Non-contradiction) — an entity CANNOT occupy two categories.  The formula:
    nothing equals two different things (June 2026: was `cat1 <> cat2 -> True`, vacuous). *)
```

Было (строка 209):

```coq
(** L3 (Excluded middle): every entity belongs to EXACTLY ONE category *)
```

Стало:

```coq
(** The reading: L3 (Excluded middle).  The formula: a category is one of the three constructors *)
```

Было (строка 222):

```coq
(** L2 consequence: entity in Cat_Element cannot ALSO be Cat_Rule *)
```

Стало:

```coq
(** Two constructors are different (the reading: L2 — an Element is not ALSO a Rule) *)
```

Было (строка 231):

```coq
(** Connection to well-formedness: L2/L3 violations = paradoxes *)
```

Стало:

```coq
(** Three constructors, pairwise different (the reading: L2 and L3 ground well-formedness) *)
```

Было (строка 270):

```coq
(** The hierarchy is strict: each level depends on the previous *)
```

Стало:

```coq
(** 0 < 1 < 2 and the two written-in numbers (the reading: each level depends on the previous) *)
```

Было (строка 285):

```coq
(*  GRAND SYNTHESIS: ALL 6 FIXES                                     *)
```

Стало:

```coq
(*  SIX FACTS SIDE BY SIDE (THE READING: SYNTHESIS OF 6 FIXES)       *)
```

Было (строка 349):

```coq
(** Element is ACTIVE (agent), not passive (satisfier of predicate) *)
```

Стало:

```coq
(** The reading: Element is ACTIVE (agent).  The formulas above: two tables that rename three names *)
```

Было (строка 368):

```coq
(** Order from generative process: can't build 5 without building 2 first *)
```

Стало в варианте А:

```coq
(** n < m gives n <= m (the reading: order from the generative process; the construction: below) *)
```

Стало в варианте Б:

```coq
(** n < m gives n <= m (the reading: order from the generative process) *)
```

Было (строка 373):

```coq
(** Successor is APPLICATION of rule, not the rule itself *)
```

Стало:

```coq
(** S n = n + 1 (the reading: successor is APPLICATION of the rule, not the rule itself) *)
```

Было (строка 379):

```coq
(** Each number CONTAINS all previous as stages of construction *)
```

Стало:

```coq
(** The same statement as order_from_generation (the reading: a number CONTAINS all previous) *)
```

Было (строки 391–392):

```coq
(** A system needs ALL three: Rules, Roles, Elements.
    Without Roles (no common function): not a system, just a collection. *)
```

Стало:

```coq
(** The reading: a system needs ALL three.  has_common_function asks one thing: is some component
    of the category Role (the reading: without Roles — not a system, just a collection). *)
```

Было (строка 398):

```coq
(** Collection without roles: NOT a system *)
```

Стало:

```coq
(** A written-in record without a Role component (the reading: a collection, NOT a system) *)
```

Было (строка 421):

```coq
(** Without function → not fully determinate *)
```

Стало:

```coq
(** The two instances side by side (the reading: no function → no system) *)
```

Было (строка 456):

```coq
(** The chain: Logic → Mathematics → Physics *)
```

Стало:

```coq
(** The numbers of Fix 6 under new names (the reading: the chain Logic → Mathematics → Physics) *)
```

Было (строка 470):

```coq
(** E/R/R is the MECHANISM by which logic generates mathematics:
```

Стало:

```coq
(** The reading: E/R/R is the MECHANISM by which logic generates mathematics:
```

Было (строка 473):

```coq
(** Physics is EMBEDDED in mathematics:
```

Стало:

```coq
(** The reading: physics is EMBEDDED in mathematics:
```

Было (строка 482):

```coq
(*  UPDATED GRAND SYNTHESIS: ALL 10 FIXES                            *)
```

Стало:

```coq
(*  TEN FACTS SIDE BY SIDE (THE READING: SYNTHESIS OF 10 FIXES)      *)
```

Было (строки 525–526):

```coq
  This file resolves ALL 10 divergences between ERR_Knowledge_Base.md (v3)
  and the Coq formalization.
```

Стало:

```coq
  The reading: this file resolves ALL 10 divergences between ERR_Knowledge_Base.md (v3)
  and the Coq formalization.  What the formulas hold: the closing note at the end.
```


**Вариант А добавляет определение и десять утверждений** (без аксиом; `Print Assumptions` — «Closed under the global context»). По-русски:
- `compare_entities_is_the_strict_test_with_a_tie_break` — связка Fix 3 со статусной машиной: сравнение `compare_entities` есть строгий тест этого файла либо равные веса и более ранний номер создания.
- `level_by_the_predecessor_rule` и `the_three_written_in_levels_are_values_of_the_predecessor_rule` — три вписанные записи суть три значения одного правила: конституция уровня n есть число n − 1. Правило вписано, и определение это говорит.
- `under_the_predecessor_rule_only_level_zero_is_its_own_constitution` — при этом правиле уровень 0 — единственный, чья конституция есть он сам.
- `the_exclusion_statement_holds_in_every_type` — формула `L2_exclusive` верна в любом типе: о категориях она ничего не читает.
- `every_category_is_exactly_one_of_three` — Fix 5 одним утверждением: категория есть ровно одна из трёх.
- `iterating_the_unit_n_times_gives_n` и `the_construction_of_m_passes_through_every_n_not_above` — содержательное: число n есть n-кратное применение единичного правила, и построение m проходит через всякое n, не большее m (m строится из n оставшимися m − n шагами). Так слова «нельзя построить 5, не построив сначала 2» получают формулу.
- `err_cat_eqb_role` (лемма) и `has_common_function_iff_some_component_is_a_role` — что именно спрашивает `has_common_function`.
- `a_system_of_one_role_has_a_common_function` — Правил и Элементов этот предикат не требует: запись из одного компонента-Роли его проходит.

В новом разделе (в конце файла) без `Import` подключается файл статусной машины:

```coq
From ToS Require foundation.StatusFromERR.
```

```coq
Theorem compare_entities_is_the_strict_test_with_a_tie_break : forall e1 e2 : ERREntity,
  StatusFromERR.compare_entities e1 e2 =
  (has_sufficient_reason_to_update (ent_weight e1) (ent_weight e2)
   || ((ent_weight e1 =? ent_weight e2)%nat && (ent_legacy_idx e1 <=? ent_legacy_idx e2)%nat)).
```

```coq
Definition level_by_the_predecessor_rule (n : nat) : SystemLevel :=
  mkSL n (Nat.pred n) true true true.
```

```coq
Theorem the_three_written_in_levels_are_values_of_the_predecessor_rule :
  level_0_logic = level_by_the_predecessor_rule 0
  /\ level_1_generation = level_by_the_predecessor_rule 1
  /\ level_2_concrete = level_by_the_predecessor_rule 2.

Theorem under_the_predecessor_rule_only_level_zero_is_its_own_constitution : forall n : nat,
  sl_constitution (level_by_the_predecessor_rule n) = sl_level (level_by_the_predecessor_rule n)
  <-> n = 0%nat.

Theorem the_exclusion_statement_holds_in_every_type : forall (A : Type) (a b c : A),
  a <> b -> ~ (c = a /\ c = b).

Theorem every_category_is_exactly_one_of_three : forall c : ERRCategory,
  (c = Cat_Element /\ c <> Cat_Role /\ c <> Cat_Rule)
  \/ (c = Cat_Role /\ c <> Cat_Element /\ c <> Cat_Rule)
  \/ (c = Cat_Rule /\ c <> Cat_Element /\ c <> Cat_Role).

Theorem iterating_the_unit_n_times_gives_n : forall n : nat, Nat.iter n Datatypes.S 0%nat = n.

Theorem the_construction_of_m_passes_through_every_n_not_above : forall n m : nat,
  (n <= m)%nat ->
  Nat.iter m Datatypes.S 0%nat = Nat.iter (m - n) Datatypes.S (Nat.iter n Datatypes.S 0%nat).

Lemma err_cat_eqb_role : forall c : ERRCategory, err_cat_eqb c Cat_Role = true <-> c = Cat_Role.

Theorem has_common_function_iff_some_component_is_a_role : forall S : ERRSystem,
  has_common_function S = true <->
  exists i : nat, (i < errs_n_components S)%nat /\ errs_category S i = Cat_Role.

Theorem a_system_of_one_role_has_a_common_function :
  has_common_function (mkERRSys 1 (fun _ => Cat_Role) (fun _ _ => false)) = true.
```

Сверка по содержанию: `StructuralPath.v` держит разбор `compare_entities` по случаям (`compare_entities_true`, `compare_entities_false`); связи с тестом `has_sufficient_reason_to_update` в `src/` нет. Определения `SystemLevel`, `has_common_function` стоят только в этом файле. Утверждений о `Nat.iter` с единичным шагом в `src/` нет. От этого файла никто не зависит; циклов подключение не создаёт. Имена свободны.

**Итоговая заметка в конце файла (вариант А).**

```coq
(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD               *)
(* ================================================================ *)

(** (Audit of foundation, second reading, step 45, December 2026.)
    1. Fix 1: two facts about process_entity with a failed gate — the status is Invalid and the
       weight is 0.  The general facts (the status is decided by the gate; weight 0 with a passed
       gate) are in StructuralPath.v.  That the gate is the Rule, the status the Role and the entity
       the Element is the reading; the order is the order of the computation in the definition.
    2. Fix 2: role_type_of is a written-in table; only_primary_is_unique reads it.  That at most
       one entity is PrimaryMax is a matter of StatusFromERR.v (it holds with distinct ids).
    3. Fix 3: has_sufficient_reason_to_update is the boolean strict order; status_preservation is
       its specification.  compare_entities is this test with a tie-break
       (compare_entities_is_the_strict_test_with_a_tie_break).
    4. Fix 4: three written-in records; the lemmas read their numbers 0, 0, 1.  They are values of
       one rule (the_three_written_in_levels_are_values_of_the_predecessor_rule), under which only
       level 0 is its own constitution
       (under_the_predecessor_rule_only_level_zero_is_its_own_constitution).  The three flags
       sl_has_* are read by no statement.
    5. Fix 5: L2_exclusive holds in every type (the_exclusion_statement_holds_in_every_type);
       L3_exhaustive is the case analysis of a type with three constructors; together
       (every_category_is_exactly_one_of_three).  That a component has one category is the
       functionality of errs_category.  The laws L2 and L3 are in no formula: they are the reading.
    6. Fixes 6 and 10: the numbers 0, 1, 2 under names; the lemmas of Fix 10 are the lemmas of Fixes
       4 and 6 under new names.  Fix 7: two tables that rename three constructors.
    7. Fix 8: order_from_generation and number_contains_predecessors are one statement, n < m
       gives n <= m.  The construction itself: iterating_the_unit_n_times_gives_n and
       the_construction_of_m_passes_through_every_n_not_above.
    8. Fix 9: has_common_function asks whether some component is a Role
       (has_common_function_iff_some_component_is_a_role); it does not ask for Rules or Elements
       (a_system_of_one_role_has_a_common_function).
    9. The two syntheses put the facts above side by side.  The reading: the file closes ten
       divergences between the Knowledge Base and the formalization.
    PRICE: all 46 statements are closed under the global context. *)
```

В варианте Б в заметке вместо строк о новых утверждениях стоят строки:

```coq
(** (Audit of foundation, second reading, step 45, December 2026; words and the note.)
    1. Fix 1: two facts about process_entity with a failed gate — the status is Invalid, the
       weight is 0.  The general facts are in StructuralPath.v.  That the gate is the Rule, the
       status the Role and the entity the Element is the reading.
    2. Fix 2: role_type_of is a written-in table, and only_primary_is_unique reads it.
    3. Fix 3: has_sufficient_reason_to_update is the boolean strict order, status_preservation
       its specification.  No formula of this file ties it to compare_entities (StatusFromERR.v).
    4. Fix 4: three written-in records; the lemmas read their numbers 0, 0, 1.  The three flags
       sl_has_* are not read by any statement.
    5. Fix 5: L2_exclusive holds for any two different things of any type; L3_exhaustive is the
       case analysis of a type with three constructors.  The laws L2 and L3 are in no formula.
    6. Fixes 6 and 10: the numbers 0, 1, 2 under names; the lemmas of Fix 10 repeat the lemmas of
       Fixes 4 and 6 under new names.  Fix 7: two tables renaming three constructors.
    7. Fix 8: order_from_generation and number_contains_predecessors are one statement: n < m
       gives n <= m.  nat_rules_count and nat_roles_for are read by no statement.
    8. Fix 9: has_common_function asks whether some component is a Role; two instances.
    9. The two syntheses put the facts above side by side.  The reading: this file closes ten
       divergences of the Knowledge Base and the formalization.
    PRICE: all 36 statements are closed under the global context. *)
```

- **240-а (совет).** Слова, десять утверждений с определением и итоговая заметка. Утверждений станет 46 (было 36), все без аксиом; файл подключает `StatusFromERR.v`.
- **240-б.** Только слова и итоговая заметка; утверждений остаётся 36.

## Вопрос 241. `StatusFromERR.v` — «статусная машина: не более одного PrimaryMax»

**Что нашло чтение.**
1. `compare_entities` — больший вес, при равных весах меньший номер создания. `find_primary` сворачивает список; что он возвращает, доказано в `StructuralPath.v` (`find_primary_spec`, `find_primary_none`, `find_primary_exists`).
2. `assign_status` читает ворота сущности, затем номер и вес выбранной. Статус `HistoricalMax` не даёт ни одна ветвь; статус `SecondaryMax` не показан ни одним утверждением файла.
3. `uniqueness`: посылки «`find_primary` вернул p» и «e в списке» в доказательстве не используются; утверждение — «сущность с другим номером не PrimaryMax» (в `StructuralPath.v` оно же записано без посылок). «Не более одного» требует различных номеров: в файле этого нет.
4. `stability` и `zero_gate_implies_invalid` имеют одну посылку — непройденные ворота. В венце конъюнкт с пометкой «Uniqueness» — это `stability`.
5. Шапка: «gate=0 → weight=0» (об этом теорема `zero_gate_law` файла `ERRProcess.v`, не этого); «This mirrors regulus/core/status_machine.py EXACTLY» — соответствие с Python-файлом в формулы не входит.
6. L5 в формулы не входит: «L5-Resolution» — чтение правила «вес, затем номер создания».

**Что меняется в словах** (строк: 15).

Было (строки 3–5):

```coq
    Roles:    PrimaryMax = unique winner via L5 (leftmost among max weight)
    Rules:    weight comparison + legacy_idx tie-breaking = L5-Resolution
    STATUS:   11 Qed, 0 Admitted, 0 new axioms
```

Стало в варианте А:

```coq
    Roles:    PrimaryMax = the entity whose id equals the id of the selected one (the reading: L5)
    Rules:    weight comparison + legacy_idx tie-breaking (the reading: L5-Resolution)
    STATUS:   17 Qed, 0 Admitted, 0 new axioms
```

Стало в варианте Б:

```coq
    Roles:    PrimaryMax = the entity whose id equals the id of the selected one (the reading: L5)
    Rules:    weight comparison + legacy_idx tie-breaking (the reading: L5-Resolution)
    STATUS:   11 Qed, 0 Admitted, 0 new axioms
```

Было (строки 16–17):

```coq
    THREE INVARIANTS (Coq-proven, runtime-verified):
    1. Uniqueness: at most one PrimaryMax
```

Стало в варианте А:

```coq
    THREE INVARIANTS (what each formula holds: the closing note at the end):
    1. Uniqueness: at most one PrimaryMax — with distinct ids (the last section)
```

Стало в варианте Б:

```coq
    THREE INVARIANTS (what each formula holds: the closing note at the end):
    1. Uniqueness: an entity with another id is not PrimaryMax (at most one: with distinct ids)
```

Было (строка 19):

```coq
    3. Zero-Gate Law: gate=0 → weight=0
```

Стало:

```coq
    3. Zero-Gate Law: gate=0 → status Invalid (gate=0 → weight=0: ERRProcess.v)
```

Было (строка 21):

```coq
    This mirrors regulus/core/status_machine.py EXACTLY.
```

Стало:

```coq
    Written after regulus/core/status_machine.py (the correspondence is not in the formulas).
```

Было (строка 118):

```coq
(** find_primary returns at most one entity *)
```

Стало:

```coq
(** An entity with another id is not PrimaryMax (the two premises on the list are not used) *)
```

Было (строка 145):

```coq
(*  INVARIANT 3: ZERO-GATE LAW (restatement)                         *)
```

Стало:

```coq
(*  INVARIANT 3: A FAILED GATE GIVES THE STATUS Invalid              *)
```

Было (строка 167):

```coq
  (* Uniqueness: non-primary entities are not PrimaryMax *)
```

Стало:

```coq
  (* stability: an entity with a failed gate is not PrimaryMax *)
```

Было (строка 170):

```coq
  (* Stability: Invalid cannot be PrimaryMax *)
```

Стало:

```coq
  (* the same premise gives the status Invalid *)
```

Было (строка 185):

```coq
  The chain is complete:
```

Стало:

```coq
  The chain (general theorems about find_primary: StructuralPath.v):
```

Было (строка 190):

```coq
  1. Uniqueness: exactly one PrimaryMax (or none)
```

Стало в варианте А:

```coq
  1. Uniqueness: with distinct ids exactly one admitted entity is PrimaryMax (the last section)
```

Стало в варианте Б:

```coq
  1. Uniqueness: an entity with another id is not PrimaryMax
```

Было (строка 192):

```coq
  3. Zero-Gate: gate=0 → weight=0 → Invalid
```

Стало:

```coq
  3. Zero-Gate: gate=0 → Invalid (the weight: ERRProcess.v)
```

Было (строка 194):

```coq
  E/R/R IS NOT A STATIC TRIPLE.
```

Стало:

```coq
  The reading: E/R/R IS NOT A STATIC TRIPLE.
```


**Вариант А добавляет шесть утверждений** (без аксиом; `Print Assumptions` — «Closed under the global context»). По-русски:
- `assign_status_gives_four_statuses_of_five` — статус `HistoricalMax` функция не присваивает никогда (том говорит это словами в главе II.5; теперь это теорема).
- `an_admitted_entity_of_equal_weight_and_another_id_is_secondary` — когда присваивается `SecondaryMax`: допущенная сущность с другим номером и весом выбранной.
- `distinct_ids_make_the_id_decide_the_entity` (лемма) — в списке с различными номерами номер определяет сущность.
- `with_distinct_ids_the_primary_status_singles_out_one_entity` — содержательное: в списке с различными номерами допущенная сущность получает PrimaryMax тогда и только тогда, когда она и есть выбранная. Это и есть «ровно один», с его настоящей посылкой.
- `with_equal_ids_two_entities_are_primary` — без этой посылки: две сущности с одним номером и разными номерами создания обе получают PrimaryMax.
- `the_status_of_an_entity_depends_on_the_other_entities` — статус читает остальных: одна и та же сущность B в одиночку — PrimaryMax, рядом с A — Candidate.

```coq
Theorem assign_status_gives_four_statuses_of_five :
  forall (e : ERREntity) (primary : option ERREntity),
  assign_status e primary <> HistoricalMax.

Theorem an_admitted_entity_of_equal_weight_and_another_id_is_secondary :
  forall e p : ERREntity,
  gate_valid (ent_gate e) = true -> ent_id e <> ent_id p -> ent_weight e = ent_weight p ->
  assign_status e (Some p) = SecondaryMax.

Lemma distinct_ids_make_the_id_decide_the_entity :
  forall (es : list ERREntity) (a b : ERREntity),
  NoDup (map ent_id es) -> In a es -> In b es -> ent_id a = ent_id b -> a = b.

Theorem with_distinct_ids_the_primary_status_singles_out_one_entity :
  forall (es : list ERREntity) (p e : ERREntity),
  NoDup (map ent_id es) -> In p es -> In e es -> gate_valid (ent_gate e) = true ->
  (assign_status e (Some p) = PrimaryMax <-> e = p).

Theorem with_equal_ids_two_entities_are_primary :
  let e1 := process_entity 0 0 valid_signals (mkRS 8 7 3) in
  let e2 := process_entity 0 1 valid_signals (mkRS 5 3 2) in
  ent_legacy_idx e1 <> ent_legacy_idx e2
  /\ assign_status e1 (find_primary [e1; e2]) = PrimaryMax
  /\ assign_status e2 (find_primary [e1; e2]) = PrimaryMax.

Theorem the_status_of_an_entity_depends_on_the_other_entities :
  assign_status entity_B (find_primary [entity_B]) = PrimaryMax
  /\ assign_status entity_B (find_primary test_entities) = Candidate.
```

Сверка по содержанию: `StructuralPath.v` держит `find_primary_spec` (выбранная — допущенная сущность списка с наибольшим весом, среди равных — созданная раньше), `find_primary_none`, `find_primary_exists`, `uniqueness_without_premises`; эти факты не повторяются (подключить его сюда нельзя: он сам опирается на этот файл). Утверждений о различных номерах, о `HistoricalMax`, о `SecondaryMax` и о зависимости статуса от списка в `src/` нет. Имена свободны; `StructuralPath.v` с вариантом А собирается.

**Итоговая заметка в конце файла (вариант А).**

```coq
(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD               *)
(* ================================================================ *)

(** (Audit of foundation, second reading, step 45, December 2026.)
    1. compare_entities: the greater weight, on equal weights the smaller creation index.
       find_primary folds the list with it over the admitted entities; what it returns (an
       admitted entity of the list with the greatest weight, among the equal the earliest
       created) is proved in StructuralPath.v (find_primary_spec, find_primary_none,
       find_primary_exists).
    2. assign_status reads the gate of the entity, then the id and the weight of the selected
       one.  It gives four statuses of five (assign_status_gives_four_statuses_of_five);
       SecondaryMax: an_admitted_entity_of_equal_weight_and_another_id_is_secondary.
    3. uniqueness does not use its premises on the list and on find_primary: it says that an
       entity with another id is not PrimaryMax.  At most one — with distinct ids
       (with_distinct_ids_the_primary_status_singles_out_one_entity); with equal ids two
       entities are PrimaryMax (with_equal_ids_two_entities_are_primary).
    4. stability and zero_gate_implies_invalid have one premise, a failed gate; in the synthesis
       the conjunct marked Uniqueness was stability.  The weight under a failed gate:
       zero_gate_law in ERRProcess.v.
    5. The status of an entity reads the other entities of the list
       (the_status_of_an_entity_depends_on_the_other_entities).
    6. The reading: weight and creation index are the L5-Resolution; Rules determine Roles, Roles
       distinguish Elements; E/R/R is the process.  L5 is in no formula of this file; the
       correspondence with the Python file is not in the formulas.
    PRICE: all 17 statements are closed under the global context. *)
```

В варианте Б в заметке вместо строк о новых утверждениях стоят строки:

```coq
(** (Audit of foundation, second reading, step 45, December 2026; words and the note.)
    1. compare_entities: the greater weight; on equal weights the smaller creation index.
       find_primary folds the list with it over the admitted entities; what it returns is proved
       in StructuralPath.v (find_primary_spec, find_primary_none, find_primary_exists).
    2. assign_status reads the gate of the entity and then the id and the weight of the selected
       one.  No branch of it gives HistoricalMax; no statement of the file shows SecondaryMax.
    3. uniqueness does not use its premises on the list and on find_primary; it says that an
       entity with another id is not PrimaryMax.  At most one PrimaryMax needs distinct ids;
       the file does not state it.
    4. stability and zero_gate_implies_invalid have one premise: a failed gate; in the synthesis
       the conjunct marked Uniqueness is stability.  The weight under a failed gate is
       the theorem zero_gate_law in ERRProcess.v.
    5. The reading: weight and creation index are the L5-Resolution; Rules determine Roles,
       Roles distinguish Elements; E/R/R is the process.  L5 is in no formula of the file; the
       correspondence with the Python file is not in its formulas.
    PRICE: all 11 statements are closed under the global context. *)
```

- **241-а (совет).** Слова, шесть утверждений и итоговая заметка. Утверждений станет 17 (было 11), все без аксиом.
- **241-б.** Только слова и итоговая заметка; утверждений остаётся 11.

## Вопрос 242. `ERRBeingAndStatus.v` — «три уровня бытия; статус производен»

**Что нашло чтение.**
1. `being_exists e := True`; `being_belongs` и `being_functions` — два данных предиката под новыми именами.
2. `functioning_presupposes_belonging` — посылка раздела `role_needs_member`, прочитанная новыми именами. `belonging_presupposes_existence` — заключение есть истина по определению. E/R/R-разбор шапки говорит: «the ladder is forced».
3. Модель (члены — n ≥ 1, функционирующие — n ≥ 2) даёт строгие свидетельства 0, 1, 2; что модель выполняет посылку (из 2 ≤ n следует 1 ≤ n), в файле не сказано.
4. Комментарий называет посылку «порядком L5»; в ядре то же условие — поле `wf_L4` записи `ERR_WellFormed` (`Roles.v`): элемент, стоящий на позиции, удовлетворяет критерию.
5. Шапка и венец: «Replaces Core_ERR's `three_levels_of_being := True`» — метка в файле ядра стоит на месте (строка 485).
6. Часть B: `status rule e := rule e` — применение функции. `status_determined` — равные аргументы дают равные значения; `status_realizable` — всякая функция есть статус самой себя; `status_needs_rule` — две постоянные функции различаются. Шапка сама называет эту часть «скромной, почти по определению».
7. L1, L4, L5, P4 в формулы не входят.

**Что меняется в словах** (строк: 14).

Было (строка 7):

```coq
    PART A — THREE LEVELS OF BEING (replaces Core_ERR's `three_levels_of_being := True`, lines 474-485).
```

Стало:

```coq
    PART A — THREE LEVELS OF BEING (next to Core_ERR's marker `three_levels_of_being := True`, l. 485).
```

Было (строки 24–25):

```coq
        (threshold >=1 member, >=2 functioning).  P4: the ladder is forced (functioning needs a member
        by the order); the levels are genuinely distinct (strict witnesses).  Honesty wall: existence
```

Стало:

```coq
        (threshold >=1 member, >=2 functioning).  The ladder is the section premise role_needs_member
        (in Roles.v: the field wf_L4); the levels are distinct in the model.  Honesty wall: existence
```

Было (строка 35):

```coq
    0 axioms (both parts stdlib-only).
```

Стало в варианте А (в варианте Б строка остаётся прежней):

```coq
    0 axioms (Parts A and B stdlib-only; the last section names the core file and Roles.v).
```

Было (строка 37):

```coq
    STATUS: 11 Qed, 0 Admitted, 0 axioms
```

Стало в варианте А:

```coq
    STATUS: 14 Qed, 0 Admitted, 0 axioms
```

Стало в варианте Б:

```coq
    STATUS: 11 Qed, 0 Admitted, 0 axioms (what the formulas hold: the closing note at the end)
```

Было (строка 52):

```coq
(* L5 order: a role can only be fulfilled by a member. *)
```

Стало:

```coq
(* The premise: a role is fulfilled only by a member (the reading: the L5 order; Roles.v: wf_L4). *)
```

Было (строка 59):

```coq
(** ★ Functioning presupposes belonging (a role is only fulfilled by a member). *)
```

Стало:

```coq
(** ★ Functioning presupposes belonging: the premise role_needs_member, read with the new names. *)
```

Было (строка 63):

```coq
(** ★ Belonging presupposes existence. *)
```

Стало:

```coq
(** ★ Belonging presupposes existence: being_exists is True by definition. *)
```

Было (строки 98–100):

```coq
(** ★★★ THE THREE LEVELS OF BEING: a presupposition ladder (functioning => belonging => existence),
    strictly nested (exists-not-belongs, belongs-not-functions), all three inhabited.  Replaces the
    `three_levels_of_being := True` marker with real structure. *)
```

Стало:

```coq
(** ★★★ THE THREE LEVELS OF BEING: the ladder under the premise (functioning => belonging => existence),
    strictly nested in the model (exists-not-belongs, belongs-not-functions), all three inhabited.  It
    stands next to the marker `three_levels_of_being := True` of the core file. *)
```

Было (строка 127):

```coq
(** ★ Status is DETERMINED by (rule, element): same rule + same element => same status. *)
```

Стало:

```coq
(** ★ Equal arguments give equal values (the reading: status is DETERMINED by (rule, element)). *)
```

Было (строка 132):

```coq
(** ★ Status is NOT a new primitive: every status-assignment is realized by a rule. *)
```

Стало:

```coq
(** ★ Every function is the status of itself (the reading: status is NOT a new primitive). *)
```

Было (строка 170):

```coq
(*  belongs_not_functions, all_three_inhabited).  Replaces                      *)
```

Стало:

```coq
(*  belongs_not_functions, all_three_inhabited).  Stands next to the marker     *)
```


**Вариант А добавляет три утверждения** (без аксиом; `Print Assumptions` — «Closed under the global context»). По-русски:
- `in_the_model_the_premise_holds` — модель выполняет посылку лестницы.
- `without_the_premise_the_ladder_fails` — содержательное: тремя определениями лестница не вынуждена — без посылки есть элемент, который «функционирует» и не «принадлежит».
- `in_a_well_formed_system_the_premise_is_the_field_wf_L4` — связка с ядром: в правильно построенной системе (запись `ERR_WellFormed` из `Roles.v`) элемент, стоящий на позиции, удовлетворяет критерию — посылка лестницы есть поле `wf_L4` этой записи. Так видно, откуда посылка берётся: она входит в определение правильной построенности.

В новом разделе (в конце файла) без `Import` подключаются файл ядра и `Roles.v`:

```coq
From ToS Require TheoryOfSystems_Core_ERR.
From ToS Require Roles.
```

```coq
Theorem in_the_model_the_premise_holds : forall n : nat, rol2 n -> mem1 n.

Theorem without_the_premise_the_ladder_fails :
  exists (E : Type) (member role_filter : E -> Prop) (e : E),
    being_functions E role_filter e /\ ~ being_belongs E member e.

Theorem in_a_well_formed_system_the_premise_is_the_field_wf_L4 :
  forall (L : TheoryOfSystems_Core_ERR.Level) (S : TheoryOfSystems_Core_ERR.StructuredSystem L),
  Roles.ERR_WellFormed L S ->
  forall e,
    being_functions _ (fun x => exists p, TheoryOfSystems_Core_ERR.ss_assignment L S p = Some x) e ->
    being_belongs _ (TheoryOfSystems_Core_ERR.crit_predicate L
                       (TheoryOfSystems_Core_ERR.sys_criterion L
                          (TheoryOfSystems_Core_ERR.ss_base L S))) e.
```

Сверка по содержанию: предикаты `being_*` стоят только в этом файле; связи с `wf_L4` в `src/` нет. Файл перестаёт быть «только на стандартной библиотеке»: последний раздел называет файл ядра и `Roles.v` (строка шапки об этом меняется); аксиом это не добавляет — «Closed under the global context». От этого файла никто не зависит. Имена свободны.

**Итоговая заметка в конце файла (вариант А).**

```coq
(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, second reading, step 45, December 2026.)
    1. Part A: being_exists is True by definition; being_belongs and being_functions are the
       two given predicates under new names.  functioning_presupposes_belonging is the section
       premise role_needs_member; belonging_presupposes_existence has True as its conclusion.
    2. The model: members are n >= 1, functioning is n >= 2; it satisfies the premise
       (in_the_model_the_premise_holds) and gives the strict witnesses 0, 1, 2.
    3. The ladder is not forced by the definitions (without_the_premise_the_ladder_fails).  In
       the core the premise is a field of well-formedness, wf_L4 of Roles.v
       (in_a_well_formed_system_the_premise_is_the_field_wf_L4); the comment of this file names
       it the L5 order.
    4. The marker three_levels_of_being := True stands in the core file (line 485); this file
       stands next to it.
    5. Part B: status rule e := rule e is application.  status_determined: equal arguments give
       equal values; status_realizable: every function is the status of itself;
       status_needs_rule: two constant rules differ on one element.
    6. The reading: three levels of being, a ladder of presupposition; status is derived, not a
       fourth primitive (Rule + Element).  L1, L4, L5 and P4 are in no formula of this file.
    PRICE: all 14 statements are closed under the global context. *)
```

В варианте Б в заметке вместо строк о новых утверждениях стоят строки:

```coq
(** (Audit of foundation, second reading, step 45, December 2026; words and the note.)
    1. Part A: being_exists is True by definition; being_belongs and being_functions are the two
       given predicates under new names.  functioning_presupposes_belonging is the section
       premise role_needs_member, and belonging_presupposes_existence has True as its conclusion.
    2. The model: members are n >= 1, functioning is n >= 2, with the strict witnesses 0, 1, 2.
       That the model satisfies the premise (2 <= n gives 1 <= n) is not stated in the file.
    3. The ladder is the premise: the three definitions alone do not give it.  In Roles.v the
       premise is the field wf_L4 of well-formedness; the comment of this file names it the L5
       order.
    4. The marker three_levels_of_being := True stands in the core file (its line 485); this file
       stands next to it and does not replace it.
    5. Part B: status rule e := rule e is application.  status_determined: equal arguments
       give equal values; status_realizable: every function is the status of itself;
       status_needs_rule: two constant rules differ on one and the same element.
    6. The reading: three levels of being, a ladder of presupposition; status is derived, not
       a fourth primitive (Rule + Element).  L1, L4, L5 and P4 are in no formula of the file.
    PRICE: all 11 statements are closed under the global context. *)
```

- **242-а (совет).** Слова, три утверждения и итоговая заметка. Утверждений станет 14 (было 11), все без аксиом; файл подключает файл ядра и `Roles.v`.
- **242-б.** Только слова и итоговая заметка; утверждений остаётся 11, файл остаётся на одной стандартной библиотеке.

## Вопрос 243. Названия карточек базы трёх файлов (`docs/database/foundation.json`, поле `title`)

Счёт `Qed` и датированные заметки карточек я обновляю сам; название — по Вашему слову.

Карточка № 248, `ERRKnowledgeBase.v`. Было:

> ERR knowledge base over Q: status logic, well-formedness, logic-math-physics chain

Стало:

> Ten places of the E/R/R Knowledge Base set next to formulas: written-in tables and levels 0, 1, 2; the strict test with a tie-break; a number as the unit rule iterated; the reading: ten divergences closed

При 240-б: «Ten places of the E/R/R Knowledge Base set next to formulas: written-in tables and levels 0, 1, 2, the boolean strict order; the reading: ten divergences closed».

Карточка № 396, `StatusFromERR.v`. Было:

> Status machine: L5-resolution assigns a unique PrimaryMax (argmax by weight, leftmost tiebreak)

Стало:

> Status machine: selection by weight with a tie-break by creation index; with distinct ids exactly one admitted entity is PrimaryMax; the reading: L5-resolution

При 241-б: «Status machine: selection by weight with a tie-break by creation index; an entity with another id is not PrimaryMax; the reading: L5-resolution».

Карточка № 1970, `ERRBeingAndStatus.v`. Было:

> Presupposition Ladder of Three Being Levels and Relational Status Evaluation

Стало:

> Three predicates in a ladder under a premise (in the core: the field wf_L4 of well-formedness) and status as function application; the reading: three levels of being, status is derived

При 242-б: «Three predicates in a ladder under a premise and status as function application; the reading: three levels of being, status is derived».

Оценка уникальности карточек (поле `uniqueness`) не меняется. В названии № 248 слова «over Q» неточны и сейчас: файл работает с натуральными числами.

- **243-а (совет).** Три замены.
- **243-б.** Названия оставить как есть: датированные заметки карточек скажут, что держат формулы.

## Что остаётся за шагом

- Следом — шаг 46, вторая часть пункта 9: `KnowledgeInteraction.v`, `KnowledgeDistinctionGrounding.v`. Затем пункты 10 и 11.
- Соседи `ERRProcess.v`, `ERRWellFormedness.v`, `StructuralPath.v` в этот шаг не входят.
- Поля `topic`, `role`, `classical_counterpart` и `uniqueness` карточек № 248, № 396, № 1970 остаются как есть до Вашего слова.
- Метка `three_levels_of_being := True` в файле ядра и строка `CLAUDE.md` «0 заглушек True» — по Вашему решению 97-б не трогаются.
