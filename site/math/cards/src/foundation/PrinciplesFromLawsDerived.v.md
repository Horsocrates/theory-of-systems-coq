---
file: "src/foundation/PrinciplesFromLawsDerived.v"
status: audited
title: "Принцип P1 как следствие законов L1 и L5, взятых посылками; условие
  Рассела в иерархии уровней; на чём держится число «два»"
title_en: "Principle P1 as a consequence of laws L1 and L5 taken as premises;
  Russell's condition in the hierarchy of levels; what the number two rests on"
summary: "При трёх посылках — у системы один уровень, порядок уровней
  иррефлексивен, организуемое лежит ниже организатора — система не содержит
  себя; каждая посылка нужна. Далее: условие Рассела при принадлежности,
  понижающей уровень; число два; проверка определений ранних модулей."
summary_en: "With three premises — a system has one level, the order of levels
  is irreflexive, what is organized lies below its organizer — no system
  contains itself; each premise is needed. Then: Russell's condition under a
  level-lowering membership; the number two; a check of early definitions."
tags: []
key:
  [
    P1_from_L1_and_L5,
    P1_needs_organized_below,
    no_universal_container,
    levelled_collector_is_harmless,
    level_label_is_free_of_content,
    two_positions_needed,
    HasType_iff_ctx
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "391fcef07859d2cfc41f70bf53c5a5966a0b5620"
---

<!-- Строка заголовка в коде: What of the principles is DERIVED, with the
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл отвечает на вопрос, что из принципов выведено, когда законы логики стоят посылками, и на чём держится число «два». Носители абстрактны: системы, уровни, порядок уровней, отношение «система $x$ организована системой $y$». Закон L1 взят в чтении «у системы один уровень»; шапка файла называет это чтение решением моделирования. Закон L5 взят в двух формах: порядок уровней иррефлексивен; организуемое лежит строго ниже организатора. Из трёх посылок выведен принцип P1 — никакая система не организована собой, — и для каждой посылки предъявлена модель, в которой две другие выполнены, а система содержит себя.

Дальше файл идёт по разделам. Условие Рассела при посылке, что принадлежность понижает уровень: условие выполнено для всего, ничто не содержит всё, собиратель условия по нижним уровням себя не содержит. Число «два»: стороны различения — два различных элемента; разметке сторон нужны две позиции, и двух хватает; с одним правилом записи из двух стороны могут совпасть. Проверка определений ранних модулей формулами: метка уровня в записи критерия (принцип P2) свободна от содержания, интенсиональное равенство систем (принцип P3) есть равенство записей, суждение типизации равносильно правильности контекста. Из законов выведен один принцип — P1. Цена: сводная теорема `complete_foundation_with_sides` стоит на исключённом третьем через член «для всякого предложения есть различение»; остальные утверждения без аксиом.

## Главное

- При трёх посылках — у системы один уровень, порядок уровней иррефлексивен, организуемое лежит строго ниже организатора — никакая система не организована собой: `P1_from_L1_and_L5`. Каждая посылка нужна: для каждой есть модель, где две другие выполнены, а некоторая система содержит себя, — `P1_needs_L1`, `P1_needs_L5`, `P1_needs_organized_below`. На типе уровней `Level`: принадлежность, понижающая уровень, не имеет самопринадлежности — `no_self_membership_Level`. Без аксиом.
- При посылке, что принадлежность понижает уровень (из принадлежности $x$ к $y$ следует $\mathrm{lev}\,x \ll \mathrm{lev}\,y$): условие Рассела «$x$ не содержит себя» выполнено для всякого $x$ — `russell_condition_holds_everywhere`; ничто не содержит всё — `no_universal_container`; если $r$ собирает условие по уровням ниже своего, то $r$ себя не содержит и содержит всё, что ниже, — `levelled_collector_is_harmless`. Собирателя условия над всем универсумом нет — `no_russell_collector`; это заключение верно для любого отношения, общий вид — `russell_no_universal_set` в `cs/RussellViaLawvere.v`. При той же посылке условия «$r$ собирает условие Рассела» и «$r$ содержит всё» равносильны, и оба исключены: `russell_collector_iff_universal_container`. Без аксиом.
- В записи `Criterion` метка уровня свободна от содержания: при $l \ll L$ для любой области и любого предиката на ней есть критерий уровня $L$ с этой областью, этим предикатом и меткой $l$ — `level_label_is_free_of_content`; то же об одной области — `level_label_is_free`. В записи `LevelledCriterion` связь метки с содержанием стоит полем: всё, что удовлетворяет критерию уровня $L$, лежит ниже $L$. При таком поле объект уровня $L$ критерию уровня $L$ не удовлетворяет — `criterion_excludes_own_level`; «S есть то, что удовлетворяет S» исключено — `levelled_membership_no_self`; принадлежность, заданная такими критериями, понижает уровень — `levelled_membership_lowers`. Без аксиом.
- Проверка определений ранних модулей. Отношение `systems_intensionally_equal` равносильно равенству записей — `intensional_iff_eq`; есть две системы второго уровня с одним критерием, интенсионально не равные, — `same_criterion_not_enough`. Суждение `HasType` равносильно правильности контекста — `HasType_iff_ctx` — и от системы не зависит — `HasType_any_system`. Заключение `p1_check` верно без посылки — `p1_check_without_premise`; заключения `l4_role_principle` и `p1_check` совпадают по определению — `l4_role_principle_is_p1_check`; заключение `wf4_check` совпадает с его посылкой по определению — `wf4_check_is_identity`. Счётчик `err_role_count` есть константа — `err_role_count_constant`. Без аксиом.
- Число «два». Стороны всякого различения — два различных элемента: список сторон без повторов и имеет длину два — `two_distinct_elements`. При любой разметке сторон позициями позиция различённого и позиция фона различны — `two_positions_needed`; одной позиции мало — `one_position_insufficient`; двух хватает: разметка «различённое / фон» двумя позициями инъективна — `side_of_injective`. С одним правилом из двух стороны могут совпасть: есть пара предложений с $P \lor N$ и $P = N$ — `without_exclusive_sides_may_coincide`; есть пара с $\neg(P \land N)$ и $P = N$ — `without_exhaustive_sides_may_coincide`. Без аксиом.
- Сводные утверждения. Для всякого различения две стороны вместе не выполнены и одна из двух выполнена; стороны различны, список сторон без повторов и длины два; никакой уровень не лежит ниже себя — `foundation_core_closed`, без аксиом. То же с добавленным членом «для всякого предложения есть различение, в котором оно стоит различённой стороной» — `complete_foundation_with_sides`; цена этого члена — исключённое третье.

## Разница с ZFC

В ZFC отсутствие самопринадлежности даёт аксиома регулярности, а множество всех множеств исключено тем, что схема выделения берёт подмножество уже данного множества; ранг множества понижается вдоль принадлежности как следствие регулярности. Здесь носители абстрактны — системы, уровни, отношение принадлежности, — а законы стоят посылками: у системы один уровень, порядок уровней иррефлексивен, организуемое лежит ниже организатора. Отсутствие самопринадлежности из них выводится, и для каждой посылки предъявлена модель, показывающая, что она нужна. Понижение уровня вдоль принадлежности — тоже посылка; при ней «ничто не содержит всё» — теорема. Остальные разделы проверяют собственные определения формализации: метку уровня у критерия, интенсиональное равенство систем, суждение типизации.

## Уникальность

Оценка 3 из 5, вид — новая рамка: известные результаты прочитаны в строе E/R/R.

Новое в корпусе: принцип P1 получен как следствие законов, взятых посылками, с моделью необходимости для каждой из трёх посылок; чтение L1 «у системы один уровень» стоит посылкой. Файл проверяет формулами определения ранних модулей корпуса: метка уровня в записи критерия свободна от содержания, интенсиональное равенство систем есть равенство записей, суждение типизации равносильно правильности контекста, счётчик ролей есть константа. Число «два» разложено на три утверждения: два различных элемента, две позиции, два правила.

Из классики: парадокс Рассела и иерархия уровней, в которой условие Рассела выполнено для всего, — разветвлённая теория типов Рассела и выделение по Цермело; отсутствие самопринадлежности в ZFC — следствие аксиомы регулярности; независимость посылки через конечную модель — стандартный приём аксиоматики.

## About the file

The file answers the question of what among the principles is derived when the laws of logic stand as premises, and what the number "two" rests on. The carriers are abstract: systems, levels, an order of levels, a relation "system $x$ is organized by system $y$". Law L1 is taken in the reading "a system has one level"; the header of the file calls this reading a modelling decision. Law L5 is taken in two forms: the order of levels is irreflexive; what is organized lies strictly below its organizer. From the three premises principle P1 is derived — no system is organized by itself — and for each premise a model is exhibited in which the other two hold and a system contains itself.

Then the file goes section by section. Russell's condition with the premise that membership lowers the level: the condition holds of everything, nothing contains everything, a collector of the condition over the lower levels does not contain itself. The number "two": the sides of a distinction are two distinct elements; a labelling of the sides needs two positions, and two suffice; with one rule of the record out of two the sides may coincide. A check of the definitions of early modules by formulas: the level label in the record of a criterion (principle P2) is free of the content, intensional equality of systems (principle P3) is equality of the records, the typing judgment is equivalent to the well-formedness of the context. One principle is derived from the laws — P1. The price: the summary theorem `complete_foundation_with_sides` rests on excluded middle through the conjunct "for every proposition there is a distinction"; the other statements are without axioms.

## Highlights

- With three premises — a system has one level, the order of levels is irreflexive, what is organized lies strictly below its organizer — no system is organized by itself: `P1_from_L1_and_L5`. Each premise is needed: for each there is a model where the other two hold and some system contains itself — `P1_needs_L1`, `P1_needs_L5`, `P1_needs_organized_below`. On the type of levels `Level`: a membership that lowers the level has no self-membership — `no_self_membership_Level`. Without axioms.
- With the premise that membership lowers the level (membership of $x$ in $y$ implies $\mathrm{lev}\,x \ll \mathrm{lev}\,y$): Russell's condition "$x$ does not contain itself" holds of every $x$ — `russell_condition_holds_everywhere`; nothing contains everything — `no_universal_container`; if $r$ collects the condition over the levels below its own, then $r$ does not contain itself and contains everything below — `levelled_collector_is_harmless`. There is no collector of the condition over the whole universe — `no_russell_collector`; this conclusion holds of any relation, the general form is `russell_no_universal_set` in `cs/RussellViaLawvere.v`. With the same premise the conditions "$r$ collects Russell's condition" and "$r$ contains everything" are equivalent, and both are excluded: `russell_collector_iff_universal_container`. Without axioms.
- In the record `Criterion` the level label is free of the content: given $l \ll L$, for any domain and any predicate on it there is a criterion of level $L$ with this domain, this predicate and the label $l$ — `level_label_is_free_of_content`; the same for the domain alone — `level_label_is_free`. In the record `LevelledCriterion` the tie between the label and the content stands as a field: whatever satisfies a criterion of level $L$ lies below $L$. With such a field an object of level $L$ does not satisfy a criterion of level $L$ — `criterion_excludes_own_level`; "S is what satisfies S" is excluded — `levelled_membership_no_self`; a membership given by such criteria lowers the level — `levelled_membership_lowers`. Without axioms.
- A check of the definitions of early modules. The relation `systems_intensionally_equal` is equivalent to equality of the records — `intensional_iff_eq`; there are two systems of the second level with one criterion that are not intensionally equal — `same_criterion_not_enough`. The judgment `HasType` is equivalent to the well-formedness of the context — `HasType_iff_ctx` — and does not depend on the system — `HasType_any_system`. The conclusion of `p1_check` holds with no premise — `p1_check_without_premise`; the conclusions of `l4_role_principle` and `p1_check` coincide by definition — `l4_role_principle_is_p1_check`; the conclusion of `wf4_check` coincides with its premise by definition — `wf4_check_is_identity`. The counter `err_role_count` is a constant — `err_role_count_constant`. Without axioms.
- The number "two". The sides of every distinction are two distinct elements: the list of sides has no repetition and has length two — `two_distinct_elements`. Under any labelling of the sides by positions the position of the distinguished and the position of the background differ — `two_positions_needed`; one position is not enough — `one_position_insufficient`; two suffice: the labelling "distinguished / background" by two positions is injective — `side_of_injective`. With one rule out of two the sides may coincide: there is a pair of propositions with $P \lor N$ and $P = N$ — `without_exclusive_sides_may_coincide`; there is a pair with $\neg(P \land N)$ and $P = N$ — `without_exhaustive_sides_may_coincide`. Without axioms.
- Summary statements. For every distinction the two sides do not hold together and one of the two holds; the sides are distinct, the list of sides has no repetition and length two; no level lies below itself — `foundation_core_closed`, without axioms. The same with the added conjunct "for every proposition there is a distinction in which it stands as the distinguished side" — `complete_foundation_with_sides`; the price of this conjunct is excluded middle.

## Difference from ZFC

In ZFC the absence of self-membership is given by the axiom of regularity, and the set of all sets is excluded because the separation schema takes a subset of a set already given; the rank of a set goes down along membership as a consequence of regularity. Here the carriers are abstract — systems, levels, a membership relation — and the laws stand as premises: a system has one level, the order of levels is irreflexive, what is organized lies below its organizer. The absence of self-membership is derived from them, and for each premise a model is exhibited showing that it is needed. The lowering of the level along membership is a premise too; with it "nothing contains everything" is a theorem. The other sections check the formalization's own definitions: the level label of a criterion, intensional equality of systems, the typing judgment.

## Uniqueness

Score 3 of 5, kind — new framing: known results read in the E/R/R order.

New in the corpus: principle P1 is obtained as a consequence of the laws taken as premises, with a model of necessity for each of the three premises; the reading of L1 "a system has one level" stands as a premise. The file checks by formulas the definitions of early modules of the corpus: the level label in the record of a criterion is free of the content, intensional equality of systems is equality of the records, the typing judgment is equivalent to the well-formedness of the context, the counter of roles is a constant. The number "two" is laid out in three statements: two distinct elements, two positions, two rules.

From the classics: Russell's paradox and a hierarchy of levels in which Russell's condition holds of everything — Russell's ramified theory of types and Zermelo's separation; the absence of self-membership in ZFC — a consequence of the axiom of regularity; the independence of a premise through a finite model — a standard device of axiomatics.
