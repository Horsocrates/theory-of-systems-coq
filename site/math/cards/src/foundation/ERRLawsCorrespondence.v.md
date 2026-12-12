---
file: "src/foundation/ERRLawsCorrespondence.v"
status: audited
title: "Категории E/R/R и законы логики: взаимно однозначное соответствие трёх
  имён трём именам и определение полной определённости системы"
title_en: "E/R/R categories and the laws of logic: a one-to-one pairing of three
  names with three names and the definition of full determinacy of a system"
summary: "Три категории E/R/R и три закона (L1, L4, L5) сопоставлены таблицей;
  доказано, что она взаимно однозначна. Полная определённость системы модели:
  есть Роль, есть Правило, система правильно построена. Показаны границы
  определения. Какой закон основывает какую категорию — довод статьи автора."
summary_en: "The three E/R/R categories and three laws (L1, L4, L5) are paired
  by a table, proved one-to-one. Full determinacy of a model system is defined
  as: a Role, a Rule, well-formedness. The bounds of the definition are shown.
  Which law grounds which category is the argument of the author's paper."
tags: []
key:
  [
    err_law_bijection,
    another_pairing_is_also_one_to_one,
    fully_determinate_iff,
    no_role_not_determinate,
    no_rule_not_determinate,
    full_determinacy_does_not_ask_for_an_element,
    each_of_the_three_conditions_can_fail_alone
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-10"
  models: [ "Claude Fable 5.2" ]
  blob: "0db6938de64f5d53f4c1336af9cc200b37b8a7a9"
---

<!-- Строка заголовка в коде: E/R/R ↔ Laws of Logic correspondence
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл записывает в формальном виде соответствие триады E/R/R трём законам логики, взятое из статьи автора: Элементы — закон тождества (L1), Роли — закон достаточного основания (L4), Правила — закон порядка (L5). Соответствие задано двумя таблицами, записанными рукой, — от категории к закону и обратно; доказано, что таблицы обращают друг друга. Какой закон основывает какую категорию — довод статьи; в файле стоят сама таблица и определение полной определённости для модели.

Вторая часть — полная определённость системы. Система модели — конечное число пронумерованных компонентов, каждому назначена одна из трёх категорий, и таблица ссылок между компонентами. Система названа полностью определённой, когда в ней есть Роль (сторона L4), есть Правило (сторона L5) и она правильно построена: ни один компонент не ссылается на себя и ни одно Правило не ссылается на Правило. Файл переводит это определение в высказывание для каждой системы модели, проверяет его на примерах и отдельными утверждениями показывает границы определения. Все утверждения — без аксиом.

## Главное

- Соответствие «категория — закон» записано таблицей в обе стороны: Элемент — L1, Роль — L4, Правило — L5. Доказано, что две таблицы обращают друг друга, то есть соответствие взаимно однозначно — `err_law_bijection`.
- Другое соответствие тех же имён (Элемент — L4, Роль — L1, Правило — L5) тоже взаимно однозначно и отличается от первого уже на Элементе: взаимная однозначность таблицу не выделяет — `another_pairing_is_also_one_to_one`.
- Для каждой системы модели полная определённость равносильна трём условиям: среди компонентов есть Роль, есть Правило, система правильно построена — `fully_determinate_iff`. Два следствия возвращают части этого определения: полностью определённая система имеет Роль (`L4_justification`), имеет Правило и правильно построена (`L5_structure`).
- При посылке, что среди компонентов системы нет Роли, система не является полностью определённой; то же при посылке, что нет Правила, — `no_role_not_determinate`, `no_rule_not_determinate`. Три примера: система из Элемента, Правила и Роли полностью определена; система из Элемента и Роли и система из Элемента и Правила — нет (`L4_L5_complementarity`).
- Границы определения. Система из одной Роли и одного Правила полностью определена, Элемента в ней нет — `full_determinacy_does_not_ask_for_an_element`. Пример из трёх компонентов полностью определён, и в его таблице ссылок нет ни одной ссылки — `nat_system_is_fully_determinate_with_no_reference_at_all`. Три условия независимы: в трёх примерах каждое по очереди не выполнено при двух выполненных — `each_of_the_three_conditions_can_fail_alone`.
- Под именем `L1_provides_identity` в файле стоит формула $x = x$ для терма любого типа; она доказана (`L1_reflexivity`). Сводная теорема собирает взаимную обратность таблиц, эту формулу и три примера — `err_laws_correspondence_synthesis`.

## Разница с ZFC

В теории множеств ZFC структура — множество с отношениями на нём, а законы логики принадлежат логике, на которой стоит теория: частям структуры они не сопоставляются, и свойства «полная определённость системы» там нет. Здесь система модели — конечное число компонентов, каждому назначена категория (Элемент, Роль или Правило), и таблица ссылок; соответствие категорий законам записано отдельной таблицей, а полная определённость — булево свойство, которое вычисляется для каждой системы. Математические средства стандартные: конечные таблицы, перебор случаев и булева проверка.

## Уникальность

Оценка — 3 из 5, вид — новая рамка.

Новое в корпусе: соответствие триады E/R/R трём законам (Элементы — L1, Роли — L4, Правила — L5) записано формальной таблицей; полная определённость системы получила определение в модели и равносильную запись для каждой системы; файл сам отмечает границы своих формул — другое соответствие тех же имён столь же взаимно однозначно, определение обходится без Элемента и ссылок между компонентами не читает, три его условия независимы. Какой закон основывает какую категорию — довод статьи автора; для формализации это горизонт.

Из классики: рефлексивность равенства, взаимная обратность двух конечных таблиц, перевод булева определения в высказывание.

## About the file

The file writes down, in formal terms, the correspondence between the E/R/R triad and three laws of logic taken from the author's paper: Elements — the law of identity (L1), Roles — the law of sufficient reason (L4), Rules — the law of order (L5). The correspondence is given by two hand-written tables, from category to law and back; the file proves that the tables undo each other. Which law grounds which category is the argument of the paper; the file holds the table itself and the definition of full determinacy for the model.

The second part is the full determinacy of a system. A system of the model is a finite number of numbered components, each assigned one of the three categories, together with a table of references between components. A system is called fully determinate when it has a Role (the L4 side), has a Rule (the L5 side) and is well-formed: no component refers to itself and no Rule refers to a Rule. The file carries this definition into a proposition for every system of the model, checks it on examples, and shows the bounds of the definition in separate statements. All statements are proved without axioms.

## Highlights

- The pairing "category — law" is written as a table in both directions: Element — L1, Role — L4, Rule — L5. The two tables are proved to undo each other, that is, the pairing is one-to-one — `err_law_bijection`.
- Another pairing of the same names (Element — L4, Role — L1, Rule — L5) is one-to-one as well and differs from the first already at the Element: being one-to-one does not single the table out — `another_pairing_is_also_one_to_one`.
- For every system of the model, full determinacy is equivalent to three conditions: a Role is present among the components, a Rule is present, the system is well-formed — `fully_determinate_iff`. Two corollaries return the parts of this definition: a fully determinate system has a Role (`L4_justification`), has a Rule and is well-formed (`L5_structure`).
- Under the premise that no component of the system is a Role, the system is not fully determinate; likewise under the premise that no component is a Rule — `no_role_not_determinate`, `no_rule_not_determinate`. Three examples: the system of an Element, a Rule and a Role is fully determinate; the system of an Element and a Role and the system of an Element and a Rule are not (`L4_L5_complementarity`).
- The bounds of the definition. A system of one Role and one Rule is fully determinate, and it has no Element — `full_determinacy_does_not_ask_for_an_element`. The three-component example is fully determinate, and its table of references holds no reference at all — `nat_system_is_fully_determinate_with_no_reference_at_all`. The three conditions are independent: in three examples each of them in turn fails while the other two hold — `each_of_the_three_conditions_can_fail_alone`.
- Under the name `L1_provides_identity` the file states the formula $x = x$ for a term of any type; it is proved (`L1_reflexivity`). The summary theorem collects the mutual inverseness of the tables, this formula and the three examples — `err_laws_correspondence_synthesis`.

## Difference from ZFC

In ZFC set theory a structure is a set with relations on it, and the laws of logic belong to the logic on which the theory stands: they are not paired with parts of a structure, and there is no property "full determinacy of a system". Here a system of the model is a finite number of components, each assigned a category (Element, Role or Rule), together with a table of references; the pairing of categories with laws is written as a separate table, and full determinacy is a boolean property computed for every system. The mathematical means are standard: finite tables, case analysis and a boolean check.

## Uniqueness

Score — 3 out of 5, kind — new framing.

New in the corpus: the correspondence of the E/R/R triad with three laws (Elements — L1, Roles — L4, Rules — L5) is written as a formal table; full determinacy of a system receives a definition in the model and an equivalent statement for every system; the file itself marks the bounds of its formulas — another pairing of the same names is just as one-to-one, the definition does without an Element and does not read the references between components, and its three conditions are independent. Which law grounds which category is the argument of the author's paper; for the formalization it is a horizon.

From the classics: reflexivity of equality, mutual inverseness of two finite tables, carrying a boolean definition into a proposition.
