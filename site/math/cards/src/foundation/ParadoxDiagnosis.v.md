---
file: "src/foundation/ParadoxDiagnosis.v"
status: audited
title: "Таблицы парадоксов в модели E/R/R: проверка правильной построенности
  отвечает «нет» на каждой; виды нарушения и исторические ответы записаны по
  тексту"
title_en: "Paradox tables in the E/R/R model: the well-formedness check rejects
  each one; the kinds of violation and the historical responses are written down
  after the text"
summary: "Пяти именам парадоксов (Рассел, Лжец, Греллинг, Кантор, Бурали-Форти)
  сопоставлены три таблицы модели E/R/R. В каждой компонент ссылается на себя, и
  булева проверка правильной построенности отвечает «нет». Вид нарушения и
  исторический ответ записаны таблицами по тексту. Всё без аксиом."
summary_en: "Five paradox names (Russell, Liar, Grelling, Cantor, Burali-Forti)
  are given three tables of the E/R/R model. In each a component refers to
  itself, and the boolean well-formedness check rejects it. The kind of
  violation and the historical response are lookup tables written after the
  text. No axioms."
tags: []
key:
  [
    all_paradoxes_ill_formed,
    well_formed_paradox_free,
    russell_violation,
    paradox_diagnosis_synthesis
  ]
uniqueness: { score: 2, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "3e91e59b046d98fb8fb09053522b5de63dd6b6b3"
---

<!-- Строка заголовка в коде: Paradox tables of the E/R/R model fail the criterion (diagnosis: the text)
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл записывает в формальной модели таблицу парадоксов из двух статей автора — о законе порядка и о рамке E/R/R: Рассел, Лжец, Греллинг, Кантор, Бурали-Форти. Модель взята из файла `ERRWellFormedness.v`: система — конечное число пронумерованных компонентов, каждому назначена одна категория (Элемент, Роль или Правило), и таблица ссылок между компонентами. Критерий правильной построенности `is_well_formed` — булева проверка двух условий: ни один компонент не ссылается на себя и ни одно Правило не ссылается на Правило. Чтение, которому служит файл: таблица парадокса критерий не проходит.

Ход файла — вычисление и две таблицы соответствия. Каждому из пяти имён определение `paradox_system` даёт таблицу модели; таблиц три: Кантору дана таблица Рассела, Бурали-Форти — таблица Греллинга. Таблицы записаны рукой в `ERRWellFormedness.v`, и в каждой ссылка компонента с номером 0 на себя вписана при записи. Проверка на каждой таблице даёт «нет»; отсюда следствие: таблица, на которой проверка даёт «да», отлична от каждой из таблиц парадоксов. Вид нарушения («Элемент есть Правило» и другие) и исторический ответ (теория типов, иерархия Тарского и другие) записаны по тексту двумя таблицами соответствия на пяти именах; утверждений, которые связывали бы их с таблицами модели, в файле нет, и столбец «нарушение уровня» из таблицы шапки формул не имеет. Диагноз «смешение категорий» принадлежит тексту статей: в записи модели у компонента одна категория. Все утверждения — без аксиом.

## Главное

- На таблице каждого из пяти имён парадоксов проверка правильной построенности даёт «нет»: `all_paradoxes_ill_formed`. Доказательство — вычисление по пяти случаям, без аксиом.
- Пяти именам отвечают три таблицы: определение `paradox_system` даёт Расселу, Лжецу и Греллингу свои таблицы (`russell_system`, `liar_system`, `grelling_system`), Кантору — таблицу Рассела, Бурали-Форти — таблицу Греллинга. Пять отдельных лемм — `russell_is_ill_formed`, `liar_is_ill_formed`, `grelling_is_ill_formed`, `cantor_is_ill_formed`, `buraliforti_is_ill_formed` — содержат три вычисления: четвёртая повторяет первую, пятая — третью.
- Откуда ответ «нет». В каждой из трёх таблиц компонент с номером 0 ссылается на себя: эта ссылка вписана при записи таблицы, а первое условие критерия, `no_self_reference`, есть отсутствие ссылки компонента на себя. Категории компонентов это условие не читает. Утверждение о ссылке на себя в таблице каждого имени стоит в соседнем файле `ERRStratification.v`: `paradox_tables_self_referential`.
- При посылке, что проверка на таблице $S$ даёт «да», таблица $S$ отлична от таблицы каждого из пяти имён: `well_formed_paradox_free`. Формула сравнивает таблицы целиком: таблица с ответом «да» отлична от таблицы с ответом «нет». Утверждение о свойстве — таблица, в которой каждая ссылка идёт строго вниз по рангу категорий, свободна от циклов ссылок любой длины — стоит в `ERRStratification.v`: `stratified_no_reference_cycle`.
- Вид нарушения и исторический ответ записаны двумя таблицами соответствия на пяти именах — `paradox_violation` и `paradox_solution`. Три строки первой таблицы вынесены в леммы, верные по определению: Рассел — «Элемент есть Правило», Лжец — «применение к себе», Греллинг — «Правило есть Элемент» (`russell_violation`, `liar_violation`, `grelling_violation`). Утверждений, связывающих эти таблицы с `paradox_system`, в файле нет; о `paradox_solution` утверждений нет.
- Сводная теорема собирает пять членов: ответ «нет» на таблице каждого имени, отличие таблицы с ответом «да» от таблиц парадоксов и три строки таблицы соответствия — `paradox_diagnosis_synthesis`.

## Разница с ZFC

В привычном изложении оснований каждый из пяти парадоксов — вывод противоречия в наивной теории множеств или в семантике языка, и у каждого свой ответ: теория типов Рассела, иерархия языков Тарского, в ZFC — схема выделения, при которой множества всех множеств и множества всех ординалов нет. Здесь вывод противоречия не записан: парадокс представлен конечной таблицей компонентов, категорий и ссылок, и одна булева проверка отвечает на всех таблицах; исторические ответы вошли в файл именами в таблице соответствия. Математические средства стандартные: конечные таблицы, перебор случаев, вычисление.

## Уникальность

Оценка 2 из 5, вид — новая рамка: непривычная формализация известного материала.

Новое в корпусе: таблица пяти парадоксов из статей автора записана в формальной модели — каждому имени сопоставлена таблица компонентов, категорий и ссылок, и одна булева проверка отвечает «нет» на всех. Файл сам называет границы своих формул: три таблицы на пять имён; ссылка компонента на себя вписана при записи таблиц; таблицы соответствия с таблицами модели формулами не связаны; диагноз «смешение категорий» — слово текста.

Из классики: сами парадоксы и ответы на них — теория типов, иерархия Тарского, стратификация типов, отсутствие универсального множества, собственные классы — стандартное изложение оснований математики. Ответ «нет» получен вычислением на малых таблицах, по построению.

## About the file

The file writes down, in a formal model, the table of paradoxes from two papers of the author — on the law of order and on the E/R/R framework: Russell, the Liar, Grelling, Cantor, Burali-Forti. The model comes from the file `ERRWellFormedness.v`: a system is a finite number of numbered components, each assigned one category (Element, Role or Rule), and a table of references between the components. The well-formedness criterion `is_well_formed` is a boolean check of two conditions: no component refers to itself, and no Rule refers to a Rule. The reading the file serves: the table of a paradox fails the criterion.

The course of the file is a computation and two lookup tables. To each of the five names the definition `paradox_system` gives a table of the model; there are three tables: Cantor is given the table of Russell, Burali-Forti the table of Grelling. The tables are written by hand in `ERRWellFormedness.v`, and in each the reference of component number 0 to itself is written in. The check gives "no" on each table; hence the consequence: a table on which the check gives "yes" differs from each of the paradox tables. The kind of violation ("an Element is a Rule" and others) and the historical response (type theory, the Tarski hierarchy and others) are written down after the text as two lookup tables on the five names; the file has no statements that would link them to the tables of the model, and the column "level violation" of the header table has no formulas. The diagnosis "confusion of categories" belongs to the text of the papers: in the record of the model a component has one category. All statements are without axioms.

## Highlights

- On the table of each of the five paradox names the well-formedness check gives "no": `all_paradoxes_ill_formed`. The proof is a computation over five cases, without axioms.
- Three tables answer to the five names: the definition `paradox_system` gives Russell, the Liar and Grelling their own tables (`russell_system`, `liar_system`, `grelling_system`), Cantor the table of Russell, Burali-Forti the table of Grelling. The five separate lemmas — `russell_is_ill_formed`, `liar_is_ill_formed`, `grelling_is_ill_formed`, `cantor_is_ill_formed`, `buraliforti_is_ill_formed` — contain three computations: the fourth repeats the first, the fifth repeats the third.
- Where the answer "no" comes from. In each of the three tables component number 0 refers to itself: this reference is written in when the table is written, and the first condition of the criterion, `no_self_reference`, is the absence of a reference of a component to itself. This condition does not read the categories of the components. The statement about the self-reference in the table of each name stands in the neighbouring file `ERRStratification.v`: `paradox_tables_self_referential`.
- With the premise that the check on a table $S$ gives "yes", the table $S$ differs from the table of each of the five names: `well_formed_paradox_free`. The formula compares whole tables: a table with the answer "yes" differs from a table with the answer "no". The statement about the property — a table in which every reference goes strictly down in the rank of categories is free of reference cycles of any length — stands in `ERRStratification.v`: `stratified_no_reference_cycle`.
- The kind of violation and the historical response are written down as two lookup tables on the five names — `paradox_violation` and `paradox_solution`. Three rows of the first table are set out as lemmas true by definition: Russell — "an Element is a Rule", the Liar — "self-application", Grelling — "a Rule is an Element" (`russell_violation`, `liar_violation`, `grelling_violation`). The file has no statements linking these tables to `paradox_system`; there are no statements about `paradox_solution`.
- The summary theorem collects five members: the answer "no" on the table of each name, the difference of a table with the answer "yes" from the paradox tables, and three rows of the lookup table — `paradox_diagnosis_synthesis`.

## Difference from ZFC

In the usual exposition of foundations each of the five paradoxes is a derivation of a contradiction in naive set theory or in the semantics of a language, and each has its own response: Russell's type theory, Tarski's hierarchy of languages, in ZFC — the separation schema, under which there is no set of all sets and no set of all ordinals. Here the derivation of a contradiction is not written down: a paradox is represented by a finite table of components, categories and references, and one boolean check answers on all the tables; the historical responses enter the file as names in a lookup table. The mathematical means are standard: finite tables, case analysis, computation.

## Uniqueness

Score 2 of 5, kind — new framing: an unusual formalization of known material.

New in the corpus: the table of five paradoxes from the author's papers is written down in a formal model — each name is given a table of components, categories and references, and one boolean check answers "no" on all of them. The file itself names the bounds of its formulas: three tables for five names; the reference of a component to itself is written in when the tables are written; the lookup tables are not linked to the tables of the model by formulas; the diagnosis "confusion of categories" is the word of the text.

From the classics: the paradoxes themselves and the responses to them — type theory, the Tarski hierarchy, type stratification, the absence of a universal set, proper classes — are the standard exposition of the foundations of mathematics. The answer "no" is obtained by computation on small tables, by construction.
