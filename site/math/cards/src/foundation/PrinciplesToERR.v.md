---
file: "src/foundation/PrinciplesToERR.v"
status: audited
title: "Принципы и триада E/R/R: таблицы триады проходят собственную проверку,
  P1 — лемма о ссылках, идущих вниз по уровням"
title_en: "Principles and the E/R/R triad: the tables of the triad pass their
  own check, and P1 is the lemma about references that go down in level"
summary: "Триада E/R/R записана таблицей категорий и ссылок — для описания самой
  триады и для различения. Обе таблицы проходят булеву проверку, таблица Рассела
  — нет. При посылке, что ссылки идут вниз по уровням, P1 даёт: строка не
  ссылается на себя, Правило не ссылается на Правило. Всё без аксиом."
summary_en: "The E/R/R triad is written as a table of categories and references
  — for the triad's own description and for a distinction. Both pass the boolean
  check; Russell's table does not. On the premise that references go down in
  level, P1 gives: no row refers to itself, no Rule refers to a Rule. No
  axioms."
tags: []
key:
  [
    self_application_not_self_membership,
    principles_err_correspondence,
    every_distinction_err_well_formed,
    P1_gives_criterion_conditions,
    err_meta_descends_iff,
    triad_tables_descend_along_some_levels,
    russell_descends_along_no_levels
  ]
uniqueness: { score: 3, kind: new-framing }
audit:
  date: "2026-12-15"
  models: [ "Claude Fable 5.2" ]
  blob: "613a004cfb428846ec6698f8582fc56cda254589"
---

<!-- Строка заголовка в коде: Architecture: principles <-> E/R/R, E/R/R self-well-formedness,
     Разделы — ровно эти заголовки; пустой раздел на сайт не выводится. Стандарт карточки: site/math/README.md -->

## О чём файл

Файл связывает три уже построенные вещи: принцип иерархии P1 (ни один уровень не стоит ниже самого себя), булеву проверку `is_well_formed` для таблиц E/R/R из `ERRWellFormedness.v` и запись различения. Таблица E/R/R — конечный список строк с отношением «строка ссылается на строку»; у каждой строки одна категория: Элемент, Роль или Правило. Проверка требует двух вещей: строка не ссылается на себя, Правило не ссылается на Правило. Вопрос файла: проходит ли триада E/R/R собственную проверку в применении к описанию самой себя и к различению и что о таких таблицах даёт P1.

Ход — две таблицы и одна теорема. Таблица триады (три строки: Правило ссылается на Роль, Роль — на Элемент) и таблица различения (шесть строк: две стороны, две Роли, два Правила) записаны определениями и проходят проверку вычислением; таблица Рассела со ссылкой строки на себя её не проходит. Затем P1 поставлен леммой: при посылке, что всякая ссылка таблицы идёт строго вниз по уровню категории, в таблице нет ссылки строки на себя и нет ссылки Правила на Правило; для обеих таблиц файла эта посылка равносильна порядку «Элемент ниже Роли, Роль ниже Правила», такое назначение уровней существует, а у таблицы Рассела ссылки не идут вниз ни при каком назначении. Все утверждения файла — без аксиом. Вывода триады из принципов в формулах файла нет: шапка называет их связь соответствием. Положение «различение типизируется своей триадой и в систему уровня не вкладывается» — решение текста; для формул файла это горизонт.

## Главное

- Таблица триады — три строки с категориями Элемент, Роль, Правило; Правило ссылается на Роль, Роль — на Элемент — проходит проверку `is_well_formed`: `err_self_well_formed`. Таблица Рассела `russell_system`, в которую вписана ссылка строки на себя, проверку не проходит; оба вычисленных значения стоят рядом в `self_application_not_self_membership`. Уровни в эти формулы не входят. В таблице триады есть строка каждой категории: `err_meta_has_all_three`.
- Три факта стоят конъюнкцией, без посылок: $\neg(l \ll l)$ для всякого уровня $l$ (P1); в таблице триады ни одна строка не ссылается на себя (`no_self_reference`); таблица триады проходит проверку. Шапка файла называет это соответствием принципов и триады; вывод из P1 стоит отдельной теоремой (четвёртый пункт): `principles_err_correspondence`.
- Таблица различения — шесть строк: две стороны (Элементы), две Роли, два Правила; Правила ссылаются на Роли, Роли — на Элементы — проходит проверку: `distinction_err_well_formed`; в ней есть строка каждой категории: `distinction_has_all_three`. Таблица одна на все различения. Для всякого различения $D$ со сторонами $P$ и $N$: первые две строки читаются как $P$ и $N$ (по определению `distinction_content`), а двум строкам-Правилам отвечают $\neg(P \wedge N)$ и $P \vee N$ — поля `exclusive` и `exhaustive` самой записи различения, которые теорема возвращает: `every_distinction_err_well_formed`.
- P1 как лемма. При посылке `references_descend` — всякая ссылка таблицы идёт строго вниз по уровню, который назначение `lvl` даёт категории строки, — в таблице нет ссылки строки на себя и нет ссылки Правила на Правило: это два условия проверки. Утверждение — о всякой таблице и всяком назначении уровней; леммой в доказательстве служит P1: `P1_gives_criterion_conditions`.
- Для таблицы триады и для таблицы различения посылка «ссылки идут вниз» равносильна порядку категорий: уровень Элемента ниже уровня Роли, уровень Роли ниже уровня Правила — `err_meta_descends_iff`, `distinction_meta_descends_iff`. Назначение уровней, при котором ссылки обеих таблиц идут вниз, существует в типе уровней ядра `Level`: `triad_tables_descend_along_some_levels`.
- У таблицы Рассела ссылки не идут вниз ни при каком назначении уровней категориям: `russell_descends_along_no_levels`.

## Разница с ZFC

В ZFC принадлежность множества самому себе исключена аксиомой регулярности, а множество Рассела не возникает, потому что выделение ограничено схемой аксиом: оба запрета опираются на аксиомы. Здесь уровни — индуктивный тип со строгим порядком, и «ни один уровень не стоит ниже самого себя» (P1) — теорема. Она служит леммой утверждения о конечных таблицах: при посылке, что ссылки идут вниз по уровням, строка не ссылается на себя; у таблицы Рассела ссылки не идут вниз ни при каком назначении уровней. Предмет утверждений — таблицы категорий и ссылок, записанные определениями; о принадлежности множеств формулы файла не говорят. Ход по содержанию классический — стратификация теории типов, перенесённая на таблицу E/R/R; все утверждения без аксиом.

## Уникальность

Оценка 3 из 5, вид — новая рамка: известное противопоставление само-применения и само-членства прочитано в строе E/R/R.

Новое в корпусе: триада E/R/R записана таблицей и проходит собственную проверку — в применении к описанию самой триады и к различению; P1 поставлен леммой теоремы о таблицах, а порядок категорий «Элемент ниже Роли, Роль ниже Правила» получен равносильностью для обеих таблиц. Файл сам проводит границу сказанного: связь принципов и триады названа соответствием, и итоговая заметка перечисляет, что держит каждая формула.

Из классики: противопоставление применения схемы к собственному описанию и принадлежности самому себе, а также стратификация как способ исключить самоссылку — теория типов Рассела; таблица с самоссылкой взята из его парадокса. Проверки таблиц — вычисления на конечных таблицах; ядро довода о ссылках — иррефлексивность строгого порядка. Тот же довод с рангами в натуральных числах стоит в `ERRStratification.v`.

## About the file

The file links three things already built: the hierarchy principle P1 (no level stands below itself), the boolean check `is_well_formed` for E/R/R tables from `ERRWellFormedness.v`, and the record of a distinction. An E/R/R table is a finite list of rows with the relation "a row refers to a row"; every row has one category: Element, Role or Rule. The check requires two things: a row does not refer to itself, and a Rule does not refer to a Rule. The question of the file: does the E/R/R triad pass its own check when applied to the description of itself and to a distinction, and what does P1 give about such tables.

The course is two tables and one theorem. The table of the triad (three rows: the Rule refers to the Role, the Role to the Element) and the table of a distinction (six rows: two sides, two Roles, two Rules) are written as definitions and pass the check by computation; Russell's table, with a reference of a row to itself, does not pass it. Then P1 is put as a lemma: with the premise that every reference of a table goes strictly down in the level of the category, the table has no reference of a row to itself and no reference of a Rule to a Rule; for both tables of the file this premise is equivalent to the order "Element below Role, Role below Rule", such an assignment of levels exists, and the references of Russell's table go down under no assignment. All statements of the file are without axioms. The formulas of the file hold no derivation of the triad from the principles: the header calls their link a correspondence. The position "a distinction is typed by its own triad and is not embedded into a system of a level" is a decision of the text; for the formulas of the file it is the horizon.

## Highlights

- The table of the triad — three rows with the categories Element, Role, Rule; the Rule refers to the Role, the Role to the Element — passes the check `is_well_formed`: `err_self_well_formed`. Russell's table `russell_system`, with a reference of a row to itself written in, does not pass the check; the two computed values stand side by side in `self_application_not_self_membership`. Levels do not enter these formulas. The table of the triad has a row of every category: `err_meta_has_all_three`.
- Three facts stand as a conjunction, with no premises: $\neg(l \ll l)$ for every level $l$ (P1); in the table of the triad no row refers to itself (`no_self_reference`); the table of the triad passes the check. The header of the file calls this the correspondence of the principles and the triad; the derivation from P1 stands as a separate theorem (the fourth item): `principles_err_correspondence`.
- The table of a distinction — six rows: two sides (Elements), two Roles, two Rules; the Rules refer to the Roles, the Roles to the Elements — passes the check: `distinction_err_well_formed`; it has a row of every category: `distinction_has_all_three`. The table is one for all distinctions. For every distinction $D$ with the sides $P$ and $N$: the first two rows are read as $P$ and $N$ (by the definition `distinction_content`), and the two Rule rows answer to $\neg(P \wedge N)$ and $P \vee N$ — the fields `exclusive` and `exhaustive` of the record of the distinction itself, which the theorem hands back: `every_distinction_err_well_formed`.
- P1 as the lemma. With the premise `references_descend` — every reference of a table goes strictly down in the level that the assignment `lvl` gives to the category of the row — the table has no reference of a row to itself and no reference of a Rule to a Rule: these are the two conditions of the check. The statement is about every table and every assignment of levels; the lemma in the proof is P1: `P1_gives_criterion_conditions`.
- For the table of the triad and for the table of a distinction the premise "the references go down" is equivalent to the order of the categories: the level of Element is below the level of Role, the level of Role is below the level of Rule — `err_meta_descends_iff`, `distinction_meta_descends_iff`. An assignment of levels under which the references of both tables go down exists in the type of levels of the core `Level`: `triad_tables_descend_along_some_levels`.
- The references of Russell's table go down under no assignment of levels to the categories: `russell_descends_along_no_levels`.

## Difference from ZFC

In ZFC the membership of a set in itself is excluded by the axiom of regularity, and Russell's set does not arise because separation is restricted by an axiom schema: both bans rest on axioms. Here the levels are an inductive type with a strict order, and "no level stands below itself" (P1) is a theorem. It serves as the lemma of a statement about finite tables: with the premise that the references go down in level, a row does not refer to itself; the references of Russell's table go down under no assignment of levels. The subject of the statements is tables of categories and references written as definitions; the formulas of the file say nothing about the membership of sets. The course is classical in content — the stratification of type theory carried over to an E/R/R table; all statements are without axioms.

## Uniqueness

Score 3 of 5, kind — new framing: the known contrast between self-application and self-membership read in the E/R/R order.

New in the corpus: the E/R/R triad is written as a table and passes its own check — applied to the description of the triad itself and to a distinction; P1 is put as the lemma of a theorem about tables, and the order of the categories "Element below Role, Role below Rule" is obtained as an equivalence for both tables. The file itself draws the boundary of what is said: the link between the principles and the triad is called a correspondence, and the closing note lists what every formula holds.

From the classics: the contrast between applying a scheme to its own description and membership in oneself, and stratification as a way to exclude self-reference — Russell's type theory; the table with a self-reference is taken from his paradox. The checks of the tables are computations on finite tables; the core of the argument about references is the irreflexivity of a strict order. The same argument with ranks in the natural numbers stands in `ERRStratification.v`.
