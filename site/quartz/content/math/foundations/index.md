---
title: "Основания математики"
description: "Направление раздела «Математика»: Логика, Онтология математики, Конечная актуальность и граница финитизации, Теория множеств, Конструктивная математика и иерархии, Формализация и теория типов."
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

Направление раздела [[math/index|«Математика»]]: 6 тем, 51 подтема. Подтемы собраны из глав тома 00, I.1–I.7, II.2, IV.1, IV.5, IV.6, X.1–X.6, XVIII.1–XVIII.3, XVIII.5, XIX.6, XX.1, XX.2, XX.4–XX.6; у каждой — места в томе и файлы формализации, на которые эти места ссылаются.

<nav class="mc-toc" data-mc-toc aria-label="Разделы страницы"><div class="mc-toc-in"><a href="#логика" data-router-ignore data-no-popover="true">Логика</a><a href="#онтология-математики" data-router-ignore data-no-popover="true">Онтология математики</a><a href="#конечная-актуальность-и-граница-финитизации" data-router-ignore data-no-popover="true">Конечная актуальность и граница финитизации</a><a href="#теория-множеств" data-router-ignore data-no-popover="true">Теория множеств</a><a href="#конструктивная-математика-и-иерархии" data-router-ignore data-no-popover="true">Конструктивная математика и иерархии</a><a href="#формализация-и-теория-типов" data-router-ignore data-no-popover="true">Формализация и теория типов</a><a href="#как-собрано-направление" data-router-ignore data-no-popover="true">Как собрано направление</a></div></nav>

## Логика

**[Текст темы →](<math/foundations/logic.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Проблема начала и положение A \= ∃](<math/foundations/logic.md#проблема-начала-и-положение-a-->)** | **I.1** [Проблема начала](<math/Том Математика/01 Перво-различие и законы логики/01 Первоначало A = ∃.md#проблема-начала>) · [Положение A \= ∃: содержательное обсуждение](<math/Том Математика/01 Перво-различие и законы логики/01 Первоначало A = ∃.md#положение-a--exists-содержательное-обсуждение>) | — |
| **[Граница формализации первоначала](<math/foundations/logic.md#граница-формализации-первоначала>)** | **I.1** [Граница формализации](<math/Том Математика/01 Перво-различие и законы логики/01 Первоначало A = ∃.md#граница-формализации>) · [Что делать с границей: переход к акту различения](<math/Том Математика/01 Перво-различие и законы логики/01 Первоначало A = ∃.md#что-делать-с-границей-переход-к-акту-различения>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/DistinctionCoDefinition.v.md\|DistinctionCoDefinition.v]], [[math/db/src/LevelForgetFunctor.v.md\|LevelForgetFunctor.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[Акт различения и его четыре момента](<math/foundations/logic.md#акт-различения-и-его-четыре-момента>)** | **I.2** [От «есть» к «различено»](<math/Том Математика/01 Перво-различие и законы логики/02 Акт различия запись Distinction.md#от-есть-к-различено>) · [Структура акта различения](<math/Том Математика/01 Перво-различие и законы логики/02 Акт различия запись Distinction.md#структура-акта-различения>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Запись Distinction в Rocq и её минимальность](<math/foundations/logic.md#запись-distinction-в-rocq-и-её-минимальность>)** | **I.2** [Формализация в Rocq: запись Record Distinction](<math/Том Математика/01 Перво-различие и законы логики/02 Акт различия запись Distinction.md#формализация-в-rocq-запись-record-distinction>) · [Конструкция distinction\_of: построение различия из пропозиции](<math/Том Математика/01 Перво-различие и законы логики/02 Акт различия запись Distinction.md#конструкция-distinction_of-построение-различия-из-пропозиции>) · [Минимальность записи: можно ли убрать одно из четырёх полей?](<math/Том Математика/01 Перво-различие и законы логики/02 Акт различия запись Distinction.md#минимальность-записи-можно-ли-убрать-одно-из-четырёх-полей>) | [[math/db/src/CauchyReal.v.md\|CauchyReal.v]], [[math/db/src/foundation/BinarityVsTotality.v.md\|BinarityVsTotality.v]], [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/DistinctionCoDefinition.v.md\|DistinctionCoDefinition.v]], [[math/db/src/foundation/TotalityNow.v.md\|TotalityNow.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]], [[math/db/src/stdlib/GroupTheory.v.md\|GroupTheory.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/logic\|ещё 1]] |
| **[Prop или bool — логический реализм](<math/foundations/logic.md#prop-или-bool--логический-реализм>)** | **I.2** [Почему Prop, а не bool: позиция логического реализма](<math/Том Математика/01 Перво-различие и законы логики/02 Акт различия запись Distinction.md#почему-prop-а-не-bool-позиция-логического-реализма>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/DistinctionCoDefinition.v.md\|DistinctionCoDefinition.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]] |
| **[Со-определение A и ¬A](<math/foundations/logic.md#со-определение-a-и-a>)** | **I.2** [Со-определение положительного и отрицательного](<math/Том Математика/01 Перво-различие и законы логики/02 Акт различия запись Distinction.md#со-определение-положительного-и-отрицательного>); **I.5** [Различие против разделения](<math/Том Математика/01 Перво-различие и законы логики/05 Со-определение A и ¬ A.md#различие-против-разделения>) · [Формальное выражение со-определения](<math/Том Математика/01 Перво-различие и законы логики/05 Со-определение A и ¬ A.md#формальное-выражение-со-определения>) · [Невозможность односторонней Distinction](<math/Том Математика/01 Перво-различие и законы логики/05 Со-определение A и ¬ A.md#невозможность-односторонней-distinction>) · [Параллели и предвосхищения](<math/Том Математика/01 Перво-различие и законы логики/05 Со-определение A и ¬ A.md#параллели-и-предвосхищения>) · [Две методологические установки](<math/Том Математика/01 Перво-различие и законы логики/05 Со-определение A и ¬ A.md#две-методологические-установки>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/DistinctionCoDefinition.v.md\|DistinctionCoDefinition.v]], [[math/db/src/foundation/LawsFromDistinction.v.md\|LawsFromDistinction.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[Отрицание — операция или аспект](<math/foundations/logic.md#отрицание--операция-или-аспект>)** | **I.5** [Отрицание: операция или аспект](<math/Том Математика/01 Перво-различие и законы логики/05 Со-определение A и ¬ A.md#отрицание-операция-или-аспект>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/DistinctionCoDefinition.v.md\|DistinctionCoDefinition.v]], [[math/db/src/foundation/ERRFromDistinction.v.md\|ERRFromDistinction.v]] |
| **[Пять законов логики как теоремы](<math/foundations/logic.md#пять-законов-логики-как-теоремы>)** | **I.3** [От структуры к теоремам: постановка задачи](<math/Том Математика/01 Перво-различие и законы логики/03 Вывод законов логики из Distinction.md#от-структуры-к-теоремам-постановка-задачи>) · [Объединяющие теоремы](<math/Том Математика/01 Перво-различие и законы логики/03 Вывод законов логики из Distinction.md#объединяющие-теоремы>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/DistinctionCoDefinition.v.md\|DistinctionCoDefinition.v]], [[math/db/src/foundation/LawsFromDistinction.v.md\|LawsFromDistinction.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Закон тождества (L1)](<math/foundations/logic.md#закон-тождества-l1>)** | **I.3** [Закон Тождества (L1)](<math/Том Математика/01 Перво-различие и законы логики/03 Вывод законов логики из Distinction.md#закон-тождества-l1>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/LawsFromDistinction.v.md\|LawsFromDistinction.v]] |
| **[Закон непротиворечия (L2)](<math/foundations/logic.md#закон-непротиворечия-l2>)** | **I.3** [Закон Непротиворечия (L2)](<math/Том Математика/01 Перво-различие и законы логики/03 Вывод законов логики из Distinction.md#закон-непротиворечия-l2>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/LawsFromDistinction.v.md\|LawsFromDistinction.v]] |
| **[Закон исключённого третьего (L3) и аксиома classic](<math/foundations/logic.md#закон-исключённого-третьего-l3-и-аксиома-classic>)** | **I.3** [Закон Исключённого Третьего (L3)](<math/Том Математика/01 Перво-различие и законы логики/03 Вывод законов логики из Distinction.md#закон-исключённого-третьего-l3>); **I.6** [classic: техническое свидетельство L3 в CIC](<math/Том Математика/01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса.md#classic-техническое-свидетельство-l3-в-cic>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/DistinctionCoDefinition.v.md\|DistinctionCoDefinition.v]], [[math/db/src/foundation/LawsFromDistinction.v.md\|LawsFromDistinction.v]], [[math/db/src/settheory/BorelDeterminacy.v.md\|BorelDeterminacy.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[Закон достаточного основания (L4) и L4\_witness](<math/foundations/logic.md#закон-достаточного-основания-l4-и-l4_witness>)** | **I.3** [Закон Достаточного Основания (L4)](<math/Том Математика/01 Перво-различие и законы логики/03 Вывод законов логики из Distinction.md#закон-достаточного-основания-l4>); **I.6** [L4\_witness: техническое свидетельство L4 в CIC](<math/Том Математика/01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса.md#l4_witness-техническое-свидетельство-l4-в-cic>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/LawsFromDistinction.v.md\|LawsFromDistinction.v]], [[math/db/src/foundation/MetaPairStrength.v.md\|MetaPairStrength.v]], [[math/db/src/settheory/ChoicePriceMap.v.md\|ChoicePriceMap.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[Закон порядка (L5)](<math/foundations/logic.md#закон-порядка-l5>)** | **I.3** [Закон Порядка (L5)](<math/Том Математика/01 Перво-различие и законы логики/03 Вывод законов логики из Distinction.md#закон-порядка-l5>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/GroundedOrderedStructure.v.md\|GroundedOrderedStructure.v]], [[math/db/src/foundation/L5_as_Theorem.v.md\|L5_as_Theorem.v]], [[math/db/src/foundation/LawsFromDistinction.v.md\|LawsFromDistinction.v]], [[math/db/src/foundation/MetaPairStrength.v.md\|MetaPairStrength.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Парадоксы — ошибки построения](<math/foundations/logic.md#парадоксы--ошибки-построения>)** | **I.4** [Парадоксы как смешение E/R/R-категорий](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#парадоксы-как-смешение-err-категорий>); **X.1** [Правило уровней и беспарадоксальность по построению](<math/Том Математика/10 Теория множеств без аксиомы выбора/01 Множество как Система, а не объект.md#правило-уровней-и-беспарадоксальность-по-построению>) · [Парадоксы как категориальные ошибки](<math/Том Математика/10 Теория множеств без аксиомы выбора/01 Множество как Система, а не объект.md#парадоксы-как-категориальные-ошибки>) | [[math/db/src/cs/RussellViaLawvere.v.md\|RussellViaLawvere.v]], [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/ERRActualization.v.md\|ERRActualization.v]], [[math/db/src/foundation/ERRBeingAndStatus.v.md\|ERRBeingAndStatus.v]], [[math/db/src/foundation/ERRGrandTour.v.md\|ERRGrandTour.v]], [[math/db/src/foundation/ERRStratification.v.md\|ERRStratification.v]], [[math/db/src/foundation/ERRSubobjectClassifier.v.md\|ERRSubobjectClassifier.v]], [[math/db/src/foundation/ERRWellFormedness.v.md\|ERRWellFormedness.v]], [[math/db/logic\|ещё 9]] |

Все файлы темы, к которым её относит том, — в [[math/db/logic|базе формализации]].

## Онтология математики

**[Текст темы →](<math/foundations/math-ontology.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Элементы, роли, правила (E/R/R)](<math/foundations/math-ontology.md#элементы-роли-правила-err>)** | **I.4** [Три аспекта подробно](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#три-аспекта-подробно>) · [Двухслойность Rules: универсальное и конкретное](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#двухслойность-rules-универсальное-и-конкретное>) | [[math/db/src/FormationRules.v.md\|FormationRules.v]], [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/PrinciplesFromLawsDerived.v.md\|PrinciplesFromLawsDerived.v]], [[math/db/src/Judgments.v.md\|Judgments.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[Принципы P1–P4](<math/foundations/math-ontology.md#принципы-p1p4>)** | **I.4** [Четыре принципа](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#четыре-принципа>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/PrinciplesFromLaws.v.md\|PrinciplesFromLaws.v]], [[math/db/src/foundation/PrinciplesFromLawsDerived.v.md\|PrinciplesFromLawsDerived.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Иерархия уровней и порождающий порядок](<math/foundations/math-ontology.md#иерархия-уровней-и-порождающий-порядок>)** | **I.4** [Асимметрия и порождающий порядок](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#асимметрия-и-порождающий-порядок>) · [Иерархия уровней](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#иерархия-уровней>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/LawsFromDistinction.v.md\|LawsFromDistinction.v]], [[math/db/src/foundation/MetaPairStrength.v.md\|MetaPairStrength.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Мета-система и самоприменение E/R/R](<math/foundations/math-ontology.md#мета-система-и-самоприменение-err>)** | **I.4** [Мета-система: Абсолют](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#мета-система-абсолют>) · [Самоприменение E/R/R](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#самоприменение-err>) · [Применение к Distinction](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#применение-к-distinction>) · [Применение к distinction\_of](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md#применение-к-distinction_of>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/ERRFromDistinction.v.md\|ERRFromDistinction.v]], [[math/db/src/foundation/ERRStratification.v.md\|ERRStratification.v]], [[math/db/src/foundation/ERRWellFormedness.v.md\|ERRWellFormedness.v]], [[math/db/src/foundation/PrinciplesToERR.v.md\|PrinciplesToERR.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Статус, роль и передача статуса](<math/foundations/math-ontology.md#статус-роль-и-передача-статуса>)** | **I.6** [Статус, роль, передача: механизм через E/R/R](<math/Том Математика/01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса.md#статус-роль-передача-механизм-через-err>) | [[math/db/src/CoinductiveSystems.v.md\|CoinductiveSystems.v]], [[math/db/src/FormationRules.v.md\|FormationRules.v]], [[math/db/src/foundation/P4_Eliminates_AC.v.md\|P4_Eliminates_AC.v]], [[math/db/src/foundation/P4ProhibitsAC.v.md\|P4ProhibitsAC.v]], [[math/db/src/foundation/StatusMechanism.v.md\|StatusMechanism.v]], [[math/db/src/L5Resolution.v.md\|L5Resolution.v]] |
| **[Статус математических объектов](<math/foundations/math-ontology.md#статус-математических-объектов>)** | **00** [Минимальный онтологический фрагмент](<math/Том Математика/00 Методологическое введение.md#минимальный-онтологический-фрагмент>) · [Статус математических объектов](<math/Том Математика/00 Методологическое введение.md#статус-математических-объектов>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]] |
| **[Онтологические позиции тома](<math/foundations/math-ontology.md#онтологические-позиции-тома>)** | **I.7** [Онтологические позиции тома](<math/Том Математика/01 Перво-различие и законы логики/07 Онтологическое ядро сквозные мотивы.md#онтологические-позиции-тома>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/DistinctionCoDefinition.v.md\|DistinctionCoDefinition.v]], [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/settheory/ListModes.v.md\|ListModes.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/math-ontology|базе формализации]].

## Конечная актуальность и граница финитизации

**[Текст темы →](<math/foundations/finite-actuality.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[P4 — бесконечность как процесс](<math/foundations/finite-actuality.md#p4--бесконечность-как-процесс>)** | **IV.1** [Принцип конечной актуальности](<math/Том Математика/04 Процессные действительные числа/01 P4 бесконечность как процесс.md#принцип-конечной-актуальности>) · [Точная формулировка и формальный статус](<math/Том Математика/04 Процессные действительные числа/01 P4 бесконечность как процесс.md#точная-формулировка-и-формальный-статус>) · [Откуда берётся P4](<math/Том Математика/04 Процессные действительные числа/01 P4 бесконечность как процесс.md#откуда-берётся-p4>) · [Где P4 уже работал](<math/Том Математика/04 Процессные действительные числа/01 P4 бесконечность как процесс.md#где-p4-уже-работал>) · [Мост к построению процесса](<math/Том Математика/04 Процессные действительные числа/01 P4 бесконечность как процесс.md#мост-к-построению-процесса>) | [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/foundation/RecordingIsBedrock.v.md\|RecordingIsBedrock.v]], [[math/db/src/process/ProcessAxiomAudit.v.md\|ProcessAxiomAudit.v]], [[math/db/src/process/ProcessBW.v.md\|ProcessBW.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessFourPrinciples.v.md\|ProcessFourPrinciples.v]], [[math/db/src/settheory/ChoicePriceMap.v.md\|ChoicePriceMap.v]], [[math/db/src/Sqrt2Processes.v.md\|Sqrt2Processes.v]], [[math/db/finite-actuality\|ещё 1]] |
| **[Бесконечность натурального ряда как схема](<math/foundations/finite-actuality.md#бесконечность-натурального-ряда-как-схема>)** | **II.2** [P4 и бесконечность](<math/Том Математика/02 Натуральные числа/02 Счёт как длина списка различий.md#p4-и-бесконечность>) | [[math/db/src/foundation/CountingStages.v.md\|CountingStages.v]], [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessEquivLimit.v.md\|ProcessEquivLimit.v]] |
| **[P4 и классические аксиомы](<math/foundations/finite-actuality.md#p4-и-классические-аксиомы>)** | **IV.1** [P4 и классические аксиомы](<math/Том Математика/04 Процессные действительные числа/01 P4 бесконечность как процесс.md#p4-и-классические-аксиомы>) · [Что P4 оставляет](<math/Том Математика/04 Процессные действительные числа/01 P4 бесконечность как процесс.md#что-p4-оставляет>) | [[math/db/src/foundation/P4_Eliminates_AC.v.md\|P4_Eliminates_AC.v]], [[math/db/src/foundation/P4_Eliminates_ATR.v.md\|P4_Eliminates_ATR.v]], [[math/db/src/foundation/P4_Eliminates_Infinity.v.md\|P4_Eliminates_Infinity.v]], [[math/db/src/foundation/P4_Eliminates_Pi11.v.md\|P4_Eliminates_Pi11.v]], [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/foundation/P4ProhibitionSynthesis.v.md\|P4ProhibitionSynthesis.v]], [[math/db/src/foundation/P4ProhibitsAC.v.md\|P4ProhibitsAC.v]], [[math/db/src/foundation/P4ProhibitsImpredicative.v.md\|P4ProhibitsImpredicative.v]] |
| **[P4 и интуиционизм Брауэра](<math/foundations/finite-actuality.md#p4-и-интуиционизм-брауэра>)** | **IV.1** [P4 и интуиционизм Брауэра](<math/Том Математика/04 Процессные действительные числа/01 P4 бесконечность как процесс.md#p4-и-интуиционизм-брауэра>) | [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[P4 как фильтр — сила деривации](<math/foundations/finite-actuality.md#p4-как-фильтр--сила-деривации>)** | **IV.6** [P4 как фильтр](<math/Том Математика/04 Процессные действительные числа/06 P4 как фильтр.md>) (вся глава) | [[math/db/src/analysis/Sqrt2Irrational.v.md\|Sqrt2Irrational.v]], [[math/db/src/Countability_Q.v.md\|Countability_Q.v]], [[math/db/src/CountabilityQValues.v.md\|CountabilityQValues.v]], [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessAxiomAudit.v.md\|ProcessAxiomAudit.v]], [[math/db/src/process/ProcessBinReal.v.md\|ProcessBinReal.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/finite-actuality\|ещё 10]] |
| **[Граница финитизации — завершающийся процесс и его роль-предел](<math/foundations/finite-actuality.md#граница-финитизации--завершающийся-процесс-и-его-роль-предел>)** | **XX.1** [Завершающийся процесс и его предел-роль](<math/Том Математика/20 Заключительный синтез/01 Граница финитизации.md#завершающийся-процесс-и-его-предел-роль>) · [Одна граница — много областей](<math/Том Математика/20 Заключительный синтез/01 Граница финитизации.md#одна-граница--много-областей>) · [Граница финитизации есть граница конструктивности](<math/Том Математика/20 Заключительный синтез/01 Граница финитизации.md#граница-финитизации-есть-граница-конструктивности>) | — |
| **[Финитизация без обрезания](<math/foundations/finite-actuality.md#финитизация-без-обрезания>)** | **XX.2** [Финитизация без обрезания](<math/Том Математика/20 Заключительный синтез/02 Финитизация без обрезания.md>) (вся глава) | — |
| **[Строить, держать как леса, называть](<math/foundations/finite-actuality.md#строить-держать-как-леса-называть>)** | **XX.4** [Построить или назвать](<math/Том Математика/20 Заключительный синтез/04 Построить или назвать.md>) (вся глава) | [[math/db/src/foundation/ZFCAxiomLedger.v.md\|ZFCAxiomLedger.v]] |
| **[Процессное прочтение математики — объект становится процессом](<math/foundations/finite-actuality.md#процессное-прочтение-математики--объект-становится-процессом>)** | **XX.5** [Карта тома: всё — процесс](<math/Том Математика/20 Заключительный синтез/05 Карта Тома II всё — процесс.md>) (вся глава) | — |
| **[Три регистра — доказано, наблюдение, горизонт](<math/foundations/finite-actuality.md#три-регистра--доказано-наблюдение-горизонт>)** | **XX.6** [Что доказано, что наблюдение, что горизонт](<math/Том Математика/20 Заключительный синтез/06 Что доказано, что наблюдение, что горизонт.md>) (вся глава) | [[math/db/src/ShrinkingIntervals_ERR.v.md\|ShrinkingIntervals_ERR.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/finite-actuality|базе формализации]].

## Теория множеств

**[Текст темы →](<math/foundations/set-theory.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Множество как режим рассмотрения списка](<math/foundations/set-theory.md#множество-как-режим-рассмотрения-списка>)** | **I.7** [Множества как режим рассмотрения списка](<math/Том Математика/01 Перво-различие и законы логики/07 Онтологическое ядро сквозные мотивы.md#множества-как-режим-рассмотрения-списка>) · [Множества как режим](<math/Том Математика/01 Перво-различие и законы логики/07 Онтологическое ядро сквозные мотивы.md#множества-как-режим>); **II.2** [Список как форма множественности](<math/Том Математика/02 Натуральные числа/02 Счёт как длина списка различий.md#список-как-форма-множественности>) | [[math/db/src/foundation/TransfiniteInductionLevel.v.md\|TransfiniteInductionLevel.v]], [[math/db/src/settheory/ListModes.v.md\|ListModes.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Множество как система; принадлежность как роль](<math/foundations/set-theory.md#множество-как-система-принадлежность-как-роль>)** | **X.1** [Множество как Система; принадлежность как роль](<math/Том Математика/10 Теория множеств без аксиомы выбора/01 Множество как Система, а не объект.md#множество-как-система-принадлежность-как-роль>) | [[math/db/src/L5Resolution.v.md\|L5Resolution.v]], [[math/db/src/settheory/ListModes.v.md\|ListModes.v]], [[math/db/src/stdlib/TSet.v.md\|TSet.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Счётность как правило-обход](<math/foundations/set-theory.md#счётность-как-правило-обход>)** | **X.2** [Счётность как правило-обход (конструктивно)](<math/Том Математика/10 Теория множеств без аксиомы выбора/02 Счётность конструктивна; несчётность — правило о процессах.md#счётность-как-правило-обход-конструктивно>) | [[math/db/src/Countability_Q.v.md\|Countability_Q.v]] |
| **[Диагональ и несчётность](<math/foundations/set-theory.md#диагональ-и-несчётность>)** | **X.2** [Диагональ как правило различения](<math/Том Математика/10 Теория множеств без аксиомы выбора/02 Счётность конструктивна; несчётность — правило о процессах.md#диагональ-как-правило-различения>) · [Несчётность как правило о процессах](<math/Том Математика/10 Теория множеств без аксиомы выбора/02 Счётность конструктивна; несчётность — правило о процессах.md#несчётность-как-правило-о-процессах>) | [[math/db/src/ProcessDiagonal.v.md\|ProcessDiagonal.v]], [[math/db/src/ShrinkingIntervals_ERR.v.md\|ShrinkingIntervals_ERR.v]], [[math/db/src/UnitIntervalUncountableGeneral.v.md\|UnitIntervalUncountableGeneral.v]] |
| **[Сравнение мощностей и теорема Шрёдера–Бернштейна](<math/foundations/set-theory.md#сравнение-мощностей-и-теорема-шрёдерабернштейна>)** | **X.3** [Сравнение как роль; инъекция как правило-предпорядок](<math/Том Математика/10 Теория множеств без аксиомы выбора/03 Сравнение мощностей без выбора Шрёдер–Бернштейн и теорема Кантора.md#сравнение-как-роль-инъекция-как-правило-предпорядок>) · [Шрёдер–Бернштейн без выбора](<math/Том Математика/10 Теория множеств без аксиомы выбора/03 Сравнение мощностей без выбора Шрёдер–Бернштейн и теорема Кантора.md#шрёдербернштейн-без-выбора>) | [[math/db/src/SchroederBernstein_ERR.v.md\|SchroederBernstein_ERR.v]], [[math/db/src/settheory/CardinalityWithoutChoice.v.md\|CardinalityWithoutChoice.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[Теорема Кантора о мощности](<math/foundations/set-theory.md#теорема-кантора-о-мощности>)** | **X.3** [Теорема Кантора: нет максимальной мощности](<math/Том Математика/10 Теория множеств без аксиомы выбора/03 Сравнение мощностей без выбора Шрёдер–Бернштейн и теорема Кантора.md#теорема-кантора-нет-максимальной-мощности>) | [[math/db/src/settheory/CantorTheoremGeneral.v.md\|CantorTheoremGeneral.v]], [[math/db/src/settheory/CardinalityWithoutChoice.v.md\|CardinalityWithoutChoice.v]] |
| **[Аксиома выбора — допустимое ядро и запрет](<math/foundations/set-theory.md#аксиома-выбора--допустимое-ядро-и-запрет>)** | **X.3** [Где живёт выбор: честная граница](<math/Том Математика/10 Теория множеств без аксиомы выбора/03 Сравнение мощностей без выбора Шрёдер–Бернштейн и теорема Кантора.md#где-живёт-выбор-честная-граница>); **X.4** [Допустимое ядро: выбор как правило L5](<math/Том Математика/10 Теория множеств без аксиомы выбора/04 Аксиома выбора запрет и переинтерпретация.md#допустимое-ядро-выбор-как-правило-l5>) · [Запрет: завершённый граф выбора несовместим с P4](<math/Том Математика/10 Теория множеств без аксиомы выбора/04 Аксиома выбора запрет и переинтерпретация.md#запрет-завершённый-граф-выбора-несовместим-с-p4>) · [Синтез: запрет сильнее переинтерпретации](<math/Том Математика/10 Теория множеств без аксиомы выбора/04 Аксиома выбора запрет и переинтерпретация.md#синтез-запрет-сильнее-переинтерпретации>) | [[math/db/src/cs/CountableDependentChoiceFree.v.md\|CountableDependentChoiceFree.v]], [[math/db/src/cs/CountableSelectionFree.v.md\|CountableSelectionFree.v]], [[math/db/src/cs/SelectionWithoutChoiceSynthesis.v.md\|SelectionWithoutChoiceSynthesis.v]], [[math/db/src/foundation/P4_Eliminates_AC.v.md\|P4_Eliminates_AC.v]], [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/foundation/P4ProhibitionSynthesis.v.md\|P4ProhibitionSynthesis.v]], [[math/db/src/foundation/P4ProhibitsAC.v.md\|P4ProhibitsAC.v]], [[math/db/src/settheory/CardinalityWithoutChoice.v.md\|CardinalityWithoutChoice.v]], [[math/db/set-theory\|ещё 1]] |
| **[L4 и аксиома выбора; Банах–Тарский](<math/foundations/set-theory.md#l4-и-аксиома-выбора-банахтарский>)** | **X.4** [L4 не есть выбор; и почему нет Банаха–Тарского](<math/Том Математика/10 Теория множеств без аксиомы выбора/04 Аксиома выбора запрет и переинтерпретация.md#l4-не-есть-выбор-и-почему-нет-банахатарского>); **XIX.6** [Иллюзорные конструкции ZFC](<math/Том Математика/19 Нестандартный анализ над процессами/06 Иллюзорные конструкции ZFC.md>) (вся глава) | [[math/db/src/foundation/P4_Eliminates_AC.v.md\|P4_Eliminates_AC.v]], [[math/db/src/nonstandard/GermInfinitesimal.v.md\|GermInfinitesimal.v]], [[math/db/src/nonstandard/IllusoryConstructions.v.md\|IllusoryConstructions.v]], [[math/db/src/nonstandard/StandardPart.v.md\|StandardPart.v]], [[math/db/src/nonstandard/UltrafilterRoleLimit.v.md\|UltrafilterRoleLimit.v]], [[math/db/src/SchroederBernstein_ERR.v.md\|SchroederBernstein_ERR.v]], [[math/db/src/settheory/CardinalityWithoutChoice.v.md\|CardinalityWithoutChoice.v]], [[math/db/src/settheory/ChoicePriceMap.v.md\|ChoicePriceMap.v]], [[math/db/set-theory\|ещё 1]] |
| **[Ординалы как процессы](<math/foundations/set-theory.md#ординалы-как-процессы>)** | **X.5** [Ординалы как процессы](<math/Том Математика/10 Теория множеств без аксиомы выбора/05 Ординалы как процессы; башня сильных аксиом (ATR_0, ^1_1) и её снятие.md#ординалы-как-процессы>); **XVIII.1** [Высота как ординал-процесс](<math/Том Математика/18 Процессная иерархия/01 Восходящая башня роль-типов.md#высота-как-ординал-процесс>) | [[math/db/src/foundation/Ordinal.v.md\|Ordinal.v]], [[math/db/src/foundation/OrdinalOrders.v.md\|OrdinalOrders.v]], [[math/db/src/foundation/TransfiniteInduction.v.md\|TransfiniteInduction.v]], [[math/db/src/foundation/TransfiniteInductionLevel.v.md\|TransfiniteInductionLevel.v]], [[math/db/src/settheory/StructuralWellOrdersWithoutChoice.v.md\|StructuralWellOrdersWithoutChoice.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Сильные аксиомы — ATR₀, Π¹₁ и импредикативность](<math/foundations/set-theory.md#сильные-аксиомы--atr-π-и-импредикативность>)** | **X.5** [ATR₀: трансфинитная рекурсия как структурная](<math/Том Математика/10 Теория множеств без аксиомы выбора/05 Ординалы как процессы; башня сильных аксиом (ATR_0, ^1_1) и её снятие.md#atr_0-трансфинитная-рекурсия-как-структурная>) · [Π¹₁: второй порядок как первый порядок по кодам](<math/Том Математика/10 Теория множеств без аксиомы выбора/05 Ординалы как процессы; башня сильных аксиом (ATR_0, ^1_1) и её снятие.md#pi1_1-второй-порядок-как-первый-порядок-по-кодам>) · [Бесконечность, импредикативность; башня как одна структура](<math/Том Математика/10 Теория множеств без аксиомы выбора/05 Ординалы как процессы; башня сильных аксиом (ATR_0, ^1_1) и её снятие.md#бесконечность-импредикативность-башня-как-одна-структура>) | [[math/db/src/foundation/Ordinal.v.md\|Ordinal.v]], [[math/db/src/foundation/P4_Eliminates_ATR.v.md\|P4_Eliminates_ATR.v]], [[math/db/src/foundation/P4_Eliminates_Infinity.v.md\|P4_Eliminates_Infinity.v]], [[math/db/src/foundation/P4_Eliminates_Pi11.v.md\|P4_Eliminates_Pi11.v]], [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/foundation/P4ProhibitsImpredicative.v.md\|P4ProhibitsImpredicative.v]], [[math/db/src/settheory/CantorBendixsonFull.v.md\|CantorBendixsonFull.v]] |
| **[Карта аксиомных цен](<math/foundations/set-theory.md#карта-аксиомных-цен>)** | **X.6** [Карта аксиомных цен](<math/Том Математика/10 Теория множеств без аксиомы выбора/06 Синтез Части X что доказуемо без выбора, и карта границ.md#карта-аксиомных-цен>) · [Честная стена: куда ToS не заходит](<math/Том Математика/10 Теория множеств без аксиомы выбора/06 Синтез Части X что доказуемо без выбора, и карта границ.md#честная-стена-куда-tos-не-заходит>) · [Единая E/R/R-структура Части X](<math/Том Математика/10 Теория множеств без аксиомы выбора/06 Синтез Части X что доказуемо без выбора, и карта границ.md#единая-err-структура-части-x>) · [Закрытие Части X](<math/Том Математика/10 Теория множеств без аксиомы выбора/06 Синтез Части X что доказуемо без выбора, и карта границ.md#закрытие-части-x>) | [[math/db/src/cs/SelectionWithoutChoiceSynthesis.v.md\|SelectionWithoutChoiceSynthesis.v]], [[math/db/src/foundation/FiniteGameDeterminacy.v.md\|FiniteGameDeterminacy.v]], [[math/db/src/foundation/FiniteWqoPigeonhole.v.md\|FiniteWqoPigeonhole.v]], [[math/db/src/foundation/FormerWallsLedger.v.md\|FormerWallsLedger.v]], [[math/db/src/foundation/Ordinal.v.md\|Ordinal.v]], [[math/db/src/foundation/OrdinalOrders.v.md\|OrdinalOrders.v]], [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/foundation/PowersetRoleType.v.md\|PowersetRoleType.v]], [[math/db/set-theory\|ещё 8]] |
| **[Деревья и дихотомия Кантора–Бендиксона](<math/foundations/set-theory.md#деревья-и-дихотомия-канторабендиксона>)** | **IV.5** [Деревья и замкнутые совокупности](<math/Том Математика/04 Процессные действительные числа/05 Процессный континуум.md#деревья-и-замкнутые-совокупности>) · [Совершенные поддеревья](<math/Том Математика/04 Процессные действительные числа/05 Процессный континуум.md#совершенные-поддеревья>) · [Дихотомия Кантора–Бендиксона](<math/Том Математика/04 Процессные действительные числа/05 Процессный континуум.md#дихотомия-канторабендиксона>) | [[math/db/src/ProcessContinuumHypothesis.v.md\|ProcessContinuumHypothesis.v]], [[math/db/src/ProcessTypes.v.md\|ProcessTypes.v]] |
| **[Континуум-гипотеза — процессное прочтение](<math/foundations/set-theory.md#континуум-гипотеза--процессное-прочтение>)** | **IV.5** [Процессное прочтение континуум-гипотезы](<math/Том Математика/04 Процессные действительные числа/05 Процессный континуум.md#процессное-прочтение-континуум-гипотезы>) | [[math/db/src/ProcessContinuumHypothesis.v.md\|ProcessContinuumHypothesis.v]], [[math/db/src/ProcessTypes.v.md\|ProcessTypes.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/set-theory|базе формализации]].

## Конструктивная математика и иерархии

**[Текст темы →](<math/foundations/constructive-hierarchies.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Башня роль-типов](<math/foundations/constructive-hierarchies.md#башня-роль-типов>)** | **XVIII.1** [Башня роль-типов](<math/Том Математика/18 Процессная иерархия/01 Восходящая башня роль-типов.md#башня-роль-типов>) · [Диагональ на каждом этаже: строгий подъём](<math/Том Математика/18 Процессная иерархия/01 Восходящая башня роль-типов.md#диагональ-на-каждом-этаже-строгий-подъём>) · [Нет вершины: порождающая структура](<math/Том Математика/18 Процессная иерархия/01 Восходящая башня роль-типов.md#нет-вершины-порождающая-структура>) | — |
| **[Лестница всеведения — LPO](<math/foundations/constructive-hierarchies.md#лестница-всеведения--lpo>)** | **XVIII.2** [Глубина \= рунг всеведения](<math/Том Математика/18 Процессная иерархия/02 Глубина = рунг всеведения.md>) (вся глава) | [[math/db/src/foundation/HierarchyDepthLadder.v.md\|HierarchyDepthLadder.v]], [[math/db/src/foundation/RoleLimitLadder.v.md\|RoleLimitLadder.v]] |
| **[Детерминированность игр](<math/foundations/constructive-hierarchies.md#детерминированность-игр>)** | **XVIII.3** [Детерминированность вверх по иерархии](<math/Том Математика/18 Процессная иерархия/03 Детерминированность вверх по иерархии.md>) (вся глава); **X.6** [Ещё доказуемое без выбора: wqo и конечная детерминированность](<math/Том Математика/10 Теория множеств без аксиомы выбора/06 Синтез Части X что доказуемо без выбора, и карта границ.md#ещё-доказуемое-без-выбора-wqo-и-конечная-детерминированность>) | [[math/db/src/foundation/DeterminacyAscent.v.md\|DeterminacyAscent.v]], [[math/db/src/foundation/FiniteGameDeterminacy.v.md\|FiniteGameDeterminacy.v]], [[math/db/src/foundation/RoleLimitLadder.v.md\|RoleLimitLadder.v]], [[math/db/src/settheory/BorelDeterminacy.v.md\|BorelDeterminacy.v]], [[math/db/src/settheory/CantorBendixsonFull.v.md\|CantorBendixsonFull.v]], [[math/db/src/settheory/FiniteTreeEmbedding.v.md\|FiniteTreeEmbedding.v]], [[math/db/src/settheory/HigmanLemma.v.md\|HigmanLemma.v]], [[math/db/src/settheory/KruskalFull.v.md\|KruskalFull.v]], [[math/db/constructive-hierarchies\|ещё 3]] |
| **[Иерархия как процесс](<math/foundations/constructive-hierarchies.md#иерархия-как-процесс>)** | **XVIII.5** [Синтез: иерархия есть процесс](<math/Том Математика/18 Процессная иерархия/05 Синтез иерархия есть процесс.md>) (вся глава) | — |

Все файлы темы, к которым её относит том, — в [[math/db/constructive-hierarchies|базе формализации]].

## Формализация и теория типов

**[Текст темы →](<math/foundations/formalization.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Слои формальной работы — аксиома, теорема, производный принцип](<math/foundations/formalization.md#слои-формальной-работы--аксиома-теорема-производный-принцип>)** | **I.6** [Слои формальной работы](<math/Том Математика/01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса.md#слои-формальной-работы>) · [Деривационная природа позиции ToS](<math/Том Математика/01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса.md#деривационная-природа-позиции-tos>) · [Онтологические Законы и технические аксиомы](<math/Том Математика/01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса.md#онтологические-законы-и-технические-аксиомы>) | [[math/db/src/foundation/BinarityVsTotality.v.md\|BinarityVsTotality.v]], [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[Конструкции Теории Систем и классические объекты](<math/foundations/formalization.md#конструкции-теории-систем-и-классические-объекты>)** | **I.6** [Конструкции ToS и их соотношение с классическими объектами](<math/Том Математика/01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса.md#конструкции-tos-и-их-соотношение-с-классическими-объектами>) | [[math/db/src/foundation/P4_Eliminates_AC.v.md\|P4_Eliminates_AC.v]], [[math/db/src/foundation/P4_Eliminates_ATR.v.md\|P4_Eliminates_ATR.v]], [[math/db/src/foundation/P4_Eliminates_Infinity.v.md\|P4_Eliminates_Infinity.v]], [[math/db/src/foundation/P4_Eliminates_Pi11.v.md\|P4_Eliminates_Pi11.v]], [[math/db/src/foundation/P4CompletedInfinity.v.md\|P4CompletedInfinity.v]], [[math/db/src/foundation/P4ProhibitsAC.v.md\|P4ProhibitsAC.v]], [[math/db/src/foundation/P4ProhibitsImpredicative.v.md\|P4ProhibitsImpredicative.v]], [[math/db/src/foundation/ZFCAxiomLedger.v.md\|ZFCAxiomLedger.v]], [[math/db/formalization\|ещё 2]] |
| **[Что встроено в исчисление конструкций (CIC)](<math/foundations/formalization.md#что-встроено-в-исчисление-конструкций-cic>)** | **I.6** [Что в CIC встроено структурно](<math/Том Математика/01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса.md#что-в-cic-встроено-структурно>) | [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/formalization|базе формализации]].

## Как собрано направление

Направление собрано из глав тома. Каждый раздел главы уходит в подтему — здесь или в другом направлении; разбор E/R/R главы — в её домашнюю тему; вводный раздел и итог главы остаются в томе.

### [0.0 Методологическое введение](<math/Том Математика/00 Методологическое введение.md>)

| Раздел главы | Куда |
|---|---|
| Место тома в Библиотеке | о самом томе — остаётся в томе |
| Минимальный онтологический фрагмент | [Основания математики › Онтология математики › Статус математических объектов](<math/foundations/math-ontology.md#статус-математических-объектов>) |
| Что том делает и чего не делает | о самом томе — остаётся в томе |
| Статус математических объектов | [Основания математики › Онтология математики › Статус математических объектов](<math/foundations/math-ontology.md#статус-математических-объектов>) |
| Порядок чтения | о самом томе — остаётся в томе |

### [1.1 Первоначало: A \= ∃](<math/Том Математика/01 Перво-различие и законы логики/01 Первоначало A = ∃.md>)

| Раздел главы | Куда |
|---|---|
| Проблема начала | [Основания математики › Логика › Проблема начала и положение A \= ∃](<math/foundations/logic.md#проблема-начала-и-положение-a-->) |
| ↳ Положение тома относительно проблемы начала | [Основания математики › Логика › Проблема начала и положение A \= ∃](<math/foundations/logic.md#проблема-начала-и-положение-a-->) |
| Положение A \= ∃: содержательное обсуждение | [Основания математики › Логика › Проблема начала и положение A \= ∃](<math/foundations/logic.md#проблема-начала-и-положение-a-->) |
| Граница формализации | [Основания математики › Логика › Граница формализации первоначала](<math/foundations/logic.md#граница-формализации-первоначала>) |
| Что делать с границей: переход к акту различения | [Основания математики › Логика › Граница формализации первоначала](<math/foundations/logic.md#граница-формализации-первоначала>) |

### [1.2 Акт различия: запись Distinction](<math/Том Математика/01 Перво-различие и законы логики/02 Акт различия запись Distinction.md>)

| Раздел главы | Куда |
|---|---|
| От «есть» к «различено» | [Основания математики › Логика › Акт различения и его четыре момента](<math/foundations/logic.md#акт-различения-и-его-четыре-момента>) |
| Структура акта различения | [Основания математики › Логика › Акт различения и его четыре момента](<math/foundations/logic.md#акт-различения-и-его-четыре-момента>) |
| Формализация в Rocq: запись Record Distinction | [Основания математики › Логика › Запись Distinction в Rocq и её минимальность](<math/foundations/logic.md#запись-distinction-в-rocq-и-её-минимальность>) |
| Почему Prop, а не bool: позиция логического реализма | [Основания математики › Логика › Prop или bool — логический реализм](<math/foundations/logic.md#prop-или-bool--логический-реализм>) |
| Конструкция distinction\_of: построение различия из пропозиции | [Основания математики › Логика › Запись Distinction в Rocq и её минимальность](<math/foundations/logic.md#запись-distinction-в-rocq-и-её-минимальность>) |
| Минимальность записи: можно ли убрать одно из четырёх полей? | [Основания математики › Логика › Запись Distinction в Rocq и её минимальность](<math/foundations/logic.md#запись-distinction-в-rocq-и-её-минимальность>) |
| Со-определение положительного и отрицательного | [Основания математики › Логика › Со-определение A и ¬A](<math/foundations/logic.md#со-определение-a-и-a>) |
| Итог Главы 2 | остаётся в томе (вводный раздел или итог главы) |

### [1.3 Вывод законов логики из Distinction](<math/Том Математика/01 Перво-различие и законы логики/03 Вывод законов логики из Distinction.md>)

| Раздел главы | Куда |
|---|---|
| От структуры к теоремам: постановка задачи | [Основания математики › Логика › Пять законов логики как теоремы](<math/foundations/logic.md#пять-законов-логики-как-теоремы>) |
| Закон Тождества (L1) | [Основания математики › Логика › Закон тождества (L1)](<math/foundations/logic.md#закон-тождества-l1>) |
| Закон Непротиворечия (L2) | [Основания математики › Логика › Закон непротиворечия (L2)](<math/foundations/logic.md#закон-непротиворечия-l2>) |
| Закон Исключённого Третьего (L3) | [Основания математики › Логика › Закон исключённого третьего (L3) и аксиома classic](<math/foundations/logic.md#закон-исключённого-третьего-l3-и-аксиома-classic>) |
| Закон Достаточного Основания (L4) | [Основания математики › Логика › Закон достаточного основания (L4) и L4\_witness](<math/foundations/logic.md#закон-достаточного-основания-l4-и-l4_witness>) |
| Закон Порядка (L5) | [Основания математики › Логика › Закон порядка (L5)](<math/foundations/logic.md#закон-порядка-l5>) |
| Объединяющие теоремы | [Основания математики › Логика › Пять законов логики как теоремы](<math/foundations/logic.md#пять-законов-логики-как-теоремы>) |

### [1.4 E/R/R: онтология системы](<math/Том Математика/01 Перво-различие и законы логики/04 ERR онтология системы.md>)

| Раздел главы | Куда |
|---|---|
| Откуда мы пришли | остаётся в томе (вводный раздел или итог главы) |
| Четыре принципа | [Основания математики › Онтология математики › Принципы P1–P4](<math/foundations/math-ontology.md#принципы-p1p4>) |
| E/R/R как онтология системы | разбор E/R/R темы [Онтология математики](<math/foundations/math-ontology.md#разбор-err>) |
| Три аспекта подробно | [Основания математики › Онтология математики › Элементы, роли, правила (E/R/R)](<math/foundations/math-ontology.md#элементы-роли-правила-err>) |
| Двухслойность Rules: универсальное и конкретное | [Основания математики › Онтология математики › Элементы, роли, правила (E/R/R)](<math/foundations/math-ontology.md#элементы-роли-правила-err>) |
| Асимметрия и порождающий порядок | [Основания математики › Онтология математики › Иерархия уровней и порождающий порядок](<math/foundations/math-ontology.md#иерархия-уровней-и-порождающий-порядок>) |
| Иерархия уровней | [Основания математики › Онтология математики › Иерархия уровней и порождающий порядок](<math/foundations/math-ontology.md#иерархия-уровней-и-порождающий-порядок>) |
| Мета-система: Абсолют | [Основания математики › Онтология математики › Мета-система и самоприменение E/R/R](<math/foundations/math-ontology.md#мета-система-и-самоприменение-err>) |
| Самоприменение E/R/R | [Основания математики › Онтология математики › Мета-система и самоприменение E/R/R](<math/foundations/math-ontology.md#мета-система-и-самоприменение-err>) |
| Применение к Distinction | [Основания математики › Онтология математики › Мета-система и самоприменение E/R/R](<math/foundations/math-ontology.md#мета-система-и-самоприменение-err>) |
| Применение к distinction\_of | [Основания математики › Онтология математики › Мета-система и самоприменение E/R/R](<math/foundations/math-ontology.md#мета-система-и-самоприменение-err>) |
| Парадоксы как смешение E/R/R-категорий | [Основания математики › Логика › Парадоксы — ошибки построения](<math/foundations/logic.md#парадоксы--ошибки-построения>) |

### [1.5 Со-определение A и ¬ A](<math/Том Математика/01 Перво-различие и законы логики/05 Со-определение A и ¬ A.md>)

| Раздел главы | Куда |
|---|---|
| Различие против разделения | [Основания математики › Логика › Со-определение A и ¬A](<math/foundations/logic.md#со-определение-a-и-a>) |
| Формальное выражение со-определения | [Основания математики › Логика › Со-определение A и ¬A](<math/foundations/logic.md#со-определение-a-и-a>) |
| Невозможность односторонней Distinction | [Основания математики › Логика › Со-определение A и ¬A](<math/foundations/logic.md#со-определение-a-и-a>) |
| Отрицание: операция или аспект | [Основания математики › Логика › Отрицание — операция или аспект](<math/foundations/logic.md#отрицание--операция-или-аспект>) |
| Параллели и предвосхищения | [Основания математики › Логика › Со-определение A и ¬A](<math/foundations/logic.md#со-определение-a-и-a>) |
| Две методологические установки | [Основания математики › Логика › Со-определение A и ¬A](<math/foundations/logic.md#со-определение-a-и-a>) |

### [1.6 Аксиоматический минимум и механизм статуса](<math/Том Математика/01 Перво-различие и законы логики/06 Аксиоматический минимум и механизм статуса.md>)

| Раздел главы | Куда |
|---|---|
| Слои формальной работы | [Основания математики › Формализация и теория типов › Слои формальной работы — аксиома, теорема, производный принцип](<math/foundations/formalization.md#слои-формальной-работы--аксиома-теорема-производный-принцип>) |
| classic: техническое свидетельство L3 в CIC | [Основания математики › Логика › Закон исключённого третьего (L3) и аксиома classic](<math/foundations/logic.md#закон-исключённого-третьего-l3-и-аксиома-classic>) |
| L4\_witness: техническое свидетельство L4 в CIC | [Основания математики › Логика › Закон достаточного основания (L4) и L4\_witness](<math/foundations/logic.md#закон-достаточного-основания-l4-и-l4_witness>) |
| Деривационная природа позиции ToS | [Основания математики › Формализация и теория типов › Слои формальной работы — аксиома, теорема, производный принцип](<math/foundations/formalization.md#слои-формальной-работы--аксиома-теорема-производный-принцип>) |
| Конструкции ToS и их соотношение с классическими объектами | [Основания математики › Формализация и теория типов › Конструкции Теории Систем и классические объекты](<math/foundations/formalization.md#конструкции-теории-систем-и-классические-объекты>) |
| Статус, роль, передача: механизм через E/R/R | [Основания математики › Онтология математики › Статус, роль и передача статуса](<math/foundations/math-ontology.md#статус-роль-и-передача-статуса>) |
| Что в CIC встроено структурно | [Основания математики › Формализация и теория типов › Что встроено в исчисление конструкций (CIC)](<math/foundations/formalization.md#что-встроено-в-исчисление-конструкций-cic>) |
| Онтологические Законы и технические аксиомы | [Основания математики › Формализация и теория типов › Слои формальной работы — аксиома, теорема, производный принцип](<math/foundations/formalization.md#слои-формальной-работы--аксиома-теорема-производный-принцип>) |
| Незавершённость: математика и квантовая суперпозиция | [Дифференциальные уравнения и математическая физика › Математическая физика › Незавершённость и квантовая суперпозиция](<math/differential-equations/mathematical-physics.md#незавершённость-и-квантовая-суперпозиция>) |

### [1.7 Онтологическое ядро](<math/Том Математика/01 Перво-различие и законы логики/07 Онтологическое ядро сквозные мотивы.md>)

| Раздел главы | Куда |
|---|---|
| Незавершённость и квантовая суперпозиция | [Дифференциальные уравнения и математическая физика › Математическая физика › Незавершённость и квантовая суперпозиция](<math/differential-equations/mathematical-physics.md#незавершённость-и-квантовая-суперпозиция>) |
| Множества как режим рассмотрения списка | [Основания математики › Теория множеств › Множество как режим рассмотрения списка](<math/foundations/set-theory.md#множество-как-режим-рассмотрения-списка>) |
| Онтологические позиции тома | [Основания математики › Онтология математики › Онтологические позиции тома](<math/foundations/math-ontology.md#онтологические-позиции-тома>) |
| ↳ Множества как режим | [Основания математики › Теория множеств › Множество как режим рассмотрения списка](<math/foundations/set-theory.md#множество-как-режим-рассмотрения-списка>) |

### [2.2 Счёт как длина списка различий](<math/Том Математика/02 Натуральные числа/02 Счёт как длина списка различий.md>)

| Раздел главы | Куда |
|---|---|
| От одного акта к нескольким | [Числа › Натуральные числа › Счёт как длина списка различий](<math/numbers/natural-numbers.md#счёт-как-длина-списка-различий>) |
| Список как форма множественности | [Основания математики › Теория множеств › Множество как режим рассмотрения списка](<math/foundations/set-theory.md#множество-как-режим-рассмотрения-списка>) |
| Технический предикат: distinction\_count | [Числа › Натуральные числа › Счёт как длина списка различий](<math/numbers/natural-numbers.md#счёт-как-длина-списка-различий>) |
| Онтологический предикат: distinction\_count\_from\_one | [Числа › Натуральные числа › Счёт как длина списка различий](<math/numbers/natural-numbers.md#счёт-как-длина-списка-различий>) |
| Реализуемость каждого числа | [Числа › Натуральные числа › Счёт как длина списка различий](<math/numbers/natural-numbers.md#счёт-как-длина-списка-различий>) |
| Откуда индукция | [Числа › Натуральные числа › Индукция — четыре обоснования](<math/numbers/natural-numbers.md#индукция--четыре-обоснования>) |
| P4 и бесконечность | [Основания математики › Конечная актуальность и граница финитизации › Бесконечность натурального ряда как схема](<math/foundations/finite-actuality.md#бесконечность-натурального-ряда-как-схема>) |
| Кратность одного | [Числа › Натуральные числа › Счёт как длина списка различий](<math/numbers/natural-numbers.md#счёт-как-длина-списка-различий>) |

### [4.1 P4: бесконечность как процесс](<math/Том Математика/04 Процессные действительные числа/01 P4 бесконечность как процесс.md>)

| Раздел главы | Куда |
|---|---|
| Принцип конечной актуальности | [Основания математики › Конечная актуальность и граница финитизации › P4 — бесконечность как процесс](<math/foundations/finite-actuality.md#p4--бесконечность-как-процесс>) |
| Точная формулировка и формальный статус | [Основания математики › Конечная актуальность и граница финитизации › P4 — бесконечность как процесс](<math/foundations/finite-actuality.md#p4--бесконечность-как-процесс>) |
| Откуда берётся P4 | [Основания математики › Конечная актуальность и граница финитизации › P4 — бесконечность как процесс](<math/foundations/finite-actuality.md#p4--бесконечность-как-процесс>) |
| Где P4 уже работал | [Основания математики › Конечная актуальность и граница финитизации › P4 — бесконечность как процесс](<math/foundations/finite-actuality.md#p4--бесконечность-как-процесс>) |
| P4 и классические аксиомы | [Основания математики › Конечная актуальность и граница финитизации › P4 и классические аксиомы](<math/foundations/finite-actuality.md#p4-и-классические-аксиомы>) |
| Что P4 оставляет | [Основания математики › Конечная актуальность и граница финитизации › P4 и классические аксиомы](<math/foundations/finite-actuality.md#p4-и-классические-аксиомы>) |
| P4 и интуиционизм Брауэра | [Основания математики › Конечная актуальность и граница финитизации › P4 и интуиционизм Брауэра](<math/foundations/finite-actuality.md#p4-и-интуиционизм-брауэра>) |
| Мост к построению процесса | [Основания математики › Конечная актуальность и граница финитизации › P4 — бесконечность как процесс](<math/foundations/finite-actuality.md#p4--бесконечность-как-процесс>) |

### [4.5 Процессный континуум](<math/Том Математика/04 Процессные действительные числа/05 Процессный континуум.md>)

| Раздел главы | Куда |
|---|---|
| От количества к структуре | [Числа › Действительные числа как процессы › Процессный континуум — бинарные процессы](<math/numbers/real-numbers.md#процессный-континуум--бинарные-процессы>) |
| Другая модель: бинарные процессы | [Числа › Действительные числа как процессы › Процессный континуум — бинарные процессы](<math/numbers/real-numbers.md#процессный-континуум--бинарные-процессы>) |
| Несчётность снова — но проще | [Числа › Действительные числа как процессы › Процессный континуум — бинарные процессы](<math/numbers/real-numbers.md#процессный-континуум--бинарные-процессы>) |
| Деревья и замкнутые совокупности | [Основания математики › Теория множеств › Деревья и дихотомия Кантора–Бендиксона](<math/foundations/set-theory.md#деревья-и-дихотомия-канторабендиксона>) |
| Совершенные поддеревья | [Основания математики › Теория множеств › Деревья и дихотомия Кантора–Бендиксона](<math/foundations/set-theory.md#деревья-и-дихотомия-канторабендиксона>) |
| Дихотомия Кантора–Бендиксона | [Основания математики › Теория множеств › Деревья и дихотомия Кантора–Бендиксона](<math/foundations/set-theory.md#деревья-и-дихотомия-канторабендиксона>) |
| Процессное прочтение континуум-гипотезы | [Основания математики › Теория множеств › Континуум-гипотеза — процессное прочтение](<math/foundations/set-theory.md#континуум-гипотеза--процессное-прочтение>) |
| Что доказано и на чём оно стоит. Итог Части IV | остаётся в томе (вводный раздел или итог главы) |

### [4.6 P4 как фильтр](<math/Том Математика/04 Процессные действительные числа/06 P4 как фильтр.md>)

| Раздел главы | Куда |
|---|---|
| Зачем главе фильтр | [Основания математики › Конечная актуальность и граница финитизации › P4 как фильтр — сила деривации](<math/foundations/finite-actuality.md#p4-как-фильтр--сила-деривации>) |
| Сила деривации: пять градаций | [Основания математики › Конечная актуальность и граница финитизации › P4 как фильтр — сила деривации](<math/foundations/finite-actuality.md#p4-как-фильтр--сила-деривации>) |
| IF-условия: Forced / Natural / Chosen | [Основания математики › Конечная актуальность и граница финитизации › P4 как фильтр — сила деривации](<math/foundations/finite-actuality.md#p4-как-фильтр--сила-деривации>) |
| Разбор E/R/R: фильтр деривации как система | остаётся в томе (вводный раздел или итог главы) |
| Фильтр на математике тома | [Основания математики › Конечная актуальность и граница финитизации › P4 как фильтр — сила деривации](<math/foundations/finite-actuality.md#p4-как-фильтр--сила-деривации>) |
| Что P4 отсекает | [Основания математики › Конечная актуальность и граница финитизации › P4 как фильтр — сила деривации](<math/foundations/finite-actuality.md#p4-как-фильтр--сила-деривации>) |
| Что P4 оставляет | [Основания математики › Конечная актуальность и граница финитизации › P4 как фильтр — сила деривации](<math/foundations/finite-actuality.md#p4-как-фильтр--сила-деривации>) |
| Что остаётся открытым | [Основания математики › Конечная актуальность и граница финитизации › P4 как фильтр — сила деривации](<math/foundations/finite-actuality.md#p4-как-фильтр--сила-деривации>) |
| Итог Части IV и место тома | остаётся в томе (вводный раздел или итог главы) |

### [10.1 Множество как Система, а не объект](<math/Том Математика/10 Теория множеств без аксиомы выбора/01 Множество как Система, а не объект.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Множество как Система; принадлежность как роль | [Основания математики › Теория множеств › Множество как система; принадлежность как роль](<math/foundations/set-theory.md#множество-как-система-принадлежность-как-роль>) |
| Правило уровней и беспарадоксальность по построению | [Основания математики › Логика › Парадоксы — ошибки построения](<math/foundations/logic.md#парадоксы--ошибки-построения>) |
| Парадоксы как категориальные ошибки | [Основания математики › Логика › Парадоксы — ошибки построения](<math/foundations/logic.md#парадоксы--ошибки-построения>) |
| E/R/R-разбор | разбор E/R/R темы [Логика](<math/foundations/logic.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [10.2 Счётность конструктивна; несчётность — правило о процессах](<math/Том Математика/10 Теория множеств без аксиомы выбора/02 Счётность конструктивна; несчётность — правило о процессах.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Счётность как правило-обход (конструктивно) | [Основания математики › Теория множеств › Счётность как правило-обход](<math/foundations/set-theory.md#счётность-как-правило-обход>) |
| Диагональ как правило различения | [Основания математики › Теория множеств › Диагональ и несчётность](<math/foundations/set-theory.md#диагональ-и-несчётность>) |
| Несчётность как правило о процессах | [Основания математики › Теория множеств › Диагональ и несчётность](<math/foundations/set-theory.md#диагональ-и-несчётность>) |
| E/R/R-разбор | разбор E/R/R темы [Теория множеств](<math/foundations/set-theory.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [10.3 Сравнение мощностей без выбора: Шрёдер–Бернштейн и теорема Кантора](<math/Том Математика/10 Теория множеств без аксиомы выбора/03 Сравнение мощностей без выбора Шрёдер–Бернштейн и теорема Кантора.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Сравнение как роль; инъекция как правило-предпорядок | [Основания математики › Теория множеств › Сравнение мощностей и теорема Шрёдера–Бернштейна](<math/foundations/set-theory.md#сравнение-мощностей-и-теорема-шрёдерабернштейна>) |
| Шрёдер–Бернштейн без выбора | [Основания математики › Теория множеств › Сравнение мощностей и теорема Шрёдера–Бернштейна](<math/foundations/set-theory.md#сравнение-мощностей-и-теорема-шрёдерабернштейна>) |
| Теорема Кантора: нет максимальной мощности | [Основания математики › Теория множеств › Теорема Кантора о мощности](<math/foundations/set-theory.md#теорема-кантора-о-мощности>) |
| Где живёт выбор: честная граница | [Основания математики › Теория множеств › Аксиома выбора — допустимое ядро и запрет](<math/foundations/set-theory.md#аксиома-выбора--допустимое-ядро-и-запрет>) |
| E/R/R-разбор | разбор E/R/R темы [Теория множеств](<math/foundations/set-theory.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [10.4 Аксиома выбора: запрет и переинтерпретация](<math/Том Математика/10 Теория множеств без аксиомы выбора/04 Аксиома выбора запрет и переинтерпретация.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Допустимое ядро: выбор как правило L5 | [Основания математики › Теория множеств › Аксиома выбора — допустимое ядро и запрет](<math/foundations/set-theory.md#аксиома-выбора--допустимое-ядро-и-запрет>) |
| Запрет: завершённый граф выбора несовместим с P4 | [Основания математики › Теория множеств › Аксиома выбора — допустимое ядро и запрет](<math/foundations/set-theory.md#аксиома-выбора--допустимое-ядро-и-запрет>) |
| Синтез: запрет сильнее переинтерпретации | [Основания математики › Теория множеств › Аксиома выбора — допустимое ядро и запрет](<math/foundations/set-theory.md#аксиома-выбора--допустимое-ядро-и-запрет>) |
| L4 не есть выбор; и почему нет Банаха–Тарского | [Основания математики › Теория множеств › L4 и аксиома выбора; Банах–Тарский](<math/foundations/set-theory.md#l4-и-аксиома-выбора-банахтарский>) |
| E/R/R-разбор | разбор E/R/R темы [Теория множеств](<math/foundations/set-theory.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [10.5 Ординалы как процессы; башня сильных аксиом (ATR₀, Π¹₁) и её снятие](<math/Том Математика/10 Теория множеств без аксиомы выбора/05 Ординалы как процессы; башня сильных аксиом (ATR_0, ^1_1) и её снятие.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Ординалы как процессы | [Основания математики › Теория множеств › Ординалы как процессы](<math/foundations/set-theory.md#ординалы-как-процессы>) |
| ATR₀: трансфинитная рекурсия как структурная | [Основания математики › Теория множеств › Сильные аксиомы — ATR₀, Π¹₁ и импредикативность](<math/foundations/set-theory.md#сильные-аксиомы--atr-π-и-импредикативность>) |
| Π¹₁: второй порядок как первый порядок по кодам | [Основания математики › Теория множеств › Сильные аксиомы — ATR₀, Π¹₁ и импредикативность](<math/foundations/set-theory.md#сильные-аксиомы--atr-π-и-импредикативность>) |
| Бесконечность, импредикативность; башня как одна структура | [Основания математики › Теория множеств › Сильные аксиомы — ATR₀, Π¹₁ и импредикативность](<math/foundations/set-theory.md#сильные-аксиомы--atr-π-и-импредикативность>) |
| E/R/R-разбор и честная карта | разбор E/R/R темы [Теория множеств](<math/foundations/set-theory.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [10.6 Синтез Части X: что доказуемо без выбора, и карта границ](<math/Том Математика/10 Теория множеств без аксиомы выбора/06 Синтез Части X что доказуемо без выбора, и карта границ.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Ещё доказуемое без выбора: wqo и конечная детерминированность | [Основания математики › Конструктивная математика и иерархии › Детерминированность игр](<math/foundations/constructive-hierarchies.md#детерминированность-игр>); [Дискретная математика › Комбинаторика › Вполне-квазиупорядоченность (wqo)](<math/discrete/combinatorics.md#вполне-квазиупорядоченность-wqo>) |
| Карта аксиомных цен | [Основания математики › Теория множеств › Карта аксиомных цен](<math/foundations/set-theory.md#карта-аксиомных-цен>) |
| Честная стена: куда ToS не заходит | [Основания математики › Теория множеств › Карта аксиомных цен](<math/foundations/set-theory.md#карта-аксиомных-цен>) |
| Единая E/R/R-структура Части X | [Основания математики › Теория множеств › Карта аксиомных цен](<math/foundations/set-theory.md#карта-аксиомных-цен>) |
| Закрытие Части X | [Основания математики › Теория множеств › Карта аксиомных цен](<math/foundations/set-theory.md#карта-аксиомных-цен>) |

### [18.1 Восходящая башня роль-типов](<math/Том Математика/18 Процессная иерархия/01 Восходящая башня роль-типов.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит часть | остаётся в томе (вводный раздел или итог главы) |
| Что глава фиксирует и что нет | остаётся в томе (вводный раздел или итог главы) |
| Башня роль-типов | [Основания математики › Конструктивная математика и иерархии › Башня роль-типов](<math/foundations/constructive-hierarchies.md#башня-роль-типов>) |
| Диагональ на каждом этаже: строгий подъём | [Основания математики › Конструктивная математика и иерархии › Башня роль-типов](<math/foundations/constructive-hierarchies.md#башня-роль-типов>) |
| Нет вершины: порождающая структура | [Основания математики › Конструктивная математика и иерархии › Башня роль-типов](<math/foundations/constructive-hierarchies.md#башня-роль-типов>) |
| Высота как ординал-процесс | [Основания математики › Теория множеств › Ординалы как процессы](<math/foundations/set-theory.md#ординалы-как-процессы>) |
| E/R/R-разбор: башня как система | разбор E/R/R темы [Конструктивная математика и иерархии](<math/foundations/constructive-hierarchies.md#разбор-err>) |

### [18.2 Глубина \= рунг всеведения](<math/Том Математика/18 Процессная иерархия/02 Глубина = рунг всеведения.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Что глава фиксирует и что нет | остаётся в томе (вводный раздел или итог главы) |
| Нулевой этаж: разрешимость без всеведения | [Основания математики › Конструктивная математика и иерархии › Лестница всеведения — LPO](<math/foundations/constructive-hierarchies.md#лестница-всеведения--lpo>) |
| Этаж предикатов — это ровно LPO | [Основания математики › Конструктивная математика и иерархии › Лестница всеведения — LPO](<math/foundations/constructive-hierarchies.md#лестница-всеведения--lpo>) |
| Лестница всеведения | [Основания математики › Конструктивная математика и иерархии › Лестница всеведения — LPO](<math/foundations/constructive-hierarchies.md#лестница-всеведения--lpo>) |
| Градация конструктивна (и видна лишь через P4) | [Основания математики › Конструктивная математика и иерархии › Лестница всеведения — LPO](<math/foundations/constructive-hierarchies.md#лестница-всеведения--lpo>) |
| E/R/R-разбор: лестница как система | разбор E/R/R темы [Конструктивная математика и иерархии](<math/foundations/constructive-hierarchies.md#разбор-err>) |

### [18.3 Детерминированность вверх по иерархии](<math/Том Математика/18 Процессная иерархия/03 Детерминированность вверх по иерархии.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Что глава фиксирует и что нет | остаётся в томе (вводный раздел или итог главы) |
| Нижний рунг: обратная индукция без оракула | [Основания математики › Конструктивная математика и иерархии › Детерминированность игр](<math/foundations/constructive-hierarchies.md#детерминированность-игр>) |
| Шаг к бесконечному — это снова LPO | [Основания математики › Конструктивная математика и иерархии › Детерминированность игр](<math/foundations/constructive-hierarchies.md#детерминированность-игр>) |
| Подъём, а не стена | [Основания математики › Конструктивная математика и иерархии › Детерминированность игр](<math/foundations/constructive-hierarchies.md#детерминированность-игр>) |
| E/R/R-разбор: подъём детерминированности как система | разбор E/R/R темы [Конструктивная математика и иерархии](<math/foundations/constructive-hierarchies.md#разбор-err>) |

### [18.5 Синтез: иерархия есть процесс](<math/Том Математика/18 Процессная иерархия/05 Синтез иерархия есть процесс.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Первая нить: единый ординал-процессный индекс | [Основания математики › Конструктивная математика и иерархии › Иерархия как процесс](<math/foundations/constructive-hierarchies.md#иерархия-как-процесс>) |
| Вторая нить: один рунг LPO повторяется | [Основания математики › Конструктивная математика и иерархии › Иерархия как процесс](<math/foundations/constructive-hierarchies.md#иерархия-как-процесс>) |
| Нулевая аксиомная база и локализованная неконструктивность | [Основания математики › Конструктивная математика и иерархии › Иерархия как процесс](<math/foundations/constructive-hierarchies.md#иерархия-как-процесс>) |
| Реестр «бывших стен» обновлён | [Основания математики › Конструктивная математика и иерархии › Иерархия как процесс](<math/foundations/constructive-hierarchies.md#иерархия-как-процесс>) |
| Иерархия есть процесс | [Основания математики › Конструктивная математика и иерархии › Иерархия как процесс](<math/foundations/constructive-hierarchies.md#иерархия-как-процесс>) |
| E/R/R-разбор: иерархия как система | разбор E/R/R темы [Конструктивная математика и иерархии](<math/foundations/constructive-hierarchies.md#разбор-err>) |

### [19.6 Иллюзорные конструкции ZFC](<math/Том Математика/19 Нестандартный анализ над процессами/06 Иллюзорные конструкции ZFC.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Три класса | [Основания математики › Теория множеств › L4 и аксиома выбора; Банах–Тарский](<math/foundations/set-theory.md#l4-и-аксиома-выбора-банахтарский>) |
| Флагман: Банах–Тарский несовместим с Element-мерой | [Основания математики › Теория множеств › L4 и аксиома выбора; Банах–Тарский](<math/foundations/set-theory.md#l4-и-аксиома-выбора-банахтарский>) |
| Что значит «растворить» | [Основания математики › Теория множеств › L4 и аксиома выбора; Банах–Тарский](<math/foundations/set-theory.md#l4-и-аксиома-выбора-банахтарский>) |
| E/R/R-разбор: вердикт-реестр как система | разбор E/R/R темы [Теория множеств](<math/foundations/set-theory.md#разбор-err>) |

### [20.1 Граница финитизации](<math/Том Математика/20 Заключительный синтез/01 Граница финитизации.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Что глава фиксирует и что нет | остаётся в томе (вводный раздел или итог главы) |
| Завершающийся процесс и его предел-роль | [Основания математики › Конечная актуальность и граница финитизации › Граница финитизации — завершающийся процесс и его роль-предел](<math/foundations/finite-actuality.md#граница-финитизации--завершающийся-процесс-и-его-роль-предел>) |
| Одна граница — много областей | [Основания математики › Конечная актуальность и граница финитизации › Граница финитизации — завершающийся процесс и его роль-предел](<math/foundations/finite-actuality.md#граница-финитизации--завершающийся-процесс-и-его-роль-предел>) |
| Иррациональные как препятствия: √2,√3,√5 | [Числа › Иррациональные числа › √2, √3, √5 как препятствия финитизации](<math/numbers/irrational-numbers.md#2-3-5-как-препятствия-финитизации>) |
| Граница финитизации есть граница конструктивности | [Основания математики › Конечная актуальность и граница финитизации › Граница финитизации — завершающийся процесс и его роль-предел](<math/foundations/finite-actuality.md#граница-финитизации--завершающийся-процесс-и-его-роль-предел>) |
| E/R/R-разбор: граница как система | разбор E/R/R темы [Конечная актуальность и граница финитизации](<math/foundations/finite-actuality.md#разбор-err>) |

### [20.2 Финитизация без обрезания](<math/Том Математика/20 Заключительный синтез/02 Финитизация без обрезания.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Что глава фиксирует и что нет | остаётся в томе (вводный раздел или итог главы) |
| Гранулярный пол | [Основания математики › Конечная актуальность и граница финитизации › Финитизация без обрезания](<math/foundations/finite-actuality.md#финитизация-без-обрезания>) |
| Ограниченное разрешение против неограниченного процесса | [Основания математики › Конечная актуальность и граница финитизации › Финитизация без обрезания](<math/foundations/finite-actuality.md#финитизация-без-обрезания>) |
| Финитизация не есть обрезание | [Основания математики › Конечная актуальность и граница финитизации › Финитизация без обрезания](<math/foundations/finite-actuality.md#финитизация-без-обрезания>) |
| E/R/R-разбор: пол как система | разбор E/R/R темы [Конечная актуальность и граница финитизации](<math/foundations/finite-actuality.md#разбор-err>) |

### [20.4 Построить или назвать](<math/Том Математика/20 Заключительный синтез/04 Построить или назвать.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Что глава фиксирует и что нет | остаётся в томе (вводный раздел или итог главы) |
| Три класса: строить, держать как леса, называть | [Основания математики › Конечная актуальность и граница финитизации › Строить, держать как леса, называть](<math/foundations/finite-actuality.md#строить-держать-как-леса-называть>) |
| Что том строит | [Основания математики › Конечная актуальность и граница финитизации › Строить, держать как леса, называть](<math/foundations/finite-actuality.md#строить-держать-как-леса-называть>) |
| Что том лишь называет; флагман Банах–Тарский | [Основания математики › Конечная актуальность и граница финитизации › Строить, держать как леса, называть](<math/foundations/finite-actuality.md#строить-держать-как-леса-называть>) |
| E/R/R-разбор: вердикт как система | разбор E/R/R темы [Конечная актуальность и граница финитизации](<math/foundations/finite-actuality.md#разбор-err>) |

### [20.5 Карта тома: всё — процесс](<math/Том Математика/20 Заключительный синтез/05 Карта Тома II всё — процесс.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Что глава фиксирует и что нет | остаётся в томе (вводный раздел или итог главы) |
| Один ход: объект становится процессом | [Основания математики › Конечная актуальность и граница финитизации › Процессное прочтение математики — объект становится процессом](<math/foundations/finite-actuality.md#процессное-прочтение-математики--объект-становится-процессом>) |
| Карта тома | [Основания математики › Конечная актуальность и граница финитизации › Процессное прочтение математики — объект становится процессом](<math/foundations/finite-actuality.md#процессное-прочтение-математики--объект-становится-процессом>) |
| Одна онтология — много лиц | [Основания математики › Конечная актуальность и граница финитизации › Процессное прочтение математики — объект становится процессом](<math/foundations/finite-actuality.md#процессное-прочтение-математики--объект-становится-процессом>) |
| E/R/R-разбор: карта как система | разбор E/R/R темы [Конечная актуальность и граница финитизации](<math/foundations/finite-actuality.md#разбор-err>) |

### [20.6 Что доказано, что наблюдение, что горизонт](<math/Том Математика/20 Заключительный синтез/06 Что доказано, что наблюдение, что горизонт.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Три регистра честности | [Основания математики › Конечная актуальность и граница финитизации › Три регистра — доказано, наблюдение, горизонт](<math/foundations/finite-actuality.md#три-регистра--доказано-наблюдение-горизонт>) |
| Что доказано: машинное ядро | остаётся в томе (вводный раздел или итог главы) |
| Что наблюдение: синтезы тома | [Основания математики › Конечная актуальность и граница финитизации › Три регистра — доказано, наблюдение, горизонт](<math/foundations/finite-actuality.md#три-регистра--доказано-наблюдение-горизонт>) |
| Что горизонт: открытые края | [Основания математики › Конечная актуальность и граница финитизации › Три регистра — доказано, наблюдение, горизонт](<math/foundations/finite-actuality.md#три-регистра--доказано-наблюдение-горизонт>) |
| E/R/R-разбор и финальное слово | разбор E/R/R темы [Конечная актуальность и граница финитизации](<math/foundations/finite-actuality.md#разбор-err>) |

---

Файлы формализации направления — [[math/db/foundations|страница направления в базе]]: 100 файлов, на которые ссылаются главы направления.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
