---
title: "Теория категорий"
description: "Направление раздела «Математика»: Категории, Функторы и лемма Йонеды, Категория систем, Сопряжения и монады, Пределы, процессы, топосы, Теория Систем как категория."
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

Направление раздела [[math/index|«Математика»]]: 6 тем, 23 подтемы. Подтемы собраны из глав тома XIV.1–XIV.7; у каждой — места в томе и файлы формализации, на которые эти места ссылаются.

<nav class="mc-toc" data-mc-toc aria-label="Разделы страницы"><div class="mc-toc-in"><a href="#категории" data-router-ignore data-no-popover="true">Категории</a><a href="#функторы-и-лемма-йонеды" data-router-ignore data-no-popover="true">Функторы и лемма Йонеды</a><a href="#категория-систем" data-router-ignore data-no-popover="true">Категория систем</a><a href="#сопряжения-и-монады" data-router-ignore data-no-popover="true">Сопряжения и монады</a><a href="#пределы-процессы-топосы" data-router-ignore data-no-popover="true">Пределы, процессы, топосы</a><a href="#теория-систем-как-категория" data-router-ignore data-no-popover="true">Теория Систем как категория</a><a href="#как-собрано-направление" data-router-ignore data-no-popover="true">Как собрано направление</a></div></nav>

## Категории

**[Текст темы →](<math/category-theory/categories.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Категория как система высшего порядка](<math/category-theory/categories.md#категория-как-система-высшего-порядка>)** | **XIV.1** [Категория как E/R/R-структура высшего порядка](<math/Том Математика/14 Категория систем/01 Категории как метасистемы.md#категория-как-err-структура-высшего-порядка>) | [[math/db/src/ERR_Categorical.v.md\|ERR_Categorical.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[Универсальные конструкции](<math/category-theory/categories.md#универсальные-конструкции>)** | **XIV.1** [Универсальные конструкции: объект определяется ролью](<math/Том Математика/14 Категория систем/01 Категории как метасистемы.md#универсальные-конструкции-объект-определяется-ролью>) | [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[Стандартные категории](<math/category-theory/categories.md#стандартные-категории>)** | **XIV.1** [Стандартные категории](<math/Том Математика/14 Категория систем/01 Категории как метасистемы.md#стандартные-категории>) | [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[Категория сетоидов SetoidCat](<math/category-theory/categories.md#категория-сетоидов-setoidcat>)** | **XIV.1** [Конструктивная природа: тип, а не «множество»](<math/Том Математика/14 Категория систем/01 Категории как метасистемы.md#конструктивная-природа-тип-а-не-множество>) · [Первая новая рабочая категория части: SetoidCat](<math/Том Математика/14 Категория систем/01 Категории как метасистемы.md#первая-новая-рабочая-категория-части-setoidcat>) | [[math/db/src/category/SetoidCategory.v.md\|SetoidCategory.v]], [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/categories|базе формализации]].

## Функторы и лемма Йонеды

**[Текст темы →](<math/category-theory/functors-yoneda.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Функторы](<math/category-theory/functors-yoneda.md#функторы>)** | **XIV.2** [Функтор как структурное соответствие](<math/Том Математика/14 Категория систем/02 Функторы, естественные преобразования, лемма Йонеды.md#функтор-как-структурное-соответствие>) | [[math/db/src/stdlib/Category.v.md\|Category.v]], [[math/db/src/stdlib/D1_DerivedFunctor.v.md\|D1_DerivedFunctor.v]], [[math/db/src/stdlib/Functor.v.md\|Functor.v]] |
| **[Естественные преобразования](<math/category-theory/functors-yoneda.md#естественные-преобразования>)** | **XIV.2** [Естественные преобразования и категория функторов \[C,D\]](<math/Том Математика/14 Категория систем/02 Функторы, естественные преобразования, лемма Йонеды.md#естественные-преобразования-и-категория-функторов-mathcalcmathcald>) · [Естественный изоморфизм: обратное естественно](<math/Том Математика/14 Категория систем/02 Функторы, естественные преобразования, лемма Йонеды.md#естественный-изоморфизм-обратное-естественно>) | [[math/db/src/category/FunctorCategory.v.md\|FunctorCategory.v]], [[math/db/src/category/NaturalIsomorphism.v.md\|NaturalIsomorphism.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]], [[math/db/src/stdlib/Functor.v.md\|Functor.v]] |
| **[Лемма Йонеды и вложение Йонеды](<math/category-theory/functors-yoneda.md#лемма-йонеды-и-вложение-йонеды>)** | **XIV.2** [Представимый функтор и лемма Йонеды](<math/Том Математика/14 Категория систем/02 Функторы, естественные преобразования, лемма Йонеды.md#представимый-функтор-и-лемма-йонеды>) · [Вложение Йонеды: объект определяется ролями](<math/Том Математика/14 Категория систем/02 Функторы, естественные преобразования, лемма Йонеды.md#вложение-йонеды-объект-определяется-ролями>) | [[math/db/src/category/FunctorCategory.v.md\|FunctorCategory.v]], [[math/db/src/category/YonedaEmbedding.v.md\|YonedaEmbedding.v]], [[math/db/src/category/YonedaLemma.v.md\|YonedaLemma.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/functors-yoneda|базе формализации]].

## Категория систем

**[Текст темы →](<math/category-theory/category-of-systems.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Категория Sys(L) — системы и морфизмы](<math/category-theory/category-of-systems.md#категория-sysl--системы-и-морфизмы>)** | **XIV.3** [Система — объект, морфизм — сохранение критерия](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#система--объект-морфизм--сохранение-критерия>) · [Категория Sys(L)](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#категория-sysl>) | [[math/db/src/stdlib/Category.v.md\|Category.v]], [[math/db/src/SystemCategory.v.md\|SystemCategory.v]], [[math/db/src/SystemMorphism.v.md\|SystemMorphism.v]] |
| **[Инициальный и терминальный объекты](<math/category-theory/category-of-systems.md#инициальный-и-терминальный-объекты>)** | **XIV.3** [Инициальный и терминальный объекты: иерархия снизу](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#инициальный-и-терминальный-объекты-иерархия-снизу>) | [[math/db/src/SystemCategory.v.md\|SystemCategory.v]] |
| **[Функтор Элементов](<math/category-theory/category-of-systems.md#функтор-элементов>)** | **XIV.3** [Функтор Элементов: забывание до носителя](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#функтор-элементов-забывание-до-носителя>) | [[math/db/src/ERR_Categorical.v.md\|ERR_Categorical.v]] |
| **[Изоморфизм и равенство (P3)](<math/category-theory/category-of-systems.md#изоморфизм-и-равенство-p3>)** | **XIV.3** [Ядро P3: изоморфизм ≠ лейбницево равенство](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md#ядро-p3-изоморфизм-neq-лейбницево-равенство>) | [[math/db/src/ERR_Categorical.v.md\|ERR_Categorical.v]] |
| **[Функторы между уровнями — embed и forget](<math/category-theory/category-of-systems.md#функторы-между-уровнями--embed-и-forget>)** | **XIV.4** [Иерархия уровней: отношение ll](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#иерархия-уровней-отношение-ll>) · [embed: уровень вкладывается в следующий](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#embed-уровень-вкладывается-в-следующий>) · [forget: частичное забывание уровня](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#forget-частичное-забывание-уровня>) | [[math/db/src/foundation/LevelStructure.v.md\|LevelStructure.v]], [[math/db/src/foundation/Ordinal.v.md\|Ordinal.v]], [[math/db/src/LevelAdjunction.v.md\|LevelAdjunction.v]], [[math/db/src/LevelFunctors.v.md\|LevelFunctors.v]], [[math/db/src/process/ProcessAdjunction.v.md\|ProcessAdjunction.v]], [[math/db/src/process/ProcessFiniteDim.v.md\|ProcessFiniteDim.v]], [[math/db/src/stdlib/Functor.v.md\|Functor.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/category-of-systems\|ещё 1]] |
| **[Сопряжение embed ⊣ forget и эквивалентность категорий](<math/category-theory/category-of-systems.md#сопряжение-embed--forget-и-эквивалентность-категорий>)** | **XIV.4** [Сопряжение embed⊣forget — это дополнительность](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#сопряжение-textttembeddashvtextttforget--это-дополнительность>) · [Эквивалентность категорий: одинаковость с точностью до роли](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md#эквивалентность-категорий-одинаковость-с-точностью-до-роли>) | [[math/db/src/category/EquivalenceOfCategories.v.md\|EquivalenceOfCategories.v]], [[math/db/src/category/IdentityEquivalence.v.md\|IdentityEquivalence.v]], [[math/db/src/LevelAdjunction.v.md\|LevelAdjunction.v]], [[math/db/src/LevelFunctors.v.md\|LevelFunctors.v]], [[math/db/src/process/ProcessAdjunction.v.md\|ProcessAdjunction.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/category-of-systems|базе формализации]].

## Сопряжения и монады

**[Текст темы →](<math/category-theory/adjunctions-monads.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Сопряжение и сохранение пределов](<math/category-theory/adjunctions-monads.md#сопряжение-и-сохранение-пределов>)** | **XIV.5** [Общее сопряжение F⊣ G](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#общее-сопряжение-fdashv-g>) · [Что сохраняет правый сопряжённый: RAPL](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#что-сохраняет-правый-сопряжённый-rapl>) | [[math/db/src/category/RightAdjointPreservesLimits.v.md\|RightAdjointPreservesLimits.v]], [[math/db/src/stdlib/Adjunction.v.md\|Adjunction.v]] |
| **[Монада](<math/category-theory/adjunctions-monads.md#монада>)** | **XIV.5** [Монада — след сопряжения](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#монада--след-сопряжения>) | [[math/db/src/foundation/ERRLink.v.md\|ERRLink.v]], [[math/db/src/process/ProcessAdjunction.v.md\|ProcessAdjunction.v]], [[math/db/src/stdlib/Monad.v.md\|Monad.v]] |
| **[Каталог двойственностей](<math/category-theory/adjunctions-monads.md#каталог-двойственностей>)** | **XIV.5** [Каталог двойственностей тома](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#каталог-двойственностей-тома>) · [Не всякий мост — сопряжение](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md#не-всякий-мост--сопряжение>) | [[math/db/src/algebra/GaloisCorrespondenceQ23.v.md\|GaloisCorrespondenceQ23.v]], [[math/db/src/algebra/GaloisDegreeQ23.v.md\|GaloisDegreeQ23.v]], [[math/db/src/algebra/GaloisQ23.v.md\|GaloisQ23.v]], [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md\|ERRGaugeFunctorSynthesis.v]], [[math/db/src/LevelAdjunction.v.md\|LevelAdjunction.v]], [[math/db/src/process/ProcessGGGalois.v.md\|ProcessGGGalois.v]], [[math/db/src/stdlib/Adjunction.v.md\|Adjunction.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/adjunctions-monads|базе формализации]].

## Пределы, процессы, топосы

**[Текст темы →](<math/category-theory/limits-topoi.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Пределы и копределы как процессы](<math/category-theory/limits-topoi.md#пределы-и-копределы-как-процессы>)** | **XIV.6** [Процессное прочтение: пределы суть процессы](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#процессное-прочтение-пределы-суть-процессы>) · [Флагман P4: копредел есть процесс](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#флагман-p4-копредел-есть-процесс>) | [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessLimitColimit.v.md\|ProcessLimitColimit.v]] |
| **[Процессная категория](<math/category-theory/limits-topoi.md#процессная-категория>)** | **XIV.6** [Процессная категория](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#процессная-категория>) | [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessCategory.v.md\|ProcessCategory.v]], [[math/db/src/process/ProcessLimitColimit.v.md\|ProcessLimitColimit.v]], [[math/db/src/process/ProcessUniversalAdjunction.v.md\|ProcessUniversalAdjunction.v]] |
| **[Сетоиды как топос](<math/category-theory/limits-topoi.md#сетоиды-как-топос>)** | **XIV.6** [Сетоидно-топосное прочтение: SetoidCat как топосный набор](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#сетоидно-топосное-прочтение-setoidcat-как-топосный-набор>) · [Честная граница: предикатный, не полный топос](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md#честная-граница-предикатный-не-полный-топос>) | [[math/db/src/category/SetoidClassifier.v.md\|SetoidClassifier.v]], [[math/db/src/category/SetoidCoproducts.v.md\|SetoidCoproducts.v]], [[math/db/src/category/SetoidEqualizers.v.md\|SetoidEqualizers.v]], [[math/db/src/category/SetoidExponential.v.md\|SetoidExponential.v]], [[math/db/src/category/SetoidProducts.v.md\|SetoidProducts.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/limits-topoi|базе формализации]].

## Теория Систем как категория

**[Текст темы →](<math/category-theory/tos-as-category.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Вся E/R/R как категория](<math/category-theory/tos-as-category.md#вся-err-как-категория>)** | **XIV.7** [Вся E/R/R есть категория](<math/Том Математика/14 Категория систем/07 Синтез вся ToS как категория; мост к теории типов; карта границ.md#вся-err-есть-категория>) · [Иерархия категорий ToS](<math/Том Математика/14 Категория систем/07 Синтез вся ToS как категория; мост к теории типов; карта границ.md#иерархия-категорий-tos>) | [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/ERRAutomorphism.v.md\|ERRAutomorphism.v]], [[math/db/src/foundation/ERRCategory.v.md\|ERRCategory.v]], [[math/db/src/foundation/ERRGaugeFunctorSynthesis.v.md\|ERRGaugeFunctorSynthesis.v]], [[math/db/src/foundation/NestedDistinction.v.md\|NestedDistinction.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[Стена вселенных](<math/category-theory/tos-as-category.md#стена-вселенных>)** | **XIV.7** [Стена вселенных: «категория всех категорий велика»](<math/Том Математика/14 Категория систем/07 Синтез вся ToS как категория; мост к теории типов; карта границ.md#стена-вселенных-категория-всех-категорий-велика>) | [[math/db/src/stdlib/Category.v.md\|Category.v]] |
| **[Мост к теории типов](<math/category-theory/tos-as-category.md#мост-к-теории-типов>)** | **XIV.7** [Мост к теории типов](<math/Том Математика/14 Категория систем/07 Синтез вся ToS как категория; мост к теории типов; карта границ.md#мост-к-теории-типов>) | [[math/db/src/Evaluator.v.md\|Evaluator.v]], [[math/db/src/Progress.v.md\|Progress.v]], [[math/db/src/SubjectReduction.v.md\|SubjectReduction.v]], [[math/db/src/TypeChecker.v.md\|TypeChecker.v]], [[math/db/src/TypeSafety.v.md\|TypeSafety.v]] |
| **[Карта границ теории категорий](<math/category-theory/tos-as-category.md#карта-границ-теории-категорий>)** | **XIV.7** [Карта границ Части XIV](<math/Том Математика/14 Категория систем/07 Синтез вся ToS как категория; мост к теории типов; карта границ.md#карта-границ-части-xiv>) | [[math/db/src/ERR_Categorical.v.md\|ERR_Categorical.v]], [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/ERRCategory.v.md\|ERRCategory.v]], [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/stdlib/Category.v.md\|Category.v]], [[math/db/src/zeta/FunctionalEquation.v.md\|FunctionalEquation.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/tos-as-category|базе формализации]].

## Как собрано направление

Направление собрано из глав тома. Каждый раздел главы уходит в подтему — здесь или в другом направлении; разбор E/R/R главы — в её домашнюю тему; вводный раздел и итог главы остаются в томе.

### [14.1 Категории как метасистемы](<math/Том Математика/14 Категория систем/01 Категории как метасистемы.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Категория как E/R/R-структура высшего порядка | [Теория категорий › Категории › Категория как система высшего порядка](<math/category-theory/categories.md#категория-как-система-высшего-порядка>) |
| Универсальные конструкции: объект определяется ролью | [Теория категорий › Категории › Универсальные конструкции](<math/category-theory/categories.md#универсальные-конструкции>) |
| Стандартные категории | [Теория категорий › Категории › Стандартные категории](<math/category-theory/categories.md#стандартные-категории>) |
| Конструктивная природа: тип, а не «множество» | [Теория категорий › Категории › Категория сетоидов SetoidCat](<math/category-theory/categories.md#категория-сетоидов-setoidcat>) |
| Первая новая рабочая категория части: SetoidCat | [Теория категорий › Категории › Категория сетоидов SetoidCat](<math/category-theory/categories.md#категория-сетоидов-setoidcat>) |
| Разбор E/R/R: категория как структура структур | остаётся в томе (вводный раздел или итог главы) |
| Что глава подготовила | остаётся в томе (вводный раздел или итог главы) |

### [14.2 Функторы, естественные преобразования, лемма Йонеды](<math/Том Математика/14 Категория систем/02 Функторы, естественные преобразования, лемма Йонеды.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Функтор как структурное соответствие | [Теория категорий › Функторы и лемма Йонеды › Функторы](<math/category-theory/functors-yoneda.md#функторы>) |
| Естественные преобразования и категория функторов \[C,D\] | [Теория категорий › Функторы и лемма Йонеды › Естественные преобразования](<math/category-theory/functors-yoneda.md#естественные-преобразования>) |
| Естественный изоморфизм: обратное естественно | [Теория категорий › Функторы и лемма Йонеды › Естественные преобразования](<math/category-theory/functors-yoneda.md#естественные-преобразования>) |
| Представимый функтор и лемма Йонеды | [Теория категорий › Функторы и лемма Йонеды › Лемма Йонеды и вложение Йонеды](<math/category-theory/functors-yoneda.md#лемма-йонеды-и-вложение-йонеды>) |
| Вложение Йонеды: объект определяется ролями | [Теория категорий › Функторы и лемма Йонеды › Лемма Йонеды и вложение Йонеды](<math/category-theory/functors-yoneda.md#лемма-йонеды-и-вложение-йонеды>) |
| Разбор E/R/R: функтор, естественность, представление | остаётся в томе (вводный раздел или итог главы) |
| Что глава подготовила | остаётся в томе (вводный раздел или итог главы) |

### [14.3 Категория систем Sys(L)](<math/Том Математика/14 Категория систем/03 Категория систем Sys(L).md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Система — объект, морфизм — сохранение критерия | [Теория категорий › Категория систем › Категория Sys(L) — системы и морфизмы](<math/category-theory/category-of-systems.md#категория-sysl--системы-и-морфизмы>) |
| Категория Sys(L) | [Теория категорий › Категория систем › Категория Sys(L) — системы и морфизмы](<math/category-theory/category-of-systems.md#категория-sysl--системы-и-морфизмы>) |
| Инициальный и терминальный объекты: иерархия снизу | [Теория категорий › Категория систем › Инициальный и терминальный объекты](<math/category-theory/category-of-systems.md#инициальный-и-терминальный-объекты>) |
| Функтор Элементов: забывание до носителя | [Теория категорий › Категория систем › Функтор Элементов](<math/category-theory/category-of-systems.md#функтор-элементов>) |
| Ядро P3: изоморфизм ≠ лейбницево равенство | [Теория категорий › Категория систем › Изоморфизм и равенство (P3)](<math/category-theory/category-of-systems.md#изоморфизм-и-равенство-p3>) |
| Разбор E/R/R: категория систем как E/R/R категорно | остаётся в томе (вводный раздел или итог главы) |
| Что глава подготовила | остаётся в томе (вводный раздел или итог главы) |

### [14.4 Функторы между уровнями и сопряжение](<math/Том Математика/14 Категория систем/04 Функторы между уровнями и сопряжение.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Иерархия уровней: отношение ll | [Теория категорий › Категория систем › Функторы между уровнями — embed и forget](<math/category-theory/category-of-systems.md#функторы-между-уровнями--embed-и-forget>) |
| embed: уровень вкладывается в следующий | [Теория категорий › Категория систем › Функторы между уровнями — embed и forget](<math/category-theory/category-of-systems.md#функторы-между-уровнями--embed-и-forget>) |
| forget: частичное забывание уровня | [Теория категорий › Категория систем › Функторы между уровнями — embed и forget](<math/category-theory/category-of-systems.md#функторы-между-уровнями--embed-и-forget>) |
| Сопряжение embed⊣forget — это дополнительность | [Теория категорий › Категория систем › Сопряжение embed ⊣ forget и эквивалентность категорий](<math/category-theory/category-of-systems.md#сопряжение-embed--forget-и-эквивалентность-категорий>) |
| Эквивалентность категорий: одинаковость с точностью до роли | [Теория категорий › Категория систем › Сопряжение embed ⊣ forget и эквивалентность категорий](<math/category-theory/category-of-systems.md#сопряжение-embed--forget-и-эквивалентность-категорий>) |
| Разбор E/R/R: межуровневая структура как E/R/R | остаётся в томе (вводный раздел или итог главы) |
| Что глава подготовила | остаётся в томе (вводный раздел или итог главы) |

### [14.5 Сопряжения как универсальный язык двойственностей](<math/Том Математика/14 Категория систем/05 Сопряжения как универсальный язык двойственностей.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Общее сопряжение F⊣ G | [Теория категорий › Сопряжения и монады › Сопряжение и сохранение пределов](<math/category-theory/adjunctions-monads.md#сопряжение-и-сохранение-пределов>) |
| Что сохраняет правый сопряжённый: RAPL | [Теория категорий › Сопряжения и монады › Сопряжение и сохранение пределов](<math/category-theory/adjunctions-monads.md#сопряжение-и-сохранение-пределов>) |
| Монада — след сопряжения | [Теория категорий › Сопряжения и монады › Монада](<math/category-theory/adjunctions-monads.md#монада>) |
| Каталог двойственностей тома | [Теория категорий › Сопряжения и монады › Каталог двойственностей](<math/category-theory/adjunctions-monads.md#каталог-двойственностей>) |
| Не всякий мост — сопряжение | [Теория категорий › Сопряжения и монады › Каталог двойственностей](<math/category-theory/adjunctions-monads.md#каталог-двойственностей>) |
| Разбор E/R/R: сопряжение как E/R/R | остаётся в томе (вводный раздел или итог главы) |
| Что глава подготовила | остаётся в томе (вводный раздел или итог главы) |

### [14.6 Процессы как универсальные конструкции; Setoid как топос](<math/Том Математика/14 Категория систем/06 Процессы как универсальные конструкции; Setoid как топос.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Процессное прочтение: пределы суть процессы | [Теория категорий › Пределы, процессы, топосы › Пределы и копределы как процессы](<math/category-theory/limits-topoi.md#пределы-и-копределы-как-процессы>) |
| Флагман P4: копредел есть процесс | [Теория категорий › Пределы, процессы, топосы › Пределы и копределы как процессы](<math/category-theory/limits-topoi.md#пределы-и-копределы-как-процессы>) |
| Процессная категория | [Теория категорий › Пределы, процессы, топосы › Процессная категория](<math/category-theory/limits-topoi.md#процессная-категория>) |
| Сетоидно-топосное прочтение: SetoidCat как топосный набор | [Теория категорий › Пределы, процессы, топосы › Сетоиды как топос](<math/category-theory/limits-topoi.md#сетоиды-как-топос>) |
| Честная граница: предикатный, не полный топос | [Теория категорий › Пределы, процессы, топосы › Сетоиды как топос](<math/category-theory/limits-topoi.md#сетоиды-как-топос>) |
| Разбор E/R/R: универсальные конструкции как E/R/R | остаётся в томе (вводный раздел или итог главы) |
| Что глава подготовила | остаётся в томе (вводный раздел или итог главы) |

### [14.7 Синтез: вся ToS как категория; мост к теории типов; карта границ](<math/Том Математика/14 Категория систем/07 Синтез вся ToS как категория; мост к теории типов; карта границ.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Вся E/R/R есть категория | [Теория категорий › Теория Систем как категория › Вся E/R/R как категория](<math/category-theory/tos-as-category.md#вся-err-как-категория>) |
| Иерархия категорий ToS | [Теория категорий › Теория Систем как категория › Вся E/R/R как категория](<math/category-theory/tos-as-category.md#вся-err-как-категория>) |
| Стена вселенных: «категория всех категорий велика» | [Теория категорий › Теория Систем как категория › Стена вселенных](<math/category-theory/tos-as-category.md#стена-вселенных>) |
| Мост к теории типов | [Теория категорий › Теория Систем как категория › Мост к теории типов](<math/category-theory/tos-as-category.md#мост-к-теории-типов>) |
| Карта границ Части XIV | [Теория категорий › Теория Систем как категория › Карта границ теории категорий](<math/category-theory/tos-as-category.md#карта-границ-теории-категорий>) |
| Разбор E/R/R: вся Часть XIV как E/R/R | остаётся в томе (вводный раздел или итог главы) |
| Итог Части XIV и мост к физике | остаётся в томе (вводный раздел или итог главы) |

---

Файлы формализации направления — [[math/db/category-theory|страница направления в базе]]: 50 файлов, на которые ссылаются главы направления.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
