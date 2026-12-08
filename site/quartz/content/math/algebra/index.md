---
title: "Алгебра"
description: "Направление раздела «Математика»: Теория полей, Теория Галуа, Группы и симметрии."
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

Направление раздела [[math/index|«Математика»]]: 3 темы, 13 подтем. Подтемы собраны из глав тома XI.1–XI.6, XII.3; у каждой — места в томе и файлы формализации, на которые эти места ссылаются.

<nav class="mc-toc" data-mc-toc aria-label="Разделы страницы"><div class="mc-toc-in"><a href="#теория-полей" data-router-ignore data-no-popover="true">Теория полей</a><a href="#теория-галуа" data-router-ignore data-no-popover="true">Теория Галуа</a><a href="#группы-и-симметрии" data-router-ignore data-no-popover="true">Группы и симметрии</a><a href="#как-собрано-направление" data-router-ignore data-no-popover="true">Как собрано направление</a></div></nav>

## Теория полей

**[Текст темы →](<math/algebra/field-theory.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Поле как роль-расширение](<math/algebra/field-theory.md#поле-как-роль-расширение>)** | **XI.1** [Поле как роль-расширение](<math/Том Математика/11 Алгебра, поля, Галуа/01 Поле как роль-расширение; степень как ярус.md#поле-как-роль-расширение>) · [Каркас поля: абстрактная структура и её роль](<math/Том Математика/11 Алгебра, поля, Галуа/01 Поле как роль-расширение; степень как ярус.md#каркас-поля-абстрактная-структура-и-её-роль>) | [[math/db/src/algebra/FieldQ23.v.md\|FieldQ23.v]], [[math/db/src/algebra/GaloisQ23.v.md\|GaloisQ23.v]], [[math/db/src/algebra/PermutationGroups.v.md\|PermutationGroups.v]], [[math/db/src/algebra/QuadraticExtension.v.md\|QuadraticExtension.v]], [[math/db/src/algebra/QuadraticFieldsQ.v.md\|QuadraticFieldsQ.v]], [[math/db/src/algebra/SolvableGroup.v.md\|SolvableGroup.v]], [[math/db/src/stdlib/CliffordField.v.md\|CliffordField.v]], [[math/db/src/stdlib/FiniteGroup.v.md\|FiniteGroup.v]], [[math/db/field-theory\|ещё 2]] |
| **[Степень расширения как ярус](<math/algebra/field-theory.md#степень-расширения-как-ярус>)** | **XI.1** [Степень как ярус роли](<math/Том Математика/11 Алгебра, поля, Галуа/01 Поле как роль-расширение; степень как ярус.md#степень-как-ярус-роли>) | [[math/db/src/algebra/FieldExtension.v.md\|FieldExtension.v]], [[math/db/src/algebra/FieldQ23.v.md\|FieldQ23.v]], [[math/db/src/algebra/GaloisDegreeQ23.v.md\|GaloisDegreeQ23.v]], [[math/db/src/algebra/IndependenceQ23.v.md\|IndependenceQ23.v]], [[math/db/src/algebra/QuadraticExtension.v.md\|QuadraticExtension.v]], [[math/db/src/analysis/Sqrt2Irrational.v.md\|Sqrt2Irrational.v]] |
| **[Алгебраические числа и минимальный многочлен](<math/algebra/field-theory.md#алгебраические-числа-и-минимальный-многочлен>)** | **XI.2** [Алгебраическое число как роль-предел процесса](<math/Том Математика/11 Алгебра, поля, Галуа/02 Алгебраическое число как роль-предел; минимальный многочлен.md#алгебраическое-число-как-роль-предел-процесса>) · [Минимальный многочлен как правило алгебраичности](<math/Том Математика/11 Алгебра, поля, Галуа/02 Алгебраическое число как роль-предел; минимальный многочлен.md#минимальный-многочлен-как-правило-алгебраичности>) | [[math/db/src/algebra/FieldCbrt2.v.md\|FieldCbrt2.v]], [[math/db/src/algebra/FieldExtension.v.md\|FieldExtension.v]], [[math/db/src/algebra/IrreducibilityQ.v.md\|IrreducibilityQ.v]], [[math/db/src/analysis/Sqrt2Irrational.v.md\|Sqrt2Irrational.v]], [[math/db/src/analysis/Sqrt3Irrational.v.md\|Sqrt3Irrational.v]], [[math/db/src/analysis/Sqrt5Irrational.v.md\|Sqrt5Irrational.v]], [[math/db/src/foundation/LiouvilleBeyondAlgebraic.v.md\|LiouvilleBeyondAlgebraic.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/field-theory\|ещё 5]] |
| **[Рациональный корневой тест](<math/algebra/field-theory.md#рациональный-корневой-тест>)** | **XI.2** [Общий рациональный корневой тест: одно правило вместо многих](<math/Том Математика/11 Алгебра, поля, Галуа/02 Алгебраическое число как роль-предел; минимальный многочлен.md#общий-рациональный-корневой-тест-одно-правило-вместо-многих>) | [[math/db/src/algebra/QuadraticTower.v.md\|QuadraticTower.v]], [[math/db/src/algebra/RationalRootTest.v.md\|RationalRootTest.v]], [[math/db/src/foundation/H1AlgebraicDecider.v.md\|H1AlgebraicDecider.v]], [[math/db/src/foundation/H1AlgebraicElement.v.md\|H1AlgebraicElement.v]], [[math/db/src/foundation/MonicRationalRoot.v.md\|MonicRationalRoot.v]], [[math/db/src/stdlib/AngleTrisection.v.md\|AngleTrisection.v]], [[math/db/src/stdlib/CubicRoleLimit.v.md\|CubicRoleLimit.v]] |
| **[Конечные поля F\_p](<math/algebra/field-theory.md#конечные-поля-f_p>)** | **XI.4** [Конечные поля F\_p](<math/Том Математика/11 Алгебра, поля, Галуа/04 Группы симметрии над Q; норменные формы; конечные поля.md#конечные-поля-ff_p>) | [[math/db/src/algebra/FiniteFieldFp.v.md\|FiniteFieldFp.v]], [[math/db/src/algebra/PrimeField.v.md\|PrimeField.v]], [[math/db/src/numbertheory/EulerFermat.v.md\|EulerFermat.v]], [[math/db/src/stdlib/RingField.v.md\|RingField.v]] |
| **[Норменные формы и башня Гурвица](<math/algebra/field-theory.md#норменные-формы-и-башня-гурвица>)** | **XI.4** [Норменные формы и башня Гурвица](<math/Том Математика/11 Алгебра, поля, Галуа/04 Группы симметрии над Q; норменные формы; конечные поля.md#норменные-формы-и-башня-гурвица>) | [[math/db/src/algebra/NormTowerUnits.v.md\|NormTowerUnits.v]], [[math/db/src/foundation/GapPythagoreanBoundary.v.md\|GapPythagoreanBoundary.v]], [[math/db/src/foundation/NormFormTowerBridge.v.md\|NormFormTowerBridge.v]], [[math/db/src/stdlib/HurwitzTower.v.md\|HurwitzTower.v]], [[math/db/src/stdlib/RationalQuaternions.v.md\|RationalQuaternions.v]] |
| **[Алгебраическое замыкание ℚ как процесс](<math/algebra/field-theory.md#алгебраическое-замыкание-ℚ-как-процесс>)** | **XI.6** [Алгебраическое замыкание ℚ как процесс](<math/Том Математика/11 Алгебра, поля, Галуа/06 Синтез и карта границ.md#алгебраическое-замыкание-ℚ-как-процесс>) | [[math/db/src/algebra/AlgebraicClosureProcess.v.md\|AlgebraicClosureProcess.v]], [[math/db/src/algebra/RadicalTower.v.md\|RadicalTower.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/field-theory|базе формализации]].

## Теория Галуа

**[Текст темы →](<math/algebra/galois-theory.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Соответствие Галуа для ℚ(√2, √3)](<math/algebra/galois-theory.md#соответствие-галуа-для-ℚ2-3>)** | **XI.5** [Настоящее соответствие Галуа для ℚ\[√2,√3\]](<math/Том Математика/11 Алгебра, поля, Галуа/05 Группа Галуа конкретное соответствие и неразрешимость квинтики.md#настоящее-соответствие-галуа-для-ℚsqrt2sqrt3>) | [[math/db/src/algebra/FieldQ23.v.md\|FieldQ23.v]], [[math/db/src/algebra/GaloisCorrespondenceQ23.v.md\|GaloisCorrespondenceQ23.v]], [[math/db/src/algebra/GaloisQ23.v.md\|GaloisQ23.v]] |
| **[Группа симметрий корней — от S₃ к S₅](<math/algebra/galois-theory.md#группа-симметрий-корней--от-s-к-s>)** | **XI.5** [Группа симметрий корней: от S₃ к S₅](<math/Том Математика/11 Алгебра, поля, Галуа/05 Группа Галуа конкретное соответствие и неразрешимость квинтики.md#группа-симметрий-корней-от-s_3-к-s_5>) | [[math/db/src/algebra/GaloisCorrespondence.v.md\|GaloisCorrespondence.v]], [[math/db/src/algebra/GaloisGroup.v.md\|GaloisGroup.v]], [[math/db/src/algebra/PermutationGroups.v.md\|PermutationGroups.v]], [[math/db/src/algebra/SolvableGroup.v.md\|SolvableGroup.v]] |
| **[Неразрешимость уравнения пятой степени](<math/algebra/galois-theory.md#неразрешимость-уравнения-пятой-степени>)** | **XI.5** [Неразрешимость через производный ряд](<math/Том Математика/11 Алгебра, поля, Галуа/05 Группа Галуа конкретное соответствие и неразрешимость квинтики.md#неразрешимость-через-производный-ряд>) | [[math/db/src/algebra/GaloisCorrespondence.v.md\|GaloisCorrespondence.v]], [[math/db/src/algebra/PermutationGroups.v.md\|PermutationGroups.v]], [[math/db/src/algebra/QuinticUnsolvable.v.md\|QuinticUnsolvable.v]], [[math/db/src/algebra/SolvableGroup.v.md\|SolvableGroup.v]] |
| **[Галуа в Теории Систем — единая картина и карта границ](<math/algebra/galois-theory.md#галуа-в-теории-систем--единая-картина-и-карта-границ>)** | **XI.6** [Галуа-в-ToS: единая картина](<math/Том Математика/11 Алгебра, поля, Галуа/06 Синтез и карта границ.md#галуа-в-tos-единая-картина>) · [Карта границ Части XI](<math/Том Математика/11 Алгебра, поля, Галуа/06 Синтез и карта границ.md#карта-границ-части-xi>) | [[math/db/src/algebra/QuinticUnsolvable.v.md\|QuinticUnsolvable.v]], [[math/db/src/foundation/H1AlgebraicDecider.v.md\|H1AlgebraicDecider.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/galois-theory|базе формализации]].

## Группы и симметрии

**[Текст темы →](<math/algebra/groups-symmetry.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Группы симметрии над ℚ и элементы конечного порядка](<math/algebra/groups-symmetry.md#группы-симметрии-над-ℚ-и-элементы-конечного-порядка>)** | **XI.4** [Симметрии и Элемент-роли конечного порядка](<math/Том Математика/11 Алгебра, поля, Галуа/04 Группы симметрии над Q; норменные формы; конечные поля.md#симметрии-и-элемент-роли-конечного-порядка>) | [[math/db/src/algebra/NormTowerUnits.v.md\|NormTowerUnits.v]], [[math/db/src/algebra/QuadraticFieldsQ.v.md\|QuadraticFieldsQ.v]], [[math/db/src/stdlib/CliffordCeiling.v.md\|CliffordCeiling.v]], [[math/db/src/stdlib/CliffordField.v.md\|CliffordField.v]], [[math/db/src/stdlib/EisensteinMUB.v.md\|EisensteinMUB.v]], [[math/db/src/stdlib/RationalQuaternions.v.md\|RationalQuaternions.v]] |
| **[Кристаллографическое ограничение](<math/algebra/groups-symmetry.md#кристаллографическое-ограничение>)** | **XI.3** [Кристаллографическое ограничение: то же правило в симметрии](<math/Том Математика/11 Алгебра, поля, Галуа/03 Конструктивность как достижимость степенью 2; греческие невозможности.md#кристаллографическое-ограничение-то-же-правило-в-симметрии>); **XII.3** [Конечные симметрии и кристаллографическое ограничение](<math/Том Математика/12 Геометрия, многообразия, группы Ли/03 Группы вращений над Q SO(2), кватернионы, SU(2).md#конечные-симметрии-и-кристаллографическое-ограничение>) | [[math/db/src/geometry/RationalSO3.v.md\|RationalSO3.v]], [[math/db/src/stdlib/CrystallographicOrders.v.md\|CrystallographicOrders.v]], [[math/db/src/stdlib/CrystallographicRestriction.v.md\|CrystallographicRestriction.v]], [[math/db/src/stdlib/NivenGeneral.v.md\|NivenGeneral.v]], [[math/db/src/stdlib/NivenRationalCosine.v.md\|NivenRationalCosine.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/groups-symmetry|базе формализации]].

## Как собрано направление

Направление собрано из глав тома. Каждый раздел главы уходит в подтему — здесь или в другом направлении; разбор E/R/R главы — в её домашнюю тему; вводный раздел и итог главы остаются в томе.

### [11.1 Поле как роль-расширение; степень как ярус](<math/Том Математика/11 Алгебра, поля, Галуа/01 Поле как роль-расширение; степень как ярус.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Поле как роль-расширение | [Алгебра › Теория полей › Поле как роль-расширение](<math/algebra/field-theory.md#поле-как-роль-расширение>) |
| Степень как ярус роли | [Алгебра › Теория полей › Степень расширения как ярус](<math/algebra/field-theory.md#степень-расширения-как-ярус>) |
| Каркас поля: абстрактная структура и её роль | [Алгебра › Теория полей › Поле как роль-расширение](<math/algebra/field-theory.md#поле-как-роль-расширение>) |
| E/R/R-разбор | разбор E/R/R темы [Теория полей](<math/algebra/field-theory.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [11.2 Алгебраическое число как роль-предел; минимальный многочлен](<math/Том Математика/11 Алгебра, поля, Галуа/02 Алгебраическое число как роль-предел; минимальный многочлен.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Алгебраическое число как роль-предел процесса | [Алгебра › Теория полей › Алгебраические числа и минимальный многочлен](<math/algebra/field-theory.md#алгебраические-числа-и-минимальный-многочлен>) |
| Минимальный многочлен как правило алгебраичности | [Алгебра › Теория полей › Алгебраические числа и минимальный многочлен](<math/algebra/field-theory.md#алгебраические-числа-и-минимальный-многочлен>) |
| Общий рациональный корневой тест: одно правило вместо многих | [Алгебра › Теория полей › Рациональный корневой тест](<math/algebra/field-theory.md#рациональный-корневой-тест>) |
| E/R/R-разбор | разбор E/R/R темы [Теория полей](<math/algebra/field-theory.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [11.3 Конструктивность как достижимость степенью 2; греческие невозможности](<math/Том Математика/11 Алгебра, поля, Галуа/03 Конструктивность как достижимость степенью 2; греческие невозможности.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Конструктивность как достижимость степенью 2 | [Геометрия › Построения циркулем и линейкой › Конструктивность как достижимость степенью 2](<math/geometry/constructions.md#конструктивность-как-достижимость-степенью-2>) |
| Греческие невозможности как теоремы о ярусе | [Геометрия › Построения циркулем и линейкой › Греческие задачи на построение](<math/geometry/constructions.md#греческие-задачи-на-построение>) |
| Кристаллографическое ограничение: то же правило в симметрии | [Алгебра › Группы и симметрии › Кристаллографическое ограничение](<math/algebra/groups-symmetry.md#кристаллографическое-ограничение>) |
| E/R/R-разбор | разбор E/R/R темы [Построения циркулем и линейкой](<math/geometry/constructions.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [11.4 Группы симметрии над Q; норменные формы; конечные поля](<math/Том Математика/11 Алгебра, поля, Галуа/04 Группы симметрии над Q; норменные формы; конечные поля.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Симметрии и Элемент-роли конечного порядка | [Алгебра › Группы и симметрии › Группы симметрии над ℚ и элементы конечного порядка](<math/algebra/groups-symmetry.md#группы-симметрии-над-ℚ-и-элементы-конечного-порядка>) |
| Норменные формы и башня Гурвица | [Алгебра › Теория полей › Норменные формы и башня Гурвица](<math/algebra/field-theory.md#норменные-формы-и-башня-гурвица>) |
| Конечные поля F\_p | [Алгебра › Теория полей › Конечные поля F\_p](<math/algebra/field-theory.md#конечные-поля-f_p>) |
| E/R/R-разбор | разбор E/R/R темы [Теория полей](<math/algebra/field-theory.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [11.5 Группа Галуа: конкретное соответствие и неразрешимость квинтики](<math/Том Математика/11 Алгебра, поля, Галуа/05 Группа Галуа конкретное соответствие и неразрешимость квинтики.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Настоящее соответствие Галуа для ℚ\[√2,√3\] | [Алгебра › Теория Галуа › Соответствие Галуа для ℚ(√2, √3)](<math/algebra/galois-theory.md#соответствие-галуа-для-ℚ2-3>) |
| Группа симметрий корней: от S₃ к S₅ | [Алгебра › Теория Галуа › Группа симметрий корней — от S₃ к S₅](<math/algebra/galois-theory.md#группа-симметрий-корней--от-s-к-s>) |
| Неразрешимость через производный ряд | [Алгебра › Теория Галуа › Неразрешимость уравнения пятой степени](<math/algebra/galois-theory.md#неразрешимость-уравнения-пятой-степени>) |
| E/R/R-разбор и честные границы | разбор E/R/R темы [Теория Галуа](<math/algebra/galois-theory.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

### [11.6 Синтез и карта границ](<math/Том Математика/11 Алгебра, поля, Галуа/06 Синтез и карта границ.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Галуа-в-ToS: единая картина | [Алгебра › Теория Галуа › Галуа в Теории Систем — единая картина и карта границ](<math/algebra/galois-theory.md#галуа-в-теории-систем--единая-картина-и-карта-границ>) |
| Алгебраическое замыкание ℚ как процесс | [Алгебра › Теория полей › Алгебраическое замыкание ℚ как процесс](<math/algebra/field-theory.md#алгебраическое-замыкание-ℚ-как-процесс>) |
| Карта границ Части XI | [Алгебра › Теория Галуа › Галуа в Теории Систем — единая картина и карта границ](<math/algebra/galois-theory.md#галуа-в-теории-систем--единая-картина-и-карта-границ>) |
| E/R/R-разбор Части XI | разбор E/R/R темы [Теория Галуа](<math/algebra/galois-theory.md#разбор-err>) |
| Итог Части XI | остаётся в томе (вводный раздел или итог главы) |

### [12.3 Группы вращений над Q: SO(2), кватернионы, SU(2)](<math/Том Математика/12 Геометрия, многообразия, группы Ли/03 Группы вращений над Q SO(2), кватернионы, SU(2).md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Вращение как рациональная точка: группа SO(2,ℚ) | [Геометрия › Группы и алгебры Ли › Рациональные вращения SO(2, ℚ)](<math/geometry/lie-theory.md#рациональные-вращения-so2-ℚ>) |
| Кватернионы и двойное накрытие SU(2)→SO(3) | [Геометрия › Группы и алгебры Ли › Кватернионы и накрытие SU(2) → SO(3)](<math/geometry/lie-theory.md#кватернионы-и-накрытие-su2--so3>) |
| Конечные симметрии и кристаллографическое ограничение | [Алгебра › Группы и симметрии › Кристаллографическое ограничение](<math/algebra/groups-symmetry.md#кристаллографическое-ограничение>) |
| E/R/R-разбор | разбор E/R/R темы [Группы и алгебры Ли](<math/geometry/lie-theory.md#разбор-err>) |
| Итог и переход | остаётся в томе (вводный раздел или итог главы) |

---

Файлы формализации направления — [[math/db/algebra|страница направления в базе]]: 55 файлов, на которые ссылаются главы направления.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
