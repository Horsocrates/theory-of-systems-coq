---
title: "Анализ"
description: "Направление раздела «Математика»: Непрерывность, Дифференциальное исчисление, Интегральное исчисление, Функции как процессы, Теория меры и интеграл Лебега, Функциональный анализ, Гармонический анализ, Нестандартный анализ."
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

Направление раздела [[math/index|«Математика»]]: 8 тем, 67 подтем. Подтемы собраны из глав тома V.3–V.7, VI.1–VI.6, VII.1–VII.5, VIII.2, VIII.3, XVI.1–XVI.6, XIX.1–XIX.5, XIX.7; у каждой — места в томе и файлы формализации, на которые эти места ссылаются.

<nav class="mc-toc" data-mc-toc aria-label="Разделы страницы"><div class="mc-toc-in"><a href="#непрерывность" data-router-ignore data-no-popover="true">Непрерывность</a><a href="#дифференциальное-исчисление" data-router-ignore data-no-popover="true">Дифференциальное исчисление</a><a href="#интегральное-исчисление" data-router-ignore data-no-popover="true">Интегральное исчисление</a><a href="#функции-как-процессы" data-router-ignore data-no-popover="true">Функции как процессы</a><a href="#теория-меры-и-интеграл-лебега" data-router-ignore data-no-popover="true">Теория меры и интеграл Лебега</a><a href="#функциональный-анализ" data-router-ignore data-no-popover="true">Функциональный анализ</a><a href="#гармонический-анализ" data-router-ignore data-no-popover="true">Гармонический анализ</a><a href="#нестандартный-анализ" data-router-ignore data-no-popover="true">Нестандартный анализ</a><a href="#как-собрано-направление" data-router-ignore data-no-popover="true">Как собрано направление</a></div></nav>

## Непрерывность

**[Текст темы →](<math/analysis/continuity.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Непрерывность — определение через δ и ε](<math/analysis/continuity.md#непрерывность--определение-через-δ-и-ε>)** | **V.3** [От топологии к непрерывности](<math/Том Математика/05 Топология и анализ процессов/03 Непрерывность.md#от-топологии-к-непрерывности>) · [Непрерывность: топологическое лицо](<math/Том Математика/05 Топология и анализ процессов/03 Непрерывность.md#непрерывность-топологическое-лицо>) | [[math/db/src/analysis/Continuity.v.md\|Continuity.v]], [[math/db/src/CantorHeineQ.v.md\|CantorHeineQ.v]], [[math/db/src/EVT_ArgmaxNotCauchy.v.md\|EVT_ArgmaxNotCauchy.v]], [[math/db/src/process/ProcessEVT.v.md\|ProcessEVT.v]], [[math/db/src/process/ProcessIVT.v.md\|ProcessIVT.v]], [[math/db/src/stdlib/ProcessContinuity.v.md\|ProcessContinuity.v]], [[math/db/src/stdlib/Topology.v.md\|Topology.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]], [[math/db/continuity\|ещё 1]] |
| **[Равномерная непрерывность и липшицевость](<math/analysis/continuity.md#равномерная-непрерывность-и-липшицевость>)** | **V.3** [Равномерная непрерывность и граница ℚ](<math/Том Математика/05 Топология и анализ процессов/03 Непрерывность.md#равномерная-непрерывность-и-граница-ℚ>) | [[math/db/src/analysis/Continuity.v.md\|Continuity.v]], [[math/db/src/analysis/HeineBorelComplete.v.md\|HeineBorelComplete.v]], [[math/db/src/CantorHeineQ.v.md\|CantorHeineQ.v]], [[math/db/src/EVT_ERR.v.md\|EVT_ERR.v]], [[math/db/src/EVT_idx.v.md\|EVT_idx.v]], [[math/db/src/IVT_ERR.v.md\|IVT_ERR.v]], [[math/db/src/UniformConvergence.v.md\|UniformConvergence.v]] |
| **[Теорема о промежуточном значении](<math/analysis/continuity.md#теорема-о-промежуточном-значении>)** | **V.3** [Теорема о промежуточном значении: бисекция](<math/Том Математика/05 Топология и анализ процессов/03 Непрерывность.md#теорема-о-промежуточном-значении-бисекция>) · [IVT на трёх уровнях](<math/Том Математика/05 Топология и анализ процессов/03 Непрерывность.md#ivt-на-трёх-уровнях>) | [[math/db/src/analysis/Continuity.v.md\|Continuity.v]], [[math/db/src/Archimedean_ERR.v.md\|Archimedean_ERR.v]], [[math/db/src/CauchyReal.v.md\|CauchyReal.v]], [[math/db/src/EVT_ERR.v.md\|EVT_ERR.v]], [[math/db/src/IVT_CauchyReal.v.md\|IVT_CauchyReal.v]], [[math/db/src/IVT_ERR.v.md\|IVT_ERR.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessIVT.v.md\|ProcessIVT.v]] |
| **[Теорема об экстремуме](<math/analysis/continuity.md#теорема-об-экстремуме>)** | **V.3** [Теорема об экстремуме: сетка](<math/Том Математика/05 Топология и анализ процессов/03 Непрерывность.md#теорема-об-экстремуме-сетка>) · [EVT: argmax-версия, index-версия, обёртка](<math/Том Математика/05 Топология и анализ процессов/03 Непрерывность.md#evt-argmax-версия-index-версия-обёртка>) | [[math/db/src/analysis/Continuity.v.md\|Continuity.v]], [[math/db/src/EVT_ArgmaxNotCauchy.v.md\|EVT_ArgmaxNotCauchy.v]], [[math/db/src/EVT_ERR.v.md\|EVT_ERR.v]], [[math/db/src/EVT_idx.v.md\|EVT_idx.v]], [[math/db/src/IVT_ERR.v.md\|IVT_ERR.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessEVT.v.md\|ProcessEVT.v]], [[math/db/src/process/ProcessIVT.v.md\|ProcessIVT.v]] |
| **[Равномерный предел непрерывных функций](<math/analysis/continuity.md#равномерный-предел-непрерывных-функций>)** | **V.3** [Равномерный предел, связь и итог главы](<math/Том Математика/05 Топология и анализ процессов/03 Непрерывность.md#равномерный-предел-связь-и-итог-главы>) | [[math/db/src/analysis/Continuity.v.md\|Continuity.v]], [[math/db/src/analysis/HeineBorelComplete.v.md\|HeineBorelComplete.v]], [[math/db/src/CauchyReal.v.md\|CauchyReal.v]], [[math/db/src/EVT_ArgmaxNotCauchy.v.md\|EVT_ArgmaxNotCauchy.v]], [[math/db/src/EVT_ERR.v.md\|EVT_ERR.v]], [[math/db/src/EVT_idx.v.md\|EVT_idx.v]], [[math/db/src/IVT_CauchyReal.v.md\|IVT_CauchyReal.v]], [[math/db/src/IVT_ERR.v.md\|IVT_ERR.v]], [[math/db/continuity\|ещё 5]] |

Все файлы темы, к которым её относит том, — в [[math/db/continuity|базе формализации]].

## Дифференциальное исчисление

**[Текст темы →](<math/analysis/differential-calculus.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Производная без деления](<math/analysis/differential-calculus.md#производная-без-деления>)** | **V.4** [Зачем производная без деления](<math/Том Математика/05 Топология и анализ процессов/04 Производная.md#зачем-производная-без-деления>) | [[math/db/src/Differentiation.v.md\|Differentiation.v]], [[math/db/src/MeanValueTheorem.v.md\|MeanValueTheorem.v]], [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessDerivative.v.md\|ProcessDerivative.v]], [[math/db/src/RealPointSetoid.v.md\|RealPointSetoid.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Правила дифференцирования](<math/analysis/differential-calculus.md#правила-дифференцирования>)** | **V.4** [Базовые правила дифференцирования](<math/Том Математика/05 Топология и анализ процессов/04 Производная.md#базовые-правила-дифференцирования>) · [Произведение и степень](<math/Том Математика/05 Топология и анализ процессов/04 Производная.md#произведение-и-степень>) | [[math/db/src/Differentiation.v.md\|Differentiation.v]], [[math/db/src/process/ProcessDerivative.v.md\|ProcessDerivative.v]], [[math/db/src/SeriesConvergence.v.md\|SeriesConvergence.v]] |
| **[Дифференцируемость и непрерывность](<math/analysis/differential-calculus.md#дифференцируемость-и-непрерывность>)** | **V.4** [Дифференцируемость влечёт непрерывность](<math/Том Математика/05 Топология и анализ процессов/04 Производная.md#дифференцируемость-влечёт-непрерывность>) | [[math/db/src/Differentiation.v.md\|Differentiation.v]], [[math/db/src/process/ProcessDerivative.v.md\|ProcessDerivative.v]], [[math/db/src/stdlib/Topology.v.md\|Topology.v]] |
| **[Единственность производной и теорема Ферма](<math/analysis/differential-calculus.md#единственность-производной-и-теорема-ферма>)** | **V.4** [Единственность и теорема Ферма](<math/Том Математика/05 Топология и анализ процессов/04 Производная.md#единственность-и-теорема-ферма>) | [[math/db/src/Differentiation.v.md\|Differentiation.v]], [[math/db/src/GradientDescent.v.md\|GradientDescent.v]], [[math/db/src/process/ProcessDerivative.v.md\|ProcessDerivative.v]] |
| **[Теорема о среднем](<math/analysis/differential-calculus.md#теорема-о-среднем>)** | **V.4** [Теорема о среднем: walk-точки](<math/Том Математика/05 Топология и анализ процессов/04 Производная.md#теорема-о-среднем-walk-точки>) | [[math/db/src/Differentiation.v.md\|Differentiation.v]], [[math/db/src/EVT_idx.v.md\|EVT_idx.v]], [[math/db/src/MeanValueTheorem.v.md\|MeanValueTheorem.v]] |
| **[Монотонность и липшицевость из производной](<math/analysis/differential-calculus.md#монотонность-и-липшицевость-из-производной>)** | **V.4** [Следствия: монотонность и Липшиц](<math/Том Математика/05 Топология и анализ процессов/04 Производная.md#следствия-монотонность-и-липшиц>) | [[math/db/src/Differentiation.v.md\|Differentiation.v]], [[math/db/src/MeanValueTheorem.v.md\|MeanValueTheorem.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/differential-calculus|базе формализации]].

## Интегральное исчисление

**[Текст темы →](<math/analysis/integral-calculus.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Интеграл как процесс накопления](<math/analysis/integral-calculus.md#интеграл-как-процесс-накопления>)** | **V.5** [Интеграл как процесс накопления](<math/Том Математика/05 Топология и анализ процессов/05 Интеграл.md#интеграл-как-процесс-накопления>) · [Интеграл простых функций](<math/Том Математика/05 Топология и анализ процессов/05 Интеграл.md#интеграл-простых-функций>) | [[math/db/src/analysis/StepIntegral.v.md\|StepIntegral.v]], [[math/db/src/IntegralApplications.v.md\|IntegralApplications.v]], [[math/db/src/MeanValueTheorem.v.md\|MeanValueTheorem.v]], [[math/db/src/process/ProcessAnalysis.v.md\|ProcessAnalysis.v]], [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessDerivative.v.md\|ProcessDerivative.v]], [[math/db/src/process/ProcessFTC.v.md\|ProcessFTC.v]], [[math/db/integral-calculus\|ещё 5]] |
| **[Свойства интеграла](<math/analysis/integral-calculus.md#свойства-интеграла>)** | **V.5** [Линейность интеграла](<math/Том Математика/05 Топология и анализ процессов/05 Интеграл.md#линейность-интеграла>) · [Монотонность и неотрицательность](<math/Том Математика/05 Топология и анализ процессов/05 Интеграл.md#монотонность-и-неотрицательность>) | [[math/db/src/analysis/FTC.v.md\|FTC.v]], [[math/db/src/analysis/StepIntegral.v.md\|StepIntegral.v]], [[math/db/src/IntegralApplications.v.md\|IntegralApplications.v]], [[math/db/src/process/ProcessIntegral.v.md\|ProcessIntegral.v]], [[math/db/src/RiemannIntegration.v.md\|RiemannIntegration.v]] |
| **[Интегрируемость как свойство Коши](<math/analysis/integral-calculus.md#интегрируемость-как-свойство-коши>)** | **V.5** [Сходимость: интегрируемость как свойство Коши](<math/Том Математика/05 Топология и анализ процессов/05 Интеграл.md#сходимость-интегрируемость-как-свойство-коши>) · [Граница главы: что интеграл готовит для FTC](<math/Том Математика/05 Топология и анализ процессов/05 Интеграл.md#граница-главы-что-интеграл-готовит-для-ftc>) | [[math/db/src/analysis/FTC.v.md\|FTC.v]], [[math/db/src/IntegralApplications.v.md\|IntegralApplications.v]], [[math/db/src/MeanValueTheorem.v.md\|MeanValueTheorem.v]], [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessDerivative.v.md\|ProcessDerivative.v]], [[math/db/src/process/ProcessFTC.v.md\|ProcessFTC.v]], [[math/db/src/process/ProcessIntegral.v.md\|ProcessIntegral.v]], [[math/db/src/RiemannIntegration.v.md\|RiemannIntegration.v]] |
| **[Вычислительные примеры](<math/analysis/integral-calculus.md#вычислительные-примеры>)** | **V.5** [Вычислительные примеры](<math/Том Математика/05 Топология и анализ процессов/05 Интеграл.md#вычислительные-примеры>) | [[math/db/src/MeanValueTheorem.v.md\|MeanValueTheorem.v]], [[math/db/src/process/ProcessAnalysis.v.md\|ProcessAnalysis.v]], [[math/db/src/process/ProcessDerivative.v.md\|ProcessDerivative.v]], [[math/db/src/process/ProcessIntegral.v.md\|ProcessIntegral.v]], [[math/db/src/RiemannIntegration.v.md\|RiemannIntegration.v]], [[math/db/src/stdlib/ProcessIntegration.v.md\|ProcessIntegration.v]] |
| **[Основная теорема анализа](<math/analysis/integral-calculus.md#основная-теорема-анализа>)** | **V.6** [Основная теорема как процессная связь](<math/Том Математика/05 Топология и анализ процессов/06 Основная теорема анализа.md#основная-теорема-как-процессная-связь>) · [Сеточная теорема и телескоп](<math/Том Математика/05 Топология и анализ процессов/06 Основная теорема анализа.md#сеточная-теорема-и-телескоп>) · [Точные и регулярные случаи](<math/Том Математика/05 Топология и анализ процессов/06 Основная теорема анализа.md#точные-и-регулярные-случаи>) · [Следствия основной теоремы](<math/Том Математика/05 Топология и анализ процессов/06 Основная теорема анализа.md#следствия-основной-теоремы>) | [[math/db/src/analysis/FTC.v.md\|FTC.v]], [[math/db/src/IntegralApplications.v.md\|IntegralApplications.v]], [[math/db/src/MeanValueTheorem.v.md\|MeanValueTheorem.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessDerivative.v.md\|ProcessDerivative.v]], [[math/db/src/process/ProcessFTC.v.md\|ProcessFTC.v]], [[math/db/src/process/ProcessIntegral.v.md\|ProcessIntegral.v]], [[math/db/src/RiemannIntegration.v.md\|RiemannIntegration.v]] |
| **[Интегрирование по частям](<math/analysis/integral-calculus.md#интегрирование-по-частям>)** | **V.6** [Правило произведения и интегрирование по частям](<math/Том Математика/05 Топология и анализ процессов/06 Основная теорема анализа.md#правило-произведения-и-интегрирование-по-частям>) | [[math/db/src/IntegralApplications.v.md\|IntegralApplications.v]], [[math/db/src/RiemannIntegration.v.md\|RiemannIntegration.v]] |
| **[Первообразная и замена переменной](<math/analysis/integral-calculus.md#первообразная-и-замена-переменной>)** | **V.6** [Единственность первообразной и замена переменной](<math/Том Математика/05 Топология и анализ процессов/06 Основная теорема анализа.md#единственность-первообразной-и-замена-переменной>) | [[math/db/src/analysis/FTC.v.md\|FTC.v]], [[math/db/src/IntegralApplications.v.md\|IntegralApplications.v]], [[math/db/src/MeanValueTheorem.v.md\|MeanValueTheorem.v]], [[math/db/src/RiemannIntegration.v.md\|RiemannIntegration.v]] |
| **[Двойственность производной и интеграла; слабые производные](<math/analysis/integral-calculus.md#двойственность-производной-и-интеграла-слабые-производные>)** | **V.6** [Двойственность производной и интеграла. Мост к слабым производным](<math/Том Математика/05 Топология и анализ процессов/06 Основная теорема анализа.md#двойственность-производной-и-интеграла-мост-к-слабым-производным>) | [[math/db/src/analysis/FTC.v.md\|FTC.v]], [[math/db/src/Differentiation.v.md\|Differentiation.v]], [[math/db/src/IntegralApplications.v.md\|IntegralApplications.v]], [[math/db/src/process/ProcessDerivative.v.md\|ProcessDerivative.v]], [[math/db/src/process/ProcessFTC.v.md\|ProcessFTC.v]], [[math/db/src/process/ProcessIntegral.v.md\|ProcessIntegral.v]], [[math/db/src/RiemannIntegration.v.md\|RiemannIntegration.v]] |
| **[Кратные интегралы — теорема Фубини](<math/analysis/integral-calculus.md#кратные-интегралы--теорема-фубини>)** | **V.7** [Теорема Фубини на процессах](<math/Том Математика/05 Топология и анализ процессов/07 Теорема Фубини на процессах.md>) (вся глава) | [[math/db/src/analysis/DominatedConvergence.v.md\|DominatedConvergence.v]], [[math/db/src/analysis/FubiniProcess.v.md\|FubiniProcess.v]], [[math/db/src/analysis/HeineBorelComplete.v.md\|HeineBorelComplete.v]], [[math/db/src/analysis/StepIntegral.v.md\|StepIntegral.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessFubiniGeneral.v.md\|ProcessFubiniGeneral.v]], [[math/db/src/RealPointSetoid.v.md\|RealPointSetoid.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/integral-calculus|базе формализации]].

## Функции как процессы

**[Текст темы →](<math/analysis/functions-as-processes.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Реификация — функция как коэффициент-процесс](<math/analysis/functions-as-processes.md#реификация--функция-как-коэффициент-процесс>)** | **XVI.1** [Онтологическая асимметрия: числа реифицированы, функции — нет](<math/Том Математика/16 Функция как процесс/01 Граница финитизации на уровне функций.md#онтологическая-асимметрия-числа-реифицированы-функции--нет>) · [Реификация: функция как коэффициент-процесс](<math/Том Математика/16 Функция как процесс/01 Граница финитизации на уровне функций.md#реификация-функция-как-коэффициент-процесс>) · [Граница Element/role-limit на функциях](<math/Том Математика/16 Функция как процесс/01 Граница финитизации на уровне функций.md#граница-elementrole-limit-на-функциях>) | [[math/db/src/FormalPowerSeries.v.md\|FormalPowerSeries.v]] |
| **[Исчисление формальных рядов — сумма, свёртка, кольцо](<math/analysis/functions-as-processes.md#исчисление-формальных-рядов--сумма-свёртка-кольцо>)** | **XVI.2** [Сложение, масштаб и свёртка](<math/Том Математика/16 Функция как процесс/02 Исчисление функций-процессов.md#сложение-масштаб-и-свёртка>) · [Кольцевая структура: коммутативность, ассоциативность, единица](<math/Том Математика/16 Функция как процесс/02 Исчисление функций-процессов.md#кольцевая-структура-коммутативность-ассоциативность-единица>) | [[math/db/src/FormalPowerSeries.v.md\|FormalPowerSeries.v]] |
| **[Формальная производная и правило Лейбница](<math/analysis/functions-as-processes.md#формальная-производная-и-правило-лейбница>)** | **XVI.2** [Формальная производная: дифференцирование без предела](<math/Том Математика/16 Функция как процесс/02 Исчисление функций-процессов.md#формальная-производная-дифференцирование-без-предела>) · [Правило Лейбница и правило степени](<math/Том Математика/16 Функция как процесс/02 Исчисление функций-процессов.md#правило-лейбница-и-правило-степени>) | [[math/db/src/FormalPowerSeries.v.md\|FormalPowerSeries.v]] |
| **[Композиция рядов и цепное правило](<math/analysis/functions-as-processes.md#композиция-рядов-и-цепное-правило>)** | **XVI.3** [Композиция рядов](<math/Том Математика/16 Функция как процесс/03 Композиция, цепное правило и формальное сердце E∘ L.md#композиция-рядов>) · [Цепное правило](<math/Том Математика/16 Функция как процесс/03 Композиция, цепное правило и формальное сердце E∘ L.md#цепное-правило>) | [[math/db/src/FormalPowerSeries.v.md\|FormalPowerSeries.v]] |
| **[Экспонента и логарифм рядов](<math/analysis/functions-as-processes.md#экспонента-и-логарифм-рядов>)** | **XVI.3** [Структурное сердце: ОДУ геометрической](<math/Том Математика/16 Функция как процесс/03 Композиция, цепное правило и формальное сердце E∘ L.md#структурное-сердце-оду-геометрической>) · [Формальное сердце: e^(-ln(1-x)) \= 1/(1-x)](<math/Том Математика/16 Функция как процесс/03 Композиция, цепное правило и формальное сердце E∘ L.md#формальное-сердце-e-ln1-x--11-x>) | [[math/db/src/FormalPowerSeries.v.md\|FormalPowerSeries.v]] |
| **[Число e как процесс](<math/analysis/functions-as-processes.md#число-e-как-процесс>)** | **VIII.2** [Последовательность (1+1/N)^N как процесс к e](<math/Том Математика/08 Обыкновенные дифференциальные уравнения/02 Метод Эйлера решение на сетке.md#последовательность-11nn-как-процесс-к-e>) | [[math/db/src/analysis/EulerTrajectoryGeneral.v.md\|EulerTrajectoryGeneral.v]], [[math/db/src/analysis/PicardLindelof.v.md\|PicardLindelof.v]], [[math/db/src/ExpFunctionalEquation.v.md\|ExpFunctionalEquation.v]], [[math/db/src/foundation/EulerProcessRoleLimit.v.md\|EulerProcessRoleLimit.v]], [[math/db/src/PowerSeries.v.md\|PowerSeries.v]], [[math/db/src/process/ProcessExpLadder.v.md\|ProcessExpLadder.v]], [[math/db/src/process/ProcessExpProcess.v.md\|ProcessExpProcess.v]], [[math/db/src/ProcessExp.v.md\|ProcessExp.v]] |
| **[Процессная экспонента — теорема Мертенса](<math/analysis/functions-as-processes.md#процессная-экспонента--теорема-мертенса>)** | **XVI.4** [Процессная экспонента exp\_ℝ](<math/Том Математика/16 Функция как процесс/04 Процессная экспонента exp_ℝ.md>) (вся глава) | [[math/db/src/CauchyProduct.v.md\|CauchyProduct.v]], [[math/db/src/ExpFunctionalEquation.v.md\|ExpFunctionalEquation.v]], [[math/db/src/ProcessExp.v.md\|ProcessExp.v]] |
| **[Теорема Таннери и уравнение логарифма](<math/analysis/functions-as-processes.md#теорема-таннери-и-уравнение-логарифма>)** | **XVI.5** [Аналитический мост eval и теорема Таннери: замыкание уравнения логарифма](<math/Том Математика/16 Функция как процесс/05 Аналитический мост eval и теорема Таннери замыкание уравнения логарифма.md>) (вся глава) | [[math/db/src/FPSEval.v.md\|FPSEval.v]], [[math/db/src/LnMulClosed.v.md\|LnMulClosed.v]], [[math/db/src/LnMulReduction.v.md\|LnMulReduction.v]], [[math/db/src/Log2FunctionalEq.v.md\|Log2FunctionalEq.v]], [[math/db/src/PolyTimesGeom.v.md\|PolyTimesGeom.v]], [[math/db/src/Tannery.v.md\|Tannery.v]] |
| **[Лестница реификации — число, функция, функционал](<math/analysis/functions-as-processes.md#лестница-реификации--число-функция-функционал>)** | **XVI.1** [Лестница реификации: число → функция → функционал](<math/Том Математика/16 Функция как процесс/01 Граница финитизации на уровне функций.md#лестница-реификации-число-to-функция-to-функционал>); **XVI.6** [Лестница реификации: число → функция → функционал](<math/Том Математика/16 Функция как процесс/06 Лестница реификации число → функция → функционал.md>) (вся глава) | [[math/db/src/FormalPowerSeries.v.md\|FormalPowerSeries.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/functions-as-processes|базе формализации]].

## Теория меры и интеграл Лебега

**[Текст темы →](<math/analysis/measure-theory.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Мера из интеграла](<math/analysis/measure-theory.md#мера-из-интеграла>)** | **VI.1** [Мера из интеграла, а не из σ-алгебры](<math/Том Математика/06 Меры и интегрирование/01 Мера как процесс приписывания.md#мера-из-интеграла-а-не-из-sigma-алгебры>) · [Неотрицательность и конечная аддитивность](<math/Том Математика/06 Меры и интегрирование/01 Мера как процесс приписывания.md#неотрицательность-и-конечная-аддитивность>) · [Счётная аддитивность как сходимость процесса](<math/Том Математика/06 Меры и интегрирование/01 Мера как процесс приписывания.md#счётная-аддитивность-как-сходимость-процесса>) | [[math/db/src/analysis/LebesgueMeasure.v.md\|LebesgueMeasure.v]], [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessMeasureIntervals.v.md\|ProcessMeasureIntervals.v]], [[math/db/src/process/ProcessMeasureTheory.v.md\|ProcessMeasureTheory.v]], [[math/db/src/process/ProcessSigmaAdditive.v.md\|ProcessSigmaAdditive.v]] |
| **[Доменно-явная мажоранта](<math/analysis/measure-theory.md#доменно-явная-мажоранта>)** | **VI.1** [Доменно-явная мажоранта — метод Части VI](<math/Том Математика/06 Меры и интегрирование/01 Мера как процесс приписывания.md#доменно-явная-мажоранта--метод-части-vi>); **VI.4** [Доменно-явная мажоранта](<math/Том Математика/06 Меры и интегрирование/04 Теоремы сходимости монотонная и мажорированная.md#доменно-явная-мажоранта>) | [[math/db/src/process/ProcessConvergenceTheorems.v.md\|ProcessConvergenceTheorems.v]], [[math/db/src/process/ProcessDCT.v.md\|ProcessDCT.v]], [[math/db/src/process/ProcessFatou.v.md\|ProcessFatou.v]] |
| **[Мера Лебега и объём Жордана](<math/analysis/measure-theory.md#мера-лебега-и-объём-жордана>)** | **VI.1** [Мера Лебега против объёма Жордана](<math/Том Математика/06 Меры и интегрирование/01 Мера как процесс приписывания.md#мера-лебега-против-объёма-жордана>) | [[math/db/src/process/ProcessCantorMeasure.v.md\|ProcessCantorMeasure.v]], [[math/db/src/process/ProcessMeasureIntervals.v.md\|ProcessMeasureIntervals.v]], [[math/db/src/process/ProcessNullCovers.v.md\|ProcessNullCovers.v]], [[math/db/src/process/ProcessRationalsNull.v.md\|ProcessRationalsNull.v]] |
| **[Мера Лебега на процессном континууме](<math/analysis/measure-theory.md#мера-лебега-на-процессном-континууме>)** | **VI.2** [Интервал и его инвариантность](<math/Том Математика/06 Меры и интегрирование/02 Мера Лебега на процессном континууме.md#интервал-и-его-инвариантность>) · [От интервалов к объединениям](<math/Том Математика/06 Меры и интегрирование/02 Мера Лебега на процессном континууме.md#от-интервалов-к-объединениям>) · [Чем была бы внешняя мера — и почему её здесь нет](<math/Том Математика/06 Меры и интегрирование/02 Мера Лебега на процессном континууме.md#чем-была-бы-внешняя-мера--и-почему-её-здесь-нет>) · [Мера на всём процессном континууме](<math/Том Математика/06 Меры и интегрирование/02 Мера Лебега на процессном континууме.md#мера-на-всём-процессном-континууме>) | [[math/db/src/analysis/LebesgueMeasure.v.md\|LebesgueMeasure.v]], [[math/db/src/CauchyReal.v.md\|CauchyReal.v]], [[math/db/src/MonotoneConvergence.v.md\|MonotoneConvergence.v]], [[math/db/src/nonstandard/SeedMeasureBridge.v.md\|SeedMeasureBridge.v]], [[math/db/src/process/ProcessMeasureIntervals.v.md\|ProcessMeasureIntervals.v]], [[math/db/src/process/ProcessSigmaAdditive.v.md\|ProcessSigmaAdditive.v]] |
| **[Множества меры нуль — счётное и канторово](<math/analysis/measure-theory.md#множества-меры-нуль--счётное-и-канторово>)** | **VI.2** [Множества меры нуль: счётное и канторово](<math/Том Математика/06 Меры и интегрирование/02 Мера Лебега на процессном континууме.md#множества-меры-нуль-счётное-и-канторово>) | [[math/db/src/process/ProcessCantorMeasure.v.md\|ProcessCantorMeasure.v]], [[math/db/src/process/ProcessNullCovers.v.md\|ProcessNullCovers.v]], [[math/db/src/process/ProcessRationalsNull.v.md\|ProcessRationalsNull.v]] |
| **[Мера без аксиомы выбора](<math/analysis/measure-theory.md#мера-без-аксиомы-выбора>)** | **VI.2** [Что теряется без Аксиомы Выбора — и почему это не потеря](<math/Том Математика/06 Меры и интегрирование/02 Мера Лебега на процессном континууме.md#что-теряется-без-аксиомы-выбора--и-почему-это-не-потеря>) | — |
| **[Измеримые функции и интеграл Лебега](<math/analysis/measure-theory.md#измеримые-функции-и-интеграл-лебега>)** | **VI.3** [Измеримые функции и интеграл Лебега](<math/Том Математика/06 Меры и интегрирование/03 Измеримые функции и интеграл Лебега.md>) (вся глава) | [[math/db/src/analysis/L1Space.v.md\|L1Space.v]], [[math/db/src/analysis/StepIntegral.v.md\|StepIntegral.v]], [[math/db/src/Measure.v.md\|Measure.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessL1Integrable.v.md\|ProcessL1Integrable.v]], [[math/db/src/process/ProcessLebesgue.v.md\|ProcessLebesgue.v]], [[math/db/src/process/ProcessMeasureIntervals.v.md\|ProcessMeasureIntervals.v]], [[math/db/src/process/ProcessSimple.v.md\|ProcessSimple.v]], [[math/db/measure-theory\|ещё 2]] |
| **[Теоремы сходимости — Беппо Леви, мажорированная, Фату](<math/analysis/measure-theory.md#теоремы-сходимости--беппо-леви-мажорированная-фату>)** | **VI.4** [Монотонная сходимость (Беппо Леви)](<math/Том Математика/06 Меры и интегрирование/04 Теоремы сходимости монотонная и мажорированная.md#монотонная-сходимость-беппо-леви>) · [Мажорированная сходимость как редукция](<math/Том Математика/06 Меры и интегрирование/04 Теоремы сходимости монотонная и мажорированная.md#мажорированная-сходимость-как-редукция>) · [Лемма Фату на процессном уровне](<math/Том Математика/06 Меры и интегрирование/04 Теоремы сходимости монотонная и мажорированная.md#лемма-фату-на-процессном-уровне>) | [[math/db/src/process/ProcessArithmetic.v.md\|ProcessArithmetic.v]], [[math/db/src/process/ProcessConvergenceTheorems.v.md\|ProcessConvergenceTheorems.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessDCT.v.md\|ProcessDCT.v]], [[math/db/src/process/ProcessFatou.v.md\|ProcessFatou.v]], [[math/db/src/process/ProcessMCT.v.md\|ProcessMCT.v]] |
| **[Теорема Радона–Никодима](<math/analysis/measure-theory.md#теорема-радонаникодима>)** | **VI.5** [Мартингальная теорема Радона–Никодима: от башни мер к плотности в L^1](<math/Том Математика/06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость.md#мартингальная-теорема-радонаникодима-от-башни-мер-к-плотности-в-l1>) | [[math/db/src/process/ProcessL1Integrable.v.md\|ProcessL1Integrable.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/measure-theory|базе формализации]].

## Функциональный анализ

**[Текст темы →](<math/analysis/functional-analysis.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Пространства L¹ и L²](<math/analysis/functional-analysis.md#пространства-l-и-l>)** | **VI.5** [L^1: итог Главы 6.3 и место в иерархии](<math/Том Математика/06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость.md#l1-итог-главы-63-и-место-в-иерархии>) · [Квадратная L^2-дистанция и бескорневая оценка](<math/Том Математика/06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость.md#квадратная-l2-дистанция-и-бескорневая-оценка>) | [[math/db/src/analysis/L1Space.v.md\|L1Space.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessL1Integrable.v.md\|ProcessL1Integrable.v]], [[math/db/src/process/ProcessL2CauchySchwarz.v.md\|ProcessL2CauchySchwarz.v]], [[math/db/src/process/ProcessL2Orthonormal.v.md\|ProcessL2Orthonormal.v]], [[math/db/src/process/ProcessL2Triangle.v.md\|ProcessL2Triangle.v]] |
| **[Неравенство Коши–Шварца](<math/analysis/functional-analysis.md#неравенство-кошишварца>)** | **VI.5** [Скалярное произведение и неравенство Коши–Шварца](<math/Том Математика/06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость.md#скалярное-произведение-и-неравенство-кошишварца>) | [[math/db/src/process/ProcessL2CauchySchwarz.v.md\|ProcessL2CauchySchwarz.v]], [[math/db/src/process/ProcessL2Orthonormal.v.md\|ProcessL2Orthonormal.v]] |
| **[Проекция, теорема Пифагора, неравенство Бесселя](<math/analysis/functional-analysis.md#проекция-теорема-пифагора-неравенство-бесселя>)** | **VI.5** [Наилучшее приближение: проекция, Пифагор, Бессель](<math/Том Математика/06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость.md#наилучшее-приближение-проекция-пифагор-бессель>) | [[math/db/src/process/ProcessFubiniGeneral.v.md\|ProcessFubiniGeneral.v]], [[math/db/src/process/ProcessL2Bessel.v.md\|ProcessL2Bessel.v]], [[math/db/src/process/ProcessL2BesselGeneral.v.md\|ProcessL2BesselGeneral.v]], [[math/db/src/process/ProcessL2Orthonormal.v.md\|ProcessL2Orthonormal.v]] |
| **[Парсеваль и Рисс–Фишер — полнота](<math/analysis/functional-analysis.md#парсеваль-и-риссфишер--полнота>)** | **VI.5** [Парсеваль: конечный критерий полноты](<math/Том Математика/06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость.md#парсеваль-конечный-критерий-полноты>) · [Рисс–Фишер: полнота по построению](<math/Том Математика/06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость.md#риссфишер-полнота-по-построению>) | [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessL2Orthonormal.v.md\|ProcessL2Orthonormal.v]], [[math/db/src/process/ProcessL2Parseval.v.md\|ProcessL2Parseval.v]], [[math/db/src/process/ProcessL2RieszFischer.v.md\|ProcessL2RieszFischer.v]] |
| **[Самосопряжённые операторы и спектр](<math/analysis/functional-analysis.md#самосопряжённые-операторы-и-спектр>)** | **VI.6** [Самосопряжённые операторы](<math/Том Математика/06 Меры и интегрирование/06 Операторы на L^2 самосопряжённость, спектр и мост в квантовую динамику.md#самосопряжённые-операторы>) · [Спектр: отношение Рэлея и ортогональность](<math/Том Математика/06 Меры и интегрирование/06 Операторы на L^2 самосопряжённость, спектр и мост в квантовую динамику.md#спектр-отношение-рэлея-и-ортогональность>) | [[math/db/src/process/ProcessCompactSpectral.v.md\|ProcessCompactSpectral.v]], [[math/db/src/process/ProcessFubiniGeneral.v.md\|ProcessFubiniGeneral.v]], [[math/db/src/process/ProcessOperatorSpectrumEvolution.v.md\|ProcessOperatorSpectrumEvolution.v]], [[math/db/src/process/ProcessSelfAdjointSpectral.v.md\|ProcessSelfAdjointSpectral.v]] |
| **[Оператор координаты и канонический коммутатор](<math/analysis/functional-analysis.md#оператор-координаты-и-канонический-коммутатор>)** | **VI.6** [Оператор координаты на решётке](<math/Том Математика/06 Меры и интегрирование/06 Операторы на L^2 самосопряжённость, спектр и мост в квантовую динамику.md#оператор-координаты-на-решётке>) · [Канонический коммутатор: почему операторы бесконечномерны](<math/Том Математика/06 Меры и интегрирование/06 Операторы на L^2 самосопряжённость, спектр и мост в квантовую динамику.md#канонический-коммутатор-почему-операторы-бесконечномерны>) | [[math/db/src/process/ProcessCanonicalCommutator.v.md\|ProcessCanonicalCommutator.v]], [[math/db/src/process/ProcessLadderRational.v.md\|ProcessLadderRational.v]], [[math/db/src/process/ProcessOperatorSpectrumEvolution.v.md\|ProcessOperatorSpectrumEvolution.v]], [[math/db/src/process/ProcessPositionMomentum.v.md\|ProcessPositionMomentum.v]] |
| **[Сжатие и неподвижная точка](<math/analysis/functional-analysis.md#сжатие-и-неподвижная-точка>)** | **VIII.3** [Оператор Пикара есть сжатие](<math/Том Математика/08 Обыкновенные дифференциальные уравнения/03 Пикар–Линделёф оператор-сжатие на пространстве функций.md#оператор-пикара-есть-сжатие>) | [[math/db/src/process/ProcessPicardGridSolution.v.md\|ProcessPicardGridSolution.v]], [[math/db/src/process/ProcessPicardOperator.v.md\|ProcessPicardOperator.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/functional-analysis|базе формализации]].

## Гармонический анализ

**[Текст темы →](<math/analysis/harmonic-analysis.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Ортонормированные системы и коэффициенты Фурье](<math/analysis/harmonic-analysis.md#ортонормированные-системы-и-коэффициенты-фурье>)** | **VII.1** [Ортонормированная система и коэффициенты Фурье](<math/Том Математика/07 Гармонический анализ/01 Ортонормированные системы и коэффициенты Фурье.md#ортонормированная-система-и-коэффициенты-фурье>) | [[math/db/src/process/ProcessBestApproximation.v.md\|ProcessBestApproximation.v]], [[math/db/src/process/ProcessCompactSpectral.v.md\|ProcessCompactSpectral.v]], [[math/db/src/process/ProcessFubiniGeneral.v.md\|ProcessFubiniGeneral.v]], [[math/db/src/process/ProcessL2BesselGeneral.v.md\|ProcessL2BesselGeneral.v]], [[math/db/src/process/ProcessL2Orthonormal.v.md\|ProcessL2Orthonormal.v]], [[math/db/src/process/ProcessL2Parseval.v.md\|ProcessL2Parseval.v]], [[math/db/src/process/ProcessOrthonormalFourier.v.md\|ProcessOrthonormalFourier.v]] |
| **[Неравенство Бесселя и наилучшее приближение](<math/analysis/harmonic-analysis.md#неравенство-бесселя-и-наилучшее-приближение>)** | **VII.1** [Наилучшее приближение и неравенство Бесселя](<math/Том Математика/07 Гармонический анализ/01 Ортонормированные системы и коэффициенты Фурье.md#наилучшее-приближение-и-неравенство-бесселя>); **VII.4** [Наилучшее приближение и критерий полноты](<math/Том Математика/07 Гармонический анализ/04 Сходимость рядов Фурье в L2.md#наилучшее-приближение-и-критерий-полноты>) | [[math/db/src/process/ProcessL2BesselGeneral.v.md\|ProcessL2BesselGeneral.v]], [[math/db/src/process/ProcessL2Orthonormal.v.md\|ProcessL2Orthonormal.v]], [[math/db/src/process/ProcessL2Parseval.v.md\|ProcessL2Parseval.v]], [[math/db/src/process/ProcessOrthonormalFourier.v.md\|ProcessOrthonormalFourier.v]] |
| **[Равенство Парсеваля и полнота](<math/analysis/harmonic-analysis.md#равенство-парсеваля-и-полнота>)** | **VII.1** [Парсеваль как конечный критерий полноты](<math/Том Математика/07 Гармонический анализ/01 Ортонормированные системы и коэффициенты Фурье.md#парсеваль-как-конечный-критерий-полноты>) | [[math/db/src/process/ProcessL2Orthonormal.v.md\|ProcessL2Orthonormal.v]], [[math/db/src/process/ProcessL2Parseval.v.md\|ProcessL2Parseval.v]], [[math/db/src/process/ProcessOrthonormalFourier.v.md\|ProcessOrthonormalFourier.v]], [[math/db/src/stdlib/PythagoreanTriples.v.md\|PythagoreanTriples.v]] |
| **[Преобразование Уолша–Адамара](<math/analysis/harmonic-analysis.md#преобразование-уолшаадамара>)** | **VII.1** [Конкретная ортогональная система: Уолш–Адамар](<math/Том Математика/07 Гармонический анализ/01 Ортонормированные системы и коэффициенты Фурье.md#конкретная-ортогональная-система-уолшадамар>); **VII.2** [Матрица Адамара: рекурсия Сильвестра](<math/Том Математика/07 Гармонический анализ/02 Уолш–Адамар преобразование без трансцендентностей.md#матрица-адамара-рекурсия-сильвестра>) · [Ортогональность: H\_NᵀH\_N \= N· I](<math/Том Математика/07 Гармонический анализ/02 Уолш–Адамар преобразование без трансцендентностей.md#ортогональность-h_nmathsf-th_n--ncdot-i>) | [[math/db/src/process/ProcessFourierON.v.md\|ProcessFourierON.v]], [[math/db/src/process/ProcessOrthogonalWalsh.v.md\|ProcessOrthogonalWalsh.v]], [[math/db/src/process/ProcessWalshHadamard.v.md\|ProcessWalshHadamard.v]] |
| **[Функции Уолша — характеры булева куба](<math/analysis/harmonic-analysis.md#функции-уолша--характеры-булева-куба>)** | **VII.2** [Функции Уолша как характеры булева куба](<math/Том Математика/07 Гармонический анализ/02 Уолш–Адамар преобразование без трансцендентностей.md#функции-уолша-как-характеры-булева-куба>) | [[math/db/src/process/ProcessMCT.v.md\|ProcessMCT.v]], [[math/db/src/process/ProcessOrthogonalWalsh.v.md\|ProcessOrthogonalWalsh.v]], [[math/db/src/process/ProcessWalshCharacter.v.md\|ProcessWalshCharacter.v]], [[math/db/src/process/ProcessWalshConvolutionGeneral.v.md\|ProcessWalshConvolutionGeneral.v]], [[math/db/src/process/ProcessWalshHadamard.v.md\|ProcessWalshHadamard.v]] |
| **[Сохранение энергии — дискретный Планшерель](<math/analysis/harmonic-analysis.md#сохранение-энергии--дискретный-планшерель>)** | **VII.2** [Сохранение энергии и вентиль Адамара](<math/Том Математика/07 Гармонический анализ/02 Уолш–Адамар преобразование без трансцендентностей.md#сохранение-энергии-и-вентиль-адамара>) | [[math/db/src/process/ProcessFourierON.v.md\|ProcessFourierON.v]], [[math/db/src/process/ProcessHadamardGate.v.md\|ProcessHadamardGate.v]], [[math/db/src/process/ProcessHadamardGateSqrt2.v.md\|ProcessHadamardGateSqrt2.v]], [[math/db/src/stdlib/CliffordField.v.md\|CliffordField.v]], [[math/db/src/stdlib/WalshHadamardN.v.md\|WalshHadamardN.v]], [[math/db/src/stdlib/WalshOrthogonality.v.md\|WalshOrthogonality.v]], [[math/db/src/stdlib/WalshQuantum.v.md\|WalshQuantum.v]] |
| **[Тригонометрия и комплексное ДПФ — где граница](<math/analysis/harmonic-analysis.md#тригонометрия-и-комплексное-дпф--где-граница>)** | **VII.3** [Тригонометрия и комплексный DFT: где граница](<math/Том Математика/07 Гармонический анализ/03 Тригонометрия и комплексный DFT где граница.md>) (вся глава) | [[math/db/src/analysis/FourierBasis.v.md\|FourierBasis.v]], [[math/db/src/analysis/FourierBranchSynthesis.v.md\|FourierBranchSynthesis.v]], [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessDiscreteCharacters.v.md\|ProcessDiscreteCharacters.v]], [[math/db/src/process/ProcessDiscreteTrig.v.md\|ProcessDiscreteTrig.v]], [[math/db/src/process/ProcessFourierSeriesL2.v.md\|ProcessFourierSeriesL2.v]], [[math/db/src/process/ProcessGaussianQ.v.md\|ProcessGaussianQ.v]], [[math/db/src/process/ProcessIntegral.v.md\|ProcessIntegral.v]], [[math/db/harmonic-analysis\|ещё 6]] |
| **[Ряды Фурье в L² — сходимость усечений](<math/analysis/harmonic-analysis.md#ряды-фурье-в-l--сходимость-усечений>)** | **VII.4** [Сходимость как процесс усечений](<math/Том Математика/07 Гармонический анализ/04 Сходимость рядов Фурье в L2.md#сходимость-как-процесс-усечений>) · [Ошибка усечения равна хвостовой энергии](<math/Том Математика/07 Гармонический анализ/04 Сходимость рядов Фурье в L2.md#ошибка-усечения-равна-хвостовой-энергии>) | [[math/db/src/process/ProcessFourierCompression.v.md\|ProcessFourierCompression.v]], [[math/db/src/process/ProcessFourierConvergenceStd.v.md\|ProcessFourierConvergenceStd.v]], [[math/db/src/process/ProcessL2Orthonormal.v.md\|ProcessL2Orthonormal.v]], [[math/db/src/process/ProcessL2RieszFischer.v.md\|ProcessL2RieszFischer.v]], [[math/db/src/process/ProcessOrthonormalFourier.v.md\|ProcessOrthonormalFourier.v]] |
| **[Система Хаара](<math/analysis/harmonic-analysis.md#система-хаара>)** | **VII.4** [Многомасштабная система Хаара: единый базис на \[0,1\] без перестройки при N→∞](<math/Том Математика/07 Гармонический анализ/04 Сходимость рядов Фурье в L2.md#многомасштабная-система-хаара-единый-базис-на-01-без-перестройки-при-ntoinfty>) | — |
| **[Поточечная сходимость и явление Гиббса](<math/analysis/harmonic-analysis.md#поточечная-сходимость-и-явление-гиббса>)** | **VII.4** [Граница: завершённый ряд, поточечная сходимость, Гиббс](<math/Том Математика/07 Гармонический анализ/04 Сходимость рядов Фурье в L2.md#граница-завершённый-ряд-поточечная-сходимость-гиббс>) | — |
| **[Сжатие как спектральное усечение](<math/analysis/harmonic-analysis.md#сжатие-как-спектральное-усечение>)** | **VII.5** [Сжатие как спектральное усечение](<math/Том Математика/07 Гармонический анализ/05 Сжатие, быстрое преобразование, свёртка.md#сжатие-как-спектральное-усечение>) | [[math/db/src/process/ProcessFourierCompression.v.md\|ProcessFourierCompression.v]], [[math/db/src/process/ProcessOrthonormalFourier.v.md\|ProcessOrthonormalFourier.v]], [[math/db/src/process/ProcessWalshCompaction.v.md\|ProcessWalshCompaction.v]], [[math/db/src/process/ProcessWalshReconstruction.v.md\|ProcessWalshReconstruction.v]] |
| **[Быстрое преобразование](<math/analysis/harmonic-analysis.md#быстрое-преобразование>)** | **VII.5** [Быстрое преобразование: алгоритм равен матрице](<math/Том Математика/07 Гармонический анализ/05 Сжатие, быстрое преобразование, свёртка.md#быстрое-преобразование-алгоритм-равен-матрице>) | [[math/db/src/process/ProcessFastWalsh.v.md\|ProcessFastWalsh.v]], [[math/db/src/process/ProcessFastWalshCost.v.md\|ProcessFastWalshCost.v]], [[math/db/src/process/ProcessSelfAdjointSpectral.v.md\|ProcessSelfAdjointSpectral.v]] |
| **[Свёртка](<math/analysis/harmonic-analysis.md#свёртка>)** | **VII.5** [Свёртка: печать Фурье](<math/Том Математика/07 Гармонический анализ/05 Сжатие, быстрое преобразование, свёртка.md#свёртка-печать-фурье>) | [[math/db/src/process/ProcessWalshCharacter.v.md\|ProcessWalshCharacter.v]], [[math/db/src/process/ProcessWalshConvolutionGeneral.v.md\|ProcessWalshConvolutionGeneral.v]], [[math/db/src/process/ProcessWalshReconstruction.v.md\|ProcessWalshReconstruction.v]] |
| **[Рациональный гармонический анализ — итог](<math/analysis/harmonic-analysis.md#рациональный-гармонический-анализ--итог>)** | **VII.5** [Закрытие Части VII: рациональный гармонический анализ](<math/Том Математика/07 Гармонический анализ/05 Сжатие, быстрое преобразование, свёртка.md#закрытие-части-vii-рациональный-гармонический-анализ>) | [[math/db/src/process/ProcessDiscreteCharacters.v.md\|ProcessDiscreteCharacters.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/harmonic-analysis|базе формализации]].

## Нестандартный анализ

**[Текст темы →](<math/analysis/nonstandard-analysis.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Бесконечно малое как процесс](<math/analysis/nonstandard-analysis.md#бесконечно-малое-как-процесс>)** | **XIX.1** [Бесконечно малое — это процесс](<math/Том Математика/19 Нестандартный анализ над процессами/01 Бесконечно малое как процесс.md#бесконечно-малое--это-процесс>) | [[math/db/src/nonstandard/GermInfinitesimal.v.md\|GermInfinitesimal.v]] |
| **[Кольцо ростков и идеал бесконечно малых](<math/analysis/nonstandard-analysis.md#кольцо-ростков-и-идеал-бесконечно-малых>)** | **XIX.1** [Кольцо ростков: ω·δ\=1 и след отсутствующего ультрафильтра](<math/Том Математика/19 Нестандартный анализ над процессами/01 Бесконечно малое как процесс.md#кольцо-ростков-omegacdotdelta1-и-след-отсутствующего-ультрафильтра>) · [Бесконечно малые образуют идеал](<math/Том Математика/19 Нестандартный анализ над процессами/01 Бесконечно малое как процесс.md#бесконечно-малые-образуют-идеал>) | [[math/db/src/nonstandard/GermInfinitesimal.v.md\|GermInfinitesimal.v]] |
| **[Стандартная часть (тень)](<math/analysis/nonstandard-analysis.md#стандартная-часть-тень>)** | **XIX.2** [Тень: стандартная часть как частичная функция](<math/Том Математика/19 Нестандартный анализ над процессами/02 Тень, производная, интеграл исчисление как одна операция st.md#тень-стандартная-часть-как-частичная-функция>) | [[math/db/src/nonstandard/StandardPart.v.md\|StandardPart.v]] |
| **[Производная и интеграл через бесконечно малые](<math/analysis/nonstandard-analysis.md#производная-и-интеграл-через-бесконечно-малые>)** | **XIX.2** [Производная через бесконечно малое: Беркли вскрыт](<math/Том Математика/19 Нестандартный анализ над процессами/02 Тень, производная, интеграл исчисление как одна операция st.md#производная-через-бесконечно-малое-беркли-вскрыт>) · [Интеграл — тень гиперконечной суммы](<math/Том Математика/19 Нестандартный анализ над процессами/02 Тень, производная, интеграл исчисление как одна операция st.md#интеграл--тень-гиперконечной-суммы>) | [[math/db/src/nonstandard/DerivativeViaInfinitesimal.v.md\|DerivativeViaInfinitesimal.v]], [[math/db/src/nonstandard/HyperfiniteSum.v.md\|HyperfiniteSum.v]] |
| **[Кольцо, а не поле — один зазор](<math/analysis/nonstandard-analysis.md#кольцо-а-не-поле--один-зазор>)** | **XIX.3** [Кольцо, а не поле: один зазор — три формы](<math/Том Математика/19 Нестандартный анализ над процессами/03 Кольцо, а не поле один зазор — три формы.md>) (вся глава) | [[math/db/src/nonstandard/NonstandardOverProcessesSynthesis.v.md\|NonstandardOverProcessesSynthesis.v]], [[math/db/src/nonstandard/UltrafilterRoleLimit.v.md\|UltrafilterRoleLimit.v]], [[math/db/src/nonstandard/UndecidedHierarchy.v.md\|UndecidedHierarchy.v]], [[math/db/src/nonstandard/UnitZeroDivisorBoundary.v.md\|UnitZeroDivisorBoundary.v]] |
| **[Ультрафильтр как движок роль-предела](<math/analysis/nonstandard-analysis.md#ультрафильтр-как-движок-роль-предела>)** | **XIX.4** [Ультрафильтр как role-limit-движок](<math/Том Математика/19 Нестандартный анализ над процессами/04 Ультрафильтр как role-limit-движок.md>) (вся глава) | [[math/db/src/nonstandard/SeedMeasureBridge.v.md\|SeedMeasureBridge.v]], [[math/db/src/nonstandard/UltrafilterRoleLimit.v.md\|UltrafilterRoleLimit.v]] |
| **[Граница как обратимость; семя negb](<math/analysis/nonstandard-analysis.md#граница-как-обратимость-семя-negb>)** | **XIX.5** [Граница — это обратимость; одно семя negb](<math/Том Математика/19 Нестандартный анализ над процессами/05 Граница — это обратимость; одно семя negb.md>) (вся глава) | [[math/db/src/nonstandard/BoundaryIsInvertibility.v.md\|BoundaryIsInvertibility.v]], [[math/db/src/nonstandard/FinitizationBoundaryGeneratingStructure.v.md\|FinitizationBoundaryGeneratingStructure.v]], [[math/db/src/nonstandard/RoleLimitIsP1Shadow.v.md\|RoleLimitIsP1Shadow.v]], [[math/db/src/nonstandard/SeedDiagonalBridge.v.md\|SeedDiagonalBridge.v]], [[math/db/src/nonstandard/UnitZeroDivisorBoundary.v.md\|UnitZeroDivisorBoundary.v]] |
| **[Карта математики за границей](<math/analysis/nonstandard-analysis.md#карта-математики-за-границей>)** | **XIX.7** [Синтез: карта математики за границей](<math/Том Математика/19 Нестандартный анализ над процессами/07 Синтез карта математики за границей.md>) (вся глава) | [[math/db/src/foundation/RoleLimitLadder.v.md\|RoleLimitLadder.v]], [[math/db/src/foundation/ZFCAxiomLedger.v.md\|ZFCAxiomLedger.v]], [[math/db/src/nonstandard/NonstandardOverProcessesSynthesis.v.md\|NonstandardOverProcessesSynthesis.v]] |

Все файлы темы, к которым её относит том, — в [[math/db/nonstandard-analysis|базе формализации]].

## Как собрано направление

Направление собрано из глав тома. Каждый раздел главы уходит в подтему — здесь или в другом направлении; разбор E/R/R главы — в её домашнюю тему; вводный раздел и итог главы остаются в томе.

### [5.3 Непрерывность](<math/Том Математика/05 Топология и анализ процессов/03 Непрерывность.md>)

| Раздел главы | Куда |
|---|---|
| От топологии к непрерывности | [Анализ › Непрерывность › Непрерывность — определение через δ и ε](<math/analysis/continuity.md#непрерывность--определение-через-δ-и-ε>) |
| Непрерывность: топологическое лицо | [Анализ › Непрерывность › Непрерывность — определение через δ и ε](<math/analysis/continuity.md#непрерывность--определение-через-δ-и-ε>) |
| Равномерная непрерывность и граница ℚ | [Анализ › Непрерывность › Равномерная непрерывность и липшицевость](<math/analysis/continuity.md#равномерная-непрерывность-и-липшицевость>) |
| Теорема о промежуточном значении: бисекция | [Анализ › Непрерывность › Теорема о промежуточном значении](<math/analysis/continuity.md#теорема-о-промежуточном-значении>) |
| IVT на трёх уровнях | [Анализ › Непрерывность › Теорема о промежуточном значении](<math/analysis/continuity.md#теорема-о-промежуточном-значении>) |
| Теорема об экстремуме: сетка | [Анализ › Непрерывность › Теорема об экстремуме](<math/analysis/continuity.md#теорема-об-экстремуме>) |
| EVT: argmax-версия, index-версия, обёртка | [Анализ › Непрерывность › Теорема об экстремуме](<math/analysis/continuity.md#теорема-об-экстремуме>) |
| Равномерный предел, связь и итог главы | [Анализ › Непрерывность › Равномерный предел непрерывных функций](<math/analysis/continuity.md#равномерный-предел-непрерывных-функций>) |

### [5.4 Производная](<math/Том Математика/05 Топология и анализ процессов/04 Производная.md>)

| Раздел главы | Куда |
|---|---|
| Зачем производная без деления | [Анализ › Дифференциальное исчисление › Производная без деления](<math/analysis/differential-calculus.md#производная-без-деления>) |
| Базовые правила дифференцирования | [Анализ › Дифференциальное исчисление › Правила дифференцирования](<math/analysis/differential-calculus.md#правила-дифференцирования>) |
| Дифференцируемость влечёт непрерывность | [Анализ › Дифференциальное исчисление › Дифференцируемость и непрерывность](<math/analysis/differential-calculus.md#дифференцируемость-и-непрерывность>) |
| Произведение и степень | [Анализ › Дифференциальное исчисление › Правила дифференцирования](<math/analysis/differential-calculus.md#правила-дифференцирования>) |
| Единственность и теорема Ферма | [Анализ › Дифференциальное исчисление › Единственность производной и теорема Ферма](<math/analysis/differential-calculus.md#единственность-производной-и-теорема-ферма>) |
| Теорема о среднем: walk-точки | [Анализ › Дифференциальное исчисление › Теорема о среднем](<math/analysis/differential-calculus.md#теорема-о-среднем>) |
| Следствия: монотонность и Липшиц | [Анализ › Дифференциальное исчисление › Монотонность и липшицевость из производной](<math/analysis/differential-calculus.md#монотонность-и-липшицевость-из-производной>) |
| Что построено и что готовится. Итог главы | остаётся в томе (вводный раздел или итог главы) |

### [5.5 Интеграл](<math/Том Математика/05 Топология и анализ процессов/05 Интеграл.md>)

| Раздел главы | Куда |
|---|---|
| Интеграл как процесс накопления | [Анализ › Интегральное исчисление › Интеграл как процесс накопления](<math/analysis/integral-calculus.md#интеграл-как-процесс-накопления>) |
| Интеграл простых функций | [Анализ › Интегральное исчисление › Интеграл как процесс накопления](<math/analysis/integral-calculus.md#интеграл-как-процесс-накопления>) |
| Линейность интеграла | [Анализ › Интегральное исчисление › Свойства интеграла](<math/analysis/integral-calculus.md#свойства-интеграла>) |
| Монотонность и неотрицательность | [Анализ › Интегральное исчисление › Свойства интеграла](<math/analysis/integral-calculus.md#свойства-интеграла>) |
| Сходимость: интегрируемость как свойство Коши | [Анализ › Интегральное исчисление › Интегрируемость как свойство Коши](<math/analysis/integral-calculus.md#интегрируемость-как-свойство-коши>) |
| Граница главы: что интеграл готовит для FTC | [Анализ › Интегральное исчисление › Интегрируемость как свойство Коши](<math/analysis/integral-calculus.md#интегрируемость-как-свойство-коши>) |
| Вычислительные примеры | [Анализ › Интегральное исчисление › Вычислительные примеры](<math/analysis/integral-calculus.md#вычислительные-примеры>) |
| Что построено и что готовится. Итог главы | остаётся в томе (вводный раздел или итог главы) |

### [5.6 Основная теорема анализа](<math/Том Математика/05 Топология и анализ процессов/06 Основная теорема анализа.md>)

| Раздел главы | Куда |
|---|---|
| Основная теорема как процессная связь | [Анализ › Интегральное исчисление › Основная теорема анализа](<math/analysis/integral-calculus.md#основная-теорема-анализа>) |
| Сеточная теорема и телескоп | [Анализ › Интегральное исчисление › Основная теорема анализа](<math/analysis/integral-calculus.md#основная-теорема-анализа>) |
| Точные и регулярные случаи | [Анализ › Интегральное исчисление › Основная теорема анализа](<math/analysis/integral-calculus.md#основная-теорема-анализа>) |
| Следствия основной теоремы | [Анализ › Интегральное исчисление › Основная теорема анализа](<math/analysis/integral-calculus.md#основная-теорема-анализа>) |
| Правило произведения и интегрирование по частям | [Анализ › Интегральное исчисление › Интегрирование по частям](<math/analysis/integral-calculus.md#интегрирование-по-частям>) |
| Единственность первообразной и замена переменной | [Анализ › Интегральное исчисление › Первообразная и замена переменной](<math/analysis/integral-calculus.md#первообразная-и-замена-переменной>) |
| Двойственность производной и интеграла. Мост к слабым производным | [Анализ › Интегральное исчисление › Двойственность производной и интеграла; слабые производные](<math/analysis/integral-calculus.md#двойственность-производной-и-интеграла-слабые-производные>) |
| Что построено и что готовится. Итог главы | остаётся в томе (вводный раздел или итог главы) |

### [5.7 Теорема Фубини на процессах](<math/Том Математика/05 Топология и анализ процессов/07 Теорема Фубини на процессах.md>)

| Раздел главы | Куда |
|---|---|
| Зачем главе Фубини | [Анализ › Интегральное исчисление › Кратные интегралы — теорема Фубини](<math/analysis/integral-calculus.md#кратные-интегралы--теорема-фубини>) |
| Конечный двойной интеграл по прямоугольным вкладам | [Анализ › Интегральное исчисление › Кратные интегралы — теорема Фубини](<math/analysis/integral-calculus.md#кратные-интегралы--теорема-фубини>) |
| Фубини для ступенчатых функций: что доказано | [Анализ › Интегральное исчисление › Кратные интегралы — теорема Фубини](<math/analysis/integral-calculus.md#кратные-интегралы--теорема-фубини>) |
| Почему перестановка пределов нетривиальна | [Анализ › Интегральное исчисление › Кратные интегралы — теорема Фубини](<math/analysis/integral-calculus.md#кратные-интегралы--теорема-фубини>) |
| Непрерывный случай: программа, не теорема | [Анализ › Интегральное исчисление › Кратные интегралы — теорема Фубини](<math/analysis/integral-calculus.md#кратные-интегралы--теорема-фубини>) |
| Обобщения и применения | [Анализ › Интегральное исчисление › Кратные интегралы — теорема Фубини](<math/analysis/integral-calculus.md#кратные-интегралы--теорема-фубини>) |
| Разбор E/R/R: Фубини-перестановка как система | остаётся в томе (вводный раздел или итог главы) |
| Итог главы. Итог Части V. Переход к Части VI | остаётся в томе (вводный раздел или итог главы) |

### [6.1 Мера как процесс приписывания](<math/Том Математика/06 Меры и интегрирование/01 Мера как процесс приписывания.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Мера из интеграла, а не из σ-алгебры | [Анализ › Теория меры и интеграл Лебега › Мера из интеграла](<math/analysis/measure-theory.md#мера-из-интеграла>) |
| Неотрицательность и конечная аддитивность | [Анализ › Теория меры и интеграл Лебега › Мера из интеграла](<math/analysis/measure-theory.md#мера-из-интеграла>) |
| Счётная аддитивность как сходимость процесса | [Анализ › Теория меры и интеграл Лебега › Мера из интеграла](<math/analysis/measure-theory.md#мера-из-интеграла>) |
| Доменно-явная мажоранта — метод Части VI | [Анализ › Теория меры и интеграл Лебега › Доменно-явная мажоранта](<math/analysis/measure-theory.md#доменно-явная-мажоранта>) |
| Мера Лебега против объёма Жордана | [Анализ › Теория меры и интеграл Лебега › Мера Лебега и объём Жордана](<math/analysis/measure-theory.md#мера-лебега-и-объём-жордана>) |
| E/R/R-разбор: мера как Правило | разбор E/R/R темы [Теория меры и интеграл Лебега](<math/analysis/measure-theory.md#разбор-err>) |

### [6.2 Мера Лебега на процессном континууме](<math/Том Математика/06 Меры и интегрирование/02 Мера Лебега на процессном континууме.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Интервал и его инвариантность | [Анализ › Теория меры и интеграл Лебега › Мера Лебега на процессном континууме](<math/analysis/measure-theory.md#мера-лебега-на-процессном-континууме>) |
| От интервалов к объединениям | [Анализ › Теория меры и интеграл Лебега › Мера Лебега на процессном континууме](<math/analysis/measure-theory.md#мера-лебега-на-процессном-континууме>) |
| Чем была бы внешняя мера — и почему её здесь нет | [Анализ › Теория меры и интеграл Лебега › Мера Лебега на процессном континууме](<math/analysis/measure-theory.md#мера-лебега-на-процессном-континууме>) |
| Множества меры нуль: счётное и канторово | [Анализ › Теория меры и интеграл Лебега › Множества меры нуль — счётное и канторово](<math/analysis/measure-theory.md#множества-меры-нуль--счётное-и-канторово>) |
| Что теряется без Аксиомы Выбора — и почему это не потеря | [Анализ › Теория меры и интеграл Лебега › Мера без аксиомы выбора](<math/analysis/measure-theory.md#мера-без-аксиомы-выбора>) |
| Мера на всём процессном континууме | [Анализ › Теория меры и интеграл Лебега › Мера Лебега на процессном континууме](<math/analysis/measure-theory.md#мера-лебега-на-процессном-континууме>) |
| E/R/R-разбор: мера Лебега как Правило на континууме | разбор E/R/R темы [Теория меры и интеграл Лебега](<math/analysis/measure-theory.md#разбор-err>) |

### [6.3 Измеримые функции и интеграл Лебега](<math/Том Математика/06 Меры и интегрирование/03 Измеримые функции и интеграл Лебега.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Ступенчатая функция и её интеграл | [Анализ › Теория меры и интеграл Лебега › Измеримые функции и интеграл Лебега](<math/analysis/measure-theory.md#измеримые-функции-и-интеграл-лебега>) |
| Интеграл Лебега как процесс накопления | [Анализ › Теория меры и интеграл Лебега › Измеримые функции и интеграл Лебега](<math/analysis/measure-theory.md#измеримые-функции-и-интеграл-лебега>) |
| Интегрируемая функция как предел ступенчатых | [Анализ › Теория меры и интеграл Лебега › Измеримые функции и интеграл Лебега](<math/analysis/measure-theory.md#измеримые-функции-и-интеграл-лебега>) |
| Прообраз-измеримость — классическое сравнение | [Анализ › Теория меры и интеграл Лебега › Измеримые функции и интеграл Лебега](<math/analysis/measure-theory.md#измеримые-функции-и-интеграл-лебега>) |
| Почти всюду и классы | [Анализ › Теория меры и интеграл Лебега › Измеримые функции и интеграл Лебега](<math/analysis/measure-theory.md#измеримые-функции-и-интеграл-лебега>) |
| E/R/R-разбор: интеграл как Правило, функция как Роль | разбор E/R/R темы [Теория меры и интеграл Лебега](<math/analysis/measure-theory.md#разбор-err>) |

### [6.4 Теоремы сходимости: монотонная и мажорированная](<math/Том Математика/06 Меры и интегрирование/04 Теоремы сходимости монотонная и мажорированная.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Монотонная сходимость (Беппо Леви) | [Анализ › Теория меры и интеграл Лебега › Теоремы сходимости — Беппо Леви, мажорированная, Фату](<math/analysis/measure-theory.md#теоремы-сходимости--беппо-леви-мажорированная-фату>) |
| Доменно-явная мажоранта | [Анализ › Теория меры и интеграл Лебега › Доменно-явная мажоранта](<math/analysis/measure-theory.md#доменно-явная-мажоранта>) |
| Мажорированная сходимость как редукция | [Анализ › Теория меры и интеграл Лебега › Теоремы сходимости — Беппо Леви, мажорированная, Фату](<math/analysis/measure-theory.md#теоремы-сходимости--беппо-леви-мажорированная-фату>) |
| Лемма Фату на процессном уровне | [Анализ › Теория меры и интеграл Лебега › Теоремы сходимости — Беппо Леви, мажорированная, Фату](<math/analysis/measure-theory.md#теоремы-сходимости--беппо-леви-мажорированная-фату>) |
| E/R/R-разбор: обмен пределов как Правило | разбор E/R/R темы [Теория меры и интеграл Лебега](<math/analysis/measure-theory.md#разбор-err>) |

### [6.5 L¹ и L²: пространства как процессы, полнота как конструируемость](<math/Том Математика/06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| L^1: итог Главы 6.3 и место в иерархии | [Анализ › Функциональный анализ › Пространства L¹ и L²](<math/analysis/functional-analysis.md#пространства-l-и-l>) |
| ↳ Мартингальная теорема Радона–Никодима: от башни мер к плотности в L^1 | [Анализ › Теория меры и интеграл Лебега › Теорема Радона–Никодима](<math/analysis/measure-theory.md#теорема-радонаникодима>) |
| Скалярное произведение и неравенство Коши–Шварца | [Анализ › Функциональный анализ › Неравенство Коши–Шварца](<math/analysis/functional-analysis.md#неравенство-кошишварца>) |
| Квадратная L^2-дистанция и бескорневая оценка | [Анализ › Функциональный анализ › Пространства L¹ и L²](<math/analysis/functional-analysis.md#пространства-l-и-l>) |
| Наилучшее приближение: проекция, Пифагор, Бессель | [Анализ › Функциональный анализ › Проекция, теорема Пифагора, неравенство Бесселя](<math/analysis/functional-analysis.md#проекция-теорема-пифагора-неравенство-бесселя>) |
| Парсеваль: конечный критерий полноты | [Анализ › Функциональный анализ › Парсеваль и Рисс–Фишер — полнота](<math/analysis/functional-analysis.md#парсеваль-и-риссфишер--полнота>) |
| Рисс–Фишер: полнота по построению | [Анализ › Функциональный анализ › Парсеваль и Рисс–Фишер — полнота](<math/analysis/functional-analysis.md#парсеваль-и-риссфишер--полнота>) |
| E/R/R-разбор: L^2-пространство как система | разбор E/R/R темы [Функциональный анализ](<math/analysis/functional-analysis.md#разбор-err>) |

### [6.6 Операторы на L²: самосопряжённость, спектр и мост в квантовую динамику](<math/Том Математика/06 Меры и интегрирование/06 Операторы на L^2 самосопряжённость, спектр и мост в квантовую динамику.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Самосопряжённые операторы | [Анализ › Функциональный анализ › Самосопряжённые операторы и спектр](<math/analysis/functional-analysis.md#самосопряжённые-операторы-и-спектр>) |
| Спектр: отношение Рэлея и ортогональность | [Анализ › Функциональный анализ › Самосопряжённые операторы и спектр](<math/analysis/functional-analysis.md#самосопряжённые-операторы-и-спектр>) |
| Оператор координаты на решётке | [Анализ › Функциональный анализ › Оператор координаты и канонический коммутатор](<math/analysis/functional-analysis.md#оператор-координаты-и-канонический-коммутатор>) |
| Канонический коммутатор: почему операторы бесконечномерны | [Анализ › Функциональный анализ › Оператор координаты и канонический коммутатор](<math/analysis/functional-analysis.md#оператор-координаты-и-канонический-коммутатор>) |
| Гармонический осциллятор: лестница и спектр | [Дифференциальные уравнения и математическая физика › Математическая физика › Квантовый гармонический осциллятор и эволюция](<math/differential-equations/mathematical-physics.md#квантовый-гармонический-осциллятор-и-эволюция>) |
| Эволюция как процесс: сохранение вероятности и энергии | [Дифференциальные уравнения и математическая физика › Математическая физика › Квантовый гармонический осциллятор и эволюция](<math/differential-equations/mathematical-physics.md#квантовый-гармонический-осциллятор-и-эволюция>) |
| E/R/R-разбор: операторы на L^2 как система | разбор E/R/R темы [Функциональный анализ](<math/analysis/functional-analysis.md#разбор-err>) |

### [7.1 Ортонормированные системы и коэффициенты Фурье](<math/Том Математика/07 Гармонический анализ/01 Ортонормированные системы и коэффициенты Фурье.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Ортонормированная система и коэффициенты Фурье | [Анализ › Гармонический анализ › Ортонормированные системы и коэффициенты Фурье](<math/analysis/harmonic-analysis.md#ортонормированные-системы-и-коэффициенты-фурье>) |
| Наилучшее приближение и неравенство Бесселя | [Анализ › Гармонический анализ › Неравенство Бесселя и наилучшее приближение](<math/analysis/harmonic-analysis.md#неравенство-бесселя-и-наилучшее-приближение>) |
| Парсеваль как конечный критерий полноты | [Анализ › Гармонический анализ › Равенство Парсеваля и полнота](<math/analysis/harmonic-analysis.md#равенство-парсеваля-и-полнота>) |
| Конкретная ортогональная система: Уолш–Адамар | [Анализ › Гармонический анализ › Преобразование Уолша–Адамара](<math/analysis/harmonic-analysis.md#преобразование-уолшаадамара>) |
| E/R/R-разбор: коэффициент как Роль-координата | разбор E/R/R темы [Гармонический анализ](<math/analysis/harmonic-analysis.md#разбор-err>) |

### [7.2 Уолш–Адамар: преобразование без трансцендентностей](<math/Том Математика/07 Гармонический анализ/02 Уолш–Адамар преобразование без трансцендентностей.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Матрица Адамара: рекурсия Сильвестра | [Анализ › Гармонический анализ › Преобразование Уолша–Адамара](<math/analysis/harmonic-analysis.md#преобразование-уолшаадамара>) |
| Ортогональность: H\_NᵀH\_N \= N· I | [Анализ › Гармонический анализ › Преобразование Уолша–Адамара](<math/analysis/harmonic-analysis.md#преобразование-уолшаадамара>) |
| Функции Уолша как характеры булева куба | [Анализ › Гармонический анализ › Функции Уолша — характеры булева куба](<math/analysis/harmonic-analysis.md#функции-уолша--характеры-булева-куба>) |
| Сохранение энергии и вентиль Адамара | [Анализ › Гармонический анализ › Сохранение энергии — дискретный Планшерель](<math/analysis/harmonic-analysis.md#сохранение-энергии--дискретный-планшерель>); [Дифференциальные уравнения и математическая физика › Математическая физика › Вентиль Адамара и квантовые вычисления](<math/differential-equations/mathematical-physics.md#вентиль-адамара-и-квантовые-вычисления>) |
| E/R/R-разбор: преобразование как характеры группы | разбор E/R/R темы [Гармонический анализ](<math/analysis/harmonic-analysis.md#разбор-err>) |

### [7.3 Тригонометрия и комплексный DFT: где граница](<math/Том Математика/07 Гармонический анализ/03 Тригонометрия и комплексный DFT где граница.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Непрерывная тригонометрия: ортогональность как интеграл | [Анализ › Гармонический анализ › Тригонометрия и комплексное ДПФ — где граница](<math/analysis/harmonic-analysis.md#тригонометрия-и-комплексное-дпф--где-граница>) |
| Комплексный DFT: корни единицы и мнимая единица | [Анализ › Гармонический анализ › Тригонометрия и комплексное ДПФ — где граница](<math/analysis/harmonic-analysis.md#тригонометрия-и-комплексное-дпф--где-граница>) |
| Дискретная выборка: что становится рациональным | [Анализ › Гармонический анализ › Тригонометрия и комплексное ДПФ — где граница](<math/analysis/harmonic-analysis.md#тригонометрия-и-комплексное-дпф--где-граница>) |
| Диагностика: граница проходит по выбору группы | [Анализ › Гармонический анализ › Тригонометрия и комплексное ДПФ — где граница](<math/analysis/harmonic-analysis.md#тригонометрия-и-комплексное-дпф--где-граница>) |
| E/R/R-разбор: граница как выбор носителя | разбор E/R/R темы [Гармонический анализ](<math/analysis/harmonic-analysis.md#разбор-err>) |

### [7.4 Сходимость рядов Фурье в L²](<math/Том Математика/07 Гармонический анализ/04 Сходимость рядов Фурье в L2.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Сходимость как процесс усечений | [Анализ › Гармонический анализ › Ряды Фурье в L² — сходимость усечений](<math/analysis/harmonic-analysis.md#ряды-фурье-в-l--сходимость-усечений>) |
| Ошибка усечения равна хвостовой энергии | [Анализ › Гармонический анализ › Ряды Фурье в L² — сходимость усечений](<math/analysis/harmonic-analysis.md#ряды-фурье-в-l--сходимость-усечений>) |
| Наилучшее приближение и критерий полноты | [Анализ › Гармонический анализ › Неравенство Бесселя и наилучшее приближение](<math/analysis/harmonic-analysis.md#неравенство-бесселя-и-наилучшее-приближение>) |
| Многомасштабная система Хаара: единый базис на \[0,1\] без перестройки при N→∞ | [Анализ › Гармонический анализ › Система Хаара](<math/analysis/harmonic-analysis.md#система-хаара>) |
| Граница: завершённый ряд, поточечная сходимость, Гиббс | [Анализ › Гармонический анализ › Поточечная сходимость и явление Гиббса](<math/analysis/harmonic-analysis.md#поточечная-сходимость-и-явление-гиббса>) |
| E/R/R-разбор: сходимость как убывание дефекта | разбор E/R/R темы [Гармонический анализ](<math/analysis/harmonic-analysis.md#разбор-err>) |

### [7.5 Сжатие, быстрое преобразование, свёртка](<math/Том Математика/07 Гармонический анализ/05 Сжатие, быстрое преобразование, свёртка.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Сжатие как спектральное усечение | [Анализ › Гармонический анализ › Сжатие как спектральное усечение](<math/analysis/harmonic-analysis.md#сжатие-как-спектральное-усечение>) |
| Быстрое преобразование: алгоритм равен матрице | [Анализ › Гармонический анализ › Быстрое преобразование](<math/analysis/harmonic-analysis.md#быстрое-преобразование>) |
| Свёртка: печать Фурье | [Анализ › Гармонический анализ › Свёртка](<math/analysis/harmonic-analysis.md#свёртка>) |
| E/R/R-разбор: применения как роли над преобразованием | разбор E/R/R темы [Гармонический анализ](<math/analysis/harmonic-analysis.md#разбор-err>) |
| Закрытие Части VII: рациональный гармонический анализ | [Анализ › Гармонический анализ › Рациональный гармонический анализ — итог](<math/analysis/harmonic-analysis.md#рациональный-гармонический-анализ--итог>) |

### [8.2 Метод Эйлера: решение на сетке](<math/Том Математика/08 Обыкновенные дифференциальные уравнения/02 Метод Эйлера решение на сетке.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Рациональная сетка и шаг Эйлера | [Дифференциальные уравнения и математическая физика › Обыкновенные дифференциальные уравнения › Метод Эйлера на рациональной сетке](<math/differential-equations/ode.md#метод-эйлера-на-рациональной-сетке>) |
| Два индекса: разрешение сетки и номер стадии | [Дифференциальные уравнения и математическая физика › Обыкновенные дифференциальные уравнения › Метод Эйлера на рациональной сетке](<math/differential-equations/ode.md#метод-эйлера-на-рациональной-сетке>) |
| Три траектории | [Дифференциальные уравнения и математическая физика › Обыкновенные дифференциальные уравнения › Метод Эйлера на рациональной сетке](<math/differential-equations/ode.md#метод-эйлера-на-рациональной-сетке>) |
| Последовательность (1+1/N)^N как процесс к e | [Анализ › Функции как процессы › Число e как процесс](<math/analysis/functions-as-processes.md#число-e-как-процесс>) |
| E/R/R-разбор: ломаная Эйлера как Роль-процесс | разбор E/R/R темы [Обыкновенные дифференциальные уравнения](<math/differential-equations/ode.md#разбор-err>) |

### [8.3 Пикар–Линделёф: оператор-сжатие на пространстве функций](<math/Том Математика/08 Обыкновенные дифференциальные уравнения/03 Пикар–Линделёф оператор-сжатие на пространстве функций.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Оператор Пикара и пространство функций над сеткой | [Дифференциальные уравнения и математическая физика › Обыкновенные дифференциальные уравнения › Теорема Пикара–Линделёфа](<math/differential-equations/ode.md#теорема-пикаралинделёфа>) |
| Оператор Пикара есть сжатие | [Анализ › Функциональный анализ › Сжатие и неподвижная точка](<math/analysis/functional-analysis.md#сжатие-и-неподвижная-точка>); [Дифференциальные уравнения и математическая физика › Обыкновенные дифференциальные уравнения › Теорема Пикара–Линделёфа](<math/differential-equations/ode.md#теорема-пикаралинделёфа>) |
| Следствия: геометрический зазор и единственность | [Дифференциальные уравнения и математическая физика › Обыкновенные дифференциальные уравнения › Теорема Пикара–Линделёфа](<math/differential-equations/ode.md#теорема-пикаралинделёфа>) |
| Локальное существование и его граница | [Дифференциальные уравнения и математическая физика › Обыкновенные дифференциальные уравнения › Теорема Пикара–Линделёфа](<math/differential-equations/ode.md#теорема-пикаралинделёфа>) |
| E/R/R-разбор: оператор Пикара как Роль-сжатие | разбор E/R/R темы [Обыкновенные дифференциальные уравнения](<math/differential-equations/ode.md#разбор-err>) |

### [16.1 Граница финитизации на уровне функций](<math/Том Математика/16 Функция как процесс/01 Граница финитизации на уровне функций.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит часть и глава | остаётся в томе (вводный раздел или итог главы) |
| Онтологическая асимметрия: числа реифицированы, функции — нет | [Анализ › Функции как процессы › Реификация — функция как коэффициент-процесс](<math/analysis/functions-as-processes.md#реификация--функция-как-коэффициент-процесс>) |
| Реификация: функция как коэффициент-процесс | [Анализ › Функции как процессы › Реификация — функция как коэффициент-процесс](<math/analysis/functions-as-processes.md#реификация--функция-как-коэффициент-процесс>) |
| Граница Element/role-limit на функциях | [Анализ › Функции как процессы › Реификация — функция как коэффициент-процесс](<math/analysis/functions-as-processes.md#реификация--функция-как-коэффициент-процесс>) |
| Лестница реификации: число → функция → функционал | [Анализ › Функции как процессы › Лестница реификации — число, функция, функционал](<math/analysis/functions-as-processes.md#лестница-реификации--число-функция-функционал>) |
| Разбор E/R/R и что глава готовит | остаётся в томе (вводный раздел или итог главы) |

### [16.2 Исчисление функций-процессов](<math/Том Математика/16 Функция как процесс/02 Исчисление функций-процессов.md>)

| Раздел главы | Куда |
|---|---|
| Замысел главы | остаётся в томе (вводный раздел или итог главы) |
| Сложение, масштаб и свёртка | [Анализ › Функции как процессы › Исчисление формальных рядов — сумма, свёртка, кольцо](<math/analysis/functions-as-processes.md#исчисление-формальных-рядов--сумма-свёртка-кольцо>) |
| Кольцевая структура: коммутативность, ассоциативность, единица | [Анализ › Функции как процессы › Исчисление формальных рядов — сумма, свёртка, кольцо](<math/analysis/functions-as-processes.md#исчисление-формальных-рядов--сумма-свёртка-кольцо>) |
| Формальная производная: дифференцирование без предела | [Анализ › Функции как процессы › Формальная производная и правило Лейбница](<math/analysis/functions-as-processes.md#формальная-производная-и-правило-лейбница>) |
| Правило Лейбница и правило степени | [Анализ › Функции как процессы › Формальная производная и правило Лейбница](<math/analysis/functions-as-processes.md#формальная-производная-и-правило-лейбница>) |
| Разбор E/R/R и что глава готовит | остаётся в томе (вводный раздел или итог главы) |

### [16.3 Композиция, цепное правило и формальное сердце E∘ L](<math/Том Математика/16 Функция как процесс/03 Композиция, цепное правило и формальное сердце E∘ L.md>)

| Раздел главы | Куда |
|---|---|
| Замысел главы | остаётся в томе (вводный раздел или итог главы) |
| Композиция рядов | [Анализ › Функции как процессы › Композиция рядов и цепное правило](<math/analysis/functions-as-processes.md#композиция-рядов-и-цепное-правило>) |
| Цепное правило | [Анализ › Функции как процессы › Композиция рядов и цепное правило](<math/analysis/functions-as-processes.md#композиция-рядов-и-цепное-правило>) |
| Структурное сердце: ОДУ геометрической | [Анализ › Функции как процессы › Экспонента и логарифм рядов](<math/analysis/functions-as-processes.md#экспонента-и-логарифм-рядов>) |
| Формальное сердце: e^(-ln(1-x)) \= 1/(1-x) | [Анализ › Функции как процессы › Экспонента и логарифм рядов](<math/analysis/functions-as-processes.md#экспонента-и-логарифм-рядов>) |
| Разбор E/R/R и что глава готовит | остаётся в томе (вводный раздел или итог главы) |

### [16.4 Процессная экспонента exp\_ℝ](<math/Том Математика/16 Функция как процесс/04 Процессная экспонента exp_ℝ.md>)

| Раздел главы | Куда |
|---|---|
| Замысел главы и смена яруса | остаётся в томе (вводный раздел или итог главы) |
| Движок: теорема Мертенса | [Анализ › Функции как процессы › Процессная экспонента — теорема Мертенса](<math/analysis/functions-as-processes.md#процессная-экспонента--теорема-мертенса>) |
| Рациональная экспонента: сложение и гомоморфизм групп | [Анализ › Функции как процессы › Процессная экспонента — теорема Мертенса](<math/analysis/functions-as-processes.md#процессная-экспонента--теорема-мертенса>) |
| Экспонента процесса: exp\_ℝ | [Анализ › Функции как процессы › Процессная экспонента — теорема Мертенса](<math/analysis/functions-as-processes.md#процессная-экспонента--теорема-мертенса>) |
| Гомоморфизм и инъективность | [Анализ › Функции как процессы › Процессная экспонента — теорема Мертенса](<math/analysis/functions-as-processes.md#процессная-экспонента--теорема-мертенса>) |
| Разбор E/R/R, ярус и что глава готовит | остаётся в томе (вводный раздел или итог главы) |

### [16.5 Аналитический мост eval и теорема Таннери: замыкание уравнения логарифма](<math/Том Математика/16 Функция как процесс/05 Аналитический мост eval и теорема Таннери замыкание уравнения логарифма.md>)

| Раздел главы | Куда |
|---|---|
| Замысел главы: что мы соединяем | остаётся в томе (вводный раздел или итог главы) |
| Мост вычисления: eval как гомоморфизм | [Анализ › Функции как процессы › Теорема Таннери и уравнение логарифма](<math/analysis/functions-as-processes.md#теорема-таннери-и-уравнение-логарифма>) |
| Формальное сердце, оценённое | [Анализ › Функции как процессы › Теорема Таннери и уравнение логарифма](<math/analysis/functions-as-processes.md#теорема-таннери-и-уравнение-логарифма>) |
| Теорема Таннери: аналитический клей | [Анализ › Функции как процессы › Теорема Таннери и уравнение логарифма](<math/analysis/functions-as-processes.md#теорема-таннери-и-уравнение-логарифма>) |
| Ключ, мультипликативный замок и замыкание | [Анализ › Функции как процессы › Теорема Таннери и уравнение логарифма](<math/analysis/functions-as-processes.md#теорема-таннери-и-уравнение-логарифма>) |
| Разбор E/R/R, ярус и что глава достигла | остаётся в томе (вводный раздел или итог главы) |

### [16.6 Лестница реификации: число → функция → функционал](<math/Том Математика/16 Функция как процесс/06 Лестница реификации число → функция → функционал.md>)

| Раздел главы | Куда |
|---|---|
| Лестница, пройденная за пять глав | [Анализ › Функции как процессы › Лестница реификации — число, функция, функционал](<math/analysis/functions-as-processes.md#лестница-реификации--число-функция-функционал>) |
| Одна граница, поднятая на ступень | [Анализ › Функции как процессы › Лестница реификации — число, функция, функционал](<math/analysis/functions-as-processes.md#лестница-реификации--число-функция-функционал>) |
| Почему реификация снимает стены | [Анализ › Функции как процессы › Лестница реификации — число, функция, функционал](<math/analysis/functions-as-processes.md#лестница-реификации--число-функция-функционал>) |
| Третья ступень: функционал | [Анализ › Функции как процессы › Лестница реификации — число, функция, функционал](<math/analysis/functions-as-processes.md#лестница-реификации--число-функция-функционал>) |
| Часть как одна система; место в Томе | [Анализ › Функции как процессы › Лестница реификации — число, функция, функционал](<math/analysis/functions-as-processes.md#лестница-реификации--число-функция-функционал>) |

### [19.1 Бесконечно малое как процесс](<math/Том Математика/19 Нестандартный анализ над процессами/01 Бесконечно малое как процесс.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит часть | остаётся в томе (вводный раздел или итог главы) |
| Бесконечно малое — это процесс | [Анализ › Нестандартный анализ › Бесконечно малое как процесс](<math/analysis/nonstandard-analysis.md#бесконечно-малое-как-процесс>) |
| Кольцо ростков: ω·δ\=1 и след отсутствующего ультрафильтра | [Анализ › Нестандартный анализ › Кольцо ростков и идеал бесконечно малых](<math/analysis/nonstandard-analysis.md#кольцо-ростков-и-идеал-бесконечно-малых>) |
| Бесконечно малые образуют идеал | [Анализ › Нестандартный анализ › Кольцо ростков и идеал бесконечно малых](<math/analysis/nonstandard-analysis.md#кольцо-ростков-и-идеал-бесконечно-малых>) |
| E/R/R-разбор: росток как система | разбор E/R/R темы [Нестандартный анализ](<math/analysis/nonstandard-analysis.md#разбор-err>) |

### [19.2 Тень, производная, интеграл: исчисление как одна операция st](<math/Том Математика/19 Нестандартный анализ над процессами/02 Тень, производная, интеграл исчисление как одна операция st.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Тень: стандартная часть как частичная функция | [Анализ › Нестандартный анализ › Стандартная часть (тень)](<math/analysis/nonstandard-analysis.md#стандартная-часть-тень>) |
| Производная через бесконечно малое: Беркли вскрыт | [Анализ › Нестандартный анализ › Производная и интеграл через бесконечно малые](<math/analysis/nonstandard-analysis.md#производная-и-интеграл-через-бесконечно-малые>) |
| Интеграл — тень гиперконечной суммы | [Анализ › Нестандартный анализ › Производная и интеграл через бесконечно малые](<math/analysis/nonstandard-analysis.md#производная-и-интеграл-через-бесконечно-малые>) |
| E/R/R-разбор: исчисление как тень | разбор E/R/R темы [Нестандартный анализ](<math/analysis/nonstandard-analysis.md#разбор-err>) |

### [19.3 Кольцо, а не поле: один зазор — три формы](<math/Том Математика/19 Нестандартный анализ над процессами/03 Кольцо, а не поле один зазор — три формы.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Кольцо, а не поле | [Анализ › Нестандартный анализ › Кольцо, а не поле — один зазор](<math/analysis/nonstandard-analysis.md#кольцо-а-не-поле--один-зазор>) |
| Один зазор — три формы | [Анализ › Нестандартный анализ › Кольцо, а не поле — один зазор](<math/analysis/nonstandard-analysis.md#кольцо-а-не-поле--один-зазор>) |
| Зазор — о величине, а не о членстве | [Анализ › Нестандартный анализ › Кольцо, а не поле — один зазор](<math/analysis/nonstandard-analysis.md#кольцо-а-не-поле--один-зазор>) |
| E/R/R-разбор: неразрешённое различение как система | разбор E/R/R темы [Нестандартный анализ](<math/analysis/nonstandard-analysis.md#разбор-err>) |

### [19.4 Ультрафильтр как role-limit-движок](<math/Том Математика/19 Нестандартный анализ над процессами/04 Ультрафильтр как role-limit-движок.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Ультрафильтр — это 2-значная мера | [Анализ › Нестандартный анализ › Ультрафильтр как движок роль-предела](<math/analysis/nonstandard-analysis.md#ультрафильтр-как-движок-роль-предела>) |
| No-go и неканоничность: почему role-limit | [Анализ › Нестандартный анализ › Ультрафильтр как движок роль-предела](<math/analysis/nonstandard-analysis.md#ультрафильтр-как-движок-роль-предела>) |
| Нужен только для поля; леса устранимы | [Анализ › Нестандартный анализ › Ультрафильтр как движок роль-предела](<math/analysis/nonstandard-analysis.md#ультрафильтр-как-движок-роль-предела>) |
| E/R/R-разбор: ультрафильтр как система | разбор E/R/R темы [Нестандартный анализ](<math/analysis/nonstandard-analysis.md#разбор-err>) |

### [19.5 Граница — это обратимость; одно семя negb](<math/Том Математика/19 Нестандартный анализ над процессами/05 Граница — это обратимость; одно семя negb.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Граница — это обратимость; два атласа | [Анализ › Нестандартный анализ › Граница как обратимость; семя negb](<math/analysis/nonstandard-analysis.md#граница-как-обратимость-семя-negb>) |
| Одно семя negb — четыре лица | [Анализ › Нестандартный анализ › Граница как обратимость; семя negb](<math/analysis/nonstandard-analysis.md#граница-как-обратимость-семя-negb>) |
| Корень — тень P1 | [Анализ › Нестандартный анализ › Граница как обратимость; семя negb](<math/analysis/nonstandard-analysis.md#граница-как-обратимость-семя-negb>) |
| E/R/R-разбор: порождающая структура границы | разбор E/R/R темы [Нестандартный анализ](<math/analysis/nonstandard-analysis.md#разбор-err>) |

### [19.7 Синтез: карта математики за границей](<math/Том Математика/19 Нестандартный анализ над процессами/07 Синтез карта математики за границей.md>)

| Раздел главы | Куда |
|---|---|
| Где стоит глава | остаётся в томе (вводный раздел или итог главы) |
| Единый корень: одно различение — три формы | [Анализ › Нестандартный анализ › Карта математики за границей](<math/analysis/nonstandard-analysis.md#карта-математики-за-границей>) |
| Карта по слоям | [Анализ › Нестандартный анализ › Карта математики за границей](<math/analysis/nonstandard-analysis.md#карта-математики-за-границей>) |
| Что не заявляем: горизонт | [Анализ › Нестандартный анализ › Карта математики за границей](<math/analysis/nonstandard-analysis.md#карта-математики-за-границей>) |
| E/R/R-разбор: часть как одна система | разбор E/R/R темы [Нестандартный анализ](<math/analysis/nonstandard-analysis.md#разбор-err>) |

---

Файлы формализации направления — [[math/db/analysis|страница направления в базе]]: 149 файлов, на которые ссылаются главы направления.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
