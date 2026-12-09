---
title: "Топология"
description: "Направление раздела «Математика»: Метрические пространства, Общая топология, Компактность."
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/db/assets/math-cards.css?v=ff19423258" data-mc-css>

Направление раздела [[math/index|«Математика»]]: 3 темы, 10 подтем. Подтемы собраны из глав тома V.1, V.2; у каждой — места в томе и файлы формализации, на которые эти места ссылаются.

<nav class="mc-toc" data-mc-toc aria-label="Разделы страницы"><div class="mc-toc-in"><a href="#метрические-пространства" data-router-ignore data-no-popover="true">Метрические пространства</a><a href="#общая-топология" data-router-ignore data-no-popover="true">Общая топология</a><a href="#компактность" data-router-ignore data-no-popover="true">Компактность</a><a href="#как-собрано-направление" data-router-ignore data-no-popover="true">Как собрано направление</a></div></nav>

## Метрические пространства

**[Текст темы →](<math/topology/metric-spaces.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Расстояние и аксиомы метрики](<math/topology/metric-spaces.md#расстояние-и-аксиомы-метрики>)** | **V.1** [Расстояние между рациональными числами](<math/Том Математика/05 Топология и анализ процессов/01 Метрика на процессах.md#расстояние-между-рациональными-числами>) · [Абстрактное метрическое пространство](<math/Том Математика/05 Топология и анализ процессов/01 Метрика на процессах.md#абстрактное-метрическое-пространство>) | [[db/src/foundation/Distinction.v.md\|Distinction.v]], [[db/src/LinearAlgebra.v.md\|LinearAlgebra.v]], [[db/src/process/ProcessTopMetric.v.md\|ProcessTopMetric.v]], [[db/src/ProcessGeneral.v.md\|ProcessGeneral.v]], [[db/src/stdlib/MetricSpace.v.md\|MetricSpace.v]], [[db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Расстояния между процессами](<math/topology/metric-spaces.md#расстояния-между-процессами>)** | **V.1** [Два процессных расстояния: поточечное и конечногоризонтное](<math/Том Математика/05 Топология и анализ процессов/01 Метрика на процессах.md#два-процессных-расстояния-поточечное-и-конечногоризонтное>) · [Метрика над процессами и общая схема](<math/Том Математика/05 Топология и анализ процессов/01 Метрика на процессах.md#метрика-над-процессами-и-общая-схема>) | [[db/src/CauchyReal.v.md\|CauchyReal.v]], [[db/src/process/ProcessBridge.v.md\|ProcessBridge.v]], [[db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[db/src/process/ProcessTopMetric.v.md\|ProcessTopMetric.v]], [[db/src/ProcessGeneral.v.md\|ProcessGeneral.v]], [[db/src/RealPointMetric.v.md\|RealPointMetric.v]], [[db/src/stdlib/ProcessSpace.v.md\|ProcessSpace.v]] |
| **[Полнота](<math/topology/metric-spaces.md#полнота>)** | **V.1** [Полнота: понятие и граница](<math/Том Математика/05 Топология и анализ процессов/01 Метрика на процессах.md#полнота-понятие-и-граница>) | [[db/src/CauchyReal.v.md\|CauchyReal.v]], [[db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[db/src/RealPointComplete.v.md\|RealPointComplete.v]], [[db/src/RealPointMetric.v.md\|RealPointMetric.v]], [[db/src/stdlib/MetricSpace.v.md\|MetricSpace.v]], [[db/src/stdlib/ProcessSpace.v.md\|ProcessSpace.v]], [[db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |

Все файлы темы, к которым её относит том, — в [[db/math/metric-spaces|базе формализации]].

## Общая топология

**[Текст темы →](<math/topology/general-topology.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Открытые и замкнутые множества над ℚ](<math/topology/general-topology.md#открытые-и-замкнутые-множества-над-ℚ>)** | **V.2** [От метрики к топологии](<math/Том Математика/05 Топология и анализ процессов/02 Топология и компактность.md#от-метрики-к-топологии>) · [Открытые и замкнутые множества над ℚ](<math/Том Математика/05 Топология и анализ процессов/02 Топология и компактность.md#открытые-и-замкнутые-множества-над-ℚ>) | [[db/src/analysis/BolzanoWeierstrass.v.md\|BolzanoWeierstrass.v]], [[db/src/HeineBorel_ERR.v.md\|HeineBorel_ERR.v]], [[db/src/process/ProcessTopConnected.v.md\|ProcessTopConnected.v]], [[db/src/process/ProcessTopOpen.v.md\|ProcessTopOpen.v]], [[db/src/QIntervalNotCompact.v.md\|QIntervalNotCompact.v]], [[db/src/RealPointSetoid.v.md\|RealPointSetoid.v]], [[db/src/RealPointTopology.v.md\|RealPointTopology.v]], [[db/src/stdlib/Topology.v.md\|Topology.v]], [[db/math/general-topology\|ещё 2]] |
| **[Открытое множество как процесс покрытий](<math/topology/general-topology.md#открытое-множество-как-процесс-покрытий>)** | **V.2** [Открытое множество как процесс покрытий](<math/Том Математика/05 Топология и анализ процессов/02 Топология и компактность.md#открытое-множество-как-процесс-покрытий>) | [[db/src/process/ProcessTopOpen.v.md\|ProcessTopOpen.v]], [[db/src/stdlib/Topology.v.md\|Topology.v]] |
| **[Отделимость — хаусдорфовость ℚ](<math/topology/general-topology.md#отделимость--хаусдорфовость-ℚ>)** | **V.2** [Отделимость: ℚ хаусдорфово](<math/Том Математика/05 Топология и анализ процессов/02 Топология и компактность.md#отделимость-ℚ-хаусдорфово>) | [[db/src/process/ProcessTopOpen.v.md\|ProcessTopOpen.v]] |
| **[Связность](<math/topology/general-topology.md#связность>)** | **V.2** [Связность, унификация и итог главы](<math/Том Математика/05 Топология и анализ процессов/02 Топология и компактность.md#связность-унификация-и-итог-главы>) | [[db/src/analysis/BolzanoWeierstrass.v.md\|BolzanoWeierstrass.v]], [[db/src/analysis/HeineBorelComplete.v.md\|HeineBorelComplete.v]], [[db/src/HeineBorel_ERR.v.md\|HeineBorel_ERR.v]], [[db/src/process/ProcessTopCompact.v.md\|ProcessTopCompact.v]], [[db/src/process/ProcessTopConnected.v.md\|ProcessTopConnected.v]], [[db/src/process/ProcessTopOpen.v.md\|ProcessTopOpen.v]], [[db/src/process/ProcessTopUnified.v.md\|ProcessTopUnified.v]], [[db/src/QIntervalNotCompact.v.md\|QIntervalNotCompact.v]], [[db/math/general-topology\|ещё 5]] |

Все файлы темы, к которым её относит том, — в [[db/math/general-topology|базе формализации]].

## Компактность

**[Текст темы →](<math/topology/compactness.md>)** разделы тома этой темы целиком, со сносками и формализацией.

| Подтема | В томе | Формализация |
|---|---|---|
| **[Компактность над ℚ и число Лебега](<math/topology/compactness.md#компактность-над-ℚ-и-число-лебега>)** | **V.2** [Компактность: где ℚ обнаруживает неполноту](<math/Том Математика/05 Топология и анализ процессов/02 Топология и компактность.md#компактность-где-ℚ-обнаруживает-неполноту>) | [[db/src/HeineBorel_ERR.v.md\|HeineBorel_ERR.v]], [[db/src/QIntervalNotCompact.v.md\|QIntervalNotCompact.v]], [[db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[Тотальная ограниченность и ε-сети](<math/topology/compactness.md#тотальная-ограниченность-и-ε-сети>)** | **V.2** [Тотальная ограниченность и ε-сети](<math/Том Математика/05 Топология и анализ процессов/02 Топология и компактность.md#тотальная-ограниченность-и-varepsilon-сети>) | [[db/src/analysis/DiscreteBolzanoWeierstrass.v.md\|DiscreteBolzanoWeierstrass.v]], [[db/src/analysis/HeineBorelComplete.v.md\|HeineBorelComplete.v]] |
| **[Теорема Больцано–Вейерштрасса](<math/topology/compactness.md#теорема-больцановейерштрасса>)** | **V.2** [Больцано–Вейерштрасс: компактность через бисекцию](<math/Том Математика/05 Топология и анализ процессов/02 Топология и компактность.md#больцановейерштрасс-компактность-через-бисекцию>) | [[db/src/analysis/BolzanoWeierstrass.v.md\|BolzanoWeierstrass.v]], [[db/src/CauchyReal.v.md\|CauchyReal.v]], [[db/src/process/ProcessBW.v.md\|ProcessBW.v]], [[db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |

Все файлы темы, к которым её относит том, — в [[db/math/compactness|базе формализации]].

## Как собрано направление

Направление собрано из глав тома. Каждый раздел главы уходит в подтему — здесь или в другом направлении; разбор E/R/R главы — в её домашнюю тему; вводный раздел и итог главы остаются в томе.

### [5.1 Метрика на процессах](<math/Том Математика/05 Топология и анализ процессов/01 Метрика на процессах.md>)

| Раздел главы | Куда |
|---|---|
| Зачем Части V нужна метрика | о самом томе — остаётся в томе |
| Расстояние между рациональными числами | [Топология › Метрические пространства › Расстояние и аксиомы метрики](<math/topology/metric-spaces.md#расстояние-и-аксиомы-метрики>) |
| Абстрактное метрическое пространство | [Топология › Метрические пространства › Расстояние и аксиомы метрики](<math/topology/metric-spaces.md#расстояние-и-аксиомы-метрики>) |
| Два процессных расстояния: поточечное и конечногоризонтное | [Топология › Метрические пространства › Расстояния между процессами](<math/topology/metric-spaces.md#расстояния-между-процессами>) |
| Метрика над процессами и общая схема | [Топология › Метрические пространства › Расстояния между процессами](<math/topology/metric-spaces.md#расстояния-между-процессами>) |
| Полнота: понятие и граница | [Топология › Метрические пространства › Полнота](<math/topology/metric-spaces.md#полнота>) |
| Архимедовость как топливо | [Числа › Иррациональные числа › Архимедово свойство](<math/numbers/irrational-numbers.md#архимедово-свойство>) |
| Что построено и что готовится. Итог главы | остаётся в томе (вводный раздел или итог главы) |

### [5.2 Топология и компактность](<math/Том Математика/05 Топология и анализ процессов/02 Топология и компактность.md>)

| Раздел главы | Куда |
|---|---|
| От метрики к топологии | [Топология › Общая топология › Открытые и замкнутые множества над ℚ](<math/topology/general-topology.md#открытые-и-замкнутые-множества-над-ℚ>) |
| Открытые и замкнутые множества над ℚ | [Топология › Общая топология › Открытые и замкнутые множества над ℚ](<math/topology/general-topology.md#открытые-и-замкнутые-множества-над-ℚ>) |
| Открытое множество как процесс покрытий | [Топология › Общая топология › Открытое множество как процесс покрытий](<math/topology/general-topology.md#открытое-множество-как-процесс-покрытий>) |
| Отделимость: ℚ хаусдорфово | [Топология › Общая топология › Отделимость — хаусдорфовость ℚ](<math/topology/general-topology.md#отделимость--хаусдорфовость-ℚ>) |
| Компактность: где ℚ обнаруживает неполноту | [Топология › Компактность › Компактность над ℚ и число Лебега](<math/topology/compactness.md#компактность-над-ℚ-и-число-лебега>) |
| Тотальная ограниченность и ε-сети | [Топология › Компактность › Тотальная ограниченность и ε-сети](<math/topology/compactness.md#тотальная-ограниченность-и-ε-сети>) |
| Больцано–Вейерштрасс: компактность через бисекцию | [Топология › Компактность › Теорема Больцано–Вейерштрасса](<math/topology/compactness.md#теорема-больцановейерштрасса>) |
| Связность, унификация и итог главы | [Топология › Общая топология › Связность](<math/topology/general-topology.md#связность>) |

---

Файлы формализации направления — [[db/math/topology|страница направления в базе]]: 27 файлов, на которые ссылаются главы направления.

<script src="/db/assets/math-cards.js?v=427cc0c3cf" data-mc-boot></script>
