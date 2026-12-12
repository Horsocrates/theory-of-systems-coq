---
title: "Topology"
description: "A branch of the section Mathematics: Metric Spaces, General Topology, Compactness."
translationOf: "math/topology/index.md"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A branch of mathematics in the section [[math/index|Mathematics]]: 3 topics, 10 subtopics. The subtopics are drawn from the chapters V.1, V.2 of the volume; each comes with its places in the volume and the formalization files these places cite.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#metric-spaces" data-router-ignore data-no-popover="true">Metric Spaces</a><a href="#general-topology" data-router-ignore data-no-popover="true">General Topology</a><a href="#compactness" data-router-ignore data-no-popover="true">Compactness</a><a href="#how-the-branch-is-assembled" data-router-ignore data-no-popover="true">How the Branch Is Assembled</a></div></nav>

## Metric Spaces

**[Text of the topic →](<math/topology/metric-spaces.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Distance and the metric axioms](<math/topology/metric-spaces.md#distance-and-the-metric-axioms>)** | **V.1** [Distance between Rational Numbers](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#distance-between-rational-numbers>) · [The Abstract Metric Space](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#the-abstract-metric-space>) | [[db/src/foundation/Distinction.v.md\|Distinction.v]], [[db/src/LinearAlgebra.v.md\|LinearAlgebra.v]], [[db/src/process/ProcessTopMetric.v.md\|ProcessTopMetric.v]], [[db/src/ProcessGeneral.v.md\|ProcessGeneral.v]], [[db/src/stdlib/MetricSpace.v.md\|MetricSpace.v]], [[db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Distances between processes](<math/topology/metric-spaces.md#distances-between-processes>)** | **V.1** [Two Process Distances: Pointwise and Finite-Horizon](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#two-process-distances-pointwise-and-finite-horizon>) · [The Metric over Processes and the General Scheme](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#the-metric-over-processes-and-the-general-scheme>) | [[db/src/CauchyReal.v.md\|CauchyReal.v]], [[db/src/process/ProcessBridge.v.md\|ProcessBridge.v]], [[db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[db/src/process/ProcessTopMetric.v.md\|ProcessTopMetric.v]], [[db/src/ProcessGeneral.v.md\|ProcessGeneral.v]], [[db/src/RealPointMetric.v.md\|RealPointMetric.v]], [[db/src/stdlib/ProcessSpace.v.md\|ProcessSpace.v]] |
| **[Completeness](<math/topology/metric-spaces.md#completeness>)** | **V.1** [Completeness: Notion and Boundary](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md#completeness-notion-and-boundary>) | [[db/src/CauchyReal.v.md\|CauchyReal.v]], [[db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[db/src/RealPointComplete.v.md\|RealPointComplete.v]], [[db/src/RealPointMetric.v.md\|RealPointMetric.v]], [[db/src/stdlib/MetricSpace.v.md\|MetricSpace.v]], [[db/src/stdlib/ProcessSpace.v.md\|ProcessSpace.v]], [[db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |

All the files the volume assigns to the topic are in the [[db/math/metric-spaces|formalization database]].

## General Topology

**[Text of the topic →](<math/topology/general-topology.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Open and closed sets over ℚ](<math/topology/general-topology.md#open-and-closed-sets-over-ℚ>)** | **V.2** [From Metric to Topology](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#from-metric-to-topology>) · [Open and Closed Sets over ℚ](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#open-and-closed-sets-over-ℚ>) | [[db/src/analysis/BolzanoWeierstrass.v.md\|BolzanoWeierstrass.v]], [[db/src/HeineBorel_ERR.v.md\|HeineBorel_ERR.v]], [[db/src/process/ProcessTopConnected.v.md\|ProcessTopConnected.v]], [[db/src/process/ProcessTopOpen.v.md\|ProcessTopOpen.v]], [[db/src/QIntervalNotCompact.v.md\|QIntervalNotCompact.v]], [[db/src/RealPointSetoid.v.md\|RealPointSetoid.v]], [[db/src/RealPointTopology.v.md\|RealPointTopology.v]], [[db/src/stdlib/Topology.v.md\|Topology.v]], [[db/math/general-topology\|2 more]] |
| **[An open set as a process of covers](<math/topology/general-topology.md#an-open-set-as-a-process-of-covers>)** | **V.2** [The Open Set as a Process of Covers](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#the-open-set-as-a-process-of-covers>) | [[db/src/process/ProcessTopOpen.v.md\|ProcessTopOpen.v]], [[db/src/stdlib/Topology.v.md\|Topology.v]] |
| **[Separation: ℚ is Hausdorff](<math/topology/general-topology.md#separation-ℚ-is-hausdorff>)** | **V.2** [Separation: ℚ Is Hausdorff](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#separation-ℚ-is-hausdorff>) | [[db/src/process/ProcessTopOpen.v.md\|ProcessTopOpen.v]] |
| **[Connectedness](<math/topology/general-topology.md#connectedness>)** | **V.2** [Connectedness, Unification, and the Summary of the Chapter](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#connectedness-unification-and-the-summary-of-the-chapter>) | [[db/src/analysis/BolzanoWeierstrass.v.md\|BolzanoWeierstrass.v]], [[db/src/analysis/HeineBorelComplete.v.md\|HeineBorelComplete.v]], [[db/src/HeineBorel_ERR.v.md\|HeineBorel_ERR.v]], [[db/src/process/ProcessTopCompact.v.md\|ProcessTopCompact.v]], [[db/src/process/ProcessTopConnected.v.md\|ProcessTopConnected.v]], [[db/src/process/ProcessTopOpen.v.md\|ProcessTopOpen.v]], [[db/src/process/ProcessTopUnified.v.md\|ProcessTopUnified.v]], [[db/src/QIntervalNotCompact.v.md\|QIntervalNotCompact.v]], [[db/math/general-topology\|5 more]] |

All the files the volume assigns to the topic are in the [[db/math/general-topology|formalization database]].

## Compactness

**[Text of the topic →](<math/topology/compactness.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Compactness over ℚ and the Lebesgue number](<math/topology/compactness.md#compactness-over-ℚ-and-the-lebesgue-number>)** | **V.2** [Compactness: Where ℚ Reveals Its Incompleteness](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#compactness-where-ℚ-reveals-its-incompleteness>) | [[db/src/HeineBorel_ERR.v.md\|HeineBorel_ERR.v]], [[db/src/QIntervalNotCompact.v.md\|QIntervalNotCompact.v]], [[db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |
| **[Total boundedness and ε-nets](<math/topology/compactness.md#total-boundedness-and-ε-nets>)** | **V.2** [Total Boundedness and ε-Nets](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#total-boundedness-and-varepsilon-nets>) | [[db/src/analysis/DiscreteBolzanoWeierstrass.v.md\|DiscreteBolzanoWeierstrass.v]], [[db/src/analysis/HeineBorelComplete.v.md\|HeineBorelComplete.v]] |
| **[The Bolzano–Weierstrass theorem](<math/topology/compactness.md#the-bolzanoweierstrass-theorem>)** | **V.2** [Bolzano–Weierstrass: Compactness through Bisection](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md#bolzanoweierstrass-compactness-through-bisection>) | [[db/src/analysis/BolzanoWeierstrass.v.md\|BolzanoWeierstrass.v]], [[db/src/CauchyReal.v.md\|CauchyReal.v]], [[db/src/process/ProcessBW.v.md\|ProcessBW.v]], [[db/src/ToS_Axioms.v.md\|ToS_Axioms.v]] |

All the files the volume assigns to the topic are in the [[db/math/compactness|formalization database]].

## How the Branch Is Assembled

The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a chapter stay in the volume.

### [5.1 Metric on Processes](<math/Volume/05 Topology and Analysis of Processes/01 Metric on Processes.md>)

| Section of the chapter | Goes to |
|---|---|
| What Part V Needs a Metric For | about the volume itself — stays in the volume |
| Distance between Rational Numbers | [Topology › Metric Spaces › Distance and the metric axioms](<math/topology/metric-spaces.md#distance-and-the-metric-axioms>) |
| The Abstract Metric Space | [Topology › Metric Spaces › Distance and the metric axioms](<math/topology/metric-spaces.md#distance-and-the-metric-axioms>) |
| Two Process Distances: Pointwise and Finite-Horizon | [Topology › Metric Spaces › Distances between processes](<math/topology/metric-spaces.md#distances-between-processes>) |
| The Metric over Processes and the General Scheme | [Topology › Metric Spaces › Distances between processes](<math/topology/metric-spaces.md#distances-between-processes>) |
| Completeness: Notion and Boundary | [Topology › Metric Spaces › Completeness](<math/topology/metric-spaces.md#completeness>) |
| The Archimedean Property as Fuel | [Numbers › Irrational Numbers › The Archimedean property](<math/numbers/irrational-numbers.md#the-archimedean-property>) |
| What Has Been Built and What Is Being Prepared. Summary of the Chapter | stays in the volume (opening section or summary of the chapter) |

### [5.2 Topology and Compactness](<math/Volume/05 Topology and Analysis of Processes/02 Topology and Compactness.md>)

| Section of the chapter | Goes to |
|---|---|
| From Metric to Topology | [Topology › General Topology › Open and closed sets over ℚ](<math/topology/general-topology.md#open-and-closed-sets-over-ℚ>) |
| Open and Closed Sets over ℚ | [Topology › General Topology › Open and closed sets over ℚ](<math/topology/general-topology.md#open-and-closed-sets-over-ℚ>) |
| The Open Set as a Process of Covers | [Topology › General Topology › An open set as a process of covers](<math/topology/general-topology.md#an-open-set-as-a-process-of-covers>) |
| Separation: ℚ Is Hausdorff | [Topology › General Topology › Separation: ℚ is Hausdorff](<math/topology/general-topology.md#separation-ℚ-is-hausdorff>) |
| Compactness: Where ℚ Reveals Its Incompleteness | [Topology › Compactness › Compactness over ℚ and the Lebesgue number](<math/topology/compactness.md#compactness-over-ℚ-and-the-lebesgue-number>) |
| Total Boundedness and ε-Nets | [Topology › Compactness › Total boundedness and ε-nets](<math/topology/compactness.md#total-boundedness-and-ε-nets>) |
| Bolzano–Weierstrass: Compactness through Bisection | [Topology › Compactness › The Bolzano–Weierstrass theorem](<math/topology/compactness.md#the-bolzanoweierstrass-theorem>) |
| Connectedness, Unification, and the Summary of the Chapter | [Topology › General Topology › Connectedness](<math/topology/general-topology.md#connectedness>) |

---

Formalization files of the branch — [[db/math/topology|the branch page in the database]]: 27 files cited by the chapters of the branch.

<script src="/db/assets/math-cards.js?v=427cc0c3cf" data-mc-boot></script>
