---
title: "Discrete Mathematics"
description: "A branch of the section Mathematics: Combinatorics, Graph Theory."
translationOf: "math/discrete/index.md"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A branch of mathematics in the section [[math/index|Mathematics]]: 2 topics, 9 subtopics. The subtopics are drawn from the chapters X.6, XVII.1, XVII.2, XVIII.4 of the volume; each comes with its places in the volume and the formalization files these places cite.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#combinatorics" data-router-ignore data-no-popover="true">Combinatorics</a><a href="#graph-theory" data-router-ignore data-no-popover="true">Graph Theory</a><a href="#how-the-branch-is-assembled" data-router-ignore data-no-popover="true">How the Branch Is Assembled</a></div></nav>

## Combinatorics

**[Text of the topic →](<math/discrete/combinatorics.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Counting as a process](<math/discrete/combinatorics.md#counting-as-a-process>)** | **XVII.1** [Counting as a Process](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md#counting-as-a-process>) | — |
| **[The pigeonhole principle](<math/discrete/combinatorics.md#the-pigeonhole-principle>)** | **XVII.1** [The Pigeonhole Principle—the Common Finite Engine](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md#the-pigeonhole-principlethe-common-finite-engine>) | [[math/db/src/stdlib/CombinatoricsExt.v.md\|CombinatoricsExt.v]] |
| **[Generating functions](<math/discrete/combinatorics.md#generating-functions>)** | **XVII.1** [Generating Functions as Processes](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md#generating-functions-as-processes>) | [[math/db/src/stdlib/CombinatoricsExt.v.md\|CombinatoricsExt.v]] |
| **[The finite is an element, the infinite is a role-limit](<math/discrete/combinatorics.md#the-finite-is-an-element-the-infinite-is-a-role-limit>)** | **XVII.1** [The Flagship: The Finite Is an Element, the Infinite a Role-Limit](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md#the-flagship-the-finite-is-an-element-the-infinite-a-role-limit>) | — |
| **[Well-quasi-ordering (wqo)](<math/discrete/combinatorics.md#well-quasi-ordering-wqo>)** | **XVIII.4** [Well-Quasi-Ordering as a Process over the Decidable](<math/Volume/18 Process Hierarchy/04 Well Ordering as Process over the Decidable.md>) (whole chapter); **X.6** [What Else Is Provable without Choice: wqo and Finite Determinacy](<math/Volume/10 Set Theory without the Axiom of Choice/06 Synthesis What Is Provable without Choice and Map of Boundaries.md#what-else-is-provable-without-choice-wqo-and-finite-determinacy>) | [[math/db/src/cs/CountableDependentChoiceFree.v.md\|CountableDependentChoiceFree.v]], [[math/db/src/foundation/FiniteGameDeterminacy.v.md\|FiniteGameDeterminacy.v]], [[math/db/src/foundation/WqoProcessDecidable.v.md\|WqoProcessDecidable.v]], [[math/db/src/settheory/BorelDeterminacy.v.md\|BorelDeterminacy.v]], [[math/db/src/settheory/CantorBendixsonFull.v.md\|CantorBendixsonFull.v]], [[math/db/src/settheory/FiniteTreeEmbedding.v.md\|FiniteTreeEmbedding.v]], [[math/db/src/settheory/HigmanLemma.v.md\|HigmanLemma.v]], [[math/db/src/settheory/KruskalFull.v.md\|KruskalFull.v]], [[math/db/combinatorics\|3 more]] |

All the files the volume assigns to the topic are in the [[math/db/combinatorics|formalization database]].

## Graph Theory

**[Text of the topic →](<math/discrete/graph-theory.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[A graph as a finite structure](<math/discrete/graph-theory.md#a-graph-as-a-finite-structure>)** | **XVII.2** [The Graph as a Finite Structure](<math/Volume/17 Discrete Mathematics Probability Information/02 Graph Theory Connectivity Cycles Curvature.md#the-graph-as-a-finite-structure>) | [[math/db/src/stdlib/Graph.v.md\|Graph.v]] |
| **[Connectivity and acyclicity](<math/discrete/graph-theory.md#connectivity-and-acyclicity>)** | **XVII.2** [Connectivity and Acyclicity—Terminating Processes](<math/Volume/17 Discrete Mathematics Probability Information/02 Graph Theory Connectivity Cycles Curvature.md#connectivity-and-acyclicityterminating-processes>) | — |
| **[The Laplacian and the spectrum of a graph](<math/discrete/graph-theory.md#the-laplacian-and-the-spectrum-of-a-graph>)** | **XVII.2** [The Laplacian and the Spectrum](<math/Volume/17 Discrete Mathematics Probability Information/02 Graph Theory Connectivity Cycles Curvature.md#the-laplacian-and-the-spectrum>) | — |
| **[Discrete curvature](<math/discrete/graph-theory.md#discrete-curvature>)** | **XVII.2** [Discrete Curvature and the Physical Substrate](<math/Volume/17 Discrete Mathematics Probability Information/02 Graph Theory Connectivity Cycles Curvature.md#discrete-curvature-and-the-physical-substrate>) | — |

All the files the volume assigns to the topic are in the [[math/db/graph-theory|formalization database]].

## How the Branch Is Assembled

The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a chapter stay in the volume.

### [10.6 Synthesis of Part X: What Is Provable without Choice, and the Map of Boundaries](<math/Volume/10 Set Theory without the Axiom of Choice/06 Synthesis What Is Provable without Choice and Map of Boundaries.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| What Else Is Provable without Choice: wqo and Finite Determinacy | [Foundations of Mathematics › Constructive Mathematics and Hierarchies › The determinacy of games](<math/foundations/constructive-hierarchies.md#the-determinacy-of-games>); [Discrete Mathematics › Combinatorics › Well-quasi-ordering (wqo)](<math/discrete/combinatorics.md#well-quasi-ordering-wqo>) |
| The Map of Axiom Prices | [Foundations of Mathematics › Set Theory › The map of axiom prices](<math/foundations/set-theory.md#the-map-of-axiom-prices>) |
| The Honest Wall: Where ToS Does Not Go | [Foundations of Mathematics › Set Theory › The map of axiom prices](<math/foundations/set-theory.md#the-map-of-axiom-prices>) |
| The Unified E/R/R Structure of Part X | [Foundations of Mathematics › Set Theory › The map of axiom prices](<math/foundations/set-theory.md#the-map-of-axiom-prices>) |
| The Closing of Part X | [Foundations of Mathematics › Set Theory › The map of axiom prices](<math/foundations/set-theory.md#the-map-of-axiom-prices>) |

### [17.1 Combinatorics: Process Counting](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Part Stands | stays in the volume (opening section or summary of the chapter) |
| Counting as a Process | [Discrete Mathematics › Combinatorics › Counting as a process](<math/discrete/combinatorics.md#counting-as-a-process>) |
| The Pigeonhole Principle—the Common Finite Engine | [Discrete Mathematics › Combinatorics › The pigeonhole principle](<math/discrete/combinatorics.md#the-pigeonhole-principle>) |
| Generating Functions as Processes | [Discrete Mathematics › Combinatorics › Generating functions](<math/discrete/combinatorics.md#generating-functions>) |
| The Flagship: The Finite Is an Element, the Infinite a Role-Limit | [Discrete Mathematics › Combinatorics › The finite is an element, the infinite is a role-limit](<math/discrete/combinatorics.md#the-finite-is-an-element-the-infinite-is-a-role-limit>) |
| E/R/R Analysis: Combinatorics as a System | the E/R/R analysis of the topic [Combinatorics](<math/discrete/combinatorics.md#err-analysis>) |

### [17.2 Graph Theory: Connectivity, Cycles, Curvature](<math/Volume/17 Discrete Mathematics Probability Information/02 Graph Theory Connectivity Cycles Curvature.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Graph as a Finite Structure | [Discrete Mathematics › Graph Theory › A graph as a finite structure](<math/discrete/graph-theory.md#a-graph-as-a-finite-structure>) |
| Connectivity and Acyclicity—Terminating Processes | [Discrete Mathematics › Graph Theory › Connectivity and acyclicity](<math/discrete/graph-theory.md#connectivity-and-acyclicity>) |
| The Laplacian and the Spectrum | [Discrete Mathematics › Graph Theory › The Laplacian and the spectrum of a graph](<math/discrete/graph-theory.md#the-laplacian-and-the-spectrum-of-a-graph>) |
| Discrete Curvature and the Physical Substrate | [Discrete Mathematics › Graph Theory › Discrete curvature](<math/discrete/graph-theory.md#discrete-curvature>) |
| E/R/R Analysis: The Graph as a System | the E/R/R analysis of the topic [Graph Theory](<math/discrete/graph-theory.md#err-analysis>) |

### [18.4 Well-Quasi-Ordering as a Process over the Decidable](<math/Volume/18 Process Hierarchy/04 Well Ordering as Process over the Decidable.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Establishes and What It Does Not | stays in the volume (opening section or summary of the chapter) |
| The Base Rung: Over ℕ There Is No Bad Sequence | [Discrete Mathematics › Combinatorics › Well-quasi-ordering (wqo)](<math/discrete/combinatorics.md#well-quasi-ordering-wqo>) |
| Closure: An ℕ-Measure Gives wqo as a Process | [Discrete Mathematics › Combinatorics › Well-quasi-ordering (wqo)](<math/discrete/combinatorics.md#well-quasi-ordering-wqo>) |
| The Method: Minimal Bad Choice Is a Process over the Decidable | [Discrete Mathematics › Combinatorics › Well-quasi-ordering (wqo)](<math/discrete/combinatorics.md#well-quasi-ordering-wqo>) |
| E/R/R Analysis: The wqo Ascent as a System | the E/R/R analysis of the topic [Combinatorics](<math/discrete/combinatorics.md#err-analysis>) |

---

Formalization files of the branch — [[math/db/discrete|the branch page in the database]]: 13 files cited by the chapters of the branch.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
