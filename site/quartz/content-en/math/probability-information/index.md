---
title: "Probability and Information"
description: "A branch of the section Mathematics: Probability Theory, Information Theory."
translationOf: "math/probability-information/index.md"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A branch of mathematics in the section [[math/index|Mathematics]]: 2 topics, 15 subtopics. The subtopics are drawn from the chapters II.4, XVII.3–XVII.7 of the volume; each comes with its places in the volume and the formalization files these places cite.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#probability-theory" data-router-ignore data-no-popover="true">Probability Theory</a><a href="#information-theory" data-router-ignore data-no-popover="true">Information Theory</a><a href="#how-the-branch-is-assembled" data-router-ignore data-no-popover="true">How the Branch Is Assembled</a></div></nav>

## Probability Theory

**[Text of the topic →](<math/probability-information/probability-theory.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Probability as an operational theory](<math/probability-information/probability-theory.md#probability-as-an-operational-theory>)** | **XVII.3** [Probability without Measure](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md#probability-without-measure>) | — |
| **[Bayes' formula as an algorithm of distinction](<math/probability-information/probability-theory.md#bayes-formula-as-an-algorithm-of-distinction>)** | **XVII.3** [Bayes as an Algorithm of Distinction](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md#bayes-as-an-algorithm-of-distinction>) | [[math/db/src/stdlib/ConditionalProbability.v.md\|ConditionalProbability.v]] |
| **[Fallacies as a structural impossibility](<math/probability-information/probability-theory.md#fallacies-as-a-structural-impossibility>)** | **XVII.3** [Fallacies as Structural Impossibility](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md#fallacies-as-structural-impossibility>) | — |
| **[Concentration and limit laws](<math/probability-information/probability-theory.md#concentration-and-limit-laws>)** | **XVII.3** [Concentration versus Limit Laws](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md#concentration-versus-limit-laws>) | — |
| **[Markov chains](<math/probability-information/probability-theory.md#markov-chains>)** | **XVII.4** [The Markov Chain and Chapman–Kolmogorov](<math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains.md#the-markov-chain-and-chapmankolmogorov>) | [[math/db/src/stdlib/ChapmanKolmogorov.v.md\|ChapmanKolmogorov.v]] |
| **[Doubly stochastic matrices and majorization](<math/probability-information/probability-theory.md#doubly-stochastic-matrices-and-majorization>)** | **XVII.4** [Double Stochasticity and Majorization](<math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains.md#double-stochasticity-and-majorization>) | — |
| **[Random walks](<math/probability-information/probability-theory.md#random-walks>)** | **XVII.4** [Random Walks](<math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains.md#random-walks>) | [[math/db/src/stdlib/PiRandomWalk.v.md\|PiRandomWalk.v]], [[math/db/src/stdlib/RandomWalkCycle.v.md\|RandomWalkCycle.v]], [[math/db/src/stdlib/RandomWalkLine.v.md\|RandomWalkLine.v]] |

All the files the volume assigns to the topic are in the [[math/db/probability-theory|formalization database]].

## Information Theory

**[Text of the topic →](<math/probability-information/information-theory.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Distinction as a bit](<math/probability-information/information-theory.md#distinction-as-a-bit>)** | **II.4** [Distinction as a Bit](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#distinction-as-a-bit>) · [The Kinship of Number and Information](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md#the-kinship-of-number-and-information>) | [[math/db/src/foundation/Binarity.v.md\|Binarity.v]], [[math/db/src/foundation/BitStringCount.v.md\|BitStringCount.v]], [[math/db/src/foundation/LandauerFromP4.v.md\|LandauerFromP4.v]], [[math/db/src/foundation/RecordingFromP4.v.md\|RecordingFromP4.v]], [[math/db/src/foundation/RecordingVsDeterminacy.v.md\|RecordingVsDeterminacy.v]], [[math/db/src/TheoryOfSystems_Core_ERR.v.md\|TheoryOfSystems_Core_ERR.v]] |
| **[Shannon entropy](<math/probability-information/information-theory.md#shannon-entropy>)** | **XVII.5** [Entropy as the Number of Distinctions](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#entropy-as-the-number-of-distinctions>) · [Entropy Is the Unique Measure](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#entropy-is-the-unique-measure>) | [[math/db/src/foundation/EntropyCountDefinitional.v.md\|EntropyCountDefinitional.v]], [[math/db/src/information/ShannonUniqueness.v.md\|ShannonUniqueness.v]] |
| **[Mutual information and the Kullback–Leibler divergence](<math/probability-information/information-theory.md#mutual-information-and-the-kullbackleibler-divergence>)** | **XVII.5** [Measures of Connection: Mutual Information, KL, Cross-Entropy](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#measures-of-connection-mutual-information-kl-cross-entropy>) | [[math/db/src/stdlib/InformationTheory.v.md\|InformationTheory.v]] |
| **[Entropy: the dyadic and the irrational](<math/probability-information/information-theory.md#entropy-the-dyadic-and-the-irrational>)** | **XVII.5** [The Dyadic Is an Element, the Irrational a Role-Limit; Landauer](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#the-dyadic-is-an-element-the-irrational-a-role-limit-landauer>) | [[math/db/src/information/LandauerConnection.v.md\|LandauerConnection.v]], [[math/db/src/stdlib/DyadicBits.v.md\|DyadicBits.v]], [[math/db/src/stdlib/ShannonSynthesis.v.md\|ShannonSynthesis.v]] |
| **[Kolmogorov complexity](<math/probability-information/information-theory.md#kolmogorov-complexity>)** | **XVII.6** [Two Measures of Information](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md#two-measures-of-information>) · [Compression Realizes K from Above](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md#compression-realizes-k-from-above>) · [K Is Uncomputable—the Fourth Face of One Boundary](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md#k-is-uncomputablethe-fourth-face-of-one-boundary>) | [[math/db/src/foundation/ObserverCompressor.v.md\|ObserverCompressor.v]], [[math/db/src/stdlib/compression/VerifiedHuffman.v.md\|VerifiedHuffman.v]] |
| **[The Shannon–Kolmogorov bridge](<math/probability-information/information-theory.md#the-shannonkolmogorov-bridge>)** | **XVII.6** [The Shannon ↔ Kolmogorov Bridge](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md#the-shannon-leftrightarrow-kolmogorov-bridge>) | — |
| **[The informational uncertainty principle](<math/probability-information/information-theory.md#the-informational-uncertainty-principle>)** | **XVII.7** [The Informational Uncertainty Principle](<math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information.md#the-informational-uncertainty-principle>) | — |
| **[Information as a quantity of distinctions](<math/probability-information/information-theory.md#information-as-a-quantity-of-distinctions>)** | **XVII.7** [The Synthesis of the Part: Information as the Number of Distinctions](<math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information.md#the-synthesis-of-the-part-information-as-the-number-of-distinctions>) | — |

All the files the volume assigns to the topic are in the [[math/db/information-theory|formalization database]].

## How the Branch Is Assembled

The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a chapter stay in the volume.

### [2.4 The Binary Path: Number as the Count of Binary Choices](<math/Volume/02 Natural Numbers/04 Binary Path Number as Count of Binary Choices.md>)

| Section of the chapter | Goes to |
|---|---|
| The Third Path | [Numbers › Natural Numbers › The binary path: number as a count of binary choices](<math/numbers/natural-numbers.md#the-binary-path-number-as-a-count-of-binary-choices>) |
| The Binarity of the Act of Distinction | [Numbers › Natural Numbers › The binary path: number as a count of binary choices](<math/numbers/natural-numbers.md#the-binary-path-number-as-a-count-of-binary-choices>) |
| Distinction as a Bit | [Probability and Information › Information Theory › Distinction as a bit](<math/probability-information/information-theory.md#distinction-as-a-bit>) |
| Number as the Count of Binary Choices | [Numbers › Natural Numbers › The binary path: number as a count of binary choices](<math/numbers/natural-numbers.md#the-binary-path-number-as-a-count-of-binary-choices>) |
| The Binary Record Generates the Series | [Numbers › Natural Numbers › The binary path: number as a count of binary choices](<math/numbers/natural-numbers.md#the-binary-path-number-as-a-count-of-binary-choices>) |
| Comparison with the Two Paths Traversed | [Numbers › Natural Numbers › Four paths, one series](<math/numbers/natural-numbers.md#four-paths-one-series>) |
| Induction on Binary Records | [Numbers › Natural Numbers › Induction: four justifications](<math/numbers/natural-numbers.md#induction-four-justifications>) |
| Summary | stays in the volume (opening section or summary of the chapter) |
| ↳ The Kinship of Number and Information | [Probability and Information › Information Theory › Distinction as a bit](<math/probability-information/information-theory.md#distinction-as-a-bit>) |

### [17.3 Probability as an Operational Theory](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Probability without Measure | [Probability and Information › Probability Theory › Probability as an operational theory](<math/probability-information/probability-theory.md#probability-as-an-operational-theory>) |
| Bayes as an Algorithm of Distinction | [Probability and Information › Probability Theory › Bayes' formula as an algorithm of distinction](<math/probability-information/probability-theory.md#bayes-formula-as-an-algorithm-of-distinction>) |
| Fallacies as Structural Impossibility | [Probability and Information › Probability Theory › Fallacies as a structural impossibility](<math/probability-information/probability-theory.md#fallacies-as-a-structural-impossibility>) |
| Concentration versus Limit Laws | [Probability and Information › Probability Theory › Concentration and limit laws](<math/probability-information/probability-theory.md#concentration-and-limit-laws>) |
| E/R/R Analysis: Probability as a System | the E/R/R analysis of the topic [Probability Theory](<math/probability-information/probability-theory.md#err-analysis>) |

### [17.4 Random Processes and Markov Chains](<math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Markov Chain and Chapman–Kolmogorov | [Probability and Information › Probability Theory › Markov chains](<math/probability-information/probability-theory.md#markov-chains>) |
| Double Stochasticity and Majorization | [Probability and Information › Probability Theory › Doubly stochastic matrices and majorization](<math/probability-information/probability-theory.md#doubly-stochastic-matrices-and-majorization>) |
| The Second Law from L5 without the Past Hypothesis | [Differential Equations and Mathematical Physics › Mathematical Physics › The second law of thermodynamics from L5](<math/differential-equations/mathematical-physics.md#the-second-law-of-thermodynamics-from-l5>) |
| Random Walks | [Probability and Information › Probability Theory › Random walks](<math/probability-information/probability-theory.md#random-walks>) |
| E/R/R Analysis: The Markov Process as a System | the E/R/R analysis of the topic [Probability Theory](<math/probability-information/probability-theory.md#err-analysis>) |

### [17.5 Shannon Entropy](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Entropy as the Number of Distinctions | [Probability and Information › Information Theory › Shannon entropy](<math/probability-information/information-theory.md#shannon-entropy>) |
| Measures of Connection: Mutual Information, KL, Cross-Entropy | [Probability and Information › Information Theory › Mutual information and the Kullback–Leibler divergence](<math/probability-information/information-theory.md#mutual-information-and-the-kullbackleibler-divergence>) |
| Entropy Is the Unique Measure | [Probability and Information › Information Theory › Shannon entropy](<math/probability-information/information-theory.md#shannon-entropy>) |
| The Dyadic Is an Element, the Irrational a Role-Limit; Landauer | [Differential Equations and Mathematical Physics › Mathematical Physics › Landauer's principle](<math/differential-equations/mathematical-physics.md#landauers-principle>); [Probability and Information › Information Theory › Entropy: the dyadic and the irrational](<math/probability-information/information-theory.md#entropy-the-dyadic-and-the-irrational>) |
| E/R/R Analysis: Entropy as a System | the E/R/R analysis of the topic [Information Theory](<math/probability-information/information-theory.md#err-analysis>) |

### [17.6 Kolmogorov Complexity and Algorithmic Information](<math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Two Measures of Information | [Probability and Information › Information Theory › Kolmogorov complexity](<math/probability-information/information-theory.md#kolmogorov-complexity>) |
| Compression Realizes K from Above | [Probability and Information › Information Theory › Kolmogorov complexity](<math/probability-information/information-theory.md#kolmogorov-complexity>) |
| K Is Uncomputable—the Fourth Face of One Boundary | [Probability and Information › Information Theory › Kolmogorov complexity](<math/probability-information/information-theory.md#kolmogorov-complexity>) |
| The Shannon ↔ Kolmogorov Bridge | [Probability and Information › Information Theory › The Shannon–Kolmogorov bridge](<math/probability-information/information-theory.md#the-shannonkolmogorov-bridge>) |
| E/R/R Analysis: Algorithmic Information as a System | the E/R/R analysis of the topic [Information Theory](<math/probability-information/information-theory.md#err-analysis>) |

### [17.7 The Uncertainty Principle in Information](<math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Informational Uncertainty Principle | [Probability and Information › Information Theory › The informational uncertainty principle](<math/probability-information/information-theory.md#the-informational-uncertainty-principle>) |
| Landauer’s Principle | [Differential Equations and Mathematical Physics › Mathematical Physics › Landauer's principle](<math/differential-equations/mathematical-physics.md#landauers-principle>) |
| Von Neumann and Quantum Information: The Bridge to Physics | [Differential Equations and Mathematical Physics › Mathematical Physics › Quantum information](<math/differential-equations/mathematical-physics.md#quantum-information>) |
| The Synthesis of the Part: Information as the Number of Distinctions | [Probability and Information › Information Theory › Information as a quantity of distinctions](<math/probability-information/information-theory.md#information-as-a-quantity-of-distinctions>) |
| E/R/R Analysis: Information as a System | the E/R/R analysis of the topic [Information Theory](<math/probability-information/information-theory.md#err-analysis>) |

---

Formalization files of the branch — [[math/db/probability-information|the branch page in the database]]: 19 files cited by the chapters of the branch.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
