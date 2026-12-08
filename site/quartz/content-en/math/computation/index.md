---
title: "Theory of Computation"
description: "A branch of the section Mathematics: Computability, Automata and Formal Languages, Decidability and Reductions, Types and Computation, Computational Complexity."
translationOf: "math/computation/index.md"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A branch of mathematics in the section [[math/index|Mathematics]]: 5 topics, 19 subtopics. The subtopics are drawn from the chapters XV.1–XV.7, XX.3 of the volume; each comes with its places in the volume and the formalization files these places cite.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#computability" data-router-ignore data-no-popover="true">Computability</a><a href="#automata-and-formal-languages" data-router-ignore data-no-popover="true">Automata and Formal Languages</a><a href="#decidability-and-reductions" data-router-ignore data-no-popover="true">Decidability and Reductions</a><a href="#types-and-computation" data-router-ignore data-no-popover="true">Types and Computation</a><a href="#computational-complexity" data-router-ignore data-no-popover="true">Computational Complexity</a><a href="#how-the-branch-is-assembled" data-router-ignore data-no-popover="true">How the Branch Is Assembled</a></div></nav>

## Computability

**[Text of the topic →](<math/computation/computability.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Computation as a process: bounded and unbounded halting](<math/computation/computability.md#computation-as-a-process-bounded-and-unbounded-halting>)** | **XV.1** [Computation as Finitization](<math/Volume/15 Computation and the Finitization Boundary/01 Computation as Finitization.md>) (whole chapter) | [[math/db/src/cs/ComputationModel.v.md\|ComputationModel.v]], [[math/db/src/cs/HaltingRoleLimit.v.md\|HaltingRoleLimit.v]] |
| **[The diagonal and the fixed point](<math/computation/computability.md#the-diagonal-and-the-fixed-point>)** | **XV.3** [One Engine: The Fixed Point](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#one-engine-the-fixed-point>) · [One Diagonal, Four Faces (and Beyond)](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#one-diagonal-four-faces-and-beyond>) | [[math/db/src/cs/LawvereFixedPoint.v.md\|LawvereFixedPoint.v]], [[math/db/src/cs/RussellViaLawvere.v.md\|RussellViaLawvere.v]], [[math/db/src/cs/TarskiUndefinability.v.md\|TarskiUndefinability.v]] |
| **[The halting problem](<math/computation/computability.md#the-halting-problem>)** | **XV.3** [The Program: There Is No Universal Halting Decider](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#the-program-there-is-no-universal-halting-decider>) | [[math/db/src/cs/HaltingRoleLimit.v.md\|HaltingRoleLimit.v]] |
| **[Rice's theorem](<math/computation/computability.md#rices-theorem>)** | **XV.3** [Semantics: There Is No Decider of Nontrivial Properties (Rice)](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#semantics-there-is-no-decider-of-nontrivial-properties-rice>) | [[math/db/src/cs/RiceRoleLimit.v.md\|RiceRoleLimit.v]] |
| **[The uncountability of the Boolean space](<math/computation/computability.md#the-uncountability-of-the-boolean-space>)** | **XV.3** [The Set: The Boolean Space Is Not Enumerable (Cantor)](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#the-set-the-boolean-space-is-not-enumerable-cantor>) | [[math/db/src/ProcessContinuumHypothesis.v.md\|ProcessContinuumHypothesis.v]], [[math/db/src/ProcessDiagonal.v.md\|ProcessDiagonal.v]], [[math/db/src/ShrinkingIntervals_ERR.v.md\|ShrinkingIntervals_ERR.v]] |
| **[The Kolmogorov facet: Berry and Chaitin](<math/computation/computability.md#the-kolmogorov-facet-berry-and-chaitin>)** | **XV.3** [Complexity: The Kolmogorov Face (Berry/Chaitin)](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md#complexity-the-kolmogorov-face-berrychaitin>) | [[math/db/src/cs/KolmogorovRoleLimit.v.md\|KolmogorovRoleLimit.v]] |
| **[Computation and the finitization boundary](<math/computation/computability.md#computation-and-the-finitization-boundary>)** | **XV.7** [Synthesis: One Diagonal, One Discriminant](<math/Volume/15 Computation and the Finitization Boundary/07 Synthesis One Diagonal One Discriminant.md>) (whole chapter) | [[math/db/src/ProcessContinuumHypothesis.v.md\|ProcessContinuumHypothesis.v]], [[math/db/src/ShrinkingIntervals_ERR.v.md\|ShrinkingIntervals_ERR.v]] |

All the files the volume assigns to the topic are in the [[math/db/computability|formalization database]].

## Automata and Formal Languages

**[Text of the topic →](<math/computation/automata.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[The finite automaton and finite memory](<math/computation/automata.md#the-finite-automaton-and-finite-memory>)** | **XV.2** [Memory as a Measure of the Distance to the Floor](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#memory-as-a-measure-of-the-distance-to-the-floor>) · [The Finite Automaton: The Element Floor](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#the-finite-automaton-the-element-floor>) | [[math/db/src/cs/RegularElementFloor.v.md\|RegularElementFloor.v]], [[math/db/src/stdlib/Automata.v.md\|Automata.v]] |
| **[The pumping lemma](<math/computation/automata.md#the-pumping-lemma>)** | **XV.2** [The Pumping Lemma: The Wall of Finite Memory](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#the-pumping-lemma-the-wall-of-finite-memory>) | [[math/db/src/cs/PumpingRoleLimit.v.md\|PumpingRoleLimit.v]] |
| **[The stack and the language aⁿbⁿ](<math/computation/automata.md#the-stack-and-the-language-aⁿbⁿ>)** | **XV.2** [The Language a^nb^n beyond the Wall; the First Step Up: The Stack](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#the-language-anbn-beyond-the-wall-the-first-step-up-the-stack>) | [[math/db/src/cs/ChomskyHierarchy.v.md\|ChomskyHierarchy.v]], [[math/db/src/cs/PumpingPigeonhole.v.md\|PumpingPigeonhole.v]] |
| **[The Chomsky hierarchy](<math/computation/automata.md#the-chomsky-hierarchy>)** | **XV.2** [The Chomsky Ladder as an Element / Role-Limit Gradient](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md#the-chomsky-ladder-as-an-element--role-limit-gradient>) | — |

All the files the volume assigns to the topic are in the [[math/db/automata|formalization database]].

## Decidability and Reductions

**[Text of the topic →](<math/computation/decidability.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[The discriminant: a rational eigenvalue](<math/computation/decidability.md#the-discriminant-a-rational-eigenvalue>)** | **XV.4** [The Mirror of the Diagonal](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-mirror-of-the-diagonal>) · [The Discriminant: A Rational Eigenvalue](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-discriminant-a-rational-eigenvalue>) | [[math/db/src/cs/BoundaryDecidability.v.md\|BoundaryDecidability.v]], [[math/db/src/stdlib/ReductionAtlasSynthesis.v.md\|ReductionAtlasSynthesis.v]] |
| **[The reduction atlas](<math/computation/decidability.md#the-reduction-atlas>)** | **XV.4** [The Reduction Atlas: Different Engines, One Question](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-reduction-atlas-different-engines-one-question>); **XX.3** [The Reduction Atlas](<math/Volume/20 Final Synthesis/03 Reduction Atlas.md>) (whole chapter) | [[math/db/src/stdlib/QuadraticDiscriminant.v.md\|QuadraticDiscriminant.v]], [[math/db/src/stdlib/ReductionAtlasNiven.v.md\|ReductionAtlasNiven.v]], [[math/db/src/stdlib/ReductionAtlasParity.v.md\|ReductionAtlasParity.v]], [[math/db/src/stdlib/ReductionAtlasPell.v.md\|ReductionAtlasPell.v]], [[math/db/src/stdlib/ReductionAtlasSurd.v.md\|ReductionAtlasSurd.v]], [[math/db/src/stdlib/ReductionAtlasUnimodular.v.md\|ReductionAtlasUnimodular.v]] |
| **[Choice without the axiom of choice](<math/computation/decidability.md#choice-without-the-axiom-of-choice>)** | **XV.4** [Choice without the Axiom of Choice](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#choice-without-the-axiom-of-choice>) | [[math/db/src/cs/CountableDependentChoiceFree.v.md\|CountableDependentChoiceFree.v]], [[math/db/src/cs/CountableSelectionFree.v.md\|CountableSelectionFree.v]], [[math/db/src/cs/DecidableKonig.v.md\|DecidableKonig.v]], [[math/db/src/cs/DecidableSelection.v.md\|DecidableSelection.v]], [[math/db/src/cs/RamseyBoundary.v.md\|RamseyBoundary.v]], [[math/db/src/cs/SelectionWithoutChoiceSynthesis.v.md\|SelectionWithoutChoiceSynthesis.v]] |
| **[The discriminant as a decision procedure](<math/computation/decidability.md#the-discriminant-as-a-decision-procedure>)** | **XV.4** [The Discriminant as a Decision Procedure](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-discriminant-as-a-decision-procedure>) · [The Horizon: General Degree](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-horizon-general-degree>) | — |

All the files the volume assigns to the topic are in the [[math/db/decidability|formalization database]].

## Types and Computation

**[Text of the topic →](<math/computation/types-computation.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Expressions, types, the reduction step](<math/computation/types-computation.md#expressions-types-the-reduction-step>)** | **XV.5** [One More Face of Finitization](<math/Volume/15 Computation and the Finitization Boundary/05 Type Safety as Fuel Finitization.md#one-more-face-of-finitization>) · [Expressions, Types, Step](<math/Volume/15 Computation and the Finitization Boundary/05 Type Safety as Fuel Finitization.md#expressions-types-step>) | [[math/db/src/Expressions.v.md\|Expressions.v]], [[math/db/src/Reduction.v.md\|Reduction.v]] |
| **[Type preservation and progress](<math/computation/types-computation.md#type-preservation-and-progress>)** | **XV.5** [Type Preservation and Progress](<math/Volume/15 Computation and the Finitization Boundary/05 Type Safety as Fuel Finitization.md#type-preservation-and-progress>) | — |
| **[Fuel finitizes reduction](<math/computation/types-computation.md#fuel-finitizes-reduction>)** | **XV.5** [Fuel Finitizes Reduction](<math/Volume/15 Computation and the Finitization Boundary/05 Type Safety as Fuel Finitization.md#fuel-finitizes-reduction>) · [The Mirror of the Discriminant](<math/Volume/15 Computation and the Finitization Boundary/05 Type Safety as Fuel Finitization.md#the-mirror-of-the-discriminant>) | [[math/db/src/Evaluator.v.md\|Evaluator.v]], [[math/db/src/Reduction.v.md\|Reduction.v]], [[math/db/src/TypeSafety.v.md\|TypeSafety.v]] |

All the files the volume assigns to the topic are in the [[math/db/types-computation|formalization database]].

## Computational Complexity

**[Text of the topic →](<math/computation/complexity.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Complexity as the price of finitization; P and NP](<math/computation/complexity.md#complexity-as-the-price-of-finitization-p-and-np>)** | **XV.6** [Complexity as the Price of Finitization](<math/Volume/15 Computation and the Finitization Boundary/06 Complexity as the Price of Finitization.md>) (whole chapter) | [[math/db/src/cs/PvsNP_Framing.v.md\|PvsNP_Framing.v]] |

All the files the volume assigns to the topic are in the [[math/db/complexity|formalization database]].

## How the Branch Is Assembled

The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a chapter stay in the volume.

### [15.1 Computation as Finitization](<math/Volume/15 Computation and the Finitization Boundary/01 Computation as Finitization.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Part and the Chapter Stand | stays in the volume (opening section or summary of the chapter) |
| Computation as a Process | [Theory of Computation › Computability › Computation as a process: bounded and unbounded halting](<math/computation/computability.md#computation-as-a-process-bounded-and-unbounded-halting>) |
| The Element Side: Bounded Halting Is Decidable | [Theory of Computation › Computability › Computation as a process: bounded and unbounded halting](<math/computation/computability.md#computation-as-a-process-bounded-and-unbounded-halting>) |
| The Role-Limit Side: Unbounded Halting | [Theory of Computation › Computability › Computation as a process: bounded and unbounded halting](<math/computation/computability.md#computation-as-a-process-bounded-and-unbounded-halting>) |
| The Finitization Boundary Made Algorithmic | [Theory of Computation › Computability › Computation as a process: bounded and unbounded halting](<math/computation/computability.md#computation-as-a-process-bounded-and-unbounded-halting>) |
| E/R/R Analysis: Computation as E/R/R | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [15.2 Finite Memory and the Chomsky Ladder](<math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy.md>)

| Section of the chapter | Goes to |
|---|---|
| Memory as a Measure of the Distance to the Floor | [Theory of Computation › Automata and Formal Languages › The finite automaton and finite memory](<math/computation/automata.md#the-finite-automaton-and-finite-memory>) |
| The Finite Automaton: The Element Floor | [Theory of Computation › Automata and Formal Languages › The finite automaton and finite memory](<math/computation/automata.md#the-finite-automaton-and-finite-memory>) |
| The Pumping Lemma: The Wall of Finite Memory | [Theory of Computation › Automata and Formal Languages › The pumping lemma](<math/computation/automata.md#the-pumping-lemma>) |
| The Language a^nb^n beyond the Wall; the First Step Up: The Stack | [Theory of Computation › Automata and Formal Languages › The stack and the language aⁿbⁿ](<math/computation/automata.md#the-stack-and-the-language-aⁿbⁿ>) |
| The Chomsky Ladder as an Element / Role-Limit Gradient | [Theory of Computation › Automata and Formal Languages › The Chomsky hierarchy](<math/computation/automata.md#the-chomsky-hierarchy>) |
| E/R/R Analysis: The Ladder as a Gradient of Roles | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [15.3 One Diagonal: Halting, Rice, Cantor, Kolmogorov](<math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov.md>)

| Section of the chapter | Goes to |
|---|---|
| One Engine: The Fixed Point | [Theory of Computation › Computability › The diagonal and the fixed point](<math/computation/computability.md#the-diagonal-and-the-fixed-point>) |
| The Program: There Is No Universal Halting Decider | [Theory of Computation › Computability › The halting problem](<math/computation/computability.md#the-halting-problem>) |
| The Set: The Boolean Space Is Not Enumerable (Cantor) | [Theory of Computation › Computability › The uncountability of the Boolean space](<math/computation/computability.md#the-uncountability-of-the-boolean-space>) |
| Semantics: There Is No Decider of Nontrivial Properties (Rice) | [Theory of Computation › Computability › Rice's theorem](<math/computation/computability.md#rices-theorem>) |
| Complexity: The Kolmogorov Face (Berry/Chaitin) | [Theory of Computation › Computability › The Kolmogorov facet: Berry and Chaitin](<math/computation/computability.md#the-kolmogorov-facet-berry-and-chaitin>) |
| One Diagonal, Four Faces (and Beyond) | [Theory of Computation › Computability › The diagonal and the fixed point](<math/computation/computability.md#the-diagonal-and-the-fixed-point>) |
| E/R/R Analysis and What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [15.4 One Discriminant: The Reduction Atlas and the Decidable Side](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md>)

| Section of the chapter | Goes to |
|---|---|
| The Mirror of the Diagonal | [Theory of Computation › Decidability and Reductions › The discriminant: a rational eigenvalue](<math/computation/decidability.md#the-discriminant-a-rational-eigenvalue>) |
| The Discriminant: A Rational Eigenvalue | [Theory of Computation › Decidability and Reductions › The discriminant: a rational eigenvalue](<math/computation/decidability.md#the-discriminant-a-rational-eigenvalue>) |
| The Reduction Atlas: Different Engines, One Question | [Theory of Computation › Decidability and Reductions › The reduction atlas](<math/computation/decidability.md#the-reduction-atlas>) |
| Choice without the Axiom of Choice | [Theory of Computation › Decidability and Reductions › Choice without the axiom of choice](<math/computation/decidability.md#choice-without-the-axiom-of-choice>) |
| The Discriminant as a Decision Procedure | [Theory of Computation › Decidability and Reductions › The discriminant as a decision procedure](<math/computation/decidability.md#the-discriminant-as-a-decision-procedure>) |
| The Horizon: General Degree | [Theory of Computation › Decidability and Reductions › The discriminant as a decision procedure](<math/computation/decidability.md#the-discriminant-as-a-decision-procedure>) |
| E/R/R Analysis and What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [15.5 Type Safety as Fuel Finitization](<math/Volume/15 Computation and the Finitization Boundary/05 Type Safety as Fuel Finitization.md>)

| Section of the chapter | Goes to |
|---|---|
| One More Face of Finitization | [Theory of Computation › Types and Computation › Expressions, types, the reduction step](<math/computation/types-computation.md#expressions-types-the-reduction-step>) |
| Expressions, Types, Step | [Theory of Computation › Types and Computation › Expressions, types, the reduction step](<math/computation/types-computation.md#expressions-types-the-reduction-step>) |
| Type Preservation and Progress | [Theory of Computation › Types and Computation › Type preservation and progress](<math/computation/types-computation.md#type-preservation-and-progress>) |
| Fuel Finitizes Reduction | [Theory of Computation › Types and Computation › Fuel finitizes reduction](<math/computation/types-computation.md#fuel-finitizes-reduction>) |
| The Mirror of the Discriminant | [Theory of Computation › Types and Computation › Fuel finitizes reduction](<math/computation/types-computation.md#fuel-finitizes-reduction>) |
| E/R/R Analysis and What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [15.6 Complexity as the Price of Finitization](<math/Volume/15 Computation and the Finitization Boundary/06 Complexity as the Price of Finitization.md>)

| Section of the chapter | Goes to |
|---|---|
| The Third Axis: Price | [Theory of Computation › Computational Complexity › Complexity as the price of finitization; P and NP](<math/computation/complexity.md#complexity-as-the-price-of-finitization-p-and-np>) |
| Verification Is Cheap; Search Is a Question of Price | stays in the volume (opening section or summary of the chapter) |
| P vs NP: A Posing, Not a Solution | [Theory of Computation › Computational Complexity › Complexity as the price of finitization; P and NP](<math/computation/complexity.md#complexity-as-the-price-of-finitization-p-and-np>) |
| E/R/R Analysis and What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [15.7 Synthesis: One Diagonal, One Discriminant](<math/Volume/15 Computation and the Finitization Boundary/07 Synthesis One Diagonal One Discriminant.md>)

| Section of the chapter | Goes to |
|---|---|
| One Boundary, Both Sides | [Theory of Computation › Computability › Computation and the finitization boundary](<math/computation/computability.md#computation-and-the-finitization-boundary>) |
| The Capstone: Computation \= the Finitization Boundary | [Theory of Computation › Computability › Computation and the finitization boundary](<math/computation/computability.md#computation-and-the-finitization-boundary>) |
| The Map of Boundaries of the Part | [Theory of Computation › Computability › Computation and the finitization boundary](<math/computation/computability.md#computation-and-the-finitization-boundary>) |
| E/R/R Analysis of the Whole Part | stays in the volume (opening section or summary of the chapter) |
| Bridges | [Theory of Computation › Computability › Computation and the finitization boundary](<math/computation/computability.md#computation-and-the-finitization-boundary>) |
| What the Part Has Established | [Theory of Computation › Computability › Computation and the finitization boundary](<math/computation/computability.md#computation-and-the-finitization-boundary>) |

### [20.3 The Reduction Atlas](<math/Volume/20 Final Synthesis/03 Reduction Atlas.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Establishes and What It Does Not | stays in the volume (opening section or summary of the chapter) |
| Five Engines | [Theory of Computation › Decidability and Reductions › The reduction atlas](<math/computation/decidability.md#the-reduction-atlas>) |
| One Matrix | [Theory of Computation › Decidability and Reductions › The reduction atlas](<math/computation/decidability.md#the-reduction-atlas>) |
| The Discriminant as a Gate | [Theory of Computation › Decidability and Reductions › The reduction atlas](<math/computation/decidability.md#the-reduction-atlas>) |
| E/R/R Analysis: The Atlas as a System | the E/R/R analysis of the topic [Decidability and Reductions](<math/computation/decidability.md#err-analysis>) |

---

Formalization files of the branch — [[math/db/computation|the branch page in the database]]: 34 files cited by the chapters of the branch.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
