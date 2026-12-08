---
title: "Number Theory"
description: "A branch of the section Mathematics: Prime Numbers, The Zeta Function, Zeta Zeros and the Riemann Hypothesis."
translationOf: "math/number-theory/index.md"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A branch of mathematics in the section [[math/index|Mathematics]]: 3 topics, 16 subtopics. The subtopics are drawn from the chapters XIII.1–XIII.7 of the volume; each comes with its places in the volume and the formalization files these places cite.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#prime-numbers" data-router-ignore data-no-popover="true">Prime Numbers</a><a href="#the-zeta-function" data-router-ignore data-no-popover="true">The Zeta Function</a><a href="#zeta-zeros-and-the-riemann-hypothesis" data-router-ignore data-no-popover="true">Zeta Zeros and the Riemann Hypothesis</a><a href="#how-the-branch-is-assembled" data-router-ignore data-no-popover="true">How the Branch Is Assembled</a></div></nav>

## Prime Numbers

**[Text of the topic →](<math/number-theory/primes.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Primality as a decidable predicate](<math/number-theory/primes.md#primality-as-a-decidable-predicate>)** | **XIII.1** [A Prime Number as a Decidable Predicate](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md#a-prime-number-as-a-decidable-predicate>) | [[math/db/src/numbertheory/PrimeFactorization.v.md\|PrimeFactorization.v]], [[math/db/src/stdlib/Primes.v.md\|Primes.v]] |
| **[The fundamental theorem of arithmetic](<math/number-theory/primes.md#the-fundamental-theorem-of-arithmetic>)** | **XIII.1** [Primes as Atoms: The Fundamental Theorem of Arithmetic](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md#primes-as-atoms-the-fundamental-theorem-of-arithmetic>) | [[math/db/src/numbertheory/PrimeFactorization.v.md\|PrimeFactorization.v]] |
| **[The infinitude of primes](<math/number-theory/primes.md#the-infinitude-of-primes>)** | **XIII.1** [The Infinitude of Primes: An Algorithm, Not a Completed Set](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md#the-infinitude-of-primes-an-algorithm-not-a-completed-set>) | [[math/db/src/numbertheory/EuclidInfinitude.v.md\|EuclidInfinitude.v]], [[math/db/src/numbertheory/PrimeFactorization.v.md\|PrimeFactorization.v]] |
| **[The distribution of primes: the function π(x)](<math/number-theory/primes.md#the-distribution-of-primes-the-function-πx>)** | **XIII.1** [The Distribution of Primes: The Counting Function](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md#the-distribution-of-primes-the-counting-function>); **XIII.3** [The Link to the Distribution of Primes](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#the-link-to-the-distribution-of-primes>) | [[math/db/src/numbertheory/PrimeCounting.v.md\|PrimeCounting.v]] |

All the files the volume assigns to the topic are in the [[math/db/primes|formalization database]].

## The Zeta Function

**[Text of the topic →](<math/number-theory/zeta-function.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Zeta as a process of partial sums](<math/number-theory/zeta-function.md#zeta-as-a-process-of-partial-sums>)** | **XIII.2** [Definition through Partial Sums](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#definition-through-partial-sums>) · [Convergence for k≥ 2](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#convergence-for-kge-2>) | [[math/db/src/zeta/ZetaProcess.v.md\|ZetaProcess.v]] |
| **[The pole at s \= 1](<math/number-theory/zeta-function.md#the-pole-at-s--1>)** | **XIII.2** [Divergence at s\=1: The Pole as a Role-Singularity](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#divergence-at-s1-the-pole-as-a-role-singularity>) | [[math/db/src/zeta/ZetaProcess.v.md\|ZetaProcess.v]] |
| **[Complex extension and analytic continuation](<math/number-theory/zeta-function.md#complex-extension-and-analytic-continuation>)** | **XIII.2** [The Complex Extension](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#the-complex-extension>) · [Analytic Continuation](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#analytic-continuation>) | [[math/db/src/stdlib/TComplex.v.md\|TComplex.v]], [[math/db/src/zeta/ComplexZeta.v.md\|ComplexZeta.v]] |
| **[Special values: Bernoulli numbers, ζ(−1), ζ(3)](<math/number-theory/zeta-function.md#special-values-bernoulli-numbers-ζ1-ζ3>)** | **XIII.2** [Special Values and the Identity ζ(-1)\=-1/12](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md#special-values-and-the-identity-zeta-1-tfrac112>) | [[math/db/src/experimental/AbelRegularization.v.md\|AbelRegularization.v]], [[math/db/src/experimental/BernoulliNumbers.v.md\|BernoulliNumbers.v]], [[math/db/src/experimental/CasimirProcess.v.md\|CasimirProcess.v]], [[math/db/src/foundation/AperyConstantERR.v.md\|AperyConstantERR.v]] |
| **[The Euler product](<math/number-theory/zeta-function.md#the-euler-product>)** | **XIII.3** [Why the Formula Holds: The Uniqueness of Factorization](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#why-the-formula-holds-the-uniqueness-of-factorization>) · [The Constructive Side: Partial Products](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#the-constructive-side-partial-products>) · [No Zeros for Re s\>1](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#no-zeros-for-re-s1>) | [[math/db/src/numbertheory/PrimeFactorization.v.md\|PrimeFactorization.v]], [[math/db/src/stdlib/EulerProductQ.v.md\|EulerProductQ.v]], [[math/db/src/zeta/EulerExtension.v.md\|EulerExtension.v]], [[math/db/src/zeta/EulerProduct.v.md\|EulerProduct.v]] |
| **[The dynamical zeta function](<math/number-theory/zeta-function.md#the-dynamical-zeta-function>)** | **XIII.3** [A Parallel with the Dynamical Zeta Function](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md#a-parallel-with-the-dynamical-zeta-function>) | [[math/db/src/stdlib/DynamicalZeta.v.md\|DynamicalZeta.v]] |

All the files the volume assigns to the topic are in the [[math/db/zeta-function|formalization database]].

## Zeta Zeros and the Riemann Hypothesis

**[Text of the topic →](<math/number-theory/riemann-hypothesis.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[The functional equation and the critical line](<math/number-theory/riemann-hypothesis.md#the-functional-equation-and-the-critical-line>)** | **XIII.4** [The Reflection s↦ 1-s and the Critical Line](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-reflection-smapsto-1-s-and-the-critical-line>) · [The Structure of the Quadruple of Zeros](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-structure-of-the-quadruple-of-zeros>) · [The Geometric Meaning](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-geometric-meaning>) | [[math/db/src/ProcessContinuumHypothesis.v.md\|ProcessContinuumHypothesis.v]], [[math/db/src/stdlib/TComplex.v.md\|TComplex.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]], [[math/db/src/zeta/FunctionalEquation.v.md\|FunctionalEquation.v]], [[math/db/src/zeta/ZeroStructure.v.md\|ZeroStructure.v]], [[math/db/src/zeta/ZetaZeros.v.md\|ZetaZeros.v]] |
| **[The trivial zeros](<math/number-theory/riemann-hypothesis.md#the-trivial-zeros>)** | **XIII.4** [The Trivial Zeros](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-trivial-zeros>) | — |
| **[The zero-free region](<math/number-theory/riemann-hypothesis.md#the-zero-free-region>)** | **XIII.5** [The Zero-Free Region](<math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md#the-zero-free-region>) · [The Trigonometric Inequality: The Algebraic Core](<math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md#the-trigonometric-inequality-the-algebraic-core>) · [Properties of the Region and Progress toward the Riemann Hypothesis](<math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md#properties-of-the-region-and-progress-toward-the-riemann-hypothesis>) | [[math/db/src/zeta/PartialSumZeros.v.md\|PartialSumZeros.v]], [[math/db/src/zeta/RH_Phase1_Synthesis.v.md\|RH_Phase1_Synthesis.v]], [[math/db/src/zeta/TrigInequality.v.md\|TrigInequality.v]], [[math/db/src/zeta/ZeroFreeRegion.v.md\|ZeroFreeRegion.v]] |
| **[The zero-counting function N(T)](<math/number-theory/riemann-hypothesis.md#the-zero-counting-function-nt>)** | **XIII.5** [The Zero-Counting Function N(T)](<math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md#the-zero-counting-function-nt>) | [[math/db/src/zeta/ZeroCountingProcess.v.md\|ZeroCountingProcess.v]] |
| **[The von Mangoldt explicit formula](<math/number-theory/riemann-hypothesis.md#the-von-mangoldt-explicit-formula>)** | **XIII.6** [Von Mangoldt’s Explicit Formula](<math/Volume/13 Zeta Function and Number Theory/06 Von Mangoldt Explicit Formula.md>) (whole chapter) | [[math/db/src/numbertheory/VonMangoldt.v.md\|VonMangoldt.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]], [[math/db/src/zeta/ExplicitFormula.v.md\|ExplicitFormula.v]], [[math/db/src/zeta/FunctionalEquation.v.md\|FunctionalEquation.v]], [[math/db/src/zeta/LogZeta.v.md\|LogZeta.v]], [[math/db/src/zeta/PrimeSumBounds.v.md\|PrimeSumBounds.v]], [[math/db/src/zeta/ZeroStructure.v.md\|ZeroStructure.v]] |
| **[The Riemann hypothesis: three forms](<math/number-theory/riemann-hypothesis.md#the-riemann-hypothesis-three-forms>)** | **XIII.4** [The Riemann Hypothesis: A Preliminary Formulation](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md#the-riemann-hypothesis-a-preliminary-formulation>); **XIII.7** [The Three Forms of the Hypothesis and Their Equivalence](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md#the-three-forms-of-the-hypothesis-and-their-equivalence>) · [RH as a Fixed Point: The Recurring Primitive of the Volume](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md#rh-as-a-fixed-point-the-recurring-primitive-of-the-volume>) · [The Map of Boundaries of Part XIII](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md#the-map-of-boundaries-of-part-xiii>) · [What Part XIII Has Prepared](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md#what-part-xiii-has-prepared>) | [[math/db/src/FixedPoint.v.md\|FixedPoint.v]], [[math/db/src/foundation/FixedPointTaxonomy.v.md\|FixedPointTaxonomy.v]], [[math/db/src/L5Resolution.v.md\|L5Resolution.v]], [[math/db/src/ProcessContinuumHypothesis.v.md\|ProcessContinuumHypothesis.v]], [[math/db/src/ToS_Axioms.v.md\|ToS_Axioms.v]], [[math/db/src/zeta/ContractionZeros.v.md\|ContractionZeros.v]], [[math/db/src/zeta/FunctionalEquation.v.md\|FunctionalEquation.v]], [[math/db/src/zeta/RH_Phase1_Synthesis.v.md\|RH_Phase1_Synthesis.v]], [[math/db/riemann-hypothesis\|4 more]] |

All the files the volume assigns to the topic are in the [[math/db/riemann-hypothesis|formalization database]].

## How the Branch Is Assembled

The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a chapter stay in the volume.

### [13.1 Prime Numbers in the Operational Ontology](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| A Prime Number as a Decidable Predicate | [Number Theory › Prime Numbers › Primality as a decidable predicate](<math/number-theory/primes.md#primality-as-a-decidable-predicate>) |
| Primes as Atoms: The Fundamental Theorem of Arithmetic | [Number Theory › Prime Numbers › The fundamental theorem of arithmetic](<math/number-theory/primes.md#the-fundamental-theorem-of-arithmetic>) |
| The Infinitude of Primes: An Algorithm, Not a Completed Set | [Number Theory › Prime Numbers › The infinitude of primes](<math/number-theory/primes.md#the-infinitude-of-primes>) |
| The Distribution of Primes: The Counting Function | [Number Theory › Prime Numbers › The distribution of primes: the function π(x)](<math/number-theory/primes.md#the-distribution-of-primes-the-function-πx>) |
| E/R/R Analysis: The Prime as a Functional System | stays in the volume (opening section or summary of the chapter) |
| Primes and Quantum Chaos: A Bridge to Physics | [Differential Equations and Mathematical Physics › Mathematical Physics › Prime numbers and quantum chaos](<math/differential-equations/mathematical-physics.md#prime-numbers-and-quantum-chaos>) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [13.2 The Zeta Function as a Process](<math/Volume/13 Zeta Function and Number Theory/02 Zeta Function as Process.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Definition through Partial Sums | [Number Theory › The Zeta Function › Zeta as a process of partial sums](<math/number-theory/zeta-function.md#zeta-as-a-process-of-partial-sums>) |
| Convergence for k≥ 2 | [Number Theory › The Zeta Function › Zeta as a process of partial sums](<math/number-theory/zeta-function.md#zeta-as-a-process-of-partial-sums>) |
| Divergence at s\=1: The Pole as a Role-Singularity | [Number Theory › The Zeta Function › The pole at s \= 1](<math/number-theory/zeta-function.md#the-pole-at-s--1>) |
| The Complex Extension | [Number Theory › The Zeta Function › Complex extension and analytic continuation](<math/number-theory/zeta-function.md#complex-extension-and-analytic-continuation>) |
| Analytic Continuation | [Number Theory › The Zeta Function › Complex extension and analytic continuation](<math/number-theory/zeta-function.md#complex-extension-and-analytic-continuation>) |
| Special Values and the Identity ζ(-1)\=-1/12 | [Number Theory › The Zeta Function › Special values: Bernoulli numbers, ζ(−1), ζ(3)](<math/number-theory/zeta-function.md#special-values-bernoulli-numbers-ζ1-ζ3>) |
| E/R/R Analysis: Zeta as a Process-System | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [13.3 The Euler Product and the Link to the Primes](<math/Volume/13 Zeta Function and Number Theory/03 Euler Product and the Link to Primes.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Why the Formula Holds: The Uniqueness of Factorization | [Number Theory › The Zeta Function › The Euler product](<math/number-theory/zeta-function.md#the-euler-product>) |
| The Constructive Side: Partial Products | [Number Theory › The Zeta Function › The Euler product](<math/number-theory/zeta-function.md#the-euler-product>) |
| No Zeros for Re s\>1 | [Number Theory › The Zeta Function › The Euler product](<math/number-theory/zeta-function.md#the-euler-product>) |
| The Link to the Distribution of Primes | [Number Theory › Prime Numbers › The distribution of primes: the function π(x)](<math/number-theory/primes.md#the-distribution-of-primes-the-function-πx>) |
| A Parallel with the Dynamical Zeta Function | [Number Theory › The Zeta Function › The dynamical zeta function](<math/number-theory/zeta-function.md#the-dynamical-zeta-function>) |
| E/R/R Analysis: The Product as a Rule of Recoding | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [13.4 The Functional Equation](<math/Volume/13 Zeta Function and Number Theory/04 Functional Equation.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Reflection s↦ 1-s and the Critical Line | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The functional equation and the critical line](<math/number-theory/riemann-hypothesis.md#the-functional-equation-and-the-critical-line>) |
| The Trivial Zeros | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The trivial zeros](<math/number-theory/riemann-hypothesis.md#the-trivial-zeros>) |
| The Riemann Hypothesis: A Preliminary Formulation | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The Riemann hypothesis: three forms](<math/number-theory/riemann-hypothesis.md#the-riemann-hypothesis-three-forms>) |
| The Structure of the Quadruple of Zeros | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The functional equation and the critical line](<math/number-theory/riemann-hypothesis.md#the-functional-equation-and-the-critical-line>) |
| The Geometric Meaning | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The functional equation and the critical line](<math/number-theory/riemann-hypothesis.md#the-functional-equation-and-the-critical-line>) |
| E/R/R Analysis: Symmetry as a Rule | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [13.5 The Zeros of Zeta and the Zero-Free Region](<math/Volume/13 Zeta Function and Number Theory/05 Zeta Zeros and the Zero Free Region.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Zero-Free Region | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The zero-free region](<math/number-theory/riemann-hypothesis.md#the-zero-free-region>) |
| The Trigonometric Inequality: The Algebraic Core | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The zero-free region](<math/number-theory/riemann-hypothesis.md#the-zero-free-region>) |
| The Zero-Counting Function N(T) | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The zero-counting function N(T)](<math/number-theory/riemann-hypothesis.md#the-zero-counting-function-nt>) |
| Properties of the Region and Progress toward the Riemann Hypothesis | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The zero-free region](<math/number-theory/riemann-hypothesis.md#the-zero-free-region>) |
| E/R/R Analysis: Zero-Process, Region-Rule, Counter-Role | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [13.6 Von Mangoldt’s Explicit Formula](<math/Volume/13 Zeta Function and Number Theory/06 Von Mangoldt Explicit Formula.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Summatory Function ψ(x) | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The von Mangoldt explicit formula](<math/number-theory/riemann-hypothesis.md#the-von-mangoldt-explicit-formula>) |
| The Logarithmic Derivative of Zeta | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The von Mangoldt explicit formula](<math/number-theory/riemann-hypothesis.md#the-von-mangoldt-explicit-formula>) |
| Von Mangoldt’s Explicit Formula | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The von Mangoldt explicit formula](<math/number-theory/riemann-hypothesis.md#the-von-mangoldt-explicit-formula>) |
| The Geometric Interpretation: The Zeros Govern the Deviations | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The von Mangoldt explicit formula](<math/number-theory/riemann-hypothesis.md#the-von-mangoldt-explicit-formula>) |
| What Is Proved: An Honest Summary by Tiers | stays in the volume (opening section or summary of the chapter) |
| E/R/R Analysis: The Lambda-Selector and the Formula-Link | stays in the volume (opening section or summary of the chapter) |
| What the Chapter Has Prepared | stays in the volume (opening section or summary of the chapter) |

### [13.7 The Riemann Hypothesis: Three Forms and the Map of Boundaries](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Three Forms of the Hypothesis and Their Equivalence | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The Riemann hypothesis: three forms](<math/number-theory/riemann-hypothesis.md#the-riemann-hypothesis-three-forms>) |
| RH as a Fixed Point: The Recurring Primitive of the Volume | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The Riemann hypothesis: three forms](<math/number-theory/riemann-hypothesis.md#the-riemann-hypothesis-three-forms>) |
| What Is Proved toward RH: The Squeeze and the Wall | stays in the volume (opening section or summary of the chapter) |
| A Bridge to Physics: The Spectral Hypothesis | [Differential Equations and Mathematical Physics › Mathematical Physics › The spectral hypothesis](<math/differential-equations/mathematical-physics.md#the-spectral-hypothesis>) |
| The Map of Boundaries of Part XIII | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The Riemann hypothesis: three forms](<math/number-theory/riemann-hypothesis.md#the-riemann-hypothesis-three-forms>) |
| E/R/R Analysis: The Riemann Hypothesis as a System | stays in the volume (opening section or summary of the chapter) |
| What Part XIII Has Prepared | [Number Theory › Zeta Zeros and the Riemann Hypothesis › The Riemann hypothesis: three forms](<math/number-theory/riemann-hypothesis.md#the-riemann-hypothesis-three-forms>) |

---

Formalization files of the branch — [[math/db/number-theory|the branch page in the database]]: 37 files cited by the chapters of the branch.

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>
