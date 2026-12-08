---
title: "Differential Equations and Mathematical Physics"
description: "A branch of the section Mathematics: Ordinary Differential Equations, Partial Differential Equations, Mathematical Physics."
translationOf: "math/differential-equations/index.md"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A branch of mathematics in the section [[math/index|Mathematics]]: 3 topics, 23 subtopics. The subtopics are drawn from the chapters I.6, I.7, VI.6, VII.2, VIII.1–VIII.5, IX.1–IX.5, XIII.1, XIII.7, XVII.4, XVII.5, XVII.7 of the volume; each comes with its places in the volume and the formalization files these places cite.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#ordinary-differential-equations" data-router-ignore data-no-popover="true">Ordinary Differential Equations</a><a href="#partial-differential-equations" data-router-ignore data-no-popover="true">Partial Differential Equations</a><a href="#mathematical-physics" data-router-ignore data-no-popover="true">Mathematical Physics</a><a href="#how-the-branch-is-assembled" data-router-ignore data-no-popover="true">How the Branch Is Assembled</a></div></nav>

## Ordinary Differential Equations

**[Text of the topic →](<math/differential-equations/ode.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[The Cauchy problem and the solution as a process](<math/differential-equations/ode.md#the-cauchy-problem-and-the-solution-as-a-process>)** | **VIII.1** [The Cauchy Problem and the Solution as a Process](<math/Volume/08 Ordinary Differential Equations/01 Cauchy Problem and Solution as Process.md>) (whole chapter) | [[math/db/src/analysis/PicardLindelof.v.md\|PicardLindelof.v]], [[math/db/src/CauchyReal.v.md\|CauchyReal.v]], [[math/db/src/FixedPoint.v.md\|FixedPoint.v]], [[math/db/src/foundation/ERRDynamicsLyapunov.v.md\|ERRDynamicsLyapunov.v]], [[math/db/src/foundation/RoleLimitSpecies.v.md\|RoleLimitSpecies.v]], [[math/db/src/process/ProcessEulerRefinement.v.md\|ProcessEulerRefinement.v]], [[math/db/src/process/ProcessODE.v.md\|ProcessODE.v]], [[math/db/src/process/ProcessPicard.v.md\|ProcessPicard.v]], [[math/db/ode\|9 more]] |
| **[Euler's method on a rational grid](<math/differential-equations/ode.md#eulers-method-on-a-rational-grid>)** | **VIII.2** [The Rational Grid and the Euler Step](<math/Volume/08 Ordinary Differential Equations/02 Euler Method Solution on a Grid.md#the-rational-grid-and-the-euler-step>) · [Two Indices: Grid Resolution and Stage Number](<math/Volume/08 Ordinary Differential Equations/02 Euler Method Solution on a Grid.md#two-indices-grid-resolution-and-stage-number>) · [Three Trajectories](<math/Volume/08 Ordinary Differential Equations/02 Euler Method Solution on a Grid.md#three-trajectories>) | [[math/db/src/analysis/EulerTrajectoryGeneral.v.md\|EulerTrajectoryGeneral.v]], [[math/db/src/analysis/PicardLindelof.v.md\|PicardLindelof.v]] |
| **[The Picard–Lindelöf theorem](<math/differential-equations/ode.md#the-picardlindelöf-theorem>)** | **VIII.3** [Picard–Lindelöf: A Contraction Operator on a Function Space](<math/Volume/08 Ordinary Differential Equations/03 Picard Lindelof Contraction on Function Space.md>) (whole chapter) | [[math/db/src/analysis/PicardLindelof.v.md\|PicardLindelof.v]], [[math/db/src/process/ProcessEulerRefinement.v.md\|ProcessEulerRefinement.v]], [[math/db/src/process/ProcessExpLadder.v.md\|ProcessExpLadder.v]], [[math/db/src/process/ProcessPicard.v.md\|ProcessPicard.v]], [[math/db/src/process/ProcessPicardGridSolution.v.md\|ProcessPicardGridSolution.v]], [[math/db/src/process/ProcessPicardOperator.v.md\|ProcessPicardOperator.v]], [[math/db/src/SeriesConvergence.v.md\|SeriesConvergence.v]] |
| **[Uniqueness and continuous dependence](<math/differential-equations/ode.md#uniqueness-and-continuous-dependence>)** | **VIII.4** [Uniqueness as Zero Perturbation](<math/Volume/08 Ordinary Differential Equations/04 Stability Uniqueness Gronwall Inequality.md#uniqueness-as-zero-perturbation>) · [The Divergence of Trajectories: Continuous Dependence](<math/Volume/08 Ordinary Differential Equations/04 Stability Uniqueness Gronwall Inequality.md#the-divergence-of-trajectories-continuous-dependence>) | [[math/db/src/process/ProcessGronwallInequality.v.md\|ProcessGronwallInequality.v]], [[math/db/src/process/ProcessODEStability.v.md\|ProcessODEStability.v]], [[math/db/src/process/ProcessPicardGridSolution.v.md\|ProcessPicardGridSolution.v]], [[math/db/src/process/ProcessPicardOperator.v.md\|ProcessPicardOperator.v]] |
| **[Grönwall's inequality](<math/differential-equations/ode.md#grönwalls-inequality>)** | **VIII.4** [Grönwall’s Inequality](<math/Volume/08 Ordinary Differential Equations/04 Stability Uniqueness Gronwall Inequality.md#grönwalls-inequality>) · [The Growth Factor and e^(Lt) as a Role-Limit](<math/Volume/08 Ordinary Differential Equations/04 Stability Uniqueness Gronwall Inequality.md#the-growth-factor-and-elt-as-a-role-limit>) | [[math/db/src/process/ProcessCore.v.md\|ProcessCore.v]], [[math/db/src/process/ProcessExpLadder.v.md\|ProcessExpLadder.v]], [[math/db/src/process/ProcessExpProcess.v.md\|ProcessExpProcess.v]], [[math/db/src/process/ProcessGronwall.v.md\|ProcessGronwall.v]], [[math/db/src/process/ProcessGronwallInequality.v.md\|ProcessGronwallInequality.v]], [[math/db/src/process/ProcessODEStability.v.md\|ProcessODEStability.v]] |
| **[Linear equations: growth and decay](<math/differential-equations/ode.md#linear-equations-growth-and-decay>)** | **VIII.5** [The Exponential as a Process](<math/Volume/08 Ordinary Differential Equations/05 Exponential Linear Equations Applications.md#the-exponential-as-a-process>) · [Linear Equations: Growth and Decay](<math/Volume/08 Ordinary Differential Equations/05 Exponential Linear Equations Applications.md#linear-equations-growth-and-decay>) | [[math/db/src/process/ProcessExpLadder.v.md\|ProcessExpLadder.v]], [[math/db/src/process/ProcessExpProcess.v.md\|ProcessExpProcess.v]], [[math/db/src/process/ProcessODEExamples.v.md\|ProcessODEExamples.v]], [[math/db/src/process/ProcessODELinearLaws.v.md\|ProcessODELinearLaws.v]] |
| **[Systems of equations and the harmonic oscillator](<math/differential-equations/ode.md#systems-of-equations-and-the-harmonic-oscillator>)** | **VIII.5** [Systems and the Harmonic Oscillator](<math/Volume/08 Ordinary Differential Equations/05 Exponential Linear Equations Applications.md#systems-and-the-harmonic-oscillator>) | [[math/db/src/physics/HarmonicOscillator.v.md\|HarmonicOscillator.v]], [[math/db/src/process/ProcessODELinearLaws.v.md\|ProcessODELinearLaws.v]], [[math/db/src/process/ProcessODESystem.v.md\|ProcessODESystem.v]], [[math/db/src/process/ProcessOperatorSpectrumEvolution.v.md\|ProcessOperatorSpectrumEvolution.v]], [[math/db/src/stdlib/ComplexOscillator.v.md\|ComplexOscillator.v]], [[math/db/src/stdlib/OscillatorRational.v.md\|OscillatorRational.v]] |
| **[Applications: price dynamics](<math/differential-equations/ode.md#applications-price-dynamics>)** | **VIII.5** [Applications: Price Dynamics](<math/Volume/08 Ordinary Differential Equations/05 Exponential Linear Equations Applications.md#applications-price-dynamics>) | [[math/db/src/FixedPoint.v.md\|FixedPoint.v]], [[math/db/src/process/PriceDynamicsODE.v.md\|PriceDynamicsODE.v]], [[math/db/src/process/PriceDynamicsStability.v.md\|PriceDynamicsStability.v]] |
| **[The unified structure of ODEs](<math/differential-equations/ode.md#the-unified-structure-of-odes>)** | **VIII.5** [The Synthesis of Part VIII and the Transition to Partial Differential Equations](<math/Volume/08 Ordinary Differential Equations/05 Exponential Linear Equations Applications.md#the-synthesis-of-part-viii-and-the-transition-to-partial-differential-equations>) | — |

All the files the volume assigns to the topic are in the [[math/db/ode|formalization database]].

## Partial Differential Equations

**[Text of the topic →](<math/differential-equations/pde.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Finite differences and the three types of equations](<math/differential-equations/pde.md#finite-differences-and-the-three-types-of-equations>)** | **IX.1** [The Solution as a Process on a Space-Time Grid](<math/Volume/09 Partial Differential Equations/01 Solution as Process on a Space Time Grid.md>) (whole chapter) | [[math/db/src/navier_stokes/FiniteDifference.v.md\|FiniteDifference.v]], [[math/db/src/navier_stokes/GalerkinSystem.v.md\|GalerkinSystem.v]], [[math/db/src/navier_stokes/GridFunction.v.md\|GridFunction.v]], [[math/db/src/process/ProcessHeatEquation.v.md\|ProcessHeatEquation.v]], [[math/db/src/process/ProcessHeatProcess.v.md\|ProcessHeatProcess.v]], [[math/db/src/process/ProcessPDEGreen.v.md\|ProcessPDEGreen.v]], [[math/db/src/process/ProcessPeriodicGrid.v.md\|ProcessPeriodicGrid.v]], [[math/db/src/process/ProcessTransportProcess.v.md\|ProcessTransportProcess.v]], [[math/db/pde\|3 more]] |
| **[The heat equation](<math/differential-equations/pde.md#the-heat-equation>)** | **IX.2** [The Heat Equation: Diffusion as Smoothing](<math/Volume/09 Partial Differential Equations/02 Heat Equation Diffusion as Smoothing.md>) (whole chapter) | [[math/db/src/navier_stokes/FiniteDifference.v.md\|FiniteDifference.v]], [[math/db/src/navier_stokes/GridFunction.v.md\|GridFunction.v]], [[math/db/src/process/ProcessHeatEquation.v.md\|ProcessHeatEquation.v]], [[math/db/src/process/ProcessHeatProcess.v.md\|ProcessHeatProcess.v]], [[math/db/src/process/ProcessPDEGreen.v.md\|ProcessPDEGreen.v]], [[math/db/src/process/ProcessPeriodicGrid.v.md\|ProcessPeriodicGrid.v]] |
| **[The wave equation](<math/differential-equations/pde.md#the-wave-equation>)** | **IX.3** [The Wave Equation: Propagation](<math/Volume/09 Partial Differential Equations/03 Wave Equation Propagation.md>) (whole chapter) | [[math/db/src/acoustics/HierarchyTheorem.v.md\|HierarchyTheorem.v]], [[math/db/src/acoustics/WavePropagation.v.md\|WavePropagation.v]], [[math/db/src/process/ProcessWaveConservation.v.md\|ProcessWaveConservation.v]], [[math/db/src/process/ProcessWaveEnergy.v.md\|ProcessWaveEnergy.v]], [[math/db/src/process/ProcessWaveProcess.v.md\|ProcessWaveProcess.v]] |
| **[The transport equation](<math/differential-equations/pde.md#the-transport-equation>)** | **IX.4** [The Upwind Scheme: A Step as a Shift-Averaging](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md#the-upwind-scheme-a-step-as-a-shift-averaging>) · [Conservation of Mass and Positivity](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md#conservation-of-mass-and-positivity>) · [A Concrete Run](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md#a-concrete-run>) | [[math/db/src/process/ProcessPDEGreen.v.md\|ProcessPDEGreen.v]], [[math/db/src/process/ProcessTransport.v.md\|ProcessTransport.v]], [[math/db/src/process/ProcessTransportProcess.v.md\|ProcessTransportProcess.v]] |
| **[Nonlinearity: Burgers' equation and shock waves](<math/differential-equations/pde.md#nonlinearity-burgers-equation-and-shock-waves>)** | **IX.4** [The Boundary of Nonlinearity: Burgers and Shock Waves](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md#the-boundary-of-nonlinearity-burgers-and-shock-waves>) | [[math/db/src/process/ProcessBurgersStep.v.md\|ProcessBurgersStep.v]], [[math/db/src/process/ProcessTransportProcess.v.md\|ProcessTransportProcess.v]] |
| **[The Navier–Stokes equations](<math/differential-equations/pde.md#the-navierstokes-equations>)** | **IX.5** [Navier–Stokes and Synthesis](<math/Volume/09 Partial Differential Equations/05 Navier Stokes and Synthesis.md>) (whole chapter) | [[math/db/src/analysis/FourierLaplacian.v.md\|FourierLaplacian.v]], [[math/db/src/foundation/SheafLaplacianQ.v.md\|SheafLaplacianQ.v]], [[math/db/src/navier_stokes/AdvectionEnergyConservation.v.md\|AdvectionEnergyConservation.v]], [[math/db/src/navier_stokes/AttackSynthesis.v.md\|AttackSynthesis.v]], [[math/db/src/navier_stokes/ConcentrationBound.v.md\|ConcentrationBound.v]], [[math/db/src/navier_stokes/Depletion.v.md\|Depletion.v]], [[math/db/src/navier_stokes/EnergyConstraint.v.md\|EnergyConstraint.v]], [[math/db/src/navier_stokes/EnergyEstimate.v.md\|EnergyEstimate.v]], [[math/db/pde\|17 more]] |

All the files the volume assigns to the topic are in the [[math/db/pde|formalization database]].

## Mathematical Physics

**[Text of the topic →](<math/differential-equations/mathematical-physics.md>)** the sections of the volume for this topic in full, with footnotes and formalization.

| Subtopic | In the volume | Formalization |
|---|---|---|
| **[Non-completion and quantum superposition](<math/differential-equations/mathematical-physics.md#non-completion-and-quantum-superposition>)** | **I.6** [Non-Completion: Mathematics and Quantum Superposition](<math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md#non-completion-mathematics-and-quantum-superposition>); **I.7** [Non-Completion and Quantum Superposition](<math/Volume/01 First Distinction and Laws of Logic/07 Ontological Core Recurring Motifs.md#non-completion-and-quantum-superposition>) | [[math/db/src/foundation/BinarityVsTotality.v.md\|BinarityVsTotality.v]], [[math/db/src/foundation/ConnectionClosesGap.v.md\|ConnectionClosesGap.v]], [[math/db/src/foundation/Distinction.v.md\|Distinction.v]], [[math/db/src/foundation/DistinctionCoDefinition.v.md\|DistinctionCoDefinition.v]], [[math/db/src/foundation/DistinctionProcess.v.md\|DistinctionProcess.v]], [[math/db/src/foundation/GraphTransitionN2.v.md\|GraphTransitionN2.v]], [[math/db/src/foundation/MeasurementSynthesis.v.md\|MeasurementSynthesis.v]], [[math/db/src/foundation/ProcessP4Synthesis.v.md\|ProcessP4Synthesis.v]], [[math/db/mathematical-physics\|3 more]] |
| **[The quantum harmonic oscillator and evolution](<math/differential-equations/mathematical-physics.md#the-quantum-harmonic-oscillator-and-evolution>)** | **VI.6** [The Harmonic Oscillator: The Ladder and the Spectrum](<math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md#the-harmonic-oscillator-the-ladder-and-the-spectrum>) · [Evolution as a Process: Conservation of Probability and Energy](<math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md#evolution-as-a-process-conservation-of-probability-and-energy>) | [[math/db/src/process/ProcessEnergyConservation.v.md\|ProcessEnergyConservation.v]], [[math/db/src/process/ProcessHarmonicLadder.v.md\|ProcessHarmonicLadder.v]], [[math/db/src/process/ProcessL2HilbertSynthesis.v.md\|ProcessL2HilbertSynthesis.v]], [[math/db/src/process/ProcessLadderRational.v.md\|ProcessLadderRational.v]], [[math/db/src/process/ProcessOperatorSpectrumEvolution.v.md\|ProcessOperatorSpectrumEvolution.v]], [[math/db/src/process/ProcessSchrodingerEvolution.v.md\|ProcessSchrodingerEvolution.v]] |
| **[The Hadamard gate and quantum computing](<math/differential-equations/mathematical-physics.md#the-hadamard-gate-and-quantum-computing>)** | **VII.2** [Conservation of Energy and the Hadamard Gate](<math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals.md#conservation-of-energy-and-the-hadamard-gate>) | [[math/db/src/process/ProcessFourierON.v.md\|ProcessFourierON.v]], [[math/db/src/process/ProcessHadamardGate.v.md\|ProcessHadamardGate.v]], [[math/db/src/process/ProcessHadamardGateSqrt2.v.md\|ProcessHadamardGateSqrt2.v]], [[math/db/src/stdlib/CliffordField.v.md\|CliffordField.v]], [[math/db/src/stdlib/WalshHadamardN.v.md\|WalshHadamardN.v]], [[math/db/src/stdlib/WalshOrthogonality.v.md\|WalshOrthogonality.v]], [[math/db/src/stdlib/WalshQuantum.v.md\|WalshQuantum.v]] |
| **[Prime numbers and quantum chaos](<math/differential-equations/mathematical-physics.md#prime-numbers-and-quantum-chaos>)** | **XIII.1** [Primes and Quantum Chaos: A Bridge to Physics](<math/Volume/13 Zeta Function and Number Theory/01 Primes in Operational Ontology.md#primes-and-quantum-chaos-a-bridge-to-physics>) | [[math/db/src/zeta/LeeYangAnalogy.v.md\|LeeYangAnalogy.v]] |
| **[The spectral hypothesis](<math/differential-equations/mathematical-physics.md#the-spectral-hypothesis>)** | **XIII.7** [A Bridge to Physics: The Spectral Hypothesis](<math/Volume/13 Zeta Function and Number Theory/07 Riemann Hypothesis Three Forms and Map of Boundaries.md#a-bridge-to-physics-the-spectral-hypothesis>) | — |
| **[The second law of thermodynamics from L5](<math/differential-equations/mathematical-physics.md#the-second-law-of-thermodynamics-from-l5>)** | **XVII.4** [The Second Law from L5 without the Past Hypothesis](<math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains.md#the-second-law-from-l5-without-the-past-hypothesis>) | — |
| **[Landauer's principle](<math/differential-equations/mathematical-physics.md#landauers-principle>)** | **XVII.5** [The Dyadic Is an Element, the Irrational a Role-Limit; Landauer](<math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy.md#the-dyadic-is-an-element-the-irrational-a-role-limit-landauer>); **XVII.7** [Landauer’s Principle](<math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information.md#landauers-principle>) | [[math/db/src/information/LandauerConnection.v.md\|LandauerConnection.v]], [[math/db/src/stdlib/DyadicBits.v.md\|DyadicBits.v]], [[math/db/src/stdlib/ShannonSynthesis.v.md\|ShannonSynthesis.v]] |
| **[Quantum information](<math/differential-equations/mathematical-physics.md#quantum-information>)** | **XVII.7** [Von Neumann and Quantum Information: The Bridge to Physics](<math/Volume/17 Discrete Mathematics Probability Information/07 Uncertainty Principle in Information.md#von-neumann-and-quantum-information-the-bridge-to-physics>) | — |

All the files the volume assigns to the topic are in the [[math/db/mathematical-physics|formalization database]].

## How the Branch Is Assembled

The branch is assembled from chapters of the volume. Each section of a chapter goes to a subtopic — here or in another branch; the E/R/R analysis of a chapter goes to its home topic; the opening section and the summary of a chapter stay in the volume.

### [1.6 The Axiomatic Minimum and the Status Mechanism](<math/Volume/01 First Distinction and Laws of Logic/06 Axiomatic Minimum and Status Mechanism.md>)

| Section of the chapter | Goes to |
|---|---|
| The Layers of Formal Work | [Foundations of Mathematics › Formalization and Type Theory › Layers of formal work: axiom, theorem, derived principle](<math/foundations/formalization.md#layers-of-formal-work-axiom-theorem-derived-principle>) |
| classic: The Technical Attestation of L3 in CIC | [Foundations of Mathematics › Logic › The law of excluded middle (L3) and the axiom classic](<math/foundations/logic.md#the-law-of-excluded-middle-l3-and-the-axiom-classic>) |
| L4\_witness: The Technical Attestation of L4 in CIC | [Foundations of Mathematics › Logic › The law of sufficient reason (L4) and L4\_witness](<math/foundations/logic.md#the-law-of-sufficient-reason-l4-and-l4_witness>) |
| The Derivational Nature of the Position of ToS | [Foundations of Mathematics › Formalization and Type Theory › Layers of formal work: axiom, theorem, derived principle](<math/foundations/formalization.md#layers-of-formal-work-axiom-theorem-derived-principle>) |
| The Constructions of ToS and Their Relation to Classical Objects | [Foundations of Mathematics › Formalization and Type Theory › Constructions of the Theory of Systems and classical objects](<math/foundations/formalization.md#constructions-of-the-theory-of-systems-and-classical-objects>) |
| Status, Role, Transfer: The Mechanism through E/R/R | [Foundations of Mathematics › Ontology of Mathematics › Status, role and the transfer of status](<math/foundations/math-ontology.md#status-role-and-the-transfer-of-status>) |
| What Is Built into CIC Structurally | [Foundations of Mathematics › Formalization and Type Theory › What is built into the Calculus of Inductive Constructions (CIC)](<math/foundations/formalization.md#what-is-built-into-the-calculus-of-inductive-constructions-cic>) |
| Ontological Laws and Technical Axioms | [Foundations of Mathematics › Formalization and Type Theory › Layers of formal work: axiom, theorem, derived principle](<math/foundations/formalization.md#layers-of-formal-work-axiom-theorem-derived-principle>) |
| Non-Completion: Mathematics and Quantum Superposition | [Differential Equations and Mathematical Physics › Mathematical Physics › Non-completion and quantum superposition](<math/differential-equations/mathematical-physics.md#non-completion-and-quantum-superposition>) |

### [1.7 The Ontological Core](<math/Volume/01 First Distinction and Laws of Logic/07 Ontological Core Recurring Motifs.md>)

| Section of the chapter | Goes to |
|---|---|
| Non-Completion and Quantum Superposition | [Differential Equations and Mathematical Physics › Mathematical Physics › Non-completion and quantum superposition](<math/differential-equations/mathematical-physics.md#non-completion-and-quantum-superposition>) |
| Sets as a Mode of Consideration of a List | [Foundations of Mathematics › Set Theory › A set as a mode of considering a list](<math/foundations/set-theory.md#a-set-as-a-mode-of-considering-a-list>) |
| The Ontological Positions of the Volume | [Foundations of Mathematics › Ontology of Mathematics › The ontological positions of the volume](<math/foundations/math-ontology.md#the-ontological-positions-of-the-volume>) |
| ↳ Sets as a Mode | [Foundations of Mathematics › Set Theory › A set as a mode of considering a list](<math/foundations/set-theory.md#a-set-as-a-mode-of-considering-a-list>) |

### [6.6 Operators on L²: Self-Adjointness, Spectrum, and the Bridge to Quantum Dynamics](<math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Self-Adjoint Operators | [Analysis › Functional Analysis › Self-adjoint operators and the spectrum](<math/analysis/functional-analysis.md#self-adjoint-operators-and-the-spectrum>) |
| The Spectrum: The Rayleigh Quotient and Orthogonality | [Analysis › Functional Analysis › Self-adjoint operators and the spectrum](<math/analysis/functional-analysis.md#self-adjoint-operators-and-the-spectrum>) |
| The Position Operator on a Lattice | [Analysis › Functional Analysis › The position operator and the canonical commutator](<math/analysis/functional-analysis.md#the-position-operator-and-the-canonical-commutator>) |
| The Canonical Commutator: Why the Operators Are Unbounded | [Analysis › Functional Analysis › The position operator and the canonical commutator](<math/analysis/functional-analysis.md#the-position-operator-and-the-canonical-commutator>) |
| The Harmonic Oscillator: The Ladder and the Spectrum | [Differential Equations and Mathematical Physics › Mathematical Physics › The quantum harmonic oscillator and evolution](<math/differential-equations/mathematical-physics.md#the-quantum-harmonic-oscillator-and-evolution>) |
| Evolution as a Process: Conservation of Probability and Energy | [Differential Equations and Mathematical Physics › Mathematical Physics › The quantum harmonic oscillator and evolution](<math/differential-equations/mathematical-physics.md#the-quantum-harmonic-oscillator-and-evolution>) |
| E/R/R Analysis: Operators on L^2 as a System | the E/R/R analysis of the topic [Functional Analysis](<math/analysis/functional-analysis.md#err-analysis>) |

### [7.2 Walsh–Hadamard: A Transform without Transcendentals](<math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Hadamard Matrix: Sylvester’s Recursion | [Analysis › Harmonic Analysis › The Walsh–Hadamard transform](<math/analysis/harmonic-analysis.md#the-walshhadamard-transform>) |
| Orthogonality: H\_NᵀH\_N \= N· I | [Analysis › Harmonic Analysis › The Walsh–Hadamard transform](<math/analysis/harmonic-analysis.md#the-walshhadamard-transform>) |
| Walsh Functions as Characters of the Boolean Cube | [Analysis › Harmonic Analysis › Walsh functions: characters of the Boolean cube](<math/analysis/harmonic-analysis.md#walsh-functions-characters-of-the-boolean-cube>) |
| Conservation of Energy and the Hadamard Gate | [Analysis › Harmonic Analysis › Energy conservation: the discrete Plancherel theorem](<math/analysis/harmonic-analysis.md#energy-conservation-the-discrete-plancherel-theorem>); [Differential Equations and Mathematical Physics › Mathematical Physics › The Hadamard gate and quantum computing](<math/differential-equations/mathematical-physics.md#the-hadamard-gate-and-quantum-computing>) |
| E/R/R Analysis: The Transform as Characters of a Group | the E/R/R analysis of the topic [Harmonic Analysis](<math/analysis/harmonic-analysis.md#err-analysis>) |

### [8.1 The Cauchy Problem and the Solution as a Process](<math/Volume/08 Ordinary Differential Equations/01 Cauchy Problem and Solution as Process.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Cauchy Problem | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › The Cauchy problem and the solution as a process](<math/differential-equations/ode.md#the-cauchy-problem-and-the-solution-as-a-process>) |
| The Solution as a Process of Approximations | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › The Cauchy problem and the solution as a process](<math/differential-equations/ode.md#the-cauchy-problem-and-the-solution-as-a-process>) |
| Existence as the Presence of a Cauchy Process | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › The Cauchy problem and the solution as a process](<math/differential-equations/ode.md#the-cauchy-problem-and-the-solution-as-a-process>) |
| E/R/R Analysis: The Solution as the Role-Limit of a Process | the E/R/R analysis of the topic [Ordinary Differential Equations](<math/differential-equations/ode.md#err-analysis>) |

### [8.2 Euler’s Method: The Solution on a Grid](<math/Volume/08 Ordinary Differential Equations/02 Euler Method Solution on a Grid.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Rational Grid and the Euler Step | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Euler's method on a rational grid](<math/differential-equations/ode.md#eulers-method-on-a-rational-grid>) |
| Two Indices: Grid Resolution and Stage Number | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Euler's method on a rational grid](<math/differential-equations/ode.md#eulers-method-on-a-rational-grid>) |
| Three Trajectories | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Euler's method on a rational grid](<math/differential-equations/ode.md#eulers-method-on-a-rational-grid>) |
| The Sequence (1+1/N)^N as a Process toward e | [Analysis › Functions as Processes › The number e as a process](<math/analysis/functions-as-processes.md#the-number-e-as-a-process>) |
| E/R/R Analysis: The Euler Polygon as a Role-Process | the E/R/R analysis of the topic [Ordinary Differential Equations](<math/differential-equations/ode.md#err-analysis>) |

### [8.3 Picard–Lindelöf: A Contraction Operator on a Function Space](<math/Volume/08 Ordinary Differential Equations/03 Picard Lindelof Contraction on Function Space.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Picard Operator and the Function Space over a Grid | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › The Picard–Lindelöf theorem](<math/differential-equations/ode.md#the-picardlindelöf-theorem>) |
| The Picard Operator Is a Contraction | [Analysis › Functional Analysis › Contraction and the fixed point](<math/analysis/functional-analysis.md#contraction-and-the-fixed-point>); [Differential Equations and Mathematical Physics › Ordinary Differential Equations › The Picard–Lindelöf theorem](<math/differential-equations/ode.md#the-picardlindelöf-theorem>) |
| Consequences: The Geometric Gap and Uniqueness | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › The Picard–Lindelöf theorem](<math/differential-equations/ode.md#the-picardlindelöf-theorem>) |
| Local Existence and Its Boundary | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › The Picard–Lindelöf theorem](<math/differential-equations/ode.md#the-picardlindelöf-theorem>) |
| E/R/R Analysis: The Picard Operator as a Role-Contraction | the E/R/R analysis of the topic [Ordinary Differential Equations](<math/differential-equations/ode.md#err-analysis>) |

### [8.4 Stability, Uniqueness, Grönwall’s Inequality](<math/Volume/08 Ordinary Differential Equations/04 Stability Uniqueness Gronwall Inequality.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Uniqueness as Zero Perturbation | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Uniqueness and continuous dependence](<math/differential-equations/ode.md#uniqueness-and-continuous-dependence>) |
| The Divergence of Trajectories: Continuous Dependence | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Uniqueness and continuous dependence](<math/differential-equations/ode.md#uniqueness-and-continuous-dependence>) |
| Grönwall’s Inequality | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Grönwall's inequality](<math/differential-equations/ode.md#grönwalls-inequality>) |
| The Growth Factor and e^(Lt) as a Role-Limit | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Grönwall's inequality](<math/differential-equations/ode.md#grönwalls-inequality>) |
| E/R/R Analysis: Divergence as a Role-Sensitivity | the E/R/R analysis of the topic [Ordinary Differential Equations](<math/differential-equations/ode.md#err-analysis>) |

### [8.5 The Exponential, Linear Equations, Applications](<math/Volume/08 Ordinary Differential Equations/05 Exponential Linear Equations Applications.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Exponential as a Process | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Linear equations: growth and decay](<math/differential-equations/ode.md#linear-equations-growth-and-decay>) |
| Linear Equations: Growth and Decay | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Linear equations: growth and decay](<math/differential-equations/ode.md#linear-equations-growth-and-decay>) |
| Systems and the Harmonic Oscillator | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Systems of equations and the harmonic oscillator](<math/differential-equations/ode.md#systems-of-equations-and-the-harmonic-oscillator>) |
| Applications: Price Dynamics | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › Applications: price dynamics](<math/differential-equations/ode.md#applications-price-dynamics>) |
| The Synthesis of Part VIII and the Transition to Partial Differential Equations | [Differential Equations and Mathematical Physics › Ordinary Differential Equations › The unified structure of ODEs](<math/differential-equations/ode.md#the-unified-structure-of-odes>) |

### [9.1 The Solution as a Process on a Space-Time Grid](<math/Volume/09 Partial Differential Equations/01 Solution as Process on a Space Time Grid.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| From ODE to PDE: The State Becomes a Function | [Differential Equations and Mathematical Physics › Partial Differential Equations › Finite differences and the three types of equations](<math/differential-equations/pde.md#finite-differences-and-the-three-types-of-equations>) |
| Finite Differences: The Derivative as a Difference | [Differential Equations and Mathematical Physics › Partial Differential Equations › Finite differences and the three types of equations](<math/differential-equations/pde.md#finite-differences-and-the-three-types-of-equations>) |
| Three Types of Equations—Three Roles | [Differential Equations and Mathematical Physics › Partial Differential Equations › Finite differences and the three types of equations](<math/differential-equations/pde.md#finite-differences-and-the-three-types-of-equations>) |
| E/R/R Analysis: The Solution as a Role-Process on a Grid | the E/R/R analysis of the topic [Partial Differential Equations](<math/differential-equations/pde.md#err-analysis>) |

### [9.2 The Heat Equation: Diffusion as Smoothing](<math/Volume/09 Partial Differential Equations/02 Heat Equation Diffusion as Smoothing.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Explicit Scheme: A Step as a Convex Average | [Differential Equations and Mathematical Physics › Partial Differential Equations › The heat equation](<math/differential-equations/pde.md#the-heat-equation>) |
| The Maximum Principle | [Differential Equations and Mathematical Physics › Partial Differential Equations › The heat equation](<math/differential-equations/pde.md#the-heat-equation>) |
| The Dissipation of Energy | [Differential Equations and Mathematical Physics › Partial Differential Equations › The heat equation](<math/differential-equations/pde.md#the-heat-equation>) |
| The Smoothing of an Impulse and the Boundary | [Differential Equations and Mathematical Physics › Partial Differential Equations › The heat equation](<math/differential-equations/pde.md#the-heat-equation>) |
| E/R/R Analysis: Diffusion as a Role-Averaging | the E/R/R analysis of the topic [Partial Differential Equations](<math/differential-equations/pde.md#err-analysis>) |

### [9.3 The Wave Equation: Propagation](<math/Volume/09 Partial Differential Equations/03 Wave Equation Propagation.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Leapfrog: The Wave as a Distributed Oscillation | [Differential Equations and Mathematical Physics › Partial Differential Equations › The wave equation](<math/differential-equations/pde.md#the-wave-equation>) |
| Causality: A Finite Domain of Dependence | [Differential Equations and Mathematical Physics › Partial Differential Equations › The wave equation](<math/differential-equations/pde.md#the-wave-equation>) |
| The Finite Speed of Propagation | [Differential Equations and Mathematical Physics › Partial Differential Equations › The wave equation](<math/differential-equations/pde.md#the-wave-equation>) |
| Energy and the Boundary | [Differential Equations and Mathematical Physics › Partial Differential Equations › The wave equation](<math/differential-equations/pde.md#the-wave-equation>) |
| E/R/R Analysis: The Wave as a Role-Propagation | the E/R/R analysis of the topic [Partial Differential Equations](<math/differential-equations/pde.md#err-analysis>) |

### [9.4 Transport and Nonlinearity](<math/Volume/09 Partial Differential Equations/04 Transport and Nonlinearity.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| The Upwind Scheme: A Step as a Shift-Averaging | [Differential Equations and Mathematical Physics › Partial Differential Equations › The transport equation](<math/differential-equations/pde.md#the-transport-equation>) |
| Conservation of Mass and Positivity | [Differential Equations and Mathematical Physics › Partial Differential Equations › The transport equation](<math/differential-equations/pde.md#the-transport-equation>) |
| A Concrete Run | [Differential Equations and Mathematical Physics › Partial Differential Equations › The transport equation](<math/differential-equations/pde.md#the-transport-equation>) |
| The Boundary of Nonlinearity: Burgers and Shock Waves | [Differential Equations and Mathematical Physics › Partial Differential Equations › Nonlinearity: Burgers' equation and shock waves](<math/differential-equations/pde.md#nonlinearity-burgers-equation-and-shock-waves>) |
| E/R/R Analysis: Transport as a Role-Motion | the E/R/R analysis of the topic [Partial Differential Equations](<math/differential-equations/pde.md#err-analysis>) |

### [9.5 Navier–Stokes and Synthesis](<math/Volume/09 Partial Differential Equations/05 Navier Stokes and Synthesis.md>)

| Section of the chapter | Goes to |
|---|---|
| Where the Chapter Stands | stays in the volume (opening section or summary of the chapter) |
| Navier–Stokes as the Combination of the Triptych | [Differential Equations and Mathematical Physics › Partial Differential Equations › The Navier–Stokes equations](<math/differential-equations/pde.md#the-navierstokes-equations>) |
| The Energy Method and Dissipation | [Differential Equations and Mathematical Physics › Partial Differential Equations › The Navier–Stokes equations](<math/differential-equations/pde.md#the-navierstokes-equations>) |
| Two Dimensions, Three Dimensions, and the “Wall” | [Differential Equations and Mathematical Physics › Partial Differential Equations › The Navier–Stokes equations](<math/differential-equations/pde.md#the-navierstokes-equations>) |
| The Synthesis of Part IX | [Differential Equations and Mathematical Physics › Partial Differential Equations › The Navier–Stokes equations](<math/differential-equations/pde.md#the-navierstokes-equations>) |
| Closing | [Differential Equations and Mathematical Physics › Partial Differential Equations › The Navier–Stokes equations](<math/differential-equations/pde.md#the-navierstokes-equations>) |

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

Formalization files of the branch — [[math/db/differential-equations|the branch page in the database]]: 96 files cited by the chapters of the branch.

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>
