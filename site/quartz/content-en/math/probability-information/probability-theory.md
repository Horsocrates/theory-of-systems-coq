---
title: "Probability Theory"
description: "Probability and Information › Probability Theory: Probability as an operational theory; Bayes' formula as an algorithm of distinction; Fallacies as a structural impossibility; Concentration and limit laws; Markov chains; Doubly stochastic matrices and majorization; Random walks."
translationOf: "math/probability-information/probability-theory.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/probability-information/index|Probability and Information]]: 7 subtopics. The text is assembled from sections of chapters 17.3 and 17.4 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#probability-as-an-operational-theory" data-router-ignore data-no-popover="true">Probability as an operational theory</a><a href="#bayes-formula-as-an-algorithm-of-distinction" data-router-ignore data-no-popover="true">Bayes' formula as an algorithm of distinction</a><a href="#fallacies-as-a-structural-impossibility" data-router-ignore data-no-popover="true">Fallacies as a structural impossibility</a><a href="#concentration-and-limit-laws" data-router-ignore data-no-popover="true">Concentration and limit laws</a><a href="#markov-chains" data-router-ignore data-no-popover="true">Markov chains</a><a href="#doubly-stochastic-matrices-and-majorization" data-router-ignore data-no-popover="true">Doubly stochastic matrices and majorization</a><a href="#random-walks" data-router-ignore data-no-popover="true">Random walks</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Probability as an operational theory

### Probability without Measure

*From the volume — [chapter 17.3, this section](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md#probability-without-measure>).*

A finite probability space is a list of outcomes with assigned rational weights whose sum equals one. An event is a decidable predicate on the list of outcomes (equivalent to a subset of outcomes in a representation without repetitions); the probability of an event is the sum of the weights of the outcomes that pass the predicate. There is no completed measure space here: there is a finite list and ℚ-arithmetic on it. Nonnegativity $P\ge 0$ is structural in the chosen model: the distribution contains only nonnegative rational weights (from a nonnegative subtype / with a proof of nonnegativity), and normalization is a condition on a finite sum. Everything is decidable by enumerating the list—the Element side.

A random variable, then, is a *morphism of lists*, not a mysterious “quantity with randomness”: a function that translates the list of outcomes into a list of values. This is operational divisibility: a random variable, its distribution, and its numerical characteristics (mean, variance) are different *role-levels* of one finite object, not different entities.

## Bayes' formula as an algorithm of distinction

### Bayes as an Algorithm of Distinction

*From the volume — [chapter 17.3, this section](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md#bayes-as-an-algorithm-of-distinction>).*

Bayes’ theorem in the operational reading is an *algorithm*: a rule that recomputes the distribution upon the arrival of a new act of distinction (evidence)[^1]. Evidence is a distinction that narrows the list of outcomes; Bayes is the rule for exactly how to redistribute the weights. There is no completed infinity here: the input is finite, the recomputation is finite.

**Formalization of the subtopic:** [[math/db/src/stdlib/ConditionalProbability.v.md|ConditionalProbability.v]]

## Fallacies as a structural impossibility

*From the volume — [chapter 17.3, this section](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md#fallacies-as-structural-impossibility>).*

The sharpest result of the chapter is the *machine diagnosis of cognitive fallacies*. And the diagnosis is stronger than “unlikely”: typical errors of judgment turn out to be *structurally impossible*—contradicting proved identities, not merely rare.

**The conjunction fallacy.** The famous “Linda problem” supposes that a conjunction of events can be more probable than one of them. But $P(A\wedge B)\le P(A)$ is a *theorem*; to assert the opposite is *absurd*, not “unlikely,” and this is proved as an absurdity[^2].

**The base-rate fallacy** confuses $P(H\mid E)$ with $P(E\mid H)$: in the nondegenerate case (nonzero $P(H)$, $P(E)$ and a nonzero joint probability $P(H\wedge E)$) the equality $P(H\mid E)=P(E\mid H)$ is legitimate only when $P(H)=P(E)$, which is detected[^3]. **The gambler’s fallacy** denies the independence of trials and is likewise caught as a contradiction[^4].

*A cognitive fallacy is a confusion of categories caught by *structure*: the error is structurally impossible, not rare. A distinction drawn incorrectly yields a P1-incompatible result—incompatible with the primary rule of the event—not an improbable one.*

This is a direct continuation of the ToS diagnosis of fallacies (Architecture of Reasoning): an incorrect judgment is a violation of the rules for structuring distinctions, and it is recognized by machine.

## Concentration and limit laws

### Concentration versus Limit Laws

*From the volume — [chapter 17.3, this section](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md#concentration-versus-limit-laws>).*

Where, then, does probability cross the finitization boundary? Exactly between *concentration* and *limit laws*.

Markov’s and Chebyshev’s inequalities are *finite* estimates: Markov’s for a nonnegative random variable, Chebyshev’s through the variance (always finite on a finite list); both give a rational bound on the probability of a deviation and are computed exactly on a finite distribution[^5]. This is an Element: a decidable estimate, a terminating count.

The weak law of large numbers is different: it asserts the *convergence in probability* of the mean to the expectation, that is, the limit of a *process* of refinement. This is the role-limit side—and our formalization draws the cut exactly along this line[^6].

*Concentration is an Element (a finite estimate); a limit law is a role-limit (convergence as a process). The same finitization boundary, now in probability.*

## Markov chains

### The Markov Chain and Chapman–Kolmogorov

*From the volume — [chapter 17.4, this section](<math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains.md#the-markov-chain-and-chapmankolmogorov>).*

A Markov chain is a stochastic matrix over ℚ: the rows sum to one, the transition is memoryless. The composition of steps obeys the Chapman–Kolmogorov identity: the matrix for $m+n$ steps is the product of the matrices for $m$ and for $n$ steps[^7]. This rule is the associativity of motion: the process can be split and reassembled, and the result is the same.

A beautiful special case: a matrix with the golden ratio generates the *addition of Fibonacci numbers* through the composition of transitions—the combinatorics of Chapter 1 and motion meet here[^8]. All of this is exact ℚ-arithmetic on $2\times 2$ matrices: Element.

**Formalization of the subtopic:** [[math/db/src/stdlib/ChapmanKolmogorov.v.md|ChapmanKolmogorov.v]]

## Doubly stochastic matrices and majorization

### Double Stochasticity and Majorization

*From the volume — [chapter 17.4, this section](<math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains.md#double-stochasticity-and-majorization>).*

A special class is the *doubly stochastic* matrices (both the rows and the columns sum to one). Let us write a distribution as a row $p$ and a step as $p\mapsto pT$. Then the initial distribution *majorizes* the mixed one, $p\succ pT$: the step *smooths*, and the uniform distribution is the *minimal* element under majorization (all distributions majorize it)[^9]. Majorization is a *structural order* on distributions (L5): “how smoothed a distribution is.” A doubly stochastic step never makes a distribution “sharper.”

## Random walks

*From the volume — [chapter 17.4, this section](<math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains.md#random-walks>).*

The concrete processes are random walks. The walks on a *finite discrete line* (a segment) and on a circle are formalized as Markov chains on a finite carrier; in concrete discrete geometry the walk is linked to *approximations* of $\pi$[^10]. At every finite stage the walk is an Element; its *limiting* (stationary) distribution and the mixing time in general form are the role-limit side, which the process only approaches.

**Formalization of the subtopic:** [[math/db/src/stdlib/PiRandomWalk.v.md|PiRandomWalk.v]] · [[math/db/src/stdlib/RandomWalkCycle.v.md|RandomWalkCycle.v]] · [[math/db/src/stdlib/RandomWalkLine.v.md|RandomWalkLine.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 17.3 and 17.4: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: Probability as a System (chapter 17.3)

*From the volume — [chapter 17.3, this section](<math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory.md#err-analysis-probability-as-a-system>).*

Let us analyze probability by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rules are the axioms of probability (nonnegativity, normalization, additivity of incompatible events) and Bayes’ update rule. Above them are the rules of concentration (Markov, Chebyshev). These rules structure the distribution of distinctions.

**Roles (L4).** A random variable (a morphism of lists), its distribution, and its characteristics (mean, variance) are three *role-levels* of one finite object. “The set of outcomes” is a mode of the list. Probability is a role-weight (a normalized weight function), structurally nonnegative.

**Elements (L1 + P4).** The bearers are finite lists of outcomes with rational weights. Under P4 it is they that are actual; a completed probability space on the continuum (Lebesgue measure, $\sigma$-algebra) and the limit of the LLN are role-limits, not completed objects.

**Well-formedness check.** The axioms and Bayes are Rules; variable/distribution/characteristics are Roles; finite weighted lists are Elements; there are no overlaps. There is no self-application: the rules stand above the distribution and are not its outcomes.

**What the analysis yields.** It explains why probability does not need Lebesgue measure: its bearers are finite, and the distribution is a ℚ-function on a list; and why a cognitive error is caught structurally: it violates the rules (Rules) rather than merely being improbable. The boundary enters only in the limit laws—the role-limit, the same one the volume carries.

The static distribution is built; in the next chapter it begins to *move*—we pass to random processes and Markov chains, where the structure of order itself yields the growth of entropy.

### E/R/R Analysis: The Markov Process as a System (chapter 17.4)

*From the volume — [chapter 17.4, this section](<math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains.md#err-analysis-the-markov-process-as-a-system>).*

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rules are the Markov property (a memoryless transition by a stochastic matrix) and the Chapman–Kolmogorov composition; above them is the structural order of majorization, from which the monotonicity of entropy follows. It is precisely the L5 order that gives the arrow of time.

**Roles (L4).** The chain, the current distribution, and its entropy are role-levels of one moving object. Double stochasticity is the role of the “mixing” step; the uniform equilibrium is the role of the attractor-maximum of entropy.

**Elements (L1 + P4).** The bearers are finite stochastic matrices over ℚ and finite distributions. Under P4 the finite steps are actual; the stationary distribution and the limit of mixing in general are a role-limit, not a completed object.

**Well-formedness check.** The Markov property, Chapman–Kolmogorov, and majorization are Rules; chain/distribution/entropy/equilibrium are Roles; finite ℚ-matrices are Elements; there are no overlaps. There is no self-application: the rule of transition stands above the states.

**What the analysis yields.** It shows that the motion of a distribution is an Element at every step, and its irreversibility (the growth of entropy) is a consequence of the L5 order, not of a special beginning; and that the only boundary is the limit of mixing (stationarity), the role-limit side. The arrow of time here is a structural role, not a postulate.

Motion and its irreversibility are built; in the next chapter the measure of irreversibility receives a name and a form—we pass to Shannon entropy as a quantitative measure of acts of distinction.

## Formalization of the Topic

5 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/probability-theory|formalization database]].

[[math/db/src/stdlib/ChapmanKolmogorov.v.md|ChapmanKolmogorov.v]] · [[math/db/src/stdlib/ConditionalProbability.v.md|ConditionalProbability.v]] · [[math/db/src/stdlib/PiRandomWalk.v.md|PiRandomWalk.v]] · [[math/db/src/stdlib/RandomWalkCycle.v.md|RandomWalkCycle.v]] · [[math/db/src/stdlib/RandomWalkLine.v.md|RandomWalkLine.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: `bayes_rule`: $P(H\mid E) P(E) = P(E\mid H) P(H)$ over ℚ, constructively; conditional probability is a separate cluster (`ConditionalProbability`). Machine-checked, 0 axioms (`Print Assumptions`).
[^2]: `conjunction_fallacy_detected`: $P(A\wedge B)\le P(A)$; `conjunction_fallacy_absurd`: the assumption $P(A\wedge B)>P(A)$ leads to a contradiction. Machine-checked, 0 axioms.
[^3]: `base_rate_fallacy_detected` and `bayes_asymmetry`: for $P(H),P(E),P(H\wedge E)\neq 0$, $P(H\mid E)=P(E\mid H)$ implies $P(H)=P(E)$; Bayes’ asymmetry as the contrapositive. Machine-checked, 0 axioms.
[^4]: `gamblers_fallacy_detected`/`gamblers_fallacy_absurd`: if the trials are given as independent, past outcomes do not change the probability of the next one; the contrary is absurd. 0 axioms.
[^5]: `markov` ($P(X\ge a)\le \mathbb{E}[X]/a$ for $X\ge 0$) and `chebyshev` (through the variance), over ℚ on a finite distribution (`dist` $=$ a list of value–weight pairs). Machine-checked, 0 axioms.
[^6]: `chebyshev_lln_boundary` formalizes the *cut*: the Chebyshev bound at fixed $n$ is an Element (decidable), while the statement about the limit $n\to\infty$ is a role-limit; `cheb_bound` is an explicit estimate decreasing in $n$. This is not a full formalization of the LLN as an analytic theorem. Machine-checked, 0 axioms.
[^7]: `chapman_kolmogorov_synthesis` (in `ChapmanKolmogorov`) with `ck_sum`—the composition of transitions; checked on concrete matrices. Machine-checked, 0 axioms.
[^8]: `ck_golden_*` and `fibonacci_addition_*`: the transitions of the golden matrix realize the Fibonacci addition identities. Machine-checked, 0 axioms.
[^9]: Double stochasticity and Schur majorization are the clusters `foundations/DoublyStochastic` and `foundations/MajorizationSchur`; checked on representative distributions (`apply_T` on concrete $p$): the step brings the distribution closer to the uniform one ($pT$ is less sharp than $p$). General majorization is a classical fact due to Schur. Machine-checked, 0 axioms.
[^10]: Random walks on a finite line and on a circle (`RandomWalkLine`/`RandomWalkCycle`) and the link to approximations of $\pi$ (`PiRandomWalk`); finite Markov chains, exact ℚ-arithmetic. Machine-checked, 0 axioms.
