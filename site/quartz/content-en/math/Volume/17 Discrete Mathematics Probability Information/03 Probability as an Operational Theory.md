---
title: "Chapter 3. Probability as an Operational Theory"
lang: en
translationOf: "math/Том Математика/17 Дискретная математика, вероятность, информация/03 Вероятность как операциональная теория.md"
sourceBlob: 34cad9bc994c937aab7a21e58296259d6a43ac5f
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Probability in the present volume is an *operational* theory: a function on a finite list of outcomes with values in ℚ. No Lebesgue measure, no $\sigma$-algebra, no axiom of choice—these constructions belong to the completed continuum, that is, to the role-limit side, and are *not needed* for discrete probability. “The set of outcomes” is a mode: in reality we work with a list of possible values, and probability distributes over it the acts of distinction that combinatorics (Chapter 1) learned to count.

*The flagship of the chapter: concentration (Markov, Chebyshev) is an **Element**—a finite, decidable estimate; the law of large numbers is a **process** with a computable stage: how many trials are needed is said in advance.*

Probabilities are structurally nonnegative ($P\ge 0$), and this is a property of the construction, not an axiom. The chapter leads from probability-without-measure through Bayes-as-algorithm to the machine diagnosis of cognitive fallacies and ends with the finitization boundary in its probabilistic form.

## Probability without Measure

A finite probability space is a list of outcomes with assigned rational weights whose sum equals one. An event is a decidable predicate on the list of outcomes (equivalent to a subset of outcomes in a representation without repetitions); the probability of an event is the sum of the weights of the outcomes that pass the predicate. There is no completed measure space here: there is a finite list and ℚ-arithmetic on it. Nonnegativity $P\ge 0$ is structural in the chosen model: the distribution contains only nonnegative rational weights (from a nonnegative subtype / with a proof of nonnegativity), and normalization is a condition on a finite sum. From these two conditions the rules of probability are *derived*: monotonicity, addition, the complement, total probability[^7]. Everything is decidable by enumerating the list—the Element side.

A random variable, then, is a *morphism of lists*, not a mysterious “quantity with randomness”: a function that translates the list of outcomes into a list of values. This is operational divisibility: a random variable, its distribution, and its numerical characteristics (mean, variance) are different *role-levels* of one finite object, not different entities.

## Bayes as an Algorithm of Distinction

Bayes’ theorem in the operational reading is an *algorithm*: a rule that recomputes the distribution upon the arrival of a new act of distinction (evidence)[^1]. Evidence is a distinction that narrows the list of outcomes; Bayes is the rule for exactly how to redistribute the weights. The narrowed list with recomputed weights is again a distribution of the same nature, so the step can be repeated. There is no completed infinity here: the input is finite, the recomputation is finite.

## Fallacies as Structural Impossibility

The sharpest result of the chapter is the *machine diagnosis of cognitive fallacies*. And the diagnosis is stronger than “unlikely”: typical errors of judgment turn out to be *structurally impossible*—contradicting proved identities, not merely rare.

**The conjunction fallacy.** The famous “Linda problem” supposes that a conjunction of events can be more probable than one of them. But $P(A\wedge B)\le P(A)$ is a *theorem*; to assert the opposite is *absurd*, not “unlikely,” and this is proved as an absurdity. It is also known when the inequality is strict: exactly when there is an outcome with nonzero weight that belongs to $A$ and does not belong to $B$[^2].

**The base-rate fallacy** confuses $P(H\mid E)$ with $P(E\mid H)$: in the nondegenerate case (nonzero $P(H)$, $P(E)$ and a nonzero joint probability $P(H\wedge E)$) the equality $P(H\mid E)=P(E\mid H)$ is legitimate only when $P(H)=P(E)$, which is detected[^3]. **The gambler’s fallacy** expects past outcomes to change the next one. For independent trials—and independence here is not assumed but proved for a series of identical trials—the probability of the next outcome is the same whatever the past[^4].

*A cognitive fallacy is a confusion of categories caught by *structure*: the numbers it assigns to events do not add up to any distribution. The error is not rare—under correct rules there is no place for it.*

This is a direct continuation of the ToS diagnosis of fallacies (Architecture of Reasoning): an incorrect judgment is a violation of the rules for structuring distinctions, and it is recognized by machine.

## Concentration and the Law of Large Numbers

Where, then, does probability meet the finitization boundary? Where one passes from a single finite estimate to the whole series of trials.

Markov’s and Chebyshev’s inequalities are *finite* estimates: Markov’s for a nonnegative random variable, Chebyshev’s through the variance (always finite on a finite list); both give a rational bound on the probability of a deviation and are computed exactly on a finite distribution[^5]. This is an Element: a decidable estimate, a terminating count.

The weak law of large numbers speaks of *every* number of trials: the probability that the mean deviates from the expectation by $\varepsilon$ or more becomes smaller than any given $\delta$. It is proved—and without a space of infinite sequences: for each $n$ a finite list of series of length $n$ is taken, and the stage from which the estimate holds is computed from $\varepsilon$ and $\delta$[^6]. The law is a process, and every stage of it is an Element.

The strong law stands on both sides of the boundary. Its finite form is proved: from a computable stage $N_0$ on, the probability that the mean deviates from the expectation by $\varepsilon$ or more at even one step from $N_0$ to $M$ is at most $\delta$—and the estimate is the same for all $M$. The weak law estimated a single step; here the whole window is estimated at once[^6]. On the other side is the classical form: it speaks of *one completed* infinite sequence of outcomes, “the mean converges with probability one.” Such a sequence is a role-limit, and in this form the law is not derived here. Beside it the price of a single question about such a sequence is named: to decide, for an arbitrary decidable predicate, whether it will fire after a given stage is exactly LPO[^6].

*Concentration is an Element (a finite estimate); the law of large numbers is a process with a computable stage; a completed sequence of trials is a role-limit. The same finitization boundary, now in probability.*

## E/R/R Analysis: Probability as a System

Let us analyze probability by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rules are the axioms of probability (nonnegativity, normalization, additivity of incompatible events) and Bayes’ update rule. Above them are the rules of concentration (Markov, Chebyshev). These rules structure the distribution of distinctions.

**Roles (L4).** A random variable (a morphism of lists), its distribution, and its characteristics (mean, variance) are three *role-levels* of one finite object. “The set of outcomes” is a mode of the list. Probability is a role-weight (a normalized weight function), structurally nonnegative.

**Elements (L1 + P4).** The bearers are finite lists of outcomes with rational weights. Under P4 it is they that are actual; a completed probability space on the continuum (Lebesgue measure, $\sigma$-algebra) and a completed infinite sequence of trials are role-limits, not completed objects.

**Well-formedness check.** The axioms and Bayes are Rules; variable/distribution/characteristics are Roles; finite weighted lists are Elements; there are no overlaps. There is no self-application: the rules stand above the distribution and are not its outcomes.

**What the analysis yields.** It explains why probability does not need Lebesgue measure: its bearers are finite, and the distribution is a ℚ-function on a list; and why a cognitive error is caught structurally: it violates the rules (Rules) rather than merely being improbable. The boundary enters only where one speaks of a completed sequence of trials—the role-limit, the same one the volume carries.

The static distribution is built; in the next chapter it begins to *move*—we pass to random processes and Markov chains, where the structure of order itself yields the growth of entropy.

---

[^1]: `bayes_rule` (in `src/Probability.v`, 12 `Qed`) and `bayes_simple` (in `src/stdlib/ConditionalProbability.v`, 26 `Qed`): $P(H\mid E) P(E) = P(E\mid H) P(H)$ over ℚ; on a finite model—`bayes_in_the_model` and `conditioning_is_a_model`: a conditional distribution is again a distribution (in `src/stdlib/FiniteProbabilityModel.v`, 25 `Qed`). Machine-checked, 0 axioms.
[^2]: `conjunction_rule` and `conjunction_is_strict_iff` (in `src/stdlib/FiniteProbabilityModel.v`, 25 `Qed`): $P(A\wedge B)\le P(A)$ and the condition of strictness. In `src/Probability.v` (12 `Qed`) the same inequality stands as a rule of the section (`conjunction_fallacy_detected`), and `conjunction_fallacy_absurd` derives a contradiction from the opposite. Machine-checked, 0 axioms.
[^3]: `base_rate_fallacy_detected` and `bayes_asymmetry` (in `src/Probability.v`, 12 `Qed`): for $P(H),P(E),P(H\wedge E)\neq 0$, $P(H\mid E)=P(E\mid H)$ implies $P(H)=P(E)$; Bayes’ asymmetry as the contrapositive; on a finite model—`base_rate_in_the_model` (in `src/stdlib/FiniteProbabilityModel.v`, 25 `Qed`). Machine-checked, 0 axioms.
[^4]: `trials_are_independent` and `past_does_not_matter` (in `src/stdlib/IndependentTrials.v`, 20 `Qed`): for a series of identical trials the weight of a series is the product of the weights, and the probability of the next outcome for any past equals its probability. `gamblers_fallacy_detected` and `gamblers_fallacy_absurd` (in `src/Probability.v`, 12 `Qed`) are the same when independence is given as a premise. Machine-checked, 0 axioms.
[^5]: `markov` ($P(X\ge a)\le \mathbb{E}[X]/a$ for $X\ge 0$) and `chebyshev` (through the variance), over ℚ on a finite distribution (`dist` $=$ a list of value–weight pairs in `src/stdlib/ChebyshevLLN.v`, 7 `Qed`). Machine-checked, 0 axioms.
[^6]: `weak_law_of_large_numbers` (in `src/stdlib/IndependentTrials.v`, 20 `Qed`): for $n \ge$ `enough` $\varepsilon\,\delta$ the probability of a deviation is at most $\delta$; the support is `sum_variance` (the variance of the sum equals $n\sigma^2$) and `deviation_bound`. `chebyshev_lln_boundary` (in `src/stdlib/ChebyshevLLN.v`, 7 `Qed`) assembles the Markov and Chebyshev inequalities and the nonnegativity of the remainder. The fourth central moment of the sum (`sum_fourth_central_moment`) gives an estimate of order $1/n^2$ (`fourth_moment_deviation_bound`), and from it comes the finite-horizon form of the strong law: for $N_0 \ge$ `strong_stage` $\varepsilon\,\delta$ the probability of a deviation at even one step of the window $[N_0,M]$ is at most $\delta$ for every $M\ge N_0$ (`trajectory_strong_law_uniform_horizon`). There too are two equivalences: to decide, for an arbitrary decidable predicate, whether it will fire on an infinite sequence after the stage $N_0$ is `LPO` (`completed_infinite_tail_event_iff_LPO`), and to decide whether it will cease to fire is `LPO_omega` (`completed_almost_sure_stabilization_iff_LPO_omega`); both are these principles themselves, written in the language of sequences of outcomes. All of this is in `src/stdlib/TrajectoryStrongLLNAndMarkovErgodic.v` (43 `Qed`). Machine-checked, 0 axioms.
[^7]: `src/stdlib/FiniteProbabilityModel.v` (25 `Qed`): `conjunction_rule`, `inclusion_exclusion`, `complement_in_the_model`, `total_probability_in_the_model`—from nonnegative weights whose sum is the number one; equiprobable outcomes are `uniform_model`. Machine-checked, 0 axioms.

---

Part: [[17 Discrete Mathematics Probability Information|Part XVII. Discrete Mathematics, Probability, Information]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/17 Discrete Mathematics Probability Information/02 Graph Theory Connectivity Cycles Curvature|Chapter 2. Graph Theory: Connectivity, Cycles, Curvature]] · [[math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains|Chapter 4. Random Processes and Markov Chains]] →
