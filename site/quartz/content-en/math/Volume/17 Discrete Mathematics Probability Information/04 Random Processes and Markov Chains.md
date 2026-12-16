---
title: "Chapter 4. Random Processes and Markov Chains"
lang: en
translationOf: "math/Том Математика/17 Дискретная математика, вероятность, информация/04 Случайные процессы и марковские цепи.md"
sourceBlob: 861f9b6ddaaa3ec02d996f174708997e9f721079
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

The distribution (Chapter 3) begins to move. A Markov chain is the simplest moving process: the distribution is updated by applying a *stochastic matrix*, and no memory is needed—the next step depends only on the current state. Over ℚ on a finite space this is again an Element: the matrix is finite, multiplication is exact, the composition of steps is decidable.

*The summit of the chapter: **a model second law from L5**—in the class of doubly stochastic (mixing) steps, entropy grows by the structure of order alone, without a separate Past Hypothesis inside the model.*

The chapter leads from the Markov step and the Chapman–Kolmogorov identity through double stochasticity and majorization to this summit, and closes with concrete random walks.

## The Markov Chain and Chapman–Kolmogorov

A Markov chain is a stochastic matrix over ℚ: the rows sum to one, the transition is memoryless. The composition of steps obeys the Chapman–Kolmogorov identity: the matrix for $m+n$ steps is the product of the matrices for $m$ and for $n$ steps—for any number of states and any $m$, $n$[^1]. This rule is the associativity of motion: the process can be split and reassembled, and the result is the same.

A beautiful special case: a matrix with the golden ratio generates the *addition of Fibonacci numbers* through the composition of transitions—the combinatorics of Chapter 1 and motion meet here[^2]. All of this is exact ℚ-arithmetic on $2\times 2$ matrices: Element.

## Double Stochasticity and Majorization

A special class is the *doubly stochastic* matrices (both the rows and the columns sum to one). Let us write a distribution as a row $p$ and a step as $p\mapsto pT$. Then the initial distribution *majorizes* the mixed one, $p\succ pT$: the step *smooths*, and the uniform distribution is the *minimal* element under majorization (all distributions majorize it)[^3]. Majorization is a *structural order* on distributions (L5): “how smoothed a distribution is.” The order is read directly: whatever threshold we take, the excess over it of the mixed distribution is in total no greater than that of the initial one. A doubly stochastic step never makes a distribution “sharper.”

## The Second Law from L5 without the Past Hypothesis

Hence the summit of the chapter and one of the machine summits of the whole volume.

The rational measure of mixedness $S_2$—an entropy in which the logarithm is replaced by a Padé fraction (Shannon entropy proper is in Chapter 5)—*does not decrease* under doubly stochastic mixing: $S_2(p) \le S_2(p T)$. This is proved for any number of states, for *every* distribution, and for each stage of the run—*without any Past Hypothesis*, without a postulate of a special low-entropy beginning[^4].

*In the class of doubly stochastic (mixing) steps, the arrow of time comes from the **structure of order** (majorization, L5) rather than from a special initial condition: the model second law is a consequence of the rule of mixing, not a postulate about the past.*

This is a strong ToS claim—and it is important to outline it honestly. In the usual formulation, the growth of entropy requires the “past hypothesis” (the universe began in an especially low-entropy state). Here the growth follows from structure alone: a doubly stochastic step smooths ($p\succ pT$), and $S_2$ is composed of concave terms. The proof works for every convex function at once: the sum of squares, the excess over a threshold, and $S_2$ are three of its applications. The condition on the step cannot be removed: if the sum of squares does not grow already from a uniform start, then the step preserves the uniform distribution, that is, it is doubly stochastic. An important caveat: this is *not* a full physical replacement for the Past Hypothesis (the macroscopic arrow of time and the low-entropy beginning of the Universe are a separate question), but a **model** second law for the class of mixing / coarse-graining dynamics; within its frame, the direction of time turns out to be a role of structure, not a given.

## Random Walks

The concrete processes are random walks. The walks on a *finite discrete line* (a segment) and on a circle are formalized as Markov chains on a finite carrier; in concrete discrete geometry the walk is linked to *approximations* of $\pi$[^5]. At every finite stage the walk is an Element. So is the equilibrium of a chain with rational transitions: for a chain on two states with transition probabilities $a$ and $b$ lying strictly between zero and one, the first state has weight $b/(a+b)$ in equilibrium—this is found from a single equation. The role-limit side is the *approach* to it: the distance to equilibrium is multiplied by $1-a-b$ at every step, becomes smaller than any given number, but at a finite step is, in general, not equal to zero[^6].

## E/R/R Analysis: The Markov Process as a System

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rules are the Markov property (a memoryless transition by a stochastic matrix) and the Chapman–Kolmogorov composition; above them is the structural order of majorization, from which the monotonicity of entropy follows. It is precisely the L5 order that gives the arrow of time.

**Roles (L4).** The chain, the current distribution, and its entropy are role-levels of one moving object. Double stochasticity is the role of the “mixing” step; the uniform equilibrium is the role of the attractor-maximum of entropy.

**Elements (L1 + P4).** The bearers are finite stochastic matrices over ℚ and finite distributions, the equilibrium one included. Under P4 the finite steps are actual; the whole infinite run toward equilibrium is a role-limit, not a completed object.

**Well-formedness check.** The Markov property, Chapman–Kolmogorov, and majorization are Rules; chain/distribution/entropy/equilibrium are Roles; finite ℚ-matrices are Elements; there are no overlaps. There is no self-application: the rule of transition stands above the states.

**What the analysis yields.** It shows that the motion of a distribution is an Element at every step, and its irreversibility (the growth of entropy) is a consequence of the L5 order, not of a special beginning; and that the only boundary is the infinite run toward equilibrium: the equilibrium itself is rational, and the approach to it is the role-limit side. The arrow of time here is a structural role, not a postulate.

Motion and its irreversibility are built; in the next chapter the measure of irreversibility receives a name and a form—we pass to Shannon entropy as a quantitative measure of acts of distinction.

---

[^1]: `chapman_kolmogorov` (in `foundations/MixingGeneral`): $T^{m+n}=T^mT^n$ for a matrix of any size and all $m$, $n$; on concrete $2\times2$ matrices the same is computed in `chapman_kolmogorov_synthesis` (`ChapmanKolmogorov`). Machine-checked, 0 axioms.
[^2]: `ck_golden_*` and `fibonacci_addition_*`: the transitions of the golden matrix realize the Fibonacci addition identities. Machine-checked, 0 axioms.
[^3]: `start_majorizes_the_step` and `uniform_is_majorized_by_all` (in `foundations/MixingGeneral`): for any number of states the initial distribution majorizes the mixed one, and every distribution majorizes the uniform one. Examples on two states are `foundations/DoublyStochastic` and `foundations/MajorizationSchur`. Machine-checked, 0 axioms.
[^4]: `mixing_lowers_convex_sums`, `pade_entropy_does_not_fall`, `entropy_along_the_run`, and `growth_from_the_uniform_iff` (in `foundations/MixingGeneral`). On two states: `the_pade_entropy_does_not_decrease_under_mixing` (in `DoublyStochasticForkBridge`); the maximum of $S_2$ at equilibrium is `binary_entropy_max` (in `ChannelCapacity`); sample points are `no_past_hypothesis_1..3` (in `foundations/SecondLaw`). Machine-checked, 0 axioms.
[^5]: Random walks on a finite line and on a circle (`RandomWalkLine`/`RandomWalkCycle`) and the link to approximations of $\pi$ (`PiRandomWalk`, the first three stages); finite Markov chains, exact ℚ-arithmetic. Machine-checked, 0 axioms.
[^6]: `two_state_equilibrium`, `two_state_distance`, `two_state_approach` (in `foundations/MixingGeneral`). Machine-checked, 0 axioms.

---

Part: [[17 Discrete Mathematics Probability Information|Part XVII. Discrete Mathematics, Probability, Information]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/17 Discrete Mathematics Probability Information/03 Probability as an Operational Theory|Chapter 3. Probability as an Operational Theory]] · [[math/Volume/17 Discrete Mathematics Probability Information/05 Shannon Entropy|Chapter 5. Shannon Entropy]] →
