---
title: "Chapter 4. Convergence Theorems: Monotone and Dominated"
lang: en
translationOf: "math/Том Математика/06 Меры и интегрирование/04 Теоремы сходимости монотонная и мажорированная.md"
sourceBlob: d3082a4f314619c21442fad2ab3d23a36b1e162a
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### The Limit under the Integral

Chapters 6.1–6.3 built measure and the Lebesgue integral as processes. The present chapter raises the question for whose sake the Lebesgue integral was created in the first place: *when may the limit be brought under the integral sign*—when is

$$
\int \lim_n f_n \;=\; \lim_n \int f_n.
$$

This is an *interchange of two limits*, and it is not automatic: the integral is itself a limit (a process of accumulation), and it can be swapped with the limit of the sequence $f_n$ only under conditions. Two classical conditions give two theorems—*monotone* convergence (Beppo Levi) and *dominated* convergence (Lebesgue); these are what the chapter analyzes, together with Fatou’s lemma, which supports both.

### Where Infinity Hides—and What Is Proved

The interchange of two limits is exactly the place where nonconstructivity hides in classical analysis: now a completed measure, now an “existing” dominating function obtained implicitly. ToS brings both into the light. We hold to the three levels of rigor. *Proved*: monotone convergence—an increasing bounded sequence of integrals converges (price: L3); the *reduction* of dominated convergence—its engine and the envelope dominating function are proved *without axioms*, and the convergence of the integrals follows from the convergence of the residuals; Fatou’s lemma at the process level. *Remains an honest boundary*: the step “pointwise convergence plus a dominating function implies the convergence of the residuals to zero” itself—the very Fatou step over a completed measure—is taken as an explicit input hypothesis rather than proved within the system.[^1]

### The E/R/R Framework of the Chapter

We set out the framework in the generating order Rules $\to$ Roles $\to$ Elements; the full analysis is in § “Analysis in the Generating Order.” The chapter introduces the system of convergence theorems.

**Rules ($\leftrightarrow$ L5).** The rule of interchange $\int\lim=\lim\int$ under conditions, split into: “monotone-bounded converges” (price L3); the engine (the difference of the integrals is no greater than the integral of the absolute value of the difference); the envelope (domination); the squeezing of the residual.

**Roles ($\leftrightarrow$ L4).** “The integral of the limit” is the role-limit of the process of integrals; the dominating function $g$ is the role-envelope (an explicit parameter); the residual
$\int|f_n-f|$ is the role-indicator of closeness.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The values $\int f_n$, the values of the dominating function $g$, the residuals $\int|f_n-f|$; the completed limit-function and the completed measure (full Fatou) lie outside the elements.

## Monotone Convergence (Beppo Levi)

Let the functions increase pointwise, $f_0\le f_1\le f_2\le…$, and be uniformly bounded. Then their integrals increase as well (the integral is monotone) and are bounded above—and an increasing bounded sequence *converges*. This is monotone convergence: $\int f_n$ increases to a limit, and this limit exists as a process.

The proof works in processes and relies on a single classical step—*a monotone bounded process is a Cauchy process*—which stands on the Law of Excluded Middle.[^2]

**The provable core of monotone convergence is a theorem: the process of integrals of an increasing
bounded sequence converges.** “The integral of the limit” $\int\lim_n f_n$ is the *role-limit* of this process; the completed limit function as an object is not needed.

The price, L3, is precisely the price of the lemma `monotone_bounded_Cauchy`: the passage from the bare boundedness of a monotone process to its Cauchy behavior without presenting a rate (the same dependence as for countable additivity in Chapter 6.1). The analytic core of the Beppo Levi theorem itself in the space of integrable functions `L1On a b`, by contrast, **requires neither L3 nor any axioms at all**: when a nonnegative series of steps or a sequence of dyadic step functions grows pointwise ($f_k\le f_m$), the absolute value of the difference opens without a sign, and the $L^1$ norm of the increment is *exactly equal* to the increment of the integral, $\|f_m-f_k\|_1 = I(f_m)-I(f_k)$ (`nonneg_tail_norm_eq_integral_gap`, `dyadic_monotone_norm_eq_integral_gap`). Hence, at **0 axioms**, the two-sided Beppo Levi criterion follows (`beppo_levi_nonneg_series_iff`, `beppo_levi_dyadic_iff`, `beppo_levi_series_limit` in `ProcessLebesgueHaarRadonNikodym.v`): *a monotone sequence converges in `L1On a b` (and defines an integrable limit $F_\infty$ with $\int F_\infty = \lim_k \int f_k$) if and only if the process of its integrals is a Cauchy process*. Thereby the classical L3 step and the interchange of the limit with the integral in $L^1$ proper are separated with surgical precision.

## The Domain-Explicit Dominating Function

Before passing to dominated convergence, let us return to the method announced in Chapter 6.1: *the dominating function is an explicit parameter, not an object existing by default.* The classical formulation begins with the words “let there exist an integrable $g$ such that $|f_n|\le g$…,” and in the classical proof this $g$ is often given as an existing upper envelope of a class of functions or as a consequence of a previous theorem, rather than presented as data. In ToS $g$ is a *given* function, presented by a hypothesis; domination is a relation that takes $g$ as an explicit argument.[^3]

*Where the classical theory silently chooses a controlling function from a completed collection, ToS requires it to be built and shown.*

It is precisely the explicitness of the dominating function that makes dominated convergence constructive without the Axiom of Choice: with $g$ in hand, what remains is the purely finite arithmetic of estimates, to which we now pass.

## Dominated Convergence as a Reduction

Lebesgue’s dominated convergence theorem states: if $f_n\to f$ pointwise and $|f_n|\le g$ with an integrable $g$, then $\int f_n\to\int f$. ToS decomposes it into three links, and the first two are proved *without axioms*.

*The engine* is the inequality

$$
\Big|\int f_n-\int f\Big| \;\le\; \int |f_n-f|.
$$

The difference of the integrals does not exceed the integral of the absolute value of the difference; this is linearity plus the triangle inequality for finite sums, proved exactly.[^4]

*The envelope*: domination drives the residual under the dominating function:

$$
|f_n-f|\le 2g \;\Longrightarrow\; \int|f_n-f|\le\int 2g.
$$

This is the monotonicity of the integral applied to the domain-explicit dominating function.[^5]

*The squeeze*: if the integral of the residual tends to zero, then by the engine also
$\big|\int f_n-\int f\big|\to 0$, that is, $\int f_n\to\int f$.[^6]

**The engine and the envelope are proved constructively, without a single axiom.** The convergence of the integrals of a dominated sequence *reduces* to one statement: the integral of the residual tends to zero.

And here is the honest boundary. The step “pointwise convergence $f_n\to f$ under a dominating function $g$ implies $\int|f_n-f|\to 0$” is the substantive core of Lebesgue’s theorem (classically it is proved through Fatou’s lemma over a completed measure). ToS takes *it* as an explicit input hypothesis rather than proving it within the system: it is precisely here that the completed measure would live, and precisely this measure is what we do not actualize (P4). What is proved is the *reduction*: the whole arithmetic machine of the interchange (engine and envelope) is assembled constructively, and exactly one infinitary step remains, honestly moved outside.

Where exactly this boundary runs has been checked from two sides. On a fixed grid of nodes there is no boundary: there the tending of the residual to zero is equivalent to pointwise convergence at the nodes and is proved without a dominating function.[^8] The boundary appears in the passage to the process of integrals—to the limit over the grid: there the premise about the residuals no longer follows from pointwise convergence and the dominating function. An example: the indicators of the first $k$ points of the enumeration of the rationals grow to one at every rational point and are bounded by the dominating function $g\equiv 1$; on the rational Riemann grid the integral of each of them equals zero, while the integral of the pointwise limit on $\mathbb{Q}$ equals one, whereas when the same point indicators are immersed into the space `L1On 0 1` (`enum_Q_l1`), each stage and the whole limiting series have *zero* $L^1$ norm and are equivalent to the zero function `zero_on 0 1` with integral identically $0$ (`enum_Q_prefix_l1_zero` in `ProcessLebesgueHaarRadonNikodym.v`, 0 axioms)—the pathology disappears, since the countable set of rational points is invisible to the $L^1$ norm.[^9] And there, too, the premise is removed if what is missing is presented as data, like the dominating function: the convergence is uniform outside a set on which the integral of the dominating function is arbitrarily small—then the residuals tend to zero, and the convergence of the integrals is proved without axioms.[^10]

## Fatou’s Lemma at the Process Level

ToS keeps Fatou’s lemma—that the integral of the lower limit does not exceed the lower limit of the integrals—at the process level: at each stage the integral of the lower envelope of a finite collection of functions does not exceed the lower envelope of their integrals; for nonnegative functions the lower envelope of the sequence of integrals is nonnegative, and under domination it is bounded by the integral of the dominating function.[^7] This is the finite-process core of Fatou: at each stage $n$ the quantities are defined and satisfy the required inequalities.

The full Fatou lemma over a completed measure—the one through which the step “residuals $\to 0$” from § “Dominated Convergence as a Reduction” is classically proved—remains beyond the P4 boundary: it requires a formulated lower limit and a measure at the level of a completed ($L^1$/measure) space, a layer that is not actualized in the present chapter. The process core is proved; the completed object is not actualized. This is the same line of honesty as everywhere in Part VI.

## E/R/R Analysis: The Interchange of Limits as a Rule

### Analysis in the Generating Order

The framework was set at the beginning of the chapter (§ “The E/R/R Framework of the Chapter”); here we unfold it with a table and a check of correctness. Let us analyze the system of convergence theorems in terms of E/R/R, continuing the analyses of Chapters 6.1–6.3. The reservation about the level is the same as before. We conduct the analysis in the generating order
Rules $\to$ Roles $\to$ Elements.

**Rules ($\leftrightarrow$ L5).** At the foundation is the rule of interchange
$\int\lim=\lim\int$ under conditions. It is split into: “monotone-bounded converges” (monotone convergence, price L3); the *engine*—the difference of the integrals is no greater than the integral of the absolute value of the difference; the *envelope*—domination drives the residual under the dominating function; the *squeezing* of the residual (the formulas are in § “Dominated Convergence as a Reduction”). The universal layer is L1–L5 (in particular L3 for the monotone limit) and P4, which moves the Fatou step beyond the boundary.

**Roles ($\leftrightarrow$ L4).** “The integral of the limit”
$\int\lim_n f_n$ is the role-limit of the process of integrals. The dominating function $g$ is the role-*envelope* that enforces the interchange: an explicit parameter, not an object “by existence” (the methodology of presenting data). “The residual $\int|f_n-f|$” is the role-indicator of closeness, whose tending to zero is precisely the honest input hypothesis.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite at
every stage: the values of the integrals $\int f_n$, the values of the dominating function $g$, the residuals $\int|f_n-f|$. The completed limit-function and the completed measure through which the full Fatou goes do not belong to the elements.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| interchange $\int\lim=\lim\int$; engine; envelope; “monotone-bounded converges” | HOW the passage of the limit under the integral is organized | Rules ($L5$) |
| integral of the limit; envelope dominating function; residual | WHAT FOR the bearers are significant: roles of the interchange | Roles ($L4$) |
| $\int f_n$; values of $g$; $\int\lvert f_n-f\rvert$ | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

### What the Analysis Yields

The analysis shows where infinity hides in the interchange of limits and how ToS deals with it. Monotone convergence honestly pays L3 for the single step “monotone-bounded converges.” Dominated convergence is *reduced*: its arithmetic machine (engine and envelope) is proved without axioms, and the only infinitary step—the tending of the residual to zero, classically going through the completed measure and Fatou—is moved out into an explicit hypothesis. The dominating function, moreover, does not “exist” but is *presented* (L4, P4). This is the way ToS makes convergence theorems constructive: not by hiding the infinitary step in a completed object but by naming it and placing it on the boundary.

The proved part—monotone convergence, the engine and envelope of dominated convergence, the process core of Fatou—gives a working apparatus for passing to the limit under the integral. The next chapter assembles *spaces* from the integral—$L^1$ and $L^2$—where this apparatus of convergence finds its natural place, and completeness, as before, turns out to be the constructibility of the limit-process.

---

[^1]: The supporting files are `ProcessMCT.v`, `ProcessDCT.v`, `ProcessFatou.v` (directory `src/process/` of the ToS Rocq repository). The lemma names are in the notes below.
[^2]: The statement `process_mct`: for a pointwise increasing and uniformly bounded sequence of integrable functions, the sequence of their integrals is a Cauchy process—`is_Cauchy`. It relies on `riemann_sum_monotone` (pointwise $f\le g$ implies $\int f\le\int g$) and `monotone_bounded_Cauchy`. The price is `classic` (L3); there are no new axioms. In `ProcessMCT.v` the statement is proved for the rational integral-sum $\int f = w\sum_i f(x_i)$, while the direct transfer of the Beppo Levi theorem to the space `L1On a b` is proved at **0 axioms** in `ProcessLebesgueHaarRadonNikodym.v` (139 Qed + 6 Defined): for nonnegative series of steps (`beppo_levi_nonneg_series_iff`, `beppo_levi_series_limit`) and for any pointwise increasing dyadic step sequences on refining scales (`dyadic_monotone_norm_eq_integral_gap`, `beppo_levi_dyadic_iff`), the $L^1$ convergence of the stages is equivalent to the Cauchy condition `is_Cauchy` for their integrals.
[^3]: The predicate `dominated` in `ProcessFatou.v`: $\forall k,\ \forall x\in[a,b]:\ |f_k(x)|\le g(x)$, where $g$ and the interval $[a,b]$ are parameters. This is a direct P4 reading (a methodology of presenting data, not an axiom used by the file): existence $\to$ presentation.
[^4]: `dct_diff_bound` in `ProcessDCT.v` (0 axioms): it relies on the additivity of sums and the componentwise triangle inequality `q_sum_abs_le`.
[^5]: `dct_dom_bound` in `ProcessDCT.v` (0 axioms).
[^6]: `process_dct` in `ProcessDCT.v` (0 axioms): from the convergence of the residuals $\int|f_n-f|\to 0$ follows the convergence of the integrals. The package `process_dct_dominated` combines the envelope and the squeeze. These are statements about the sum on a fixed grid of nodes; for the process of integrals (the limit over the grid) the same three links are `lebesgue_engine`, `lebesgue_envelope`, `process_dct_lebesgue` (the file `ProcessConvergenceTheorems.v`, 0 axioms).
[^7]: The inequality is `process_fatou_inf` (over the tail of the sequence, `process_fatou_tail`; on the grid of nodes, `grid_fatou`); the estimates through the dominating function are `process_fatou_bounded_g` (the lower envelope of the integrals is no greater than the integral of $g$) and `dominated_integral_bound_g` (the difference of the integrals is no greater than the integral of $2g$). All in `ProcessConvergenceTheorems.v`, 0 axioms. In `ProcessFatou.v` (0 axioms): `process_fatou_nonneg`, as well as `process_fatou_bounded` and `dominated_integral_bound`—estimates with a constant $M$ in place of the dominating function.
[^8]: `grid_residual_from_pointwise`, `grid_pointwise_from_residual`, `grid_dct_pointwise` in `ProcessConvergenceTheorems.v` (0 axioms).
[^9]: `pointwise_dominated_not_enough` and `dct_fails_on_rational_grid` in `ProcessConvergenceTheorems.v` (0 axioms)—for pointwise querying on the rational grid; in the passage to `L1On 0 1` this paradox does not form—`enum_Q_prefix_l1_zero` in `ProcessLebesgueHaarRadonNikodym.v` (0 axioms): with values $\ge 1$ at the first $n$ points of the enumeration $q_0,\dots,q_{n-1}$, the whole process `enum_Q_l1` satisfies `l1_on_equiv (enum_Q_l1 ...) (zero_on 0 1)` and has zero integral at every stage.
[^10]: `almost_uniform_residual` and `dominated_almost_uniform_convergence` in `ProcessConvergenceTheorems.v` (0 axioms); uniform convergence is a special case (`uniform_convergence_integral`, `uniform_is_almost_uniform`). Classically the passage from pointwise convergence to uniform convergence outside a set of small measure is given by Egorov’s theorem—over a completed measure.

---

Part: [[06 Measure and Integration|Part VI. Measure and Integration]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/06 Measure and Integration/03 Measurable Functions and the Lebesgue Integral|Chapter 3. Measurable Functions and the Lebesgue Integral]] · [[math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility|Chapter 5. L¹ and L²: Spaces as Processes, Completeness as Constructibility]] →
