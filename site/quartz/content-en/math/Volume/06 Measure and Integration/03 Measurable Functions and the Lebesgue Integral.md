---
title: "Chapter 3. Measurable Functions and the Lebesgue Integral"
lang: en
translationOf: "math/Том Математика/06 Меры и интегрирование/03 Измеримые функции и интеграл Лебега.md"
sourceBlob: 53744b6257abdd1a17c24d5f03a0b2a2978bf1dd
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### From Sets to Functions

Chapters 6.1 and 6.2 built measure: the rule $\mu(A)=I(\chi_A)$, invariance, sets of measure zero. But the measure of an interval was already obtained as the integral of the indicator—so the integral is primary and measure is derived. The present chapter returns to the integral and extends it from indicators to arbitrary *integrable functions*, clarifying along the way what “a function is measurable” means, what “almost everywhere” means, and how the Lebesgue integral relates to the Riemann integral of Part V.

### Two Definitions of Measurability

The textbook defines a measurable function through the *preimage*: $f$ is measurable if the preimage $f^{-1}(U)$ of every open $U$ is measurable. This definition inherits all the presuppositions of textbook measure, above all a completed $\sigma$-algebra in which the preimages must lie.

ToS, as with measure, follows Bishop–Cheng and defines not a preimage-measurable but an *integrable* function: one that is a *limit of step functions* in the norm
$\|\cdot\|_1$. This is a direct continuation of “measurable $=$ distinguishable”: a function is integrable when it can be approximated with arbitrary precision by finite step data—just as a set is measurable when its indicator is distinguishable.

*An integrable function is not an object with measurable preimages but a process of step approximations converging in the integral norm.*

We will introduce preimage measurability in § “Preimage Measurability—a Classical Comparison” as a *classical comparison*; the spine of the exposition follows integrability. And again we hold to the three levels of rigor: *proved without axioms*—the step integral and its properties, the integral-process on bounded functions, the L¹ integral as a limit with the structure of a vector space, regular diagonal Riesz–Fischer completeness, and classes of equality almost everywhere, as well as the canonical embedding of uniformly continuous functions $C_{\mathrm{unif}}([a,b])\hookrightarrow\mathrm{L1On}\ a\ b$ with the constructive agreement of their Lebesgue and Riemann integrals; *remains a substantive reading or a classical comparison*—preimage measurability over a completed $\sigma$-algebra and the fully pointwise “almost everywhere.”

### The E/R/R Framework of the Chapter

We set out the framework in the generating order Rules $\to$ Roles $\to$ Elements; the full analysis is in § “Analysis in the Generating Order.” The chapter introduces the system of the Lebesgue integral.

**Rules ($\leftrightarrow$ L5).** The integral of a step function (the exact sum $\sum v_i w_i$) and its properties; the $L^1$ completion (an integrable function is a Cauchy sequence of step functions in $\|\cdot\|_1$); identification almost everywhere
($\|f-g\|_1\to0$).

**Roles ($\leftrightarrow$ L4).** “Integrable function” is the role of a process of step approximations (an $L^1$ class); “integral” is the role-limit of sums; “almost everywhere” is a role-mode that suppresses distinctions of zero norm; “measurability” is the role of distinguishability.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** Step functions, their
exact integrals $\sum v_i w_i$, the terms of the approximating sequence; the completed limit function and a ready $L^1$ lie outside the elements.

## The Step Function and Its Integral

The brick of the whole construction is the step function: a finite list of steps, each with its own value on its own interval. Its integral is exact and requires no limit: it is a finite sum of areas $\sum_i v_i\cdot w_i$ (value times width), computed in rational arithmetic.[^1]

At this finite level the integral already has all the expected properties—without a single axiom: proved as exact finite-arithmetic identities are *additivity under concatenation* (the integral of a joined list of steps is the sum of the integrals of the parts) and *homogeneity* (pulling out a constant factor), and through an asymptotic comparison with the Riemann grid, *monotonicity* (if one step function is everywhere no greater than another, then its integral is no greater either).[^2] This is the same motif as with the measure of an interval: at the step level the “properties of the integral” are theorems about the construction.

## The Lebesgue Integral as a Process of Accumulation

On a bounded function the integral is naturally read as a *process of accumulation*: at each stage $n$ there is a finite step sum, and the integral itself is the limit of these sums, a sequence of rational approximations, not a completed number. In the process layer of the code this integral-process *coincides* with the Riemann one—and coincides not by chance: the “Lebesgue process” there is simply *defined* as the Riemann process, so their equivalence is an identity by definition, not a separate substantive theorem.[^3]

*The true power of Lebesgue—to integrate functions inaccessible to the Riemann grid—lives not in another process of accumulation but in another notion of integrable function: in approximability by step functions in the norm $\|\cdot\|_1$.*

It is to this notion, an integrable function as an L¹ limit of step functions, that we now pass; it is the exact route of ToS. The agreement of Lebesgue with Riemann, for its part, is proved without axioms at once on two levels: for every step function its Riemann process converges to the step integral (`step_riemann_equiv`) and names the same point as the L¹ integral of its embedding (`lebesgue_step_agrees`); and through the seamless dyadic engine `dyadic_sf` every uniformly continuous function $f\in C_{\mathrm{unif}}([a,b])$ is canonically embedded into `L1On a b` (`ucont_to_l1_on`, with closure under $|f|$, $\max$, $\min$—`ucont_lattice_closed`), and its Lebesgue L¹ integral is equivalent to the Riemann process (`ucont_lebesgue_eq_riemann` in `ProcessLebesgueHaarRadonNikodym.v`; in particular, for $f(x)=x$ on $[0,1]$ a nonstationary L¹ element `id_on_01` is built with the exact integral $\tfrac12-\tfrac{1}{2^{n+1}}\to\tfrac12$—`id_on_01_integral_exact`).

## An Integrable Function as a Limit of Step Functions

Now the exact definition. An *integrable function* is a Cauchy sequence of step functions in the norm $\|\cdot\|_1$ (the integral of the absolute value): a sequence $f_n$ of step functions for which $\|f_n-f_m\|_1$ becomes arbitrarily small.[^4] Its integral is the limit of the integrals of the approximating step functions; it is defined as a process and is provably stable.[^5]

*The completion is built into the type itself: an L¹ object already is a Cauchy process of step functions, and for regular Cauchy sequences of the elements of `L1On a b` themselves the diagonal process $n\mapsto (F_n)_n$ gives a constructive limit inside `L1On a b` without axioms (`l1_on_riesz_fischer_complete`, along with the linear operations `l1_on_add`, `l1_on_scale`, consistent with `l1_on_equiv` and with the integral; a ready quotient space of classes is not reified here).* In Chapter 6.5 the same mechanism will unfold into a constructive martingale Radon–Nikodym theorem, which recovers the density $\frac{d\mu}{d\lambda}\in\mathrm{L1On}\ 0\ 1$ from a dyadic tower of measures.

This is the same reformulation of completeness that ran through Part V: completeness is not the existence of a completed limit in a ready space but the *constructibility* of the limit-process. An integrable function does not “lie” in an L¹ given in advance; it *is* a process, and L¹ is the type of such processes, considered up to equality almost everywhere (§ “Almost Everywhere and Classes”).

## Preimage Measurability—a Classical Comparison

Let us return to the textbook definition. Measurability through the preimage—$f^{-1}(U)$ is measurable for every open $U$—is powerful and familiar, but in our order it is *not a foundation but an alternative route*. To speak of the preimages of all open sets one needs a completed $\sigma$-algebra, which ToS does not build ([[math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum#What Outer Measure Would Be—and Why It Is Not Here|§ “What Outer Measure Would Be—and Why It Is Not Here”]] of Chapter VI.2). Therefore preimage measurability is introduced as a classical comparison, while the spine follows integrability.

The connection between the two notions has content: for “good” functions they coincide, and preimage measurability is a convenient criterion where it applies. But what is *defining* in ToS is integrability, approximability by step functions, precisely because it is constructive and does not require a completed collection of preimages.[^6]

## Almost Everywhere and Classes

The last brick is the relation “almost everywhere.” Two integrable functions are naturally *identified* if they differ on a set of measure zero: the integral of their difference then does not feel the distinction. In the process reading this is expressed without any completed “measure zero as an object”: two L¹ functions are equivalent if the integral of the absolute value of their difference converges to zero, that is, $\|f-g\|_1\to 0$.[^7]

**“Almost everywhere” is a mode of identification, not a property of points.** A function in L¹ is not a separate pointwise object but a *class* of functions indistinguishable in the integral norm; distinctions on a set of measure zero are suppressed as inessential.

This is a direct echo of a position of the volume: the set as a mode. A rational number was a *class* of fractions (Chapter 3.2, the relation of $ℚ$-equality); a point of the continuum, a *class* of convergent processes (Chapter 4.3); now an integrable function is a *class* of functions equal almost everywhere. Each time a class is a *mode* in which the system declares inessential those distinctions that do not affect its rule (equality of fractions, equivalence of processes, zero norm of a difference). This is the mode of consideration: ignoring distinctions that are not significant for the system. As in Chapter 4.3, what is formally given are the *representatives* (the type of L¹ processes) and the equivalence *relation* ($\|f-g\|_1\to 0$), but a separate quotient type of L¹ classes is not built: the class remains a mode of reading, not a built object.

## E/R/R Analysis: The Integral as a Rule, the Function as a Role

### Analysis in the Generating Order

The framework was set at the beginning of the chapter (§ “The E/R/R Framework of the Chapter”); here we unfold it with a table and a check of correctness. Let us analyze the system of the Lebesgue integral in terms of E/R/R, continuing the analyses of Chapters 6.1–6.2. The reservation about the level is the same as before: the “system of the integral” is a substantive interpretation of the construction. We conduct the analysis in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules ($\leftrightarrow$ L5).** At the foundation is the integral of a step function (the exact sum $\sum v_i w_i$) and its properties (additivity, homogeneity, monotonicity). Above it are the rule of L¹ completion (an integrable function is a Cauchy sequence of step functions in $\|\cdot\|_1$), the rule of identification almost everywhere ($\|f-g\|_1\to 0$), and the agreement of the integral-process with the Riemann one (on bounded functions, by definition). The universal layer is L1–L5 and P4.

**Roles ($\leftrightarrow$ L4).** “Integrable function” is the role of a process of step approximations (an L¹ class), not a preimage object. “The integral of a function” is the role-limit of the process of step sums. “Almost everywhere” is a role-mode that suppresses distinctions of zero norm. “Measurability” is the role of distinguishability, extended from sets to functions.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite at every stage: step functions, their exact integrals $\sum v_i w_i$, the terms of the approximating sequence. The completed limit function and the completed L¹ as a ready pleroma do not belong to the elements; only finite approximations are actual.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| integral of a step function; L¹ completion; $\|f-g\|_1\to 0$ | HOW integration and identification are organized | Rules ($L5$) |
| integrable function (L¹ class); integral; “almost everywhere” | WHAT FOR the bearers are significant: role-processes | Roles ($L4$) |
| step functions; $\sum v_i w_i$; terms of the approximation | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

### What the Analysis Yields

The analysis fixes two things. First: *an integrable function is a Role*—a process of step approximations, read up to equality almost everywhere—not a preimage object in a completed $\sigma$-algebra. To take it for a pointwise object with measurable preimages is to substitute a ready element for a role-process, the same confusion of categories as in the other chapters. Second: *“almost everywhere” is a mode*, the third embodiment of the class-as-role after the rational number (Chapter 3.2) and the point (Chapter 4.3); the system suppresses distinctions that do not affect its rule ($\|f-g\|_1=0$), just as it suppressed the distinctions of fractions ($ℚ$-equality) and of processes (equivalence).

The proved part—the step integral and its properties, the Lebesgue integral as a process, the agreement with Riemann, the L¹ integral as a limit and its classes—gives a firm foundation for the next step. The next chapter raises the question of the *limit under the integral sign*: when the integral of the limit equals the limit of the integrals—the theorems of monotone and dominated convergence, where the domain-explicit dominating function (Chapter 6.1) carries the whole constructive load.

---

[^1]: The type of a step function and `step_integral` (the area of one step), `step_fun_integral` (the sum) in `StepIntegral.v` (directory `src/analysis/`, 17 proved statements, 0 `Admitted`, 0 axioms).
[^2]: `integral_app` (additivity under concatenation) in `StepIntegral.v`; in the same file, for one step, `integral_scale`, `integral_monotone_step`, `step_integral_nonneg` (the two-sided Darboux estimates `lower_upper_bound` and `integral_bounds` are set out in `Measure.v`, 15 Qed, 0 axioms; process applications to the Parry invariant measure and to metric entropy are in `stdlib/InvariantMeasureProcess.v` and `stdlib/MeasureEntropy.v`, both 0 axioms). For lists of steps (the file `ProcessL1Integrable.v`, directory `src/process/`, where `step_eval f x` computes the formal linear combination of closed indicators $\sum_i v_i \chi_{[a_i,b_i]}(x)$ without requiring the steps to be disjoint, so that edge overlaps at the joints are cancelled by degenerate point steps of zero norm): homogeneity is `step_fun_integral_scale`; monotonicity is `step_integral_monotone`: if the value of one step function at each point is no greater than the value of another, then the integral is no greater either, whatever partitions they are written with (proved by comparing the sums on one sufficiently fine grid). A corollary: the integral depends only on the function, not on the list of steps with which it is written (`step_integral_depends_on_function`).
[^3]: In `ProcessLebesgue.v` (directory `src/process/`) `lebesgue_process` is defined as `riemann_process`, and `lebesgue_riemann_equiv` proves their `process_equiv` as an identity. This is a process identification, not a separate construction of Lebesgue at the layer of values.
[^4]: The type `L1On` (the file `ProcessL1Integrable.v`, directory `src/process/`, 0 axioms): a sequence of step functions on an interval in which the difference of two distant stages—as a function of the point—is written by a list of steps of arbitrarily small norm (`l1_close`; the norm is `step_fun_norm` from `StepIntegral.v`). Such closeness does not depend on the partitions with which the stages are written. The former type `L1Process` (`L1Space.v`, directory `src/analysis/`, 16 proved statements, 0 `Admitted`, 0 axioms) subtracts steps by their place in the list; what is said in this section holds for it when all stages are written on a common partition (`l1_integral_cauchy_aligned`), and without this condition it does not (`l1_process_integral_unbounded`).
[^5]: `on_integral`—the integral of an integrable function as the process of the integrals of its stages; `l1_on_integral_is_Cauchy`—this process is a Cauchy process; `l1_on_equiv_integral`—for equivalent functions it names one point. `step_to_l1_on`—the embedding of a step function; `series_l1`—a series of steps with summable norms is an integrable function; an example is `staircase`: infinitely many steps condensing toward zero; it is equivalent to none of its stages (`staircase_beyond_every_stage`). All in the file `ProcessL1Integrable.v`, 0 axioms. The vector operations and their consistency with equivalence (`l1_on_add`, `l1_on_scale`, `on_integral_add`, `on_integral_scale`, `l1_on_add_compat`, `l1_on_scale_compat`), regular diagonal Riesz–Fischer completeness (`l1_on_riesz_fischer_complete`), the seamless dyadic engine of half-intervals with exact minimality of the norm among all list notations (`dyadic_sf`, `dyadic_sf_norm_minimal`), the canonical embedding $C_{\mathrm{unif}}([a,b])\hookrightarrow\mathrm{L1On}\ a\ b$ with the agreement of the Lebesgue and Riemann integrals (`ucont_to_l1_on`, `ucont_lebesgue_eq_riemann`, `ucont_lattice_closed`), and the explicit witness $f(x)=x$ on $[0,1]$ (`id_on_01`, `id_on_01_integral_exact`) are proved in `ProcessLebesgueHaarRadonNikodym.v` (`src/process/`, 139 Qed + 6 Defined, 0 axioms).
[^6]: For sets, distinguishability is written by the predicate `distinguishable` (the file `ProcessMeasureIntervals.v`): a set coincides with a finite collection of intervals—that is, its indicator with a step function—up to a cover of arbitrarily small total length. For functions the same role is carried by integrability (§ “An Integrable Function as a Limit of Step Functions”); a separate type of “preimage-measurable function” is not built in the current corpus and is given as a classical comparison.
[^7]: `l1_on_equiv` in `ProcessL1Integrable.v`: $\forall\varepsilon>0\ \exists N\ \forall n\ge N:\ \|f_n-g_n\|_1<\varepsilon$. It is proved that this is an equivalence relation (`l1_on_equiv_equivalence`) and that it preserves the integral (`l1_on_equiv_integral`). An example: the function equal to one at a single point and zero elsewhere is equivalent to the zero function (`point_differs_but_equivalent`), while the constant one is not (`one_not_equiv_zero`). This is the L¹ sense of equality almost everywhere; the fully pointwise “they differ only on a set of measure zero” is a substantive reading on top of this core.

---

Part: [[06 Measure and Integration|Part VI. Measure and Integration]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/06 Measure and Integration/02 Lebesgue Measure on the Process Continuum|Chapter 2. Lebesgue Measure on the Process Continuum]] · [[math/Volume/06 Measure and Integration/04 Convergence Theorems Monotone and Dominated|Chapter 4. Convergence Theorems: Monotone and Dominated]] →
