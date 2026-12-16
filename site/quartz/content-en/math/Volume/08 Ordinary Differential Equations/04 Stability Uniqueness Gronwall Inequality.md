---
title: "Chapter 4. Stability, Uniqueness, Grönwall’s Inequality"
lang: en
translationOf: "math/Том Математика/08 Обыкновенные дифференциальные уравнения/04 Устойчивость, единственность, неравенство Гронуолла.md"
sourceBlob: ccffab3e98a06e4db66ec44a49a40f537c897d8a
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### From Existence to Sensitivity

Chapter 8.3 gave a guarantee: when the right-hand side is Lipschitz, on a sufficiently short interval ($LT<1$) the Picard operator contracts, and its iterations draw together geometrically; and on the grid the solution exists and is unique for any length of the interval. But the Cauchy problem has one more question, no less important for applications: how *sensitive* is the solution to the initial condition? If $y_0$ is shifted slightly, how far will the trajectories diverge? The answer is *stability*, or continuous dependence on the initial data, and the instrument for it is *Grönwall’s inequality*.

These three topics—uniqueness, stability, Grönwall—are one geometry read from three angles. Uniqueness is the extreme case: zero perturbation, the trajectories coincide. Stability is the general case: the perturbation $\Delta_0 = y_0 -
\tilde y_0$ generates a divergence, and this divergence is *controllable*: it does not exceed a geometric factor multiplied by the initial perturbation. Grönwall is the general principle behind this factor: if a quantity grows at a rate bounded by a multiple of itself, then it is bounded by a geometric (in the limit, exponential) estimate.

### What This Chapter Claims—and What It Does Not

The proved core is concrete process estimates over ℚ. The divergence of two Euler trajectories with different initial conditions grows at each step by a factor of at most $(1+Lh)$, and over $n$ steps by at most $(1+Lh)^n$; the homogeneous Grönwall iteration gives the same geometric form $u_0 (1+\alpha h)^n$, and, with a factor not greater than one, decay.[^1] These estimates are exact rational inequalities over ℚ, and their 0-axiom status is checked with `Print Assumptions`; the $\varepsilon$-convergence of the factor—the Cauchy property of the ladder $(1+Lt/n)^n$—is also proved without axioms; the completed $e^{Lt}$ as an object is not built by the formal layer.

What the chapter does *not* do: it does not present the classical factor $e^{Lt}$ as a completed exponential, does not assert an unconditional estimate on an infinite interval, and does not prove the global continuation of the solution. The factor $(1+Lh)^n$ is a rational process; its limit $e^{Lt}$ is a role-limit, while the $\varepsilon$-convergence is the Cauchy property of the process itself and requires no axioms.

Three levels. The *first* is the rational estimates of divergence and growth: proved over ℚ without axioms. The *second* is the process readings: divergence as sensitivity, the factor as the role-of-growth, stability as controllability. The *third*—$e^{Lt}$ as a completed exponential and the estimate on an infinite interval—is role-limits.

### The E/R/R Framework of the Chapter

The framework in the generating order; the full analysis is in § “Analysis in the Generating Order.” We rely on the E/R/R header of `ProcessODEStability.v`. The chapter introduces the system of *control of the divergence of solutions*.

**Rules ($\leftrightarrow$ L5).** The Lipschitz condition gives the stepwise estimate $\lvert\Delta_{n+1}\rvert \le (1+Lh)\lvert\Delta_n\rvert$, whence the geometric one, $\lvert\Delta_n\rvert \le (1+Lh)^n\lvert\Delta_0\rvert$; Grönwall’s inequality generalizes: growth bounded by a multiple of itself entails the geometric estimate $u_0(1+\alpha h)^n$; the factor $(1+Lh)^n$ is a stage of the process for $e^{Lt}$.

**Roles ($\leftrightarrow$ L4).** The divergence $\lvert\Delta_n\rvert$ is the role-sensitivity; the factor $(1+Lh)^n$ is the role-of-growth; the Lipschitz constant $L$ is the role-rate of error growth; the perturbation $\Delta_0$ is the role-cause; stability is a role-property (the controllability of the divergence); $e^{Lt}$ is the role-limit.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** Rational
divergences $\lvert\Delta_n\rvert$, factors $(1+Lh)^n$, Grönwall iterates $u_n$, the finite index $n$. Under P4 the completed $e^{Lt}$ and the estimate on an infinite interval lie outside the elements.

## Uniqueness as Zero Perturbation

The uniqueness of the solution is an already proved fact (Chapter 8.3): the contracting Picard operator has at most one fixed point on the grid (through a finite maximum over the nodes), and for families of Volterra processes on the continuous rational interval of a local cylinder $[t_0,t_0+T]\times[y_0-b,y_0+b]$ with $LT<1$ it is established just as constructively, through a $2b$-bootstrap of contracting iterations—without computing a supremum over an infinite set of points and without the Law of Excluded Middle.[^2] In the context of stability it acquires a vivid reading: *uniqueness is stability under zero perturbation*. If the initial conditions coincide, $\Delta_0 = 0$, then the divergence estimate $\lvert\Delta_n\rvert \le (1+Lh)^n\cdot 0 = 0$ makes the trajectories coincide at every step. One and the same beginning, under one and the same law, generates one and the same trajectory.

*Uniqueness is role-rigidity read as the limiting case of stability: zero perturbation gives zero divergence. The solution is determined by its beginning uniquely—not because “it is so postulated,” but because the process of contraction leaves no room for a second trajectory.*

## The Divergence of Trajectories: Continuous Dependence

Take two Euler trajectories $y$ and $\tilde y$ of one equation, starting from different points, and denote their divergence by $\Delta_n = y_n - \tilde y_n$. One Euler step changes the divergence predictably: the new values differ by the old divergence plus the difference of the slopes, and the Lipschitz condition bounds this difference,

$$
\lvert\Delta_{n+1}\rvert \;\le\; \lvert\Delta_n\rvert + h L \lvert\Delta_n\rvert
  \;=\; (1 + L h) \lvert\Delta_n\rvert .
$$

Each step stretches the divergence by a factor of at most $(1+Lh)$.[^3] Accumulating over $n$ steps, we obtain *continuous dependence on the initial data*:

$$
\lvert\Delta_n\rvert \;\le\; (1+Lh)^n \lvert\Delta_0\rvert .
$$

The divergence at any moment is bounded by the initial perturbation multiplied by a geometric factor.[^4] On a *finite* interval the factor is finite, and therefore a small perturbation gives a small divergence: this is the substantive stability over ℚ, the discrete process form of continuous dependence (a small initial divergence gives a small divergence over any finite number of steps).

*The divergence $\lvert\Delta_n\rvert$ is the role-sensitivity: the measure of how the solution responds to a shift of the beginning. The factor $(1+Lh)^n$ is the role-of-growth of this sensitivity. Stability is not the absence of divergence but its *controllability*: a finite factor on a finite interval.*

## Grönwall’s Inequality

The geometric factor $(1+Lh)^n$ is a special case of a general principle that the theory of ODEs calls *Grönwall’s inequality*. The principle is this: if a quantity grows at a rate bounded by a multiple of itself (plus, possibly, an external inflow), then it is bounded by a geometric estimate. In discrete process form the recurrent Grönwall step is

$$
u_{n+1} \;=\; u_n + h (\alpha  u_n + \beta) \;=\; (1+\alpha h) u_n + \beta h,
$$

where $\alpha$ is the rate of self-action and $\beta$ is the external inflow.[^5] In the homogeneous case ($\beta = 0$) the iteration is solved explicitly and gives exactly geometric growth:

$$
u_n \;=\; u_0 (1+\alpha h)^n .
$$

This is the process form of Grönwall, and for $\alpha = L$, $u_0 = \lvert\Delta_0\rvert$ it coincides with the divergence estimate of the previous section: stability is Grönwall for the divergence.[^6] And if the factor does not exceed one ($r = 1+\alpha h$ in the range $0 \le r \le 1$, the damped regime), the iteration with a nonnegative beginning $u_0 \ge 0$ does not grow but *decreases*: $u_{n+1} \le u_n \le u_0$.[^7]

*Grönwall is the role-rule of control: it turns local information about the rate of growth (“no faster than a multiple of itself”) into a global estimate of the whole trajectory. The geometric factor $(1+\alpha h)^n$ is the role-of-growth; stability and decay are its two regimes ($\alpha$ positive—or negative with $\lvert\alpha\rvert h \le 1$.)*

## The Growth Factor and $e^{Lt}$ as a Role-Limit

The classical theory of stability writes the estimate of continuous dependence in *exponential* form:

$$
\lvert y(t) - \tilde y(t)\rvert \;\le\; \lvert y_0 - \tilde y_0\rvert \; e^{L t} .
$$

Where does the exponential come from here? It is the role-limit of our geometric factor. If we take the step $h = t/n$ (that is, reach the moment $t$ in $n$ steps), the factor becomes $(1 + L t/n)^n$—and this is exactly a stage of the process for $e^{Lt}$, the very $e$-process analyzed in Chapter 8.2 and to be analyzed in Chapter 8.5.[^8] Thus the classical form $e^{Lt}$ turns out to be not a pregiven exponential but the *role-limit* of the rational process $(1+Lt/n)^n$—a ladder of factors, each of which is rational and computable.

What is proved is concrete and process-level: the stepwise and geometric estimates of divergence, their coincidence with homogeneous Grönwall, the identity of the factor with a stage of the $e^{Lt}$-process, the estimate of the divergence at the moment $t$ by a number independent of the number of steps, and the $\varepsilon$-convergence of the ladder of factors itself. The completed $e^{Lt}$ and the unconditional estimate on an infinite interval are a role-limit and a boundary: they are absent from the formal layer.

*The classical factor $e^{Lt}$ is the role-limit of a process of growth, not a pregiven exponential. The stability estimate $\lvert\Delta(t)\rvert \le \lvert\Delta_0\rvert e^{Lt}$ reads as the direction toward which the rational estimate $\lvert\Delta_n\rvert \le (1+Lh)^n\lvert\Delta_0\rvert$ tends; the finite estimate is actual, and $e^{Lt}$ is its role-limit.*

## E/R/R Analysis: Divergence as a Role-Sensitivity

### Setup

Let us analyze the constructed system—the control of the divergence of solutions—in terms of E/R/R, reading the E/R/R header of `ProcessODEStability.v`.[^9] This is an ontological comprehension and a reading of the header. The abbreviation sets the epistemic order (Elements $\to$ Roles $\to$ Rules); we conduct the analysis in the generating one.

### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the stepwise divergence estimate $\lvert\Delta_{n+1}\rvert \le (1+Lh)\lvert\Delta_n\rvert$ from the Lipschitz condition. Above it are the geometric estimate $\lvert\Delta_n\rvert \le (1+Lh)^n\lvert\Delta_0\rvert$ and its generalization, Grönwall’s inequality ($u_n = u_0(1+\alpha h)^n$ in the homogeneous case, decay for a factor $\le 1$). Crowning it are the identity of the factor $(1+Lt/n)^n$ with a stage of the $e^{Lt}$-process and the estimate of the divergence at the moment $t$ by this stage: the ladder of stages does not decrease, is bounded, and forms a Cauchy process. The universal layer L3 does not enter what is proved: neither the rational estimates nor the $\varepsilon$-convergence of the factor require it; to L3 belongs only the actualization of $e^{Lt}$ as a completed object (Chapter 8.1, § “Where the Boundary Appears”), and it is absent from the formal layer.

**Roles ($\leftrightarrow$ L4).** The divergence $\lvert\Delta_n\rvert$ is the role-sensitivity (how the solution responds to a shift of the beginning). The factor $(1+Lh)^n$ is the role-of-growth. The Lipschitz constant $L$ is the role-rate of error growth. The perturbation $\Delta_0$ is the role-cause. Stability is a role-property (the controllability of the divergence by a finite factor). $e^{Lt}$ is the role-limit of the process of growth.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite:
rational divergences $\lvert\Delta_n\rvert \in ℚ$, factors $(1+Lh)^n \in ℚ$, Grönwall iterates $u_n \in ℚ$, constants $L, h \in ℚ$, the index $n \in ℕ$. Under P4 the completed $e^{Lt}$ and the estimate on an infinite interval are not elements: finite estimates on finite intervals are actual.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| $\lvert\Delta_{n+1}\rvert\le(1+Lh)\lvert\Delta_n\rvert$; Grönwall $u_0(1+\alpha h)^n$; factor ${}={}$ stage of $e^{Lt}$ | HOW the growth of divergence is controlled | Rules ($L5$) |
| divergence $\lvert\Delta_n\rvert$; factor $(1+Lh)^n$; $L$; perturbation $\Delta_0$; stability; $e^{Lt}$ | WHAT FOR the bearers are significant: roles in control | Roles ($L4$) |
| $\lvert\Delta_n\rvert,(1+Lh)^n,u_n\inℚ$; $L,h\inℚ$; $n\inℕ$ | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component falls into exactly one E/R/R category, and there is no self-reference (P1). What is essential is that stability is taken as the *controllability* of the divergence by a finite factor, not as a statement about completed behavior on an infinite interval. The factor $(1+Lh)^n$ is an Element (a rational number at each stage), while its limit $e^{Lt}$ is a role-limit; to mix them would be to put a completed exponential in the place of a rational factor.

What the analysis yields. It translates the results of the chapter into the language of structure: *divergence is a Role-sensitivity*, *the growth factor is a Role-of-growth*, *stability is a Role-property of controllability*, and the numbers $\lvert\Delta_n\rvert$, $(1+Lh)^n$, $u_n$ themselves are *Elements*. Uniqueness fits in as the limiting case (zero perturbation), and Grönwall as the general Rule of which the divergence estimate is a special case. To take $e^{Lt}$ as a completed exponential is to put the role-limit in the place of an Element—the same confusion as “number as an object” (Part II) or “the solution as a ready function” (Chapter 8.1).

The final chapter of the Part will gather the threads together: the exponential as a process (the solution of $y'=y$), linear equations and decay, systems and the harmonic oscillator, applications—and will sum up the ontology “the solution is a process,” marking the transition to partial differential equations.

---

[^1]: The supporting files are `ProcessODEStability.v` (continuous dependence: `euler_step_diff`, `euler_diff_bound`; 0 axioms, `Print Assumptions` “closed under the global context”) and `ProcessGronwall.v` (`gronwall_step`, `gronwall_iterate`, `gronwall_beta_zero`: $u_0(1+\alpha h)^n$; `gronwall_decay_factor`: decay for a factor $\le 1$), and also `ProcessGronwallInequality.v` (Grönwall’s inequality for an arbitrary sequence, the divergence estimate as its special case, the estimates at the moment $t$, decay; 0 axioms) and `ProcessExpLadder.v` (the ladder $(1+s/n)^n$: growth, boundedness, the Cauchy property; 0 axioms). Uniqueness is `picard_unique` (`ProcessPicardOperator.v`, Chapter 8.3).
[^2]: `picard_unique` in `ProcessPicardOperator.v`: for $LT<1$, if two grid functions are fixed under the Picard operator, they coincide at all nodes of the grid; without a condition on $LT$, `picard_unique_any_rate` (`ProcessPicardGridSolution.v`). The reading “uniqueness is stability under zero perturbation” is recorded by theorems in `ProcessGronwallInequality.v`: two fixed points with beginnings $y_0$ and $\tilde y_0$ diverge at node $k$ by no more than $(1+Lh)^k$ times $\lvert y_0 - \tilde y_0\rvert$ (`picard_fixed_stability`), and with equal beginnings they coincide (`picard_unique_as_zero_perturbation`); for the Euler polygons themselves, `euler_same_start`. On the continuous rational interval of the local Cauchy cylinder ($MT\le b$, $LT<1$), where the finite maximum `gmax` is inapplicable, the constructive uniqueness of any two processes with values in the band and a uniformly vanishing Volterra residual (`is_volterra_cyl_process`, which `picard_diag` satisfies by `picard_diag_is_volterra_cyl_process`) is proved by the $2b$-bootstrap method in `volterra_process_unique` (`ProcessCauchyCylinderODE.v`). All: 0 axioms.
[^3]: `euler_step_diff` in `ProcessODEStability.v`: $\lvert\Delta_{k+1}\rvert \le (1+Lh)\lvert\Delta_k\rvert$, via the triangle inequality and the Lipschitz condition. 0 axioms.
[^4]: `euler_diff_bound` in `ProcessODEStability.v`: $\lvert\Delta_n\rvert \le (1+Lh)^n\lvert\Delta_0\rvert$, by induction on $n$ via `euler_step_diff`. 0 axioms. The estimate is sharp: for $f(t,y) = Ly$ it holds with equality (`euler_diff_bound_sharp`). “A small perturbation gives a small divergence” in the form “for every $\varepsilon$ there is a $\delta$” is `euler_continuous_dependence` (at a given step) and `euler_continuous_dependence_uniform` (at the moment $t$: one $\delta$ for every number of steps) in `ProcessGronwallInequality.v`. 0 axioms.
[^5]: `gronwall_step` and `gronwall_iterate` in `ProcessGronwall.v`; `gronwall_process` is the corresponding `RealProcess`.
[^6]: `gronwall_beta_zero` in `ProcessGronwall.v`: `gronwall_iterate alpha 0 h u0 n == u0 * Qpow (1+alpha*h) n`. 0 axioms. For $\alpha=L$ this is the right-hand side of `euler_diff_bound` (`euler_bound_is_gronwall_iterate`). The inequality itself—for every sequence that grows no faster than the step, with a nonnegative factor $1+\alpha h$—is `gronwall_inequality` (the homogeneous case, `gronwall_inequality_hom`; with an explicit inflow, `gronwall_inequality_forced`); the divergence estimate as its special case is `euler_divergence_gronwall`. All in `ProcessGronwallInequality.v`, 0 axioms.
[^7]: `gronwall_decay_factor` in `ProcessGronwall.v`: for $0 \le r \le 1$ and $u_0 \ge 0$ we have $u_0 r^n \le u_0$; without the condition $u_0 \ge 0$ this is false (`decay_factor_needs_u0_nonneg`). For the iteration itself, `gronwall_iterate_decay` ($u_n \le u_0$) and `gronwall_iterate_decay_monotone` ($u_{n+1} \le u_n$) in `ProcessGronwallInequality.v`. With a beginning of any sign, the absolute value decreases: if $\lvert r\rvert \le 1$, then $\lvert u_{n+1}\rvert \le \lvert u_n\rvert \le \lvert u_0\rvert$ (`gronwall_iterate_abs_monotone`, `gronwall_iterate_abs_decay`), and for $\lvert r\rvert < 1$ the iteration tends to zero (`gronwall_iterate_vanishes`). 0 axioms.
[^8]: `euler_growth_is_expt_process` in `ProcessODEStability.v`: the factor $(1+s/(k{+}1))^{k+1}$ *is* the stage $\texttt{expt\_process} s k$ from `ProcessExpProcess.v`—by the definition of this process. 0 axioms. For $s = Lt$ this is $(1+Lt/n)^n$. Content is given to the identity by theorems: substituting the step $h = t/n$ into the divergence estimate is `euler_divergence_expt` (`ProcessGronwallInequality.v`): the divergence at the moment $t$ is no greater than a stage of the ladder multiplied by $\lvert\Delta_0\rvert$; the stages do not decrease (`expt_monotone`) and are bounded by a number, one for all (`expt_bounded`; both in `ProcessExpLadder.v`), so the divergence at the moment $t$ is estimated independently of the number of steps (`euler_divergence_uniform`); the ladder of factors is a Cauchy process with an explicit modulus (`expt_process_is_Cauchy`, `expt_modulus`); for $s = 1$ it coincides with the $e$-process (`expt_at_one`). 0 axioms.
[^9]: The header labels directly: Rules—Lipschitz $\Rightarrow$ $\lvert\Delta_{n+1}\rvert\le(1+Lh)\lvert\Delta_n\rvert$ $\Rightarrow$ $\lvert\Delta_n\rvert\le(1+Lh)^n\lvert\Delta_0\rvert$; Roles—$\lvert\Delta_n\rvert$ is the role-divergence, $(1+Lh)^n$ the role-of-growth, $e^{Lt}$ the role-limit; Elements—rational $\lvert\Delta_n\rvert$, $(1+Lh)^n$, finite $n$.

---

Part: [[08 Ordinary Differential Equations|Part VIII. Ordinary Differential Equations]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/08 Ordinary Differential Equations/03 Picard Lindelof Contraction on Function Space|Chapter 3. Picard–Lindelöf: A Contraction Operator on a Function Space]] · [[math/Volume/08 Ordinary Differential Equations/05 Exponential Linear Equations Applications|Chapter 5. The Exponential, Linear Equations, Applications]] →
