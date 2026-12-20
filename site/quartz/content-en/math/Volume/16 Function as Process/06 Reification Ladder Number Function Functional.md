---
title: "Chapter 6. The Reification Ladder: Number → Function → Functional"
lang: en
translationOf: "math/Том Математика/16 Функция как процесс/06 Лестница реификации число → функция → функционал.md"
sourceBlob: 872e9bc880849fc1237d7f0d9a397bc188ae45f6
translated: 2026-12-16
status: draft
---

## The Ladder Climbed in Five Chapters

This part has built *one ladder* rather than proved five separate results. Let us gather its rungs into one ascent.

- **16.1.** The function is *reified* as a process—the coefficient process $\texttt{FPS} = ℕ\toℚ$. And the boundary shows through at once: a polynomial has finitely many nonzero coefficients, its tail breaks off (Element); a nonpolynomial series is a coefficient process without a zero tail (role-limit).
- **16.2.** On this carrier, a full calculus: the convolution ring, the derivative, Leibniz, powers.
- **16.3.** Composition and the chain rule give the *formal heart* $E\circ L = \texttt{geom}$, $e^{-\ln(1-x)} = 1/(1-x)$—as the recurrence $c_n = 1$, with 0 axioms.
- **16.4.** The real exponential of a process, $\exp_{ℝ}$: the group homomorphism and injectivity.
- **16.5.** The bridge $\mathrm{eval}$ and Tannery’s theorem close the functional equation $L(x)+L(y) \sim L(x\oplus y)$, $x\oplus y = x+y-xy$.

Each rung rests on the previous one; together they form a single ascent from the reification of the function to a genuine functional equation over number-processes. A caveat about the word: in this part “function” means above all a function reified as a formal power series (a coefficient process). Beyond series a first step has been made—uniformly continuous functions with rational values at rational points (below, “The Third Rung”); a general function in Bishop’s sense—approximations with a modulus of continuity—remains a horizon.

| chapter | rung | tier |
|---|---|---|
| 16.1 | function $=$ coefficient process; boundary finite/infinite support | 0 axioms |
| 16.2 | calculus of process functions (convolution ring, derivative) | 0 axioms |
| 16.3 | composition $+$ formal heart $E\circ L$ | 0 axioms |
| 16.4 | real $\exp_{ℝ}$ (Mertens, homomorphism, injectivity) | 0 axioms |
| 16.5 | bridge $\mathrm{eval}$ $+$ Tannery $\to$ closure of the $\ln$-equation | 0 axioms |
| 16.6 | ladder number $\to$ function $\to$ functional (synthesis) | observation |

## One Boundary, Raised by a Rung

The organizing boundary of the whole Volume is Element / role-limit, the boundary of *finitization*. At the level of *numbers* (Parts IV–V) it reads as follows: the rational is a process *equal* to a finite datum, a fraction; the irrational is a process equal to no fraction. This is the frontier between Element (equal to a finite datum) and role-limit (not equal to a finite datum).

Part XVI shows: *the same boundary*, one rung higher. Among functions the Element is the *polynomial*: the coefficient process is equal to a finite list, the tail $\equiv 0$; the role-limit relative to the polynomial layer is the *nonpolynomial* series: a coefficient process without a zero tail. The cut is single; each level has its own equality: series are compared coefficient by coefficient, numbers in the limit. Therefore for a series the breaking off is seen on the process itself, and for a number only through equality with a fraction (§ 16.1.4). Transcendental functions are a finer sublayer of the infinite side: the geometric $1/(1-x)$ is already nonpolynomial but *rational*; the exponential and the logarithm satisfy no equation with polynomial coefficients. The witnesses are explicit and *0-axiom*: neither the geometric function, nor the exponential, nor the logarithm is a polynomial, and the predicate “to be a polynomial” catches exactly the breaking-off tail.[^1]

The level of this is—honestly—*synthesis and observation*, *not a new theorem*: the same status as thesis H1, raised by a rung. The value is ontological: the finitization boundary is a *structural feature* of mathematics-as-process, recurring at every level of the hierarchy of objects, not a fact about numbers.

## Why Reification Removes Walls

A methodological reading. Twice in this part a “wall” turned out to be a rung.

*The formal heart $E\circ L$* (16.3): the obstruction was an *object that had not been built*—a function taken as a ready thing rather than as a process—not a theorem that could not be proved. Reified as a coefficient process, the identity $e^{-\ln(1-x)} = 1/(1-x)$ became the simple recurrence $c_n = 1$, with 0 axioms.

*The horizon of $\ln$-multiplication* (16.5) closed exactly when the exponential became a real *operator* on processes and $\mathrm{eval}$ carried the formal identity over to the other side.

The law here is P4 (Finite Actuality): a process is *potential*, it is never a completed whole. A “wall” between objects is often a category mistake: a process taken for a closed object. Reify the object as a process—and the wall becomes a step. That is why the program advances by *reification*, not by force.

## The Third Rung: The Functional

The ladder has a visible next rung. A *functional* is a map that takes a function and returns a number. Such is already the definite integral of Part V: from a function with a modulus of continuity it gives a number-process; the function in it is still an external map.[^3] And $\mathrm{eval}$ (16.5) takes the process function itself—a coefficient process that has a value at the point—and returns a number, a Cauchy process. Hence $\mathrm{eval}$ is the *first functional on process functions*, the third rung of the ladder

$$
\text{number} \;\to\; \text{function} \;\to\; \text{functional},
$$

where each rung reifies the next object as a process (or as a process-respecting map). *Number*: a real is a process $ℕ\toℚ$. *Function*: a function is a coefficient process. *Functional*: $\mathrm{eval}$ is a map functions $\to$ numbers, consistent with the process structure.

On this rung the first steps have been made.[^4]

*The boundary on functionals.* A functional on series with coefficients $|a_n|\le 1$ is an Element when it is equal to a finite weighted sum of coefficients. Such are the value at zero and the $k$-th coefficient. The value of a series at a point $x_0$ and the integral from zero to $x_0$ with $0<|x_0|<1$ are equal to no such sum: the boundary runs along the same question as for numbers and functions.

*Functions beyond series.* A record of a function uniformly continuous on an interval, with a modulus of continuity, has been introduced. Its values at rational points are rational; the exponential and the root therefore do not fall under it. The function $|x-\tfrac12|$ falls under it, and on $[0,1]$ it is not the sum of a power series with the bound $|a_n|\le BR^n$, $R<1$. Every function of this record on $[0,1]$ is approximated by the Bernstein polynomials uniformly at rational points—the Weierstrass theorem in Bernstein’s proof.

*Functionals on such functions.* For linear bounded functionals the sum, the value at a point, and the integral over $[0,1]$ are defined; the values of a functional on the Bernstein polynomials converge to its value on the function. The integral of the sum of a power series over $[0,x]$ equals the value of its formal antiderivative—for series whose sum at rational points is rational.

The general rung remains a *horizon*: the Bishop form of an arbitrary function—a sequence of approximations with a modulus of continuity, which takes in the exponential and the root; functionals on such functions and their calculus. They are named here as the next ascent of the system—not as something done.

## The Part as One System; Its Place in the Volume

| component of the Part | role in the system | E/R/R layer |
|---|---|---|
| coefficients, partial sums, finite blocks (stage $n$) | bearers, finite | Element (P4) |
| function-as-process (FPS) | reified object | Role |
| $\exp_{ℝ}$ (operator), $\mathrm{eval}$ (bridge functional) | carry the structure across | Role / Rule |
| boundary finite/infinite support | witness diagnostics | Rule, 0 ax |
| Mertens, Tannery | analytic rules of transfer | Rule, 0 ax |

**The tier of the whole Part, honestly.** The whole Part has *0 axioms*: both the formal layer of Chapters 16.1–16.3 and the analytic layer of Chapters 16.4–16.5 (the real $\exp_{ℝ}$, the bridge $\mathrm{eval}$, the closure of the equation). The analytic layer does without the Law of Excluded Middle, because every series in it has an explicit estimate of the tail. On L3 stands only the general statement about an increasing bounded sequence, and the Part does not use it.[^2]

**Place in the Volume.** Part XV studied computation and the finitization boundary; Part XVI is this same boundary *one rung higher*, among functions. The thread to H1 and to the general thesis of the Volume: the Element / role-limit boundary is the *backbone* of process mathematics, not a local observation about one class of objects. Next, Part XVII turns to the discrete—as the next synthesis after the functional layer.

**Conclusion.** The reification program now has two rungs climbed—*number* (IV–V) and *function* (XVI)—and a third in view. This is the ontological backbone of the whole enterprise: mathematics done as processes, where the former walls between completed objects show through as *rungs* of a single ladder—and the next step arises where the next object is reified as a process.

---

[^1]: `src/FormalPowerSeries.v` (37 `Qed`): `geom_not_polynomial`, `exp_fps_not_polynomial` (direct witnesses of the role-limit), `is_polynomial` (breaking-off tail $=$ Element). `src/algebra/FormalSeriesLayers.v` (42 `Qed`): `log1m_never_ends`, `geom_is_rational`, `exp_not_algebraic`, `log1m_not_algebraic`. `src/algebra/FormalSeriesStrictHierarchyAndInversion.v` (57 `Qed`): `catalan_is_algebraic`, `catalan_not_rational`, `four_layers_strict_hierarchy` ($\mathrm{Poly}\subsetneq\mathrm{Rat}\subsetneq\mathrm{Alg}\subsetneq\mathrm{FPS}$). `src/analysis/ElementByEquality.v` (12 `Qed`): `element_by_equality`. All are “Closed under the global context,” **0 axioms**.
[^2]: In summary, machine-checked across Chapters 16.1–16.6: the formal layer (`FormalPowerSeries.v` 37 `Qed`, `FormalSeriesRing.v` 49 `Qed`, `FormalSeriesLayers.v` 42 `Qed`, `FormalSeriesStrictHierarchyAndInversion.v` 57 `Qed`) and the analytic layer (`ProcessExp.v` 21 `Qed`, `FPSEval.v` 35 `Qed`, `Tannery.v` 4 `Qed`, `LnMulComposition.v` 5 `Qed`, `LnMulReduction.v` 9 `Qed`, `LnMulClosed.v` 11 `Qed`, `SeriesEvaluation.v` 36 `Qed`, `ExponentialPositive.v` 8 `Qed`, `RealLogarithmAndExpSurjectivity.v` 44 `Qed`, `BishopFunctionAndWeierstrass.v` 57 `Qed`, `ProcessFunctionals.v` 40 `Qed`)—`Print Assumptions` gives “Closed under the global context” (**0 axioms**). On `classic` stand `q_inc_bounded_cauchy` from `src/MonotoneConvergence.v` (15 `Qed`) and what is derived from it; in the files of the Part these are `partial_sum_nonneg_bound`, `conv_cauchy`, `partial_sum_abs_cauchy`, and `mertens_cauchy_product`.
[^3]: `ucont_riemann_integrable` in `src/process/ProcessRiemannComplete.v` (40 `Qed`, Chapter 5.5): for a function uniformly continuous on $[a,b]$ the Riemann sums form a Cauchy process (**0 axioms**).
[^4]: `src/analysis/ProcessFunctionals.v` (40 `Qed`, **0 axioms**): `is_element_functional`, `delta0_is_element_functional`, `coeff_functional_is_element`, `eval_functional_element_iff_zero`, `integ_functional_element_iff_zero`—the boundary on functionals over series with $|a_n|\le 1$; the record `ProcessFunctional`, `pf_plus`, `pf_eval_at`, `pf_riemann_01`, `pf_bernstein_convergence_0ax`, `riemann_bernstein_quadrature_convergence_0ax`—functionals on the functions of the record `BishopFun`; `termwise_integration_power_series_0ax`—the integral of the sum of a series under the bound $|a_n|\le BR^n$, $Rx<1$, and with a rational sum at the rational points of the interval $[0,x]$. `src/analysis/BishopFunctionAndWeierstrass.v` (57 `Qed`, **0 axioms**): the record `BishopFun`—a function $ℚ\toℚ$ with a modulus of continuity on an interval, `bf_eval` (the value on a process), `bf_bounded`; `abs_half_not_differentiable_at_half`, `abs_half_not_power_series_on_unit_interval`; `bernstein_partition_of_unity_all`, `bernstein_first_moment_all`, `bernstein_variance_identity_all`, `bernstein_fps_is_polynomial`, `bernstein_weierstrass_uniform_0ax`. Earlier the Bernstein identities were proved in `src/analysis/StoneWeierstrass.v` (24 `Qed`) for degrees 1 and 2.

---

Part: [[16 Function as Process|Part XVI. Function as Process]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/16 Function as Process/05 Analytic Bridge Eval and Tannery Theorem Closing the Logarithm Equation|Chapter 5. The Analytic Bridge eval and Tannery’s Theorem: Closing the Logarithm Equation]] · [[math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting|Chapter 1. Combinatorics: Process Counting—Part XVII]] →
