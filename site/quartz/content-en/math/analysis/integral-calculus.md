---
title: "Integral Calculus"
description: "Analysis › Integral Calculus: The integral as a process of accumulation; Properties of the integral; Integrability as a Cauchy property; Computational examples; The fundamental theorem of calculus; Integration by parts; The antiderivative and change of variables; The duality of derivative and integral; weak derivatives; Multiple integrals: Fubini's theorem."
translationOf: "math/analysis/integral-calculus.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/analysis/index|Analysis]]: 9 subtopics. The text is assembled from sections of chapters 5.5, 5.6 and 5.7 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-integral-as-a-process-of-accumulation" data-router-ignore data-no-popover="true">The integral as a process of accumulation</a><a href="#properties-of-the-integral" data-router-ignore data-no-popover="true">Properties of the integral</a><a href="#integrability-as-a-cauchy-property" data-router-ignore data-no-popover="true">Integrability as a Cauchy property</a><a href="#computational-examples" data-router-ignore data-no-popover="true">Computational examples</a><a href="#the-fundamental-theorem-of-calculus" data-router-ignore data-no-popover="true">The fundamental theorem of calculus</a><a href="#integration-by-parts" data-router-ignore data-no-popover="true">Integration by parts</a><a href="#the-antiderivative-and-change-of-variables" data-router-ignore data-no-popover="true">The antiderivative and change of variables</a><a href="#the-duality-of-derivative-and-integral-weak-derivatives" data-router-ignore data-no-popover="true">The duality of derivative and integral; weak derivatives</a><a href="#multiple-integrals-fubinis-theorem" data-router-ignore data-no-popover="true">Multiple integrals: Fubini's theorem</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The integral as a process of accumulation

### The Integral as a Process of Accumulation

*From the volume — [chapter 5.5, this section](<math/Volume/05 Topology and Analysis of Processes/05 Integral.md#the-integral-as-a-process-of-accumulation>).*

#### What the Previous Chapters Built

Part V builds analysis layer by layer. Chapter 5.1 introduced distance; 5.2, topology and compactness; 5.3, continuity; 5.4, the derivative: the division-free criterion $o(h)$, the derivative-process `deriv_process`, and the grid mean value theorem via walk points. The integral is the next layer, and it is dual to the derivative: there we measured the rate of change, here we measure an accumulated quantity—the area under the graph.

The connection with the previous chapter is direct and technical. The Riemann sum by which the integral is built is defined on the same *walk points* as the mean value theorem of § 5.4: the grid $x, x+s, x+2s,…$ sets the nodes at which the values of the function are taken. That is, the chapter on the integral stands directly on the grid built by the chapter on the derivative. And the uniform differentiability `udiff_on` of § 5.4 will turn out to be exactly the condition under which the sums of the derivative converge to the increment of the function.

#### Area and the Limit as a Problem

Classically the integral is the limit of Riemann sums as the partition is refined:

$$
\int_a^b f \;=\; \lim_{\text{partition}\to 0} \sum_i f(x_i) \Delta x_i.
$$

As with the derivative, it is worth understanding precisely what *constitutes* the difficulty here and what does not.

A *finite* Riemann sum constitutes no difficulty. If the grid is fixed—say, $n$ equal intervals—then $\sum_i
f(x_i) \Delta x_i$ is a finite sum of products of rational numbers, that is, a rational number computed exactly. It needs no limit at all.

The difficulty lies in the limit. First, $\lim$ under refinement is a completed object, and under $P4$ there are no completed limits. Second, “a partition as fine as one likes” refers to a potential infinity of levels of refinement. What is needed is a formulation in which the limit of the sums does *not* stand in the place of the primary definition—exactly as with the derivative, where the limit of the quotient was not primary.

#### The Finite Riemann Sum on a Grid

The first layer of the integral is a *finite* sum. On a uniform grid of walk points with step `step`, the left Riemann sum is defined by recursion on the number of nodes:

```coq
Fixpoint riemann_sum (f : Q -> Q) (a step : Q) (n : nat) : Q :=
  match n with
  | O => 0
  | S n' => f (walk_point a step n') * step + riemann_sum f a step n'
  end.
```

That is, $\texttt{riemann\_sum} f a \texttt{step} n = \sum_{k=0}^{n-1}
f(\texttt{walk\_point} a \texttt{step} k)\cdot\texttt{step}$—the sum of the areas of $n$ rectangles with height $f$ at a node and width `step`. At each fixed $n$ this is a rational number, exact, with no approximation whatsoever.

Let us note the level of the type (the Part V safeguard): $f:ℚ\toℚ$, and the sum is a rational number. And at once a warning about names (safeguard C4). The repository has *three different* definitions named `riemann_sum`: this one, the main one, from `RiemannIntegration.v` (the left sum over `walk_point`); a separate `riemann_sum_01` on the interval $[0,1]$ in `ProcessIntegration.v`; and one more, a demonstration one, in `ProcessAnalysis.v`. The names coincide, the definitions differ; below, by `riemann_sum` we always mean the first, and we will turn to the other two separately in § 5.7, naming the file each time.

#### The Integral-Process: `integral_process`

The second layer is a *process*. To obtain the integral, the finite sum has to be refined. Let us fix a sequence of ever finer grids: at level $n$ we take $n+1$ subintervals with the step

$$
\texttt{integral\_step}\;a\;b\;n \;=\; \frac{b-a}{n+1}
$$

and compute the Riemann sum on this grid. We obtain a process—at level $n$, a rational number:

```coq
Definition integral_step (a b : Q) (n : nat) : Q :=
  (b - a) / inject_Z (Z.of_nat (S n)).

Definition integral_process (f : Q -> Q) (a b : Q) : RealProcess :=
  fun n => riemann_sum f a (integral_step a b n) (S n).
```

Under $P4$ the integral is conceived as the process itself of rational approximations of the area, not as the limit of this process—exactly as in § 5.4 the derivative was a process of approximations of the slope. The step is positive for $a<b$ (`integral_step_pos`), and refinement works: `integral_step_vanishes` states that for every $\delta>0$ there is a level $N$ with a step smaller than $\delta$ (through the Archimedean lemma `nat_above_Q` from § 5.4). The type of the process is `RealProcess`, that is, $ℕ\toℚ$.

The same *safeguard* is needed here as for the derivative-process in § 5.4. The process `integral_process` $f a b$ is defined for *any* function $f:ℚ\toℚ$—but its existence alone does *not* yet make $f$ integrable. `integral_process` is the canonical *candidate*, a representative of the integral; its analytic legitimacy requires the process of sums to *converge* (to have the Cauchy property). For constants this is seen at once (§ 5.2.1); for broader classes of functions the Cauchy property is assembled from grid estimates and the grid form of the fundamental theorem (§ 5.5). The theorem `integral_is_process_construction`, which presents the process of sums as a construction, is *not* a theorem of integrability, and the one should not be passed off as the other.

#### E/R/R Analysis: The Integral as a System

The integral is a system, and the E/R/R methodology (Part I) applies to it. The analysis unfolds the labeling from the headers of the supporting files: *elements—partial Riemann sums; role—a Cauchy process converging to the value of the integral; rules—linearity, monotonicity, nonnegativity*.[^1] We conduct the analysis in the ontological order Rules $\to$ Roles $\to$ Elements. The caveat on status is the same as in Chapters 5.1–5.4: we are dealing with functions $ℚ \to ℚ$, not with an integral on quotient classes; the “system” is a substantive ontological interpretation, not an object `System` $L$.

*Rules* (the law $L5$). The constitution of the integral is *accumulation*: the Riemann sum on the walk grid (§ 5.1.3) plus refinement (`integral_process`, § 5.1.4). Adjoining it is a concrete layer—linearity (§ 5.3), monotonicity and *nonnegativity* (§ 5.4): it is precisely these order rules that make the integral the foundation of measure. The legitimacy of the process as an integral is given by one more rule-condition—*integrability* as the Cauchy property of the process of sums (through grid-FTC, § 5.5). An honest boundary: the core has no separate predicate of integrability; the Cauchy property is assembled from grid estimates for a particular class of functions (§ 5.5.3).

*Roles—the significance of positions* (the law $L4$). The central role is the *accumulated quantity*, the area under the graph, which integration assigns to a function on an interval. The computational side of the role is carried by the *process* of Riemann sums—a Cauchy process converging to the value of the integral (this is how the role is named in the file header). In the exact step line the same role appears as *integration* and the $L^1$-*norm* (§ 5.2.3). By $L4$ the role is grounded: the area is structurally given by a sum of values with widths as weights, not from outside.

*Elements—the bearers* (the law $L1$ and the principle $P4$). The elements are integrand functions $ℚ \to ℚ$ and *partial Riemann sums* $\texttt{RS}_n$ (and in the step line, records `Step`). By $L1$ each sum is identical to itself. By $P4$ the bearers are finite at each level: $\texttt{RS}_n$ is a finite sum of rationals, exact and surveyable; the integral is actual as a process of accumulation, and there is no completed limit of the sums.

Let us gather the analysis into a table.

| Component | What it determines | E/R/R |
|---|---|---|
| functions $ℚ \to ℚ$; sums $\texttt{RS}_n$; `Step` records | bearers | Element |
| area; the process converging to the value of the integral | roles | Role |
| the Riemann sum on the grid $+$ refinement | constitution as accumulation | Rule (constr.) |
| linearity, monotonicity, nonnegativity | order rules | Rule (constr.) |
| integrability $=$ the Cauchy property (grid-FTC) | condition of legitimacy | Rule |
| the laws $L1$–$L5$ | universal layer | Rule (univ.) |

*Well-formedness.* The labeling is unambiguous: functions and sums are elements, the area is a role, accumulation and the order laws are rules. There is no self-reference: the sum works *on* the values of the function and stands above them—by $L5$ the operation stands above its operands. The two constructions—the exact step line and the process of Riemann sums—are two agreed representations of one role-integral (§ 5.2.5); they do not compete. The integral is well-formed.

 The analysis clarifies the place of the integral in Part V. It is *dual* to the derivative (§ 5.4): both systems have one role pattern—a process converging to a value (the slope there, the area here)—and dual rules (differentiation versus accumulation); the fundamental theorem (Chapter 5.6) will link the two processes into one. Nonnegativity is the rule by which the integral becomes a *positive functional*, the foundation of measure (Part VI). And the two constructions, the exact and the process one, are two intensional representations of one integral—the same multiplicity of representations ($P3$) as with the three levels of the intermediate value theorem in Chapter 5.3. The same analysis also sets the pattern for Part V: every analytic concept is read as a system with its own E/R/R structure.

#### The Plan of the Chapter

From here the chapter proceeds as follows. § 5.2: the integral of simple functions—the constant, the width of the grid, exact step functions. § 5.3: linearity. § 5.4: monotonicity and nonnegativity. § 5.5: estimates and convergence—integrability as the Cauchy property of the process of sums. § 5.6: the boundary of the chapter—what the integral prepares for the fundamental theorem of calculus (the telescope, grid-FTC as a bridge, a brief survey of the rules that Chapter 5.6 will unfold). § 5.7: computational examples. § 5.8: the summary.

The supporting files have two anchors: `RiemannIntegration.v`, the core of finite Riemann sums, and `ProcessIntegral.v`, the process built from these sums. Additional layers: `StepIntegral.v` (the exact integral of piecewise constant functions) and demonstration files with examples; `IntegralApplications.v`, with the rules of the integral, we will only name in § 5.6, leaving its analysis to Chapter 5.6. The caveat on the status of axioms—with the important case of `ProcessArithmetic.v`, where the header diverges from the fact—the chapter gives in § 5.8.

### The Integral of Simple Functions

*From the volume — [chapter 5.5, this section](<math/Volume/05 Topology and Analysis of Processes/05 Integral.md#the-integral-of-simple-functions>).*

#### The Integral of a Constant

Let us test the definition on the simplest case—a constant function. Formally, the lemma `integral_process_const` states an equivalence of processes:

$$
\texttt{integral\_process}\;(\lambda_. c)\;a\;b
\;\sim\;
\texttt{const\_process}\;\bigl(c\cdot(b-a)\bigr),
$$

that is, the process of the integral of the constant $c$ is equivalent to the constant process with value $c\cdot(b-a)$. It is worth stating precisely: the result is expressed through the equivalence of processes (`process_equiv`), although the proof shows even a *pointwise zero* gap at each level. Indeed, at level $n$ the Riemann sum of the constant is $c\cdot(n+1)\cdot\texttt{step}$ (by `riemann_sum_const`), and the product $(n+1)\cdot\texttt{step}$ equals exactly $b-a$ (by `grid_width_eq`); therefore the difference from $c\cdot(b-a)$ is zero at every $n$, and not only in the limit.

In substance this is the familiar area under a horizontal line: height $c$ times width $b-a$, exactly and at once. And this is the only class where integrability in the sense of § 5.1.4 is visible immediately—without any grid estimates: the process is already constant.

#### The Width of the Grid

The fact on which the previous subsection relied deserves a line of its own. The integral of the unit function is the total width of the grid:

$$
\texttt{riemann\_sum}\;(\lambda_. 1)\;a\;\texttt{step}\;n
\;=\; n\cdot\texttt{step}
$$

(the lemma `riemann_sum_width`), and on a grid of $n+1$ subintervals with step $(b-a)/(n+1)$ this gives exactly $b-a$ (`grid_width_eq`). That is, the total width of the grid is exactly equal to the length of the interval, *independently* of the level of refinement. This is the “normalization” on which all the estimates of § 5.4 and § 5.5 later rest: however many rectangles we take, their total width is one and the same.

#### The Exact Integral of Piecewise Constant Functions: Step Functions

There is also an entirely different construction of the integral, requiring neither a grid nor refinement—the integral of *piecewise constant* functions. It lives in the file `StepIntegral.v`. A step function is a finite sum $f=\sum_i c_i\cdot\chi_{[a_i,b_i]}$; in the code its element is given by a record with a value field and two endpoints:

```coq
Record Step := mkStep {
  step_val : Q;
  step_left : Q;
  step_right : Q;
  step_valid : step_left <= step_right
}.

Definition step_integral (s : Step) : Q :=
  step_val s * (step_right s - step_left s).
```

The integral of a step function, `step_fun_integral`, is the sum $\sum_i c_i (b_i-a_i)$ over a finite list of steps. It is an *exact* rational number, with no limit or refinement at all: a finite sum over a finite list. The examples from the file are direct: the integral of the constant $c$ on the interval is $c$ (`integral_constant`); the integral of the indicator $\chi_{[0,1/2]}$ is $1/2$; the integral of the function “$2$ on $[0,1/2]$ and $3$ on $[1/2,1]$” is $5/2$ (`integral_two_step`).

Let us name the role precisely (safeguards C1 and C4). This is an *exact* construction—neither a process nor a grid limit; and it uses its own record `Step`, separate from the Riemann sums—a parallel line. The file header calls it a “P4-compatible measure theory: integration first, measure derived” and “the foundation of Bishop–Cheng measure theory.” This is worth speaking of as a *bridge*, not as a built measure: step functions are the foundation of a future measure; the integration of piecewise constant functions is already built, but general measure itself and the $L^1$ completion are the subject of the following parts. Here we only note the exact line and do not mix it with the process.

#### Two Constructions of the Integral

So we have two constructions before us. Step functions give an *exact* integral where the function is piecewise constant: a finite sum, without approximation. Riemann sums give a *process* of approximations for an arbitrary $ℚ$-function: a grid being refined.

The connection between them is simple and instructive. The Riemann sum at level $n$ is exactly the integral of a step function approximating $f$ on the grid: each rectangle of the sum is a step of constant height. That is, the process `integral_process` is a sequence of exact integrals of ever denser step approximations of the function $f$. The exact line and the process line are two sides of one thing rather than rivals: at each level the process *is* an exact step integral, and the integral of $f$ itself is the process of these exact values. In the analysis of § 5.1.5 these are two representations of one role-integral: the exact one (step) and the process one (Riemann sums).

Let us add a caveat on the status of this connection (an honest remark). In the repository it is set out as a *mathematical reading*, not as a proved lemma: the supporting files of the chapter have no separate theorem identifying `riemann_sum` with the `step_fun_integral` of a specially built step function, and `StepIntegral.v` and `RiemannIntegration.v` exist as two parallel lines (one over lists of `Step`, the other over `walk_point` grids). Such a lemma would be a natural future bridge between them. We will return to the convergence of the process of sums in § 5.5.

**Formalization of the subtopic:** [[math/db/src/analysis/StepIntegral.v.md|StepIntegral.v]] · [[math/db/src/IntegralApplications.v.md|IntegralApplications.v]] · [[math/db/src/MeanValueTheorem.v.md|MeanValueTheorem.v]] · [[math/db/src/process/ProcessAnalysis.v.md|ProcessAnalysis.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessDerivative.v.md|ProcessDerivative.v]] · [[math/db/src/process/ProcessFTC.v.md|ProcessFTC.v]] · [[math/db/src/process/ProcessIntegral.v.md|ProcessIntegral.v]] · [[math/db/src/process/ProcessMCT.v.md|ProcessMCT.v]] · [[math/db/src/RiemannIntegration.v.md|RiemannIntegration.v]] · [[math/db/src/stdlib/ProcessIntegration.v.md|ProcessIntegration.v]] · and 1 more in the [[math/db/integral-calculus|formalization database]]

## Properties of the integral

### The Linearity of the Integral

*From the volume — [chapter 5.5, this section](<math/Volume/05 Topology and Analysis of Processes/05 Integral.md#the-linearity-of-the-integral>).*

#### Additivity and the Scalar

The first substantive property of the integral is linearity. At the level of the finite Riemann sum these are two identities, true on *every* grid. A sum of functions gives a sum of sums:

$$
\texttt{riemann\_sum}\;(\lambda x. f x + g x)\;a\;\texttt{step}\;n
\;=\;
\texttt{riemann\_sum}\;f\;a\;\texttt{step}\;n
+ \texttt{riemann\_sum}\;g\;a\;\texttt{step}\;n
$$

(the lemma `riemann_sum_add`); a scalar multiple can be pulled out: $\texttt{riemann\_sum} (\lambda x. c\cdot f x) = c\cdot
\texttt{riemann\_sum} f$ (the lemma `riemann_sum_scale`). Both are proved by a short induction on the number of nodes: at each step a ring identity for rational numbers does the work.

At the level of the process these identities are lifted verbatim: `integral_process_add` and `integral_process_scale` give additivity and homogeneity pointwise at each level, and `integral_linearity_process` joins them into one: $\int(c\cdot f + g) = c\cdot\int f + \int g$. Safeguard C1: on the finite sum this is an *exact* identity; on the process, a pointwise equality at each level. In substance the integral is linear for the same reason that a sum is linear: the Riemann sum is a linear combination of the values of the function with widths as weights.

#### The Difference

The difference is derived from the sum and the scalar rather than proved anew. The lemma `riemann_sum_negate_fn` gives $\texttt{RS}(-f) =
-\texttt{RS}(f)$, and `riemann_sum_sub` gives $\texttt{RS}(f-g) =
\texttt{RS}(f) - \texttt{RS}(g)$. Both are obtained by rewriting through `riemann_sum_ext`—the extensionality lemma: if $f$ and $g$ coincide at the nodes of the grid, their Riemann sums are equal. This is the same economy of means as with the difference rule of the derivative in § 5.4: each next identity is set on top of those already proved. Safeguard C4, on sources: `riemann_sum_sub` and `riemann_sum_negate_fn` belong to the FTC layer of the repository—the file `analysis/FTC.v`; the extensionality lemma `riemann_sum_ext` lives in `IntegralApplications.v`. What matters for the chapter in substance is this: the difference is derived from additivity and scaling rather than proved anew.

#### What the Linearity of the Integral Means

Linearity reflects the fact that the Riemann sum is a linear combination of the values of the integrand; it is no accident. And it is *dual* to the linearity of the derivative from § 5.4: differentiation carried linear operations on functions into linear operations on slopes, integration carries them into linear operations on areas. Both operations of analysis are linear, and the fundamental theorem (Chapter 5.6) will link them into one. For now this is the first bridge forward: that the integral and the derivative behave alike with respect to addition and the scalar is a sign of their coming kinship, not a coincidence. In the terms of § 5.1.5 this is an E/R/R duality: the integral and the derivative share a role pattern (a process converging to a value) under dual rules.

### Monotonicity and Nonnegativity

*From the volume — [chapter 5.5, this section](<math/Volume/05 Topology and Analysis of Processes/05 Integral.md#monotonicity-and-nonnegativity>).*

#### Monotonicity

The integral preserves order. The lemma `riemann_sum_monotone` states: if $f\le g$ at all nodes of the grid and the step is nonnegative, then $\texttt{riemann\_sum} f \le \texttt{riemann\_sum} g$. At the level of the process this is `integral_monotone`: from $f\le g$ on the grid follows $\texttt{integral\_process} f \le \texttt{integral\_process} g$ pointwise. The proof is induction on the number of nodes: at each step $f(x_k)\cdot\texttt{step}\le g(x_k)\cdot\texttt{step}$, since the factor `step` is nonnegative. Safeguard C1: on the finite sum, an exact inequality; on the process, a pointwise one. In substance: a larger integrand covers a larger area.

#### Nonnegativity

A special case of monotonicity is the key property of the whole of Part V. The lemma `riemann_sum_nonneg`: if $f\ge 0$ at all nodes of the grid and the step is nonnegative, then $\texttt{riemann\_sum} f\ge 0$. This is *structural nonnegativity*: the integral of a nonnegative function is nonnegative. It follows from monotonicity with $g=f$, $f=0$, or is proved by direct induction.

In substance the property is simple: the area under a nonnegative graph is nonnegative. But it is precisely the basis for the integral’s defining a *measure*: a positive linear functional taking nonnegative functions to nonnegative numbers. This is a bridge to Part VI, where general measure will grow out of the integral of piecewise constant functions. Nonnegativity here is the order law for the sake of which the integral is fit to be the foundation of measure at all, not a technical detail. In the analysis of § 5.1.5, nonnegativity is the rule (Rule) by which the integral is a positive functional.

#### The Nonnegativity of the Norm of Step Functions

The same nonnegativity also shows itself in the exact step line. The $L^1$-norm of a step function is defined as the integral of its absolute value, $\lVert f\rVert_1 = I(|f|)$, and the lemma `norm_nonneg` states $\lVert f\rVert_1\ge 0$. Together with `step_integral_nonneg` (the integral of a nonnegative step is nonnegative) this shows: the law of nonnegativity is one for both lines—the process-grid line (`riemann_sum_nonneg`) and the exact step line (`norm_nonneg`). One and the same order law of the integral shows itself twice, on two different constructions—as befits a fundamental property.

#### Upper and Lower Estimates

Order also gives quantitative estimates. The lemma `riemann_sum_abs_bound`: if $|f|\le M$ at the nodes, then $|\texttt{riemann\_sum} f a \texttt{step} n|\le M\cdot
n\cdot\texttt{step}$. The lemma `riemann_sum_global_bound`: for $\mathrm{lo}\le f\le \mathrm{hi}$ at the nodes, the sum of $n$ terms is squeezed between $\mathrm{lo}\cdot n\cdot\texttt{step}$ and $\mathrm{hi}\cdot
n\cdot\texttt{step}$. These are estimates of an arbitrary finite sum with $n$ subintervals. In the integral process at level $n$ the number of subintervals equals $S n$ (that is, $n+1$), and the normalization is this: $(S n)\cdot\texttt{integral\_step} a b n = b-a$ (`grid_width_eq`). Substituting, we obtain for the finite sum of the process $\texttt{RS}_n$:

$$
|\texttt{RS}_n(f)| \le M\cdot(b-a),
\quad
\mathrm{lo}\cdot(b-a) \le \texttt{RS}_n(f) \le \mathrm{hi}\cdot(b-a).
$$

They are worth formulating *exactly so*—as estimates of the *finite sum* $\texttt{RS}_n$, theorems about a particular level, not about the limiting integral. As estimates of the integral—$|\int f|\le M\cdot(b-a)$ and so on—they are read *after* the process of sums has been accepted as the integral’s representative in the Cauchy sense (§ 5.1.4, § 5.5). Safeguard C1: the estimates on the finite sum are exact and unconditional; the integral reading is secondary and conditional. These estimates prepare the convergence estimate of § 5.5.

**Formalization of the subtopic:** [[math/db/src/analysis/FTC.v.md|FTC.v]] · [[math/db/src/analysis/StepIntegral.v.md|StepIntegral.v]] · [[math/db/src/IntegralApplications.v.md|IntegralApplications.v]] · [[math/db/src/process/ProcessIntegral.v.md|ProcessIntegral.v]] · [[math/db/src/RiemannIntegration.v.md|RiemannIntegration.v]]

## Integrability as a Cauchy property

### Convergence: Integrability as the Cauchy Property

*From the volume — [chapter 5.5, this section](<math/Volume/05 Topology and Analysis of Processes/05 Integral.md#convergence-integrability-as-the-cauchy-property>).*

#### The Telescope and the Connection with the Derivative

To understand when the process of sums converges, let us begin with a construction that connects the sums with the increment of the function—the telescoping sum. Let us define $\texttt{tele\_sum} f a \texttt{step} n =
\sum_{k=0}^{n-1}\bigl[f(y_{k+1})-f(y_k)\bigr]$, the sum of the increments of $f$ over consecutive nodes $y_k=\texttt{walk\_point} a \texttt{step} k$. The lemma `telescope_collapse` collapses it exactly:

$$
\texttt{tele\_sum}\;f\;a\;\texttt{step}\;n \;=\;
f(y_n) - f(a).
$$

The sum of the increments over the nodes equals the total increment from $a$ to the end of the grid—and this coincidence is *Leibniz-exact*, because the nodes are given by the recursive `walk_point` of § 5.4 rather than by the formula $a+ks$ (the same honest detail that was examined in the chapter on the derivative).

The connection with the derivative is given by the lemma `rs_tele_error_bound`: if $f$ is uniformly differentiable on $[a,b]$ with derivative $f'$ (`udiff_on` from § 5.4), then the difference between the Riemann sum of $f'$ and the telescoping sum of $f$ is small—there is a level $N$ at which it does not exceed $\varepsilon\cdot(b-a)$. Safeguard C1: this is an estimate with a choice of level, an $\varepsilon$-grid form. The proof is an inner induction on the number of steps of the grid; at each step the bound from uniform differentiability does the work.

#### grid-FTC: The Riemann Sum of the Derivative Approximates the Increment

Joining the telescope with its collapse, we obtain the grid form of the fundamental theorem of calculus—the lemma `ftc_grid`. If $f$ is uniformly differentiable on $[a,b]$ with derivative $f'$, then for every $\varepsilon>0$ there is a level $N$ at which

$$
\bigl| \texttt{riemann\_sum}\;f'\;a\;\texttt{step}\;(N{+}1)
\;-\; \bigl(f(y_{N+1}) - f(a)\bigr) \bigr|
\;\le\; \varepsilon\cdot(b-a).
$$

Here $N{+}1$ corresponds to `S N` in the code. In substance: the sum of the values of the derivative over the grid approximates the total increment of the function. The proof is direct: `rs_tele_error_bound` estimates the distance from the telescope, and `telescope_collapse` identifies the telescope with the increment $f(y_{N+1})-f(a)$.

Let us name the status honestly (safeguard C1). This is the *grid, approximate* form of the classical equality $\int_a^b f' = f(b)-f(a)$, *not* that equality itself: for a fine enough grid the sum of the derivative is arbitrarily close to the increment. The fully unfolded fundamental theorem of calculus—its exact grid-process formulation and its corollaries—is the subject of Chapter 5.6; here `ftc_grid` serves as a *bridge*, showing that refinement really does bring the sum closer to the increment.

#### Integrability as the Cauchy Property of the Process

Now we can say what “the function is integrable” means in the process sense. It means that the process `integral_process` is a *Cauchy* process: its values at different levels draw closer as the grid is refined. Then the candidate process of § 5.1.4 becomes a legitimate integral—a converging process with a stable value. For some sufficiently regular classes this behavior is already supported by grid estimates. In particular, `ftc_grid` controls the Riemann sums of the derivative of a uniformly differentiable function through the increment of the function itself (§ 5.5.2). A more general statement—about the Cauchy convergence of `integral_process` for *all* Lipschitz or *all* continuous functions—would require a separate theorem, which the supporting files do not have.

Here a terminological safeguard is needed. We use the word “integrability” as a *process reading* of the infrastructure, not as a predicate already introduced in the repository. The core has *no* separate predicate `is_riemann_integrable` with proved general properties, and *no* single theorem “the process `integral_process` is Cauchy for all continuous functions.” What it has is grid estimates for particular classes, from which the Cauchy property is assembled for a particular function. Such a predicate could be introduced later as a generalization of the current infrastructure—but the reader should not look in the code for a central predicate of integrability: it is not there, and this is an honest boundary. (Here also `ProcessArithmetic.v` comes into play, with the preservation of the Cauchy property under operations—and its caveat about `classic`, to which § 5.8.3 will return.)

#### Refinement without Completed Infinity

One last brick remains—that refinement really reaches any precision. The lemma `integral_step_vanishes`: for every $\delta>0$ there is a level $N$ at which the step of the grid is smaller than $\delta$. It relies on the Archimedean property—specifically on the lemma `nat_above_Q` from the process layer of the derivative (§ 5.4). A kindred Archimedean lemma `q_archimedean` exists in `ProcessArithmetic.v`, but it is a different technical route (monotone bounded processes), and `integral_step_vanishes` does not use it. In a *finite* number of subdivisions the step becomes as small as desired.

This is the same intonation as in § 5.1 (the scale of processes is arbitrarily fine) and § 5.4 (`walk_step_small`). Under $P4$ “refinement to infinity” is a process, not a completed infinity: each level is finite, at each level the grid has a finite number of nodes, and the limit is not taken as a separate object. The integral *is* a process of ever finer finite partitions; it does not wait for an “infinitely fine partition.”

### The Boundary of the Chapter: What the Integral Prepares for the FTC

*From the volume — [chapter 5.5, this section](<math/Volume/05 Topology and Analysis of Processes/05 Integral.md#the-boundary-of-the-chapter-what-the-integral-prepares-for-the-ftc>).*

#### The Telescoping Sum as a Bridge to the Derivative

This chapter builds the integral and its basic properties; the fully unfolded fundamental theorem of calculus and its corollaries are the subject of the next chapter. Here we only outline the boundary: what is already ready and what will unfold further.

The constructive kernel of the future theorem is already in hand—the telescope of § 5.5.1. The lemma `telescope_collapse` collapses the sum of the increments of a function over the nodes of the grid into the difference of the endpoints, $f(y_n)-f(a)$. This is the idea of the fundamental theorem in embryo: the accumulation of the increments of a function equals its total change. The integral of the derivative and the increment of the function are connected by the telescope—it remains to turn this connection into a theorem, which Chapter 5.6 will do.

#### grid-FTC as a Preliminary Form

The second ready brick is `ftc_grid` from § 5.5.2. Let us stress its status once more: it is the *preliminary*, grid form of the fundamental theorem—the inequality $| \texttt{RS}(f') - (f(\text{end})-f(a)) |\le\varepsilon\cdot(b-a)$, not the exact equality $\int f' = f(b)-f(a)$. Safeguard C1: an $\varepsilon$-grid form. Chapter 5.5 does *not* prove the unfolded theorem and its corollaries—it only carries matters as far as the grid bridge, on which the next chapter will build the exact connection.

#### The Rules the Next Chapter Will Unfold

Let us name—precisely name, without analyzing—what Chapter 5.6 will build on top of grid-FTC. The file `IntegralApplications.v` contains the product rule for the integral (`udiff_product`, with the same $\varepsilon/3$-decomposition `product_decomp` as the product rule of the derivative in § 5.4), integration by parts (`integration_by_parts` and its special case `ibp_self`), and the uniqueness of the antiderivative (`antiderivative_unique`: two functions with one derivative have equal increments—a grid parallel to the fact that a zero derivative means near-constancy, § 5.4). All these theorems have been checked and exist in the repository—but their natural place is the chapter on the fundamental theorem of calculus. Here it suffices to note that the infrastructure for them is ready: grid-FTC, the linearity of the sums, and uniform differentiability are already in place.

#### Why the General Change of Variables Is Not Yet Built

One boundary deserves special mention—the change of variables. The core has no general chain rule, as already noted in § 5.4; it has only the *affine* case: `udiff_chain_affine` for the inner function $g=c\cdot x+d$, and on it the affine substitution in the integral (`ftc_u_substitution_affine`). That is, substitution is formalized only for a linear change of variables; the general substitution $u=g(x)$ with an arbitrary smooth $g$ is not. This is an honest boundary, outlined concretely: Chapter 5.6 will unfold the rules of the integral within the proved limits, without attributing to the theory more than it contains.

**Formalization of the subtopic:** [[math/db/src/analysis/FTC.v.md|FTC.v]] · [[math/db/src/IntegralApplications.v.md|IntegralApplications.v]] · [[math/db/src/MeanValueTheorem.v.md|MeanValueTheorem.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessDerivative.v.md|ProcessDerivative.v]] · [[math/db/src/process/ProcessFTC.v.md|ProcessFTC.v]] · [[math/db/src/process/ProcessIntegral.v.md|ProcessIntegral.v]] · [[math/db/src/RiemannIntegration.v.md|RiemannIntegration.v]]

## Computational examples

*From the volume — [chapter 5.5, this section](<math/Volume/05 Topology and Analysis of Processes/05 Integral.md#computational-examples>).*

### The Integral on the Interval [0,1]: The Process in Numbers

The process integral is good in that at each level it gives a concrete rational number that can be computed. The file `ProcessIntegration.v` does this explicitly on the interval $[0,1]$: its own sum `riemann_sum_01` with $K+1$ nodes and the integral `process_integral_01` $f K$ at level $K$. The examples are proved by direct computation (`vm_compute`): the integral of one, $\int_0^1 1$, equals $1$ at the levels $K=0,1,2$; the integral of zero equals zero; the integral of two equals $2$. At each level there is an exact rational value, machine-checkable.

Safeguard C4: this is a *separate* `riemann_sum_01` on $[0,1]$, distinct from the main `riemann_sum` over `walk_point` of § 5.1.3. The file is a demonstration; we use it as an illustration that “the integral computes,” not as the main theory.

### Calculus as a Process: A Demonstration

The file `ProcessAnalysis.v` goes further still—an unfolded demonstration of “calculus as a process over $ℚ$” without any $\varepsilon$-$\delta$, on rational computations alone. The derivative of the square there is the process `process_derivative` $f_square$, equal to $2x+1/(K+1)$; at the point $x=1$ it gives $3,\ 5/2,\ 21/10,\ 201/100$ at the levels $K=0,1,9,99$—one can see how the values approach $2$. The integral $\int_0^1 1$ equals $1$ at every level. The concluding `process_analysis_foundation` gathers these examples into one statement.

Here safeguard C4 is especially important. The file `ProcessAnalysis.v` contains *its own* `process_derivative`, `riemann_sum`, and `process_integral`—definitions *different* from those in `ProcessDerivative.v` and `RiemannIntegration.v`, although the names coincide. It is a self-standing demonstration file; its `process_integral` should not be confused with the main integral of the chapter. We cite it as a vivid illustration, not as an anchor of the theory.

### What the Examples Show

The examples confirm the main thesis of the chapter vividly. The integral and the derivative under $P4$ are processes, and each level of such a process is an exact rational computation, checkable by machine, without recourse to completed infinity. The values approach the classical ones—$2$ for the derivative of the square at one, $1$ for $\int_0^1 1$—but the approximation itself is the object: the process, not its limit. Where classical analysis says “the limit equals two,” the Theory of Systems says “the process $3, 5/2, 21/10, 201/100,…$”—and this is enough, because under $P4$ a number *is represented* by such a process, and a point-number in the strict sense is read as a class of equivalent processes (as was specified in Chapters IV.3–IV.4).

**Formalization of the subtopic:** [[math/db/src/MeanValueTheorem.v.md|MeanValueTheorem.v]] · [[math/db/src/process/ProcessAnalysis.v.md|ProcessAnalysis.v]] · [[math/db/src/process/ProcessDerivative.v.md|ProcessDerivative.v]] · [[math/db/src/process/ProcessIntegral.v.md|ProcessIntegral.v]] · [[math/db/src/RiemannIntegration.v.md|RiemannIntegration.v]] · [[math/db/src/stdlib/ProcessIntegration.v.md|ProcessIntegration.v]]

## The fundamental theorem of calculus

### The Fundamental Theorem as a Process Connection

*From the volume — [chapter 5.6, this section](<math/Volume/05 Topology and Analysis of Processes/06 Fundamental Theorem of Calculus.md#the-fundamental-theorem-as-a-process-connection>).*

#### What the Previous Chapters Built

Part V has built analysis layer by layer: distance, topology, continuity, the derivative, the integral. The last two chapters gave two processes. Chapter 5.4 built the derivative as the process of difference quotients `deriv_process` and the grid mean value theorem via walk points. Chapter 5.5 built the integral as the process of accumulation of Riemann sums `integral_process`. The present chapter is where these two processes close together. The fundamental theorem of calculus connects differentiation and integration: the integral of the derivative restores the increment of the function.

The connection was prepared in advance. The telescoping sum `telescope_collapse`, which collapses a sum of increments into the difference of the endpoints, was introduced in § 5.5.1; the grid form of the theorem, `ftc_grid`, was named in § 5.5.2 as a bridge. Here they become the subject rather than an auxiliary means.

#### The Classical Theorem and Why It Cannot Be Taken Directly

The classical fundamental theorem of calculus has two parts. The first part: if $F(x)=\int_a^x f$, then $F'=f$—integration with a variable upper limit is inverse to differentiation. The second part: $\int_a^b f' = f(b)-f(a)$—the integral of the derivative equals the increment.

What prevents carrying this over into ToS directly is the arrangement of the current layer, not logic. The classical theorem cannot simply be imported as a ready statement about the real line: the current layer has no primary completed $ℝ$, no integral function $F(x)=\int_a^x f$ with a variable upper limit on quotient classes, and the integral itself is represented by a process of Riemann sums (§ 5.5). Therefore the classical formula has to be restored as a *grid-process connection*, not as an equality of completed limits. This is an honest boundary, and we name it at the very beginning of the chapter: what is built below is the grid form of the theorem plus exact special cases, rather than the full classical two-part theorem.

#### The Grid Form: `ftc_grid`

The substantive core of the chapter is the theorem `ftc_grid` from `RiemannIntegration.v`. If a function $f$ is uniformly differentiable on $[a,b]$ with derivative $f'$ (the condition `udiff_on` from § 5.4), then for every $\varepsilon>0$ there is a level $N$ at which the Riemann sum of the derivative on a grid of $N+1$ subintervals approximates the increment:

$$
\bigl| \texttt{riemann\_sum}\;f'\;a\;\texttt{step}\;(N{+}1)
\;-\;\bigl(f(y_{N+1}) - f(a)\bigr) \bigr|
\;\le\; \varepsilon\cdot(b-a),
$$

where $y_{N+1}=\texttt{walk\_point} a \texttt{step} (N{+}1)$ and $N{+}1$ corresponds to `S N` in the code. There is no limiting division by $h$ here: the derivative enters through the division-free criterion `udiff_on` (§ 5.4). The grid itself, of course, uses safe rational division in choosing the step $(b-a)/(S N)$—the denominator is nonzero, and this is a legitimate finite division, not an inadmissible passage to the limit. The form is a grid form. The proof is assembled from two lemmas of § 5.5.1: `telescope_collapse` identifies the sum of increments with the difference of the endpoints, and `rs_tele_error_bound` estimates the distance between the Riemann sum of $f'$ and this telescope. It is here that the probative force of the whole chapter lies.

One point of precision is worth naming at once (Qeq hygiene). The theorem compares the Riemann sum with $f(y_{N+1})-f(a)$, where $y_{N+1}$ is the last walk point, and *not* literally with $f(b)-f(a)$. The lemma `walk_endpoint_qeq` gives that $y_{N+1}$ equals $b$ in the sense of the relation `Qeq`; but to carry this under $f$ and read $f(y_{N+1})$ as $f(b)$, the function $f$ must respect `Qeq` (be `Proper`). For an arbitrary $f:ℚ\toℚ$ this requires a separate caveat. Below, reading `ftc_grid` as “the sum of $f'$ approximates $f(b)-f(a)$,” we keep this subtlety in mind.

#### The Process Wrapper: `ftc_error_process`

A process layer is built on top of the grid estimate—the file `ProcessFTC.v`. It defines the error of the fundamental theorem as a process:

```coq
Definition ftc_error (f f' : Q -> Q) (a b : Q) (n : nat) : Q :=
  Qabs (integral_process f' a b n - (f b - f a)).

Definition ftc_error_process (f f' : Q -> Q) (a b : Q) : RealProcess :=
  fun n => integral_process f' a b n - (f b - f a).
```

At level $n$ this is the difference between the Riemann sum of the derivative and the increment of the function; `ftc_error` is its absolute value. The theorem `ftc_is_process_construction` presents this error process as a construction (the E/R/R form).

Let us name the status honestly (safeguards C1 and C4). This is a *process wrapper*: the definitions of `ProcessFTC.v` record the error of the fundamental theorem in process form, but by themselves they do *not* prove that this error decreases or forms a Cauchy process. The substantive estimate is given by `ftc_grid` from `RiemannIntegration.v`, not by `ProcessFTC.v`. Moreover: although the header of `ProcessFTC.v` names `ftc_grid` among its “rules,” `ftc_grid` is not invoked in the proofs of the file itself—the file builds a process record, while the probative work remains with `RiemannIntegration.v`. We separate this explicitly, so as not to pass the wrapper off as the source of the theorem.

#### E/R/R Analysis: The Fundamental Theorem as a Connection of Systems

The fundamental theorem is a *connection* between two systems already analyzed—the derivative (Chapter 5.4) and the integral (Chapter 5.5)—rather than a new separate system. But this connection too has an E/R/R arrangement, and the headers of the supporting files give it directly. `FTC.v` labels the objects: *$f$—the integrand, $f'$—the derivative, $K$—the Lipschitz bound; rule—the FTC equation (constitution), the Lipschitz estimate (constraint)*. `ProcessFTC.v` labels the processes: *elements—the derivative and integral processes; role—the bridge between differentiation and integration; rule—`ftc_grid`*.[^2] We conduct the analysis in the ontological order Rules $\to$ Roles $\to$ Elements. The caveat on status is the same as in Chapters 5.1–5.5: we are dealing with functions $ℚ \to ℚ$, not with quotient classes; and the theorem here is in grid form, not the classical two-part one (§ 6.1.2).

*Rules* (the law $L5$). The constitution is the *equation of the fundamental theorem* itself: the integral of the derivative restores the increment of the function; in the current layer it is written in grid form (`ftc_grid`, § 6.2.3). Adjoining the constitution are the condition of *uniform differentiability* (`udiff_on`) and the Lipschitz estimate as a constraint controlling the remainder (§ 6.3); the probative support is the telescope (§ 6.2.1). An honest boundary: this is a grid, approximate form, exact only for affine functions (§ 6.3.2)—so the constitution here is a *process* one, a family of estimates rather than one completed equality.

*Roles—the significance of positions* (the law $L4$). At the level of objects the theorem distributes roles: $f$ plays the role of the *integrand*, $f'$ that of the *derivative*, $K$ that of the *Lipschitz bound* (this is how `FTC.v` labels them). And at the level of processes the central role of the theorem itself is one—to be the *bridge* between the derivative-process (§ 5.4) and the integral-process (§ 5.5). By $L4$ these roles are grounded by the FTC equation: it is precisely this equation that makes $f'$ “what is integrated in order to get $f$ back.”

*Elements—the bearers* (the law $L1$ and the principle $P4$). The elements are functions, their derivatives and integrals (Riemann sums), and at the process level, the derivative and integral processes themselves, linked by the theorem. By $L1$ each preserves its identity. By $P4$ both are processes of approximation, not completed limits—and the connection between them is also a process one: a family of grid estimates, sharpening with refinement.

Let us gather the analysis into a table.

| Component | What it determines | E/R/R |
|---|---|---|
| functions, derivatives, integrals; the derivative and integral processes | bearers | Element |
| $f \to$ integrand, $f' \to$ derivative, $K \to$ bound; the theorem as a bridge | roles | Role |
| the FTC equation (`ftc_grid`, grid form) | constitution | Rule |
| uniform differentiability, the Lipschitz estimate | condition / constraint | Rule |
| the telescope | probative support | Rule |
| the laws $L1$–$L5$ | universal layer | Rule (univ.) |

*Well-formedness.* The fundamental theorem connects two *already well-formed* systems—the derivative and the integral—without a confusion of categories: $f$ remains the element-integrand, $f'$ its role-derivative, the FTC equation a rule. There is no self-reference. One honest clarification: the loud theorem `derivative_integral_duality` (§ 6.7.1) is modest by itself—the real connection rests on the *pair of bridges* (`ftc_grid` and `deriv_process_converges`), not on it, and it is precisely this pair that is well-formed.

 The analysis closes the E/R/R thread of Part V. The fundamental theorem is a *rule connecting two dual systems*: the derivative (the process of the slope, § 5.4) and the integral (the process of the area, § 5.5). Both have one role pattern—a process converging to a value—and the FTC joins them so that one action is restored by the other. Under $P4$ the connection itself is a process, not a completed identity. Thus the analytic layer of Part V—metric, topology, continuity, derivative, integral—is assembled into a single whole, and each of its links has been read as a system with its own E/R/R structure.

#### The Plan of the Chapter

From here the chapter proceeds as follows. § 6.2: the grid theorem and the telescope (the substantive proof). § 6.3: exact and regular cases—the affine function exactly, the uniformly differentiable one approximately. § 6.4: corollaries—the estimate of the increment, monotonicity, the difference. § 6.5: the product rule and integration by parts (here, at last, a full analysis of the applications). § 6.6: the uniqueness of the antiderivative and the affine change of variables. § 6.7: the duality of the derivative and the integral as processes, and the bridge to weak derivatives. § 6.8: the summary.

The supporting files are distributed as follows. The substantive anchors are `RiemannIntegration.v` (`ftc_grid`, the telescope) and `FTC.v` (the Lipschitz property, monotonicity, affine substitution). The applications are in `IntegralApplications.v` (the product rule, integration by parts, the uniqueness of the antiderivative). `ProcessFTC.v` is the process wrapper. The chapter gives the caveat on the status of axioms in § 6.8.

### The Grid Theorem and the Telescope

*From the volume — [chapter 5.6, this section](<math/Volume/05 Topology and Analysis of Processes/06 Fundamental Theorem of Calculus.md#the-grid-theorem-and-the-telescope>).*

#### The Telescope: The Sum of Increments Is the Difference of the Endpoints

The proof of the grid fundamental theorem rests on the telescoping sum. Let us define it as the sum of the increments of the function over consecutive nodes of the walk grid: $\texttt{tele\_sum} f a \texttt{step} n =
\sum_{k=0}^{n-1}\bigl[f(y_{k+1})-f(y_k)\bigr]$, where $y_k=\texttt{walk\_point} a \texttt{step} k$. The lemma `telescope_collapse` collapses it exactly:

$$
\texttt{tele\_sum}\;f\;a\;\texttt{step}\;n \;=\; f(y_n) - f(a).
$$

The intermediate values cancel in pairs; the difference of the endpoints remains. This is the constructive kernel of the fundamental theorem: the accumulation of the increments of a function over the grid equals its total change from $a$ to $y_n$. The coincidence is *Leibniz-exact*, since the nodes are given by the recursive `walk_point` of § 5.4 rather than by a closed formula—the same honest detail that was examined in the chapter on the derivative.

#### Estimating the Error of the Telescope: `rs_tele_error_bound`

The second brick connects the telescope of a function with the Riemann sum of its derivative. The lemma `rs_tele_error_bound`: under uniform differentiability `udiff_on` $f f' a b$, for every $\varepsilon>0$ there is a level $N$ at which

$$
\bigl| \texttt{riemann\_sum}\;f'\;a\;\texttt{step}\;(N{+}1)
\;-\; \texttt{tele\_sum}\;f\;a\;\texttt{step}\;(N{+}1) \bigr|
\;\le\; \varepsilon\cdot(b-a).
$$

The idea of the proof is an inner induction on the number of steps of the grid. On one step the Riemann term $f'(y_k)\cdot\texttt{step}$ differs from the increment $f(y_{k+1})-f(y_k)$ exactly by the error of the linear approximation of the derivative, and this error, by uniform differentiability, is smaller than $\varepsilon\cdot\texttt{step}$ (the one-step estimate $|f(x+h)-f(x)-f'(x)h|<\varepsilon|h|$). Summing over $k$ steps, we accumulate $k\cdot\varepsilon\cdot\texttt{step}$; for $k=N{+}1$, where $(N{+}1)\cdot\texttt{step}=b-a$, this gives $\varepsilon\cdot(b-a)$. The full code is a large induction; what matters here is the scheme: uniformity gives the estimate of one step, the addition of the steps gives the overall one.

#### The Grid Theorem as the Result

Putting the two bricks together, we obtain `ftc_grid`. The telescope equals the difference of the endpoints (`telescope_collapse`), and the Riemann sum of the derivative is close to the telescope (`rs_tele_error_bound`); hence the Riemann sum of the derivative is close to the difference of the endpoints:

$$
\bigl| \texttt{riemann\_sum}\;f'\;a\;\texttt{step}\;(N{+}1)
\;-\;\bigl(f(y_{N+1}) - f(a)\bigr) \bigr|
\;\le\; \varepsilon\cdot(b-a).
$$

This is the central theorem of § 6.2. Let us name its status honestly (safeguard C1): the form is *division-free*, *grid*, *approximate*—it is not the exact equality $\int_a^b f' =
f(b)-f(a)$. Where classical analysis puts an equals sign, here there stands $\le\varepsilon\cdot(b-a)$ for a sufficiently fine grid.

And again the Qeq precision of § 6.1.3: on the right-hand side stands $f(y_{N+1})$, not $f(b)$. The lemma `walk_endpoint_qeq` gives $y_{N+1}=b$ in the sense of `Qeq`; reading $f(y_{N+1})$ as $f(b)$ is correct when $f$ respects `Qeq`. The prose phrase “the sum of $f'$ approximates $f(b)-f(a)$” keeps this caveat in mind.

#### Why This Is Already the Fundamental Theorem

It may seem that an “approximate” theorem is weaker than the classical one. But under $P4$ this is not so. `ftc_grid` contains the whole essence of the fundamental theorem: the integral of the derivative restores the increment of the function. “Approximateness” here is the very nature of the object, not a defect: no completed limit is taken, and the process of approximations *is* the theorem. This is the same intonation as in § 5.4 with the bridge `deriv_process_converges`: there the process of difference quotients converged to the slope; here the process of Riemann sums of the derivative converges to the increment. The two chapters—the derivative and the integral—close together, and the closing is also a process one. The duality of differentiation and integration (§ 6.7 will return to it) lives precisely in this pair of bridges. In the terms of the analysis of § 6.1.5, the fundamental theorem is exactly that rule which connects two dual systems—the derivative and the integral.

### Exact and Regular Cases

*From the volume — [chapter 5.6, this section](<math/Volume/05 Topology and Analysis of Processes/06 Fundamental Theorem of Calculus.md#exact-and-regular-cases>).*

#### Zero Derivative

The simplest case of the fundamental theorem is the zero derivative. The lemma `ftc_zero_deriv` states: $\texttt{integral\_process} 
(\lambda_. 0) a b n = 0$ pointwise at each level $n$. The integral of the zero derivative is zero—exactly, without approximation; it is proved by direct induction on the number of nodes. This agrees with the fundamental theorem: if $f$ is constant, then $f'=0$, the increment $f(b)-f(a)=0$, and the integral of the derivative is also zero. Safeguard C1: here the result is *exact*; the process is identically zero.

#### Constant Derivative: An Exact Theorem for the Affine Function

The next case is a constant derivative, that is, an affine function. The lemma `ftc_error_const` is the only nontrivial substantive fact of the file `ProcessFTC.v`: for $f(x)=c\cdot x$ with derivative $f'=c$ the error process of the fundamental theorem is equivalent to the constant process zero,

$$
\texttt{ftc\_error\_process}\;(\lambda x. c x)\;(\lambda_. c)\;a\;b
\;\sim\; \texttt{const\_process}\;0.
$$

That is, $\int_a^b c = c (b-a) = f(b)-f(a)$ *exactly*: the error is identically zero at each level. This is the *exact process case* of the fundamental theorem.

Here two close results must be separated (safeguard C1). What is exact is precisely `ftc_error_const`—the process zero for $f(x)=c x$. The lemma `ftc_affine` from `RiemannIntegration.v`, by contrast, casts the same affine theme in the *grid* $\varepsilon$-form through `ftc_grid` (of the form “there exists $N$ at which the error is $\le\varepsilon(b-a)$”), not as a separate exact equality at each level. To place them in one row as “exact” would be wrong: `ftc_error_const` is exact, `ftc_affine` is an $\varepsilon$-estimate. (A third relative, `ftc_const_deriv`, re-exports `integral_process_const` from § 5.5.) In substance: for a straight line the area under the derivative is exactly equal to the increment, and the same fact is visible in grid form.

#### Uniformly Differentiable Functions: A Grid Estimate

For general uniformly differentiable functions the fundamental theorem is a grid one rather than exact: `ftc_grid` gives an error $\le\varepsilon(b-a)$, but not zero. The boundary between the exact and the approximate runs exactly along linearity. Affine functions—exactly, because their increment is linear in the step and the Riemann sum catches it without remainder. Nonlinear ones—approximately, because a remainder of higher order appears (the same theme as with the square in § 5.4: the error of the linear approximation was $h^2$). The finer the grid, the smaller this remainder.

The grid estimate `ftc_grid` itself stands on uniform differentiability (`udiff_on`), the telescope (`telescope_collapse`), and the estimate `rs_tele_error_bound`—it needs no additional regularity. However, `FTC.v` builds a regularity layer on top of it: lemmas such as `udiff_implies_bounded` (an estimate of the values of the function through the derivative) and `lipschitz_bounded` (the boundedness of a Lipschitz function) help to control the classes of functions on which grid arguments apply stably—this is useful for the applications of § 6.4–6.5, not for the central estimate itself.

#### The Nonnegativity of the Integral of the Derivative

The last case connects the fundamental theorem with order. The lemma `ftc_nonneg_integral` (`RiemannIntegration.v`): for $f'\ge 0$ the Riemann sum of the derivative is nonnegative up to the grid error. In substance: a nonnegative derivative gives a nondecreasing increment—if the rate of the function is nowhere negative, its value does not fall. This is the grid FTC form of nonnegativity from § 5.5 and a bridge to the monotonicity of § 6.4: the sign of the derivative governs the growth of the increment.

### Corollaries of the Fundamental Theorem

*From the volume — [chapter 5.6, this section](<math/Volume/05 Topology and Analysis of Processes/06 Fundamental Theorem of Calculus.md#corollaries-of-the-fundamental-theorem>).*

#### The Estimate of the Increment

The first corollary is the estimate of the increment through the derivative. The lemma `ftc_increment_bound` (`FTC.v`) is in essence the same `bounded_deriv_bounded_increment` from the mean value theorem of § 4.6 of Chapter 5.4: a bounded derivative gives a bounded increment of the function. Safeguard C4: this is the same lemma as in the chapter on the derivative, read here in the context of the fundamental theorem. The connection is direct—the grid mean value theorem was one of the forerunners of `ftc_grid`, and the estimate of the increment carries over unchanged.

#### Monotonicity from the Sign of the Derivative

The second corollary is monotonicity. The lemma `ftc_monotone`: for $f'\ge 0$ the function grows on the grid (the increment is nonnegative); `ftc_strict_monotone` (the same as `pos_deriv_increases` from § 5.4) gives strict growth for a derivative bounded away from zero. The fundamental theorem turns the local property “the derivative is positive” into the global one “the function grows”: the sign of the derivative governs the growth of the accumulated increment. These are grid results, like everything in § 6.2–6.4.

#### The Difference and the Linearity of Increments

The third corollary is linearity. The lemma `ftc_difference` gives the increment of a difference of functions, and `ftc_sum_rule` (also known as `ftc_linearity`) and `ftc_scale_rule` (through `udiff_scale`) the increments of a sum and of a scalar multiple. The fundamental theorem respects linear operations: the increment of a sum is the sum of the increments, in full agreement with the linearity of the integral in § 5.5.3 and of the derivative in § 5.4.2. This is a manifestation of the fact that both operations of analysis are linear and that the connection between them preserves linearity; it is nothing new.

#### The Absolute Estimate

The fourth corollary is the absolute estimate. The lemma `ftc_absolute_value_bound` (`FTC.v`): for $|f'|\le M$ the Riemann sum of the derivative does not exceed $M\cdot(b-a)$ in absolute value. This is the FTC form of the estimate of § 5.4.4, now applied to the derivative. It will be needed in § 6.5: in the product rule and in integration by parts the factors will have to be bounded, and this lemma gives the needed control.

**Formalization of the subtopic:** [[math/db/src/analysis/FTC.v.md|FTC.v]] · [[math/db/src/IntegralApplications.v.md|IntegralApplications.v]] · [[math/db/src/MeanValueTheorem.v.md|MeanValueTheorem.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessDerivative.v.md|ProcessDerivative.v]] · [[math/db/src/process/ProcessFTC.v.md|ProcessFTC.v]] · [[math/db/src/process/ProcessIntegral.v.md|ProcessIntegral.v]] · [[math/db/src/RiemannIntegration.v.md|RiemannIntegration.v]]

## Integration by parts

### The Product Rule and Integration by Parts

*From the volume — [chapter 5.6, this section](<math/Volume/05 Topology and Analysis of Processes/06 Fundamental Theorem of Calculus.md#the-product-rule-and-integration-by-parts>).*

#### The Product Rule for Uniform Differentiability

The main nonlinear application of the fundamental theorem is the product rule, the lemma `udiff_product` from `IntegralApplications.v`. If $f$ and $g$ are uniformly differentiable on an interval with bounded values and derivatives, then their product $f\cdot g$ is uniformly differentiable with the derivative

$$
(f\cdot g)' = f' g + f g'.
$$

We give the proof as an idea in three steps. First, `product_decomp` decomposes the increment of the product into three terms—on the pattern of the decomposition from the derivative rule of § 4.4.2 of Chapter 5.4. Second, each term is bounded by a share $\varepsilon/3$. Third, the factors are controlled by the bounds $M_f, M_g, M_{f'}, M_{g'}$ on the values and derivatives. The sum of the three estimates of $\varepsilon/3$ each gives what is required. This is a full theorem (safeguard C1), a direct uniform version of the product rule for the derivative—but on an interval, as integration requires. A special case is `udiff_square`: the derivative of the square, $(f^2)' =
2f f'$.

#### The Fundamental Theorem for a Product

Applying `ftc_grid` to the derivative of the product, we obtain the lemma `ftc_product`: the Riemann sum of the expression $f'g + fg'$ approximates the increment of the product $fg$. This is a direct corollary of the product rule and the grid theorem: since $(fg)' = f'g + fg'$, the integral of the right-hand side restores the increment of $fg$. The lemma is a bridge to integration by parts.

#### Integration by Parts

Regrouping `ftc_product`, we obtain integration by parts—the lemma `integration_by_parts`. In grid form it states: the Riemann sum of $f'g$ approximates the boundary term $fg$ minus the Riemann sum of $fg'$,

$$
\bigl| \texttt{RS}(f'g) - \bigl(f(\text{end})g(\text{end}) -
f(a)g(a)\bigr) + \texttt{RS}(fg') \bigr| \;\le\;
\varepsilon\cdot(b-a).
$$

The proof is `ftc_product` plus the linearity of Riemann sums (`riemann_sum_add`, `riemann_sum_sub`). Safeguard C1: this is an $\varepsilon$-grid form, not an exact equality. Special cases: `ibp_self` gives $2\int f'f \approx
f(\text{end})^2 - f(a)^2$, and `ibp_identity` a formula with the identity factor, $\int g \approx xg |_a^b - \int xg'$.

#### What Integration by Parts Means

The geometric and operational meaning of integration by parts is worth naming directly. The formula redistributes the derivative between the factors: the derivative can be *transferred* from one function to the other—at the price of the boundary term $fg |_a^b$. This is a direct corollary of the product rule integrated over the interval: since the increment of the product breaks up into two contributions, $f'g$ and $fg'$, knowing the increment of the product and one of the integrals, we restore the other. Transferring differentiation from factor to factor is exactly the device that in the analysis of functions of several variables will become the definition of the *weak* derivative; the chapter will return to this bridge in § 6.7.

**Formalization of the subtopic:** [[math/db/src/IntegralApplications.v.md|IntegralApplications.v]] · [[math/db/src/RiemannIntegration.v.md|RiemannIntegration.v]]

## The antiderivative and change of variables

### The Uniqueness of the Antiderivative and the Change of Variables

*From the volume — [chapter 5.6, this section](<math/Volume/05 Topology and Analysis of Processes/06 Fundamental Theorem of Calculus.md#the-uniqueness-of-the-antiderivative-and-the-change-of-variables>).*

#### The Uniqueness of the Antiderivative

One more classical corollary is the uniqueness of the antiderivative. The lemma `antiderivative_unique` from `IntegralApplications.v`: if functions $f$ and $g$ have one and the same derivative $h$ on $[a,b]$, then their increments coincide (up to the grid error $\varepsilon(b-a)$). The proof relies on `udiff_sub`: the difference $f-g$ has a zero derivative, and then `ftc_grid` with a zero derivative gives a small increment of the difference. In substance this is the grid form of the statement “an antiderivative is determined up to a constant”: two antiderivatives of one function differ by something with a zero derivative, that is, something nearly constant. A direct parallel with `zero_deriv_near_constant` from § 4.7 of Chapter 5.4: a zero derivative implies near-constancy.

#### Change of Variables: Only the Affine Case

The change of variables is formalized only partially, and this must be named honestly (safeguards C1 and C4). The core has no general chain rule, as already noted in § 5.4 and § 5.5. There is only the *affine* case: `udiff_chain_affine` (`FTC.v`)—the chain rule for the inner function $g = c\cdot x + d$ with $c>0$—and `udiff_chain_affine_neg` with $c<0$. On them is built the affine change of variables in the integral, `ftc_u_substitution_affine`. That is, the substitution $u = g(x)$ is proved only for a linear $g$; the general substitution with an arbitrary smooth $g$ is not formalized. The boundary is outlined concretely.

#### The Lipschitz Property and Uniform Continuity

The regularity on which the FTC estimates stand forms a hierarchy, but it must be named carefully. There is one strict bridge: `lipschitz_uniform_cont` (`FTC.v`) proves that a Lipschitz function is uniformly continuous. The notions `Lipschitz_on` and `uniformly_continuous_on` are defined right there.

Beyond this, one should be careful. The file does not contain a separate theorem of the form “`udiff_on` $\Rightarrow$ `Lipschitz_on`” in standard form, and the hierarchy should not be presented as a ready chain. What is there for certain: `lipschitz_bounded`—the boundedness of a function if it is already Lipschitz; `udiff_implies_bounded`—an estimate of the values through the layer of the mean value theorem. For uniformly differentiable functions there are grid and MVT estimates of increments (for example, `bounded_deriv_bounded_increment` from § 5.4 and its relatives), but this is not one simple theorem “uniformly differentiable, hence Lipschitz.” The connection with § 5.3, where the Lipschitz property was introduced as a condition, and with § 5.4, where MVT estimates of increments close to Lipschitz ones were derived from a bounded derivative, rests precisely on these particular lemmas, not on a single implication.

**Formalization of the subtopic:** [[math/db/src/analysis/FTC.v.md|FTC.v]] · [[math/db/src/IntegralApplications.v.md|IntegralApplications.v]] · [[math/db/src/MeanValueTheorem.v.md|MeanValueTheorem.v]] · [[math/db/src/RiemannIntegration.v.md|RiemannIntegration.v]]

## The duality of derivative and integral; weak derivatives

### The Duality of the Derivative and the Integral. The Bridge to Weak Derivatives

*From the volume — [chapter 5.6, this section](<math/Volume/05 Topology and Analysis of Processes/06 Fundamental Theorem of Calculus.md#the-duality-of-the-derivative-and-the-integral-the-bridge-to-weak-derivatives>).*

#### The Derivative and the Integral as Dual Processes

In `ProcessFTC.v` the duality of the derivative and the integral is declared by a theorem with the loud name `derivative_integral_duality`. Let us name its content honestly (safeguard C1). For $a<b$ the theorem states two things: first, that a process exists, and that under `has_derivative` $f x (f' x)$ the derivative-process is Cauchy (through `deriv_process_cauchy`); second, that `integral_process` $f' a b$ exists.

The name “duality” sounds stronger than the formal content. In the code the first process `proc_d` is *fictitious* (literally $\lambda_. 0$, with the author’s comment “dummy”); the real content is a re-export of `deriv_process_cauchy` from § 5.4 plus the trivial existence of `integral_process`. This is *not* a proof of the duality of $d/dx$ and $\int$ as operations; it is a statement that both processes exist and that the derivative-process is Cauchy when the derivative exists. It should be called exactly that—a conjunction of existences, not a duality theorem.

#### In What Sense the Duality Is Real

What has been said does not mean that there is no duality—it means only that the duality rests on two separate bridges, genuinely proved, rather than on the theorem with the loud name. The first bridge is `ftc_grid` of this chapter: the integral of the derivative restores the increment of the function. The second is `deriv_process_converges` from § 5.4: the derivative-process converges to the slope. Together they make up the substantive duality of differentiation and integration: one action is restored by the other, at the level of processes. The honest separation is this: the loud name `derivative_integral_duality` is modest by itself, and the real duality lies in the pair `ftc_grid` and `deriv_process_converges`.

#### Interval Splitting

The lemma `ftc_interval_split` (`ProcessFTC.v`) states that for $a<m<b$ there exist processes on $[a,m]$ and $[m,b]$ pointwise equal to `integral_process`. Let us name its status directly (safeguard C1): it is *not* the additivity of the integral over intervals, $\int_a^b = \int_a^m + \int_m^b$. The proof is the presentation of two processes and `reflexivity`; the lemma asserts only the *existence* of subprocesses on the subintervals, not the equality of the integral to their sum. Full additivity over intervals would require a separate theorem, which the supporting files do not have. This is an honest boundary, and the name of the lemma should not be read as saying more than it proves.

#### The Bridge to Weak Derivatives

The integration by parts of § 6.5 opens a door into analysis that goes beyond the limits of this chapter—and it is worth naming this door, marking clearly that the door itself is not built here. The integration-by-parts formula transfers the derivative from one function to another at the price of a boundary term. If the boundary term is made zero (taking test functions that vanish at the endpoints), a pure transfer results: $\int f' \varphi = -\int f \varphi'$. It is this equality that is taken as the *definition* of the weak (generalized) derivative—a derivative given through its action on test functions rather than pointwise. Weak derivatives are the entry point of Sobolev spaces and of the modern theory of partial differential equations.

Let us stress with the utmost clarity: the supporting files of this chapter have *no* weak derivatives and no Sobolev spaces. Integration by parts shows only the *formal pattern* they need—the transfer of differentiation with a boundary term. These notions themselves are a motivating program for future parts of the volume, not the proved content of `FTC.v` or `IntegralApplications.v`. We name the direction without attributing to the repository what it does not yet contain. In the terms of the analysis of § 6.1.5, integration by parts is a rule (Rule) that transfers differentiation; it only sketches the pattern of weak derivatives, without building them.

**Formalization of the subtopic:** [[math/db/src/analysis/FTC.v.md|FTC.v]] · [[math/db/src/Differentiation.v.md|Differentiation.v]] · [[math/db/src/IntegralApplications.v.md|IntegralApplications.v]] · [[math/db/src/process/ProcessDerivative.v.md|ProcessDerivative.v]] · [[math/db/src/process/ProcessFTC.v.md|ProcessFTC.v]] · [[math/db/src/process/ProcessIntegral.v.md|ProcessIntegral.v]] · [[math/db/src/RiemannIntegration.v.md|RiemannIntegration.v]]

## Multiple integrals: Fubini's theorem

### What This Chapter Needs Fubini For

*From the volume — [chapter 5.7, this section](<math/Volume/05 Topology and Analysis of Processes/07 Fubini Theorem on Processes.md#what-this-chapter-needs-fubini-for>).*

#### Where the Chapter Stands

Part V has gone through one-dimensional analysis on processes: the metric (Chapter 5.1), topology and compactness (5.2), continuity (5.3), the derivative as a process of refining the slope (5.4), the integral as a process of accumulation (5.5), and the fundamental theorem of calculus that linked them (5.6). The one-dimensional picture is closed. One step remains—into *multidimensional* integration—and its first law is Fubini’s theorem: the connection of the *double* integral with the *iterated* one-dimensional ones.

#### What Exactly This Chapter Proves—and What It Does Not

Honesty is needed here from the very beginning, for the subject is deceptive. Formally, what is proved in this chapter is a finite *step* level: lists of rectangular contributions with exact rational arithmetic—*not* a process of refining two-dimensional partitions. The supporting file has neither the type `RealProcess`, nor a function `nat` $\to$ ℚ, nor a sequence of ever finer 2D grids; it has a finite list of rectangles and finite sums of their contributions.[^3]

But it is precisely this modest level that shows *the first law of the order of observation*—that the result does not depend on the order in which the contributions are added—and shows *where* this law turns from trivial into hard. “The double integral as a process over 2D partitions” will remain in this chapter a *philosophical frame* and a program, not a proved object; what is proved is a finite prototype, which this process must in the future lift to the limit.

#### The Plan of the Chapter

The chapter proceeds as follows. First, the finite double integral over rectangular contributions (§ 7.2) and Fubini’s theorem for step functions proved on it (§ 7.3), with concrete computations. Then the methodological summit: *why* the interchange of limits is nontrivial and what legitimizes it (§ 7.4). Then the honest boundary: the continuous case as a program, not a theorem, with its bricks named (§ 7.5). Then generalizations and applications as a perspective (§ 7.6), the E/R/R analysis (§ 7.7), and the summary of the chapter and of the whole of Part V (§ 7.8).

### The Finite Double Integral over Rectangular Contributions

*From the volume — [chapter 5.7, this section](<math/Volume/05 Topology and Analysis of Processes/07 Fubini Theorem on Processes.md#the-finite-double-integral-over-rectangular-contributions>).*

#### From One Dimension to Two

The one-dimensional integral of a step function (Chapter 5.5) is a sum of contributions $c_i\cdot(b_i-a_i)$—the value on a piece multiplied by the length of the piece. The two-dimensional analogue takes the value on a *rectangle* and multiplies it by its *area*: $c\cdot(x_2-x_1)\cdot(y_2-y_1)$. This is the bearer of the present chapter.

#### The Rectangle and Its Integral

ToS records a rectangular contribution with the type `Rectangle`: a constant rational value on a rational rectangle, with a condition that the bounds are well-formed.

```coq
Record Rectangle := mkRect {
  rect_val : Q;
  rect_x1 : Q;  rect_x2 : Q;
  rect_y1 : Q;  rect_y2 : Q;
  rect_x_valid : rect_x1 <= rect_x2;
  rect_y_valid : rect_y1 <= rect_y2 }.

Definition rect_integral (r : Rectangle) : Q :=
  rect_val r * (rect_x2 r - rect_x1 r) * (rect_y2 r - rect_y1 r).
```

A two-dimensional step function is a finite list of such rectangles, `StepFun2D := list Rectangle`, and its double integral `integral_2d` is the sum of the contributions `rect_integral` over the list. All the arithmetic is exact, in ℚ; there are no limits at this level.

#### A Caveat: A List of Contributions, Not a Partition

Precision is needed here; otherwise a modest object will sound stronger than it is. `StepFun2D` is a *formal finite sum of rectangular contributions*—*not* necessarily a partition of the domain and *not* necessarily a disjoint set of rectangles. The file defines the sum of the contributions and proves its properties; it builds no theory of covers of the domain and does not require the rectangles to tile $[a,b]\times[c,d]$ without gaps and overlaps. This suffices to see the law of order, but it is not the general double integral of an arbitrary function.

### Fubini for Step Functions: What Is Proved

*From the volume — [chapter 5.7, this section](<math/Volume/05 Topology and Analysis of Processes/07 Fubini Theorem on Processes.md#fubini-for-step-functions-what-is-proved>).*

#### One Rectangle: The Order Does Not Matter

The iterated integral over one rectangle can be taken in two orders: first in $x$, then in $y$—or the other way round. ToS records both and proves their equality.

```coq
Definition iterated_xy (r : Rectangle) : Q :=
  rect_val r * (rect_x2 r - rect_x1 r) * (rect_y2 r - rect_y1 r).
Definition iterated_yx (r : Rectangle) : Q :=
  rect_val r * (rect_y2 r - rect_y1 r) * (rect_x2 r - rect_x1 r).

Lemma fubini_rectangle : forall r : Rectangle,
  iterated_xy r == iterated_yx r.
Proof. intros r. unfold iterated_xy, iterated_yx. ring. Qed.
```

The proof is the single word `ring`: the equality is exactly the commutativity of multiplication, $c\cdot\Delta x\cdot\Delta y = c\cdot\Delta y\cdot\Delta x$. And both iterated quantities equal the double integral of the rectangle (`iterated_eq_double`, `iterated_yx_eq_double`).

#### A List of Rectangles: Induction

For a finite list of contributions Fubini’s theorem is proved by induction on the list: on the empty list, an identity; on the step, the equality for the head rectangle (`fubini_rectangle`) plus the induction hypothesis.

```coq
Theorem fubini_step : forall f : StepFun2D,
  iterated_xy_list f == iterated_yx_list f.
Proof.
  intros f. induction f as [| r rest IH].
  - simpl. ring.
  - simpl. rewrite fubini_rectangle. rewrite IH. ring.
Qed.
```

And both iterated integrals of the list equal the double one (`iterated_xy_eq_2d`, `iterated_yx_eq_2d`): the order of adding the contributions and the order of integration inside a contribution are both immaterial.

#### Concrete Computations

In the spirit of Part V—not only a construction but a working computation. Take $f=3$ on $[0,1]\times[0,2]$: the double integral is $3\cdot1\cdot2=6$, and both orders give the same (`example_rect_integral`, `example_fubini_concrete`). For two rectangles—$f=2$ on $[0,1]\times[0,1]$ and $f=3$ on $[1,2]\times[0,1]$—the double integral is $2+3=5$ (`example_two_rects`). Rocq checks all this by exact rational arithmetic: in these examples the proofs reduce to `ring` or a direct application of `fubini_rectangle`—process analysis here is computation, not abstraction.

#### Trivial at the Step, Hard at the Limit

*At the step level Fubini’s theorem is **trivial**: it is the commutativity of multiplication, proved by a single `ring`. The whole substantive weight of the theorem lies **not here** but at the level of the limit—where the finite list of contributions must give way to a process of refining partitions. The proved `fubini_step` is a finite **prototype** of the law of order; the real Fubini begins beyond it.*

### Why the Interchange of Limits Is Nontrivial

*From the volume — [chapter 5.7, this section](<math/Volume/05 Topology and Analysis of Processes/07 Fubini Theorem on Processes.md#why-the-interchange-of-limits-is-nontrivial>).*

#### The Double Limit

Let us pass from the step to the real subject. The double integral of a continuous function is a *process*—a process of Riemann sums over ever finer two-dimensional grids. The iterated integral is a *process of processes*: first the process of one-dimensional integration in $y$, giving a function of $x$, then the process of integrating this function. Fubini’s statement is therefore a *change in the order of a double limit process*: first the limit in $y$, then in $x$—or the other way round.

#### In General, Limits Cannot Be Interchanged

And changing the order of two limits is a delicate operation, *invalid* in general. The quantities $\lim_n \lim_m a_{nm}$ and $\lim_m \lim_n a_{nm}$ may give different values, or even fail to exist at all. This is a well-known fact of analysis, and Fubini’s theorem is exactly the statement that for the integrand *here* the interchange is legitimate. Without justification this statement is false: there exist functions for which the iterated integrals in different orders give different numbers.

It is worth saying precisely *what* the familiar classical exposition hides when it presents Fubini as a technical result. What it hides is less a single act of choice than the *conditions* under which changing the order of limits *is permitted*: the completeness of $L^1$, the integrability of the integrand, dominated convergence, the Fubini–Tonelli machinery. In a constructive reading it is precisely these places that require explicit processes and moduli of convergence rather than a silent passage to the limit.

#### What Legitimizes the Interchange: Uniformity

What, then, makes the interchange legitimate for a *continuous* function on a compact rectangle? *Uniform* continuity (Chapter 5.3). When $f(x,y)$ is continuous on the compact set $[a,b]\times[c,d]$, its modulus of continuity $\omega(\varepsilon)$ depends *neither* on $x$ nor on $y$. Hence the rate of convergence of the Riemann sums is estimated by one common function $\varepsilon\mapsto\delta(\varepsilon)$ for all points of the rectangle—and the refinement of the partition in $x$ and in $y$ can be *synchronized*: for any precision $\varepsilon$, a sufficiently fine grid can be chosen in both coordinates at once. This simultaneity is exactly what makes the double limit correct.

#### Three Conditions

So the interchange of limits in Fubini on a compact rectangle rests on three conditions:

| Condition | What it gives |
|---|---|
| continuity of $f$ | local moduli of continuity at each point |
| compactness of the domain (Heine–Borel, 5.2) | uniformity—a single modulus on the whole rectangle |
| the Archimedean property of ℚ (3.4) | coordination of the partition levels in the two coordinates by one $N$ |

Without any one of the three the theorem in general form breaks down: for discontinuous functions or on noncompact domains there are classical counterexamples in which the iterated integrals disagree. With the three conditions a framework of the future justification appears: they give the synchronization of grids and control of the approximations. But—and this is the subject of the next section—the proof itself of the interchange of two limit processes requires the $L^1$ layer and dominated convergence, and in the repository it has not yet been assembled into a machine theorem.

### The Continuous Case: A Program, Not a Theorem

*From the volume — [chapter 5.7, this section](<math/Volume/05 Topology and Analysis of Processes/07 Fubini Theorem on Processes.md#the-continuous-case-a-program-not-a-theorem>).*

#### A Framework, Not a Proof

The three conditions of § 7.4 are the correct and standard path to the continuous Fubini. But by themselves they do *not prove* the theorem: they give an engineering framework for building synchronized two-dimensional grids. The interchange of two limit processes requires, beyond this framework, a separate layer—the approximation of a continuous function by step functions and control of the convergence of the integrals (of the dominated-convergence type). *This layer is not assembled here.* The repository has no single machine theorem “Fubini for continuous functions.”[^4]

#### The Bricks—and What Exactly They Are

The bricks for the future continuous case exist in the repository, and it is important to name each one *precisely*, without attributing to it a strength that belongs to something else.

*The exact step integral.* The file `StepIntegral.v` (20 Qed, 0 axioms) gives the exact integral of step functions over ℚ—the foundation of the Bishop–Cheng approach, on which everything else is the $L^1$ completion. This is the future *bearer* of the approximation; the theorem itself on approximating a continuous function by step functions is *not proved* in this chapter.

*The skeleton of dominated convergence.* The file `DominatedConvergence.v` (20 Qed, 0 axioms) gives the foundations at the *step* level: domination, $L^1$ convergence, convergence of integrals, the skeleton of the dominated convergence theorem. The file itself honestly notes that at the step level this theorem is almost trivial, and that the deep content arises in the passage to the $L^1$ completion. This is *not yet* the dominated convergence that proves the continuous Fubini.

*Compactness—with the ℚ limitation.* The file `HeineBorelComplete.v` (22 Qed, 0 axioms) gives the total boundedness of ℚ-intervals and uniform continuity *from the Lipschitz property*, plus the theory of $\varepsilon$-nets. But it also notes directly: the full Heine–Borel theorem and the passage “continuity $\Rightarrow$ uniformity” in general form over ℚ are *not available in the current layer*—only the Lipschitz special case or the assumption of a Lebesgue number is used. This is an honest boundary of the compactness instrument itself.

#### What Remains a Frontier

So the continuous Fubini is a *program*, not a theorem: the framework of three conditions is correct and the bricks are named, but all of them are of the step level, and the decisive step (the $L^1$ completion and dominated convergence on it, with a careful way around the ℚ limitation on uniformity) remains a frontier of process analysis. In the working map of the formalization (see the summary of the volume) this task stands as an explicit item.

### Generalizations and Applications

*From the volume — [chapter 5.7, this section](<math/Volume/05 Topology and Analysis of Processes/07 Fubini Theorem on Processes.md#generalizations-and-applications>).*

What follows are directions for which the step Fubini is the first finite prototype—*not* results of the current file.

*The n-dimensional generalization.* Fubini generalizes to integrals over $n$-dimensional domains; the constructive path is induction on dimension, reducing the $n$-dimensional integral to a one-dimensional one step by step. The code does not contain this generalization—it is sketched as a program.

*Applications.* The continuous Fubini, once it is assembled, is relied on by: the computation of volumes of multidimensional bodies; the reduction of multidimensional equations (in particular PDEs) to one-dimensional ones; the Laplace and Fourier transforms (Part VII); the construction of product measure (Part VI). All this is a perspective lying beyond the present chapter, not its consequences.

**Formalization of the subtopic:** [[math/db/src/analysis/DominatedConvergence.v.md|DominatedConvergence.v]] · [[math/db/src/analysis/FubiniProcess.v.md|FubiniProcess.v]] · [[math/db/src/analysis/HeineBorelComplete.v.md|HeineBorelComplete.v]] · [[math/db/src/analysis/StepIntegral.v.md|StepIntegral.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessFubiniGeneral.v.md|ProcessFubiniGeneral.v]] · [[math/db/src/RealPointSetoid.v.md|RealPointSetoid.v]]

## Formalization of the Topic

22 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/integral-calculus|formalization database]].

[[math/db/src/analysis/DominatedConvergence.v.md|DominatedConvergence.v]] · [[math/db/src/analysis/FTC.v.md|FTC.v]] · [[math/db/src/analysis/FubiniProcess.v.md|FubiniProcess.v]] · [[math/db/src/analysis/HeineBorelComplete.v.md|HeineBorelComplete.v]] · [[math/db/src/analysis/StepIntegral.v.md|StepIntegral.v]] · [[math/db/src/Differentiation.v.md|Differentiation.v]] · [[math/db/src/EVT_idx.v.md|EVT_idx.v]] · [[math/db/src/IntegralApplications.v.md|IntegralApplications.v]] · [[math/db/src/MeanValueTheorem.v.md|MeanValueTheorem.v]] · [[math/db/src/process/ProcessAnalysis.v.md|ProcessAnalysis.v]] · [[math/db/src/process/ProcessArithmetic.v.md|ProcessArithmetic.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessDerivative.v.md|ProcessDerivative.v]] · [[math/db/src/process/ProcessFTC.v.md|ProcessFTC.v]] · [[math/db/src/process/ProcessFubiniGeneral.v.md|ProcessFubiniGeneral.v]] · [[math/db/src/process/ProcessIntegral.v.md|ProcessIntegral.v]] · [[math/db/src/process/ProcessMCT.v.md|ProcessMCT.v]] · [[math/db/src/RealPointSetoid.v.md|RealPointSetoid.v]] · [[math/db/src/RiemannIntegration.v.md|RiemannIntegration.v]] · [[math/db/src/stdlib/ProcessIntegration.v.md|ProcessIntegration.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: The E/R/R labeling is in the headers of the files `ProcessIntegral.v` (elements, role) and `StepIntegral.v` (rules); here it is unfolded on the pattern of Part I.
[^2]: The E/R/R labeling is in the headers of the files `FTC.v` (objects) and `ProcessFTC.v` (processes); here it is unfolded on the pattern of Part I.
[^3]: The supporting file is `FubiniProcess.v` of the ToS Rocq repository (directory `src/analysis/`), 20 proved statements, 0 `Admitted`, 0 axioms. The names given below are from it.
[^4]: In the preliminary plan of the chapter the proof of the continuous case was mistakenly attributed to a nonexistent file `Fubini.v`; the file that exists, `FubiniProcess.v`, proves the step case. This has been corrected here.
