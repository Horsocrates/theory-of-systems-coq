---
title: "Chapter 2. Shadow, Derivative, Integral: Calculus as One Operation st"
lang: en
translationOf: "math/Том Математика/19 Нестандартный анализ над процессами/02 Тень, производная, интеграл исчисление как одна операция st.md"
sourceBlob: b3dd7b6778756c39cbf6cd27782d1815322e3263
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

In the previous chapter the infinitesimal became the process $\delta=1/(n+1)$. Now comes the opposite operation: the *shadow*, the standard part $\st$, which returns from a process to a standard value. The whole of differential and integral calculus rests on it.

*The flagship of the chapter: the derivative and the integral are ONE operation, the shadow of an infinitesimal expression. $f'(x)=\st\big((f(x+h)-f(x))/h\big)$ is one and the same for every infinitesimal $h$ that is nonzero at every step; $\int_0^1 f=\st\big(\sum_k f(k\delta) \delta\big)$. The increment is nonzero at every step—division and summation are legitimate; “$o=0$” is not a substitution of zero but the taking of the shadow at the end. This is how Berkeley’s paradox of the “ghosts of departed quantities” is laid open by machine.*

The shadow is a *partial* function, and there are three cases here. The process has a rational shadow (the Element side). The stages of the process converge among themselves, but there is no rational number to which they are close (the shadow is a number of Part IV, a role-limit). The process is bounded, but it has no shadow at all (a choice of subsequence is needed). We begin with the shadow itself.

## The Shadow: The Standard Part as a Partial Function

The standard part $\st(x)$ is the standard value to which the process $x$ is infinitely close. Where it exists, it is **unique**: two limits of one convergent process coincide—this is the L5 determinism of the shadow (mathematically, the ordinary uniqueness of the limit)[^1]. “Infinitely close” means: the difference $x-L$ is infinitesimal[^11]. This is the Element side.

There is a middle case as well. The process of approximations to $\sqrt2$ is a Cauchy process: its stages converge among themselves. But there is no rational number to which it is infinitely close. Its shadow is a number of Part IV, that is, this very process up to an infinitesimal difference: a role-limit. A Cauchy process has a rational shadow exactly when the number it defines is an Element[^12].

Finally, the shadow may not exist at all: it is **partial**. The canonical witness is the oscillator $\mathrm{alt}(n)=(-1)^n$: $1,-1,1,-1,…$ It is *bounded* but *not Cauchy* and **has no shadow**[^2]. To assign it a shadow, one must CHOOSE which subsequence is the limit: “the evens are large”—shadow $+1$; “the odds are large”—shadow $-1$. Two incompatible values[^3]—there is no canon: the shadow is completed only by an external choice of tail (the even or the odd subsequence), and an ultrafilter is the global version of such a choice (a role-limit, Chapter 4).

*And here is the machine bridge to Chapter 1: $\mathrm{alt}=E-O$, the difference of the same indicators of the evens and the odds whose PRODUCT was a zero divisor[^4]. One undecided Evens/Odds split shows itself twice: additively, as an oscillator without a shadow; multiplicatively, as a zero divisor. The same boundary, two algebraic forms.*

## The Derivative through the Infinitesimal: Berkeley’s Paradox Laid Open

The derivative is the shadow of the difference quotient, *one and the same* for every infinitesimal increment that is nonzero at every step. A single increment is not enough: for the absolute value at zero, the quotient along $\delta$ has the shadow $1$, along $-\delta$ the shadow $-1$, and there is no derivative there. The ordinary derivative, through $\varepsilon$ and a bound for $h$, gives a single shadow along every increment. The converse is proved at a price no greater than $\mathrm{LPO}_\omega$ and without the axiom of choice: a bad increment, if there is one, is found by a search through fractions. When the secant slopes near the point are Lipschitz—as they are for every polynomial—or monotone, as for a convex function, the converse is proved without this premise: in the first case a single increment suffices, in the second two, $+\delta$ and $-\delta$. The rules of differentiation—the sum, the product, the quotient, the composite function—are proved directly for the single shadow[^13].

Take $f(x)=x^2$. The increment $\delta$ is nonzero at every step, so division is legitimate (no $0/0$), and pointwise

$$
\frac{f(x+\delta)-f(x)}{\delta}=2x+\delta
$$

*exactly*—an identity of field algebra on the Element side[^5]. The remainder is exactly $\delta$; the shadow removes it, and $f'(x)=2x$ **exactly**[^6].

This is where Berkeley’s paradox is laid open. The classical charge against fluxions is that they divide by $o$ as by a nonzero quantity, THEN set $o=0$—phantoms of vanished quantities (Berkeley’s *ghosts of departed quantities*). There is no contradiction: $\delta$ is a process, at every step $\delta_n>0$ (we divide legitimately), and nowhere does it “become” zero; “$o=0$” is a separate operation, the taking of the *shadow* (the limit of the process). The ghost is $\delta_n$: nonzero at each step, vanishing only in the shadow.

The same device carries the cube through as well: from the identity $(f(x+\delta)-f(x))/\delta = 3x^2+3x\delta+\delta^2$ the remainder $3x\delta+\delta^2$ is bounded by $(3|x|+1) \delta$ and vanishes in the shadow, so that $f'(x^3)=3x^2$ **exactly**[^7]. And the finitization boundary: the limits $2x$ and $3x^2$ are *rational* for rational $x$, and the processes $2x+\delta_n$ and $3x^2+3x\delta_n+\delta_n^2$ converge INSIDE the Element side. So it is for *every polynomial*: along any infinitesimal increment the quotient has a single shadow—the value of the derivative polynomial, also with rational coefficients; for $x^{n+1}$ this is $(n+1)x^n$. Transcendental functions take their values among the numbers of Part IV. For them the first steps have been made: for the quotient of the partial sums of the exponential series at zero and of the logarithmic series at the number one the shadow equals $1$; at a rational point $x$ the quotient for the exponential series and the process of Part IV—the exponential at the point $x$—draw together: their difference tends to zero[^14].

## The Integral Is the Shadow of a Hyperfinite Sum

The integral is the same shadow operation, only over a sum. The left Riemann sum for $f(x)=x$ with $n$ subintervals (step $1/n$—the same infinitesimal grid $\delta$ as the increment of the derivative; points $k/n$) is $\sum_{k<n}(k/n)(1/n)$. This is a *process of finite sums* (hyperfinite in the process reading), not a substituted formula; its closed form is expressed through Gauss’s sum $\sum_{k<n}k=n(n-1)/2$, proved over $ℕ$[^8]. Explicitly, the sum equals $\tfrac12-\tfrac{1}{2n}$ (the finite sum itself), and its *shadow* (the limit of the process) equals $\int_0^1 x=\tfrac12$ **exactly**[^9]: the grid $\delta$ is nowhere zero (we summed legitimately), $\tfrac12$ is reached only in the shadow, and the remainder $\tfrac{1}{2n}$ vanishes.

*Here is the heart of nonstandard analysis: $\int=\st\!\big(\sum f(k\delta) \delta\big)$ and $f'=\st\!\big(\Delta f/\delta\big)$—BOTH halves of the calculus are one operation $\st$ over processes with an infinitesimal $\delta$. And again the Element: the limits $\tfrac12$ and $\tfrac13$ are rational, and so is the integral of every polynomial over a segment with rational endpoints.*

By the same device $\int_0^1 x^2=\tfrac13$ is also closed by machine (through $6\sum k^2=n(n-1)(2n-1)$: the sum is $\tfrac13-\tfrac1{2n}+\tfrac1{6n^2}$, the shadow $=\tfrac13$)[^10]. In the general case a closed form of the sum is not needed. The sum of the thin shares of a polynomial $p$ over a segment $[a,b]$ differs from $F(b)-F(a)$ by an infinitesimal, where $F$ is the polynomial whose derivative is $p$: the coefficient of $x^k$ is divided by $k+1$. Hence $\int_0^b x^k=\tfrac{b^{k+1}}{k+1}$ for every $k$, and the two shadows are mutually inverse: the derivative of the integral with respect to the upper endpoint is $p$ itself[^15]. For every function uniformly continuous on a segment, the sums converge among themselves—its integral is a number of Part IV; whether it is rational is a separate question[^16].

## E/R/R Analysis: Calculus as a Shadow

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the shadow $\st$: single-valued where it exists (L5 determinism); $\delta\neq 0$ at every step makes division and summation legitimate; the difference quotient and the Riemann sum are *exact* identities (the derivative plus remainder $\cdot\delta$; the closed form through Gauss’s sum), and the shadow removes the remainder. One operation $\st$ generates both halves of analysis.

**Roles (L4).** $\delta$ has the role of the increment and the grid (infinitesimal, nonzero); the difference quotient, the role of the slope of the secant; the Riemann sum, the role of the approximation of area; $\st$, the role of the shadow; the derivative and the integral are the tangent and the area as shadows.

**Elements (L1 + P4).** The bearers are processes $ℕ\toℚ$: $\delta_n=1/(n+1)$, the difference quotients $2x+\delta_n$, the partial sums $\tfrac12-\tfrac{1}{2n}$. They are finitely actual at every stage; the shadow is not a term of the process but its limit.

**Well-formedness check.** The rule is the shadow and the exact identities; the roles are the increment, the slope, the area, the shadow; the elements are rational processes; there are no overlaps. The oscillator $\mathrm{alt}$ is an element as a system: the values $\pm 1$ alternate, the role is the oscillator, while the value of the shadow is *not determined internally* $\Rightarrow$ the system is incomplete $\Rightarrow$ an external choice is needed (a role-limit).

**What the analysis yields.** It reduces the calculus to one shadow operation over the infinitesimal and names where it remains on the Element side (a polynomial: the limits $2x$ and $\tfrac12$ are rational) and where the role-limit begins (a number without a rational value; the shadow of a bounded divergent process requires a choice of subsequence). And it connects the additive form of the gap (an oscillator without a shadow) with the multiplicative one (the zero divisor of Chapter 1): one Evens/Odds split.

From this split the next chapter extracts the common root: one undecided distinction generates *three* algebraic forms—a zero divisor, an oscillator without a shadow, and non-invertibility. The ring of germs is not a field, and there is exactly one reason for this.

---

[^1]: `shadow_unique`: `converges` $x\;L_1$ and `converges` $x\;L_2$ imply $L_1=L_2$; convergence is taken two-sidedly ($-\varepsilon<x_n-L<\varepsilon$), purely linearly. Constants converge to themselves and have a shadow (`const_has_shadow`). In `StandardPart.v` (12 `Qed`); the algebra of the standard part under addition, multiplication, and the inversion of a nonzero shadow (`converges_add`, `converges_mul`, `converges_inv`) is in `src/nonstandard/InfinitesimalCalculusAndTranscendentals.v` (70 `Qed`). Machine-checked, 0 axioms.
[^2]: `alt_bounded`, `alt_not_cauchy`, `no_shadow_for_alt`: $\mathrm{alt}$ is bounded ($|\cdot|\le 1$), but neighboring terms differ by $2$, and a supposed shadow $L$ would have to lie near $+1$ and near $-1$ at once—a contradiction. In `StandardPart.v`. Machine-checked, 0 axioms.
[^3]: `alt_shadow_mod_evens` (shadow $=1$) and `alt_shadow_mod_odds` (shadow $=-1$). In `StandardPart.v`. Machine-checked, 0 axioms.
[^4]: `alt_decomp`: $\mathrm{alt}_n=E_n-O_n$. In `StandardPart.v`. Machine-checked, 0 axioms.
[^5]: `dq_sq`: $\operatorname{diffquot}\;f_{\mathrm{sq}}\;x\;n = 2x+\delta_n$, given $\delta_n\neq 0$ (`delta_nonzero`). In `DerivativeViaInfinitesimal.v` (15 `Qed`). Machine-checked, 0 axioms.
[^6]: `deriv_sq` (the flagship): `converges` $(\operatorname{diffquot}\;f_{\mathrm{sq}}\;x)\;(2x)$; plus $f'(x)=1$ (`deriv_id`) and $f'(c)=0$ (`deriv_const`). The summary theorem `derivative_summary` (in `DerivativeViaInfinitesimal.v`, 15 `Qed`). Machine-checked, 0 axioms.
[^7]: `dq_cube` (the exact identity) and `deriv_cube`: $f'(x^3)=3x^2$ through the shadow, the remainder estimated through the absolute value of the difference. In `DerivativeViaInfinitesimal.v`. Machine-checked, 0 axioms.
[^8]: `rsumlin_closed` (the termwise sum in closed form, not a substituted formula) and `sumk_closed_Q` ($2\sum k=n(n-1)$). In `HyperfiniteSum.v` (16 `Qed`). Machine-checked, 0 axioms.
[^9]: `integral_x_closed` ($=\tfrac12-\tfrac12\cdot\tfrac1n$) and `integral_x_converges` ($\int_0^1 x=\tfrac12$). The summary theorem `hyperfinite_sum_summary` (in `HyperfiniteSum.v`, 16 `Qed`). Machine-checked, 0 axioms.
[^10]: `rsumquad_closed`, `sumk2_closed_Q`, `integral_xsq_converges` (in `HyperfiniteSum.v`). Machine-checked, 0 axioms.
[^11]: `shadow_is_an_infinitesimal_difference` (in `GermRing.v`, 31 `Qed`). Machine-checked, 0 axioms.
[^12]: `a_cauchy_process_without_a_rational_shadow`, `shadow_is_rational_iff_number_is_an_element`; summary `three_cases_of_the_shadow` (in `GermRing.v`). Machine-checked, 0 axioms.
[^13]: `one_step_does_not_define_the_derivative`, `derivative_is_the_shadow_along_every_step`, `one_shadow_gives_the_derivative` (in `DerivativeEveryInfinitesimal.v`, 20 `Qed`, where `LPO_omega` stands as a premise of the last theorem). In `src/nonstandard/InfinitesimalCalculusAndTranscendentals.v` (70 `Qed`) the rules of differentiation are proved directly for the single shadow: the sum, the product, the reciprocal, the quotient (`one_shadow_add`, `one_shadow_mul`, `one_shadow_inv`, `one_shadow_div`), and the chain rule (`one_shadow_chain`; the outer function takes equal fractions to equal ones). The converse passage to the ordinary derivative is proved without `LPO_omega` under a condition on the secants: if the secant slopes near the point are Lipschitz, the single increment `delta` suffices (`lipschitz_secant_single_step_gives_derivative_0ax`, the equivalence `lipschitz_secant_one_shadow_iff_derivative_0ax`; for every polynomial the secant slopes are Lipschitz—`polynomial_has_locally_lipschitz_secant`); if the secant slopes near the point are monotone, as for a convex function, two increments suffice, $+\delta$ and $-\delta$ (`convex_two_steps_give_derivative_0ax`). For every function the premise `MP_antitone_sigma1` is sufficient; it follows from `LPO_omega`, and whether it is weaker is not proved (`lpo_omega_implies_mp_antitone_sigma1`, `mp_antitone_sigma1_gives_the_derivative`). On the family of spike functions `spike_fn` the statement “every function of the family has at zero the derivative $0$” is equivalent to `LPO` (`every_spike_differentiable_iff_LPO`).
[^14]: `polynomial_has_one_shadow`, `power_has_one_shadow` (in `DerivativeEveryInfinitesimal.v`, 20 `Qed`) and the local Lipschitz property of the secants of every polynomial `polynomial_has_locally_lipschitz_secant` (in `src/nonstandard/InfinitesimalCalculusAndTranscendentals.v`, 70 `Qed`). The exponential and logarithmic series are there too. Along every infinitesimal increment $h$ that is nonzero at every step, the quotient $(E_{n+1}(h_n)-1)/h_n$, where $E_k$ is the partial sum of the exponential series, has the shadow $1$ (`exp_zero_hyperfinite_shadow`); the quotient of the partial sum of the series $\ln(1+u)$ at the point $h_n$ by $h_n$ has the shadow $1$ (`ln_one_hyperfinite_shadow`). The partial sums of the exponential series at a rational point $x$ form the Cauchy process `exp_real` (`exp_partial_is_cauchy`), and the difference between the quotient $(E_{n+1}(x+h_n)-E_{n+1}(x))/h_n$ and the $n$-th term of this process tends to zero (`exp_true_quotient_shadow_is_exp_real`). For the logarithm the case of the point $1$ is proved. Machine-checked, 0 axioms.
[^15]: `integral_of_a_polynomial`, `integral_of_a_power`, `the_integral_and_the_derivative` (in `IntegralPowerShadow.v`, 18 `Qed`). Machine-checked, 0 axioms.
[^16]: `the_integral_is_a_number` (in `IntegralPowerShadow.v`, 18 `Qed`) is a reading of the theorem `ucont_riemann_integrable` (in `src/process/ProcessRiemannComplete.v`, 40 `Qed`). Machine-checked, 0 axioms.

---

Part: [[19 Nonstandard Analysis over Processes|Part XIX. Nonstandard Analysis over Processes]] · Volume: [[math/index|“Mathematics”]]

Concepts: [[Paradox]]

Navigation: ← [[math/Volume/19 Nonstandard Analysis over Processes/01 Infinitesimal as Process|Chapter 1. The Infinitesimal as a Process]] · [[math/Volume/19 Nonstandard Analysis over Processes/03 A Ring Not a Field One Gap Three Forms|Chapter 3. A Ring, Not a Field: One Gap, Three Forms]] →
