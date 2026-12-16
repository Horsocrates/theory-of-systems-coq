---
title: "Chapter 5. L¹ and L²: Spaces as Processes, Completeness as Constructibility"
lang: en
translationOf: "math/Том Математика/06 Меры и интегрирование/05 L^1 и L^2 пространства как процессы, полнота как конструируемость.md"
sourceBlob: 8d00e347a614c993acb15a6c362440042afdc3f2
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### From the Integral to Spaces

Chapters 6.1–6.4 built measure, the Lebesgue integral, and the apparatus for passing to the limit under the integral. The present chapter takes the next step: it assembles *function spaces* from the integral—$L^1$ and $L^2$. $L^1$ is the completion of step functions in the integral norm $\|f\|_1=\int|f|$; it was already built in Chapter 6.3 as a process. $L^2$ is the space of functions with finite $\int|f|^2$, equipped with an *inner product* $\langle f,g\rangle=\int fg$, and therefore with geometry: lengths, angles, orthogonality. This geometry is the new material of the chapter: it turns analysis into geometry, and it is $L^2$, a Hilbert space, that will become the stage for operators and quantum mechanics (Chapter 6.6, then physics).

### Where Infinity Hides—and What Is Proved

The main question about any such space is *completeness*: does every sequence that “converges in itself” (Cauchy) have a limit *inside* the space? The classical answer for $L^2$, the Riesz–Fischer theorem, says yes; but the classical proof drags in a completed measure, the choice of a subsequence almost everywhere, and the limit function as a ready object. This is where nonconstructivity hides.

ToS rereads completeness the same way as everywhere in Part VI: *completeness is the constructibility of the limit-process*, not existence obtained by Zorn or the Axiom of Choice. We hold to the three levels of rigor. *Proved without axioms* (on a finite support of $N$ points, at every stage): the Cauchy–Schwarz inequality (through the sum-of-squares identity), the square-root-free squared estimate for the $L^2$ distance, best approximation and the general Bessel inequality, Parseval’s identity as a *finite criterion of the completeness of an expansion*, and Riesz–Fischer *by construction*: the limit of a Cauchy sequence is built coordinatewise. *Remains an honest boundary* (P4): the completed infinite-dimensional $\ell^2/L^2$—where the norm is a sum over *all* coordinates ($N\to\infty$)—and a completed orthobasis; these are role-limits, not actualizable objects. We hold this boundary explicitly in every section.[^1]

### The E/R/R Framework of the Chapter

Before building, let us set out the framework of the system in the generating order
Rules $\to$ Roles $\to$ Elements; the full analysis with a table and a check of correctness is in § “E/R/R Analysis: The $L^2$ Space as a System.” The chapter introduces a system: the space $L^2$.

**Rules ($\leftrightarrow$ L5).** The geometry of the inner product (Cauchy–Schwarz, best approximation, Bessel, Parseval) and completeness as the constructibility of the limit-process. These rules organize everything else.

**Roles ($\leftrightarrow$ L4).** The inner product is a pairing (geometry); the norm is a magnitude (energy); the coordinate $\langle e_k,f\rangle$ is a projection; the limit $f_\infty$ is a role-limit.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** Rational
values $f_i$ and finite sums at every stage; the completed $\ell^2$ lies outside the elements (the P4 boundary).

The subsequent sections fill in the framework: § “The Inner Product and the Cauchy–Schwarz Inequality”—the pairing and Cauchy–Schwarz; § “Best Approximation: Projection, Pythagoras, Bessel”—projection and Bessel; § “Parseval: A Finite Criterion of Completeness”—Parseval; § “Riesz–Fischer: Completeness by Construction”—completeness as a limit.

## $L^1$: The Result of Chapter 6.3 and Its Place in the Hierarchy

The present chapter does not build the space $L^1$ anew: it was built in Chapter 6.3. Let us recall the result: *an integrable function is a limit of step functions in the integral norm* $\|f\|_1=\int|f|$, that is, a Cauchy sequence of step functions. The space $L^1$ itself is the type of such Cauchy processes, up to the relation “to coincide in the mean” ($\|f-g\|_1\to0$, the process reading of “almost everywhere”). The completeness of $L^1$ is then a *property of the construction*: $L^1$ *is* the space of Cauchy processes of step functions. The limit of a sequence of integrable functions with a given rate of approach is built directly, along the diagonal, and this is proved: `l1_on_riesz_fischer_complete`, 0 axioms.[^2]

Where, then, is the place of $L^2$ relative to $L^1$? On a finite sample of $N$ points both measure the same function, and the proved Cauchy–Schwarz inequality (§ “The Inner Product and the Cauchy–Schwarz Inequality”) links them at once: taking the constant one as the second argument, we get

$$
\Big(\textstyle\sum_{i<N}|f_i|\Big)^2 \;\le\; \Big(\textstyle\sum_{i<N}|f_i|^2\Big)\cdot N,
  \quad\text{that is,}\quad \|f\|_1^2 \;\le\; N \|f\|_2^2 .
$$

$L^2$ control implies $L^1$ control (on $N$ points): closeness in the mean square gives closeness in the mean.[^3]

*$L^1$ is the background built in 6.3; $L^2$ is the new geometry. Their connection on a finite sample is one application of Cauchy–Schwarz.* On passing to seamless dyadic step functions on $[0,1]$, where the cell width $2^{-n}$ is already built into the integral, the factor $N$ cancels against $2^{-n}$, giving an exact continuum bridge $\|w\|_{L^1([0,1])}^2 \le \|w\|_{L^2([0,1])}^2$ (`dyadic_l1_sq_le_l2_sq`, 0 axioms); the full set-theoretic inclusions $L^2\subset L^1$ of ready, completed spaces lie, for their part, on the common P4 boundary.

### The Martingale Radon–Nikodym Theorem: From a Tower of Measures to a Density in $L^1$

It is precisely this bridge $\|w\|_1^2 \le \|w\|_2^2$ that makes it possible to prove, with no axioms, the classical culmination of the link between measure and integral—the **constructive Radon–Nikodym theorem** (`ProcessLebesgueHaarRadonNikodym.v`, 0 axioms). In the order of ToS a measure on $[0,1]$ is given by a *projective dyadic tower* $\mu = \{\mu_n(i)\}_{i<2^n}$ (`DyadicMeasureTower`): by nonnegative masses of the binary cells $I_{n,i}=[i2^{-n},(i+1)2^{-n})$, made consistent by the rule of finite additivity $\mu_n(i)=\mu_{n+1}(2i)+\mu_{n+1}(2i+1)$. Dividing the mass of a cell by its length $2^{-n}$, we obtain at each stage $n$ a step density $f_n^\mu(x)=2^n\mu_n(i)$ (`rn_step_fun`), which satisfies the exact **martingale property of conditional expectation** $f_n^\mu(i)=\tfrac12\bigl(f_{n+1}^\mu(2i)+f_{n+1}^\mu(2i+1)\bigr)$ (`rn_martingale_property`) and coincides with the $2^n$-term partial sum of the single Haar series of the measure $\mu$ (`rn_eq_haar_partial_sum`, see Chapter 7.4).

From the martingale orthogonality of the increments it follows that the quadratic Rényi energy $E_n(\mu):=\|f_n^\mu\|_{L^2}^2$ is monotonically nondecreasing (`rn_energy_monotone`) and obeys the exact Pythagorean law $\|f_n^\mu-f_m^\mu\|_{L^2}^2 = E_n(\mu)-E_m(\mu)$ for all $m\le n$ (`rn_l2_diff_eq_energy_gap`). Joining it with the Cauchy–Schwarz bridge $\|f_n^\mu-f_m^\mu\|_{L^1}^2 \le \|f_n^\mu-f_m^\mu\|_{L^2}^2$, we obtain the **constructive Radon–Nikodym theorem** (`radon_nikodym_l2_tower`): *if the Rényi energy $E_n(\mu)$ forms a Cauchy process, then the martingale $(f_n^\mu)$ converges to an integrable Radon–Nikodym derivative $\frac{d\mu}{d\lambda}\in\mathrm{L1On}\ 0\ 1$ (`rn_derivative`), whose integral over each dyadic cell $I_{k,i}$ recovers exactly the original mass $\mu_k(i)$*. The picture is closed from both sides: for the quadratic tower $\mu_n(i)=\frac{2i+1}{4^n}$ the energy equals $E_n=\frac43-\frac{1}{3\cdot 4^n}\to\frac43$, and the density so built coincides, in the sense of `l1_on_equiv`, with the continuous function $f(x)=2x$ (`linear_density_rn_is_2x`); by contrast, for the singular Dirac measure $\delta_0$ the energy blows up as $E_n(\delta_0)=2^n$, and the $L^1$ distance between neighboring stages is exactly $1$ at *every* step (`~ l1_close 0 1 (rn_step_fun dirac0_tower (S n)) (rn_step_fun dirac0_tower n) 1`, thanks to the minimality of the norm, `dyadic_sf_norm_minimal`), so that the singular measure is cut off already in `L1On 0 1` itself (`dirac0_singular_not_radon_nikodym`). Absolutely continuous measures with unbounded $L^2$ energy (such as the density $\tfrac{1}{2\sqrt{x}}\in L^1\setminus L^2$, which requires the Dunford–Pettis criterion of uniform integrability) honestly remain outside the energy $L^2$ criterion.

## The Inner Product and the Cauchy–Schwarz Inequality

The inner product of two functions (on a finite support or on a sample of $N$ points) is $\langle f,g\rangle=\sum_{i<N} f_i g_i$, and the norm is $\|f\|^2=\langle f,f\rangle$. This is a finite sum at every stage: the bearer is rational values, and the sum is actually finite (P4).

The cornerstone inequality of $L^2$ geometry is *Cauchy–Schwarz*:

$$
\langle f,g\rangle^2 \;\le\; \|f\|^2 \|g\|^2 .
$$

It says that “the cosine of an angle is no greater than one,” and it is proved *exactly, without axioms*, through Lagrange’s identity, which expresses the gap as a sum of squares:

$$
\|f\|^2\|g\|^2-\langle f,g\rangle^2
  \;=\;\tfrac12\sum_{i,j}(f_i g_j-f_j g_i)^2 \;\ge\;0 .
$$

The right-hand side is nonnegative as a sum of squares of rational quantities: neither completeness nor a passage to the limit is needed here.[^4]

### Polarization: The Norm Remembers the Product

The inner product is symmetric, $\langle f,g\rangle=\langle g,f\rangle$, and from it, by *polarization*, the whole bilinear structure is recovered: the product is expressed through norms alone,

$$
\langle f,g\rangle \;=\; \tfrac12\bigl(\|f+g\|^2-\|f\|^2-\|g\|^2\bigr).
$$

This identity is pure finite algebra, and it shows that the geometry of $L^2$ is entirely encoded in a single norm.[^5]

**Cauchy–Schwarz is a purely finite-arithmetic fact.** The geometry of $L^2$ (angles, projections, orthogonality) stands not on a completed space but on the nonnegativity of a sum of squares, at every finite stage.

## The Squared $L^2$ Distance and the Square-Root-Free Estimate

The inner product sets the square of the distance $d^2(f,g)=\|f-g\|^2$. The classical *metric* $d=\sqrt{d^2}$ would require extracting a square root—and a root in ToS is not a number but a *process* (ℝ as `RealProcess`, $ℕ\toℚ$): we are not entitled to actualize it as a ready object. Therefore we work with the *square* of the distance, the part of it that lives in ℚ, and prove the square-root-free squared estimate

$$
d^2(f,h)\;\le\;2 d^2(f,g)+2 d^2(g,h),
$$

whose gap is the sum of squares $\sum_i\bigl(f_i-2g_i+h_i\bigr)^2\ge0$, proved exactly and without axioms.[^6]

*An important reservation.* What is proved is *not* the classical triangle inequality
$d(f,h)\le d(f,g)+d(g,h)$ but its square-root-free squared substitute, sufficient for *energy control* (estimates through the square of the norm). The full metric is obtained by extracting the root, that is, by passing to the real / process-real layer; in the ℚ-part that we keep, there is no root. This is the same discipline as in Chapters 6.1–6.4: compute in the rational, without turning the root into a ready number.

## Best Approximation: Projection, Pythagoras, Bessel

An *orthonormal* (ON) system is a finite family $\{e_k\}_{k<K_0}$ with $\langle e_i,e_j\rangle=1$ for $i=j$ and $0$ otherwise. The *projection* of a function $f$ onto the first $K\le K_0$ directions is the sum $P_K f=\sum_{k<K}c_k e_k$ with coefficients $c_k=\langle e_k,f\rangle$; the *remainder* is $r_K=f-P_K f$. The core of the theory is the *identity for the norm of the remainder*:

$$
\|r_K\|^2 \;=\; \|f\|^2-\sum_{k<K}c_k^2 .
$$

It is proved by induction on $K$ and relies on the *linearity of the inner product over a finite expansion* $\langle h,\sum_{k<K}c_k e_k\rangle=\sum_{k<K}c_k\langle h,e_k\rangle$—and this is an interchange of a double finite sum, a discrete analogue of Fubini’s theorem from Chapter 5.7 (the end of Part V)—plus orthogonality.[^7]

For a single unit direction the identity takes the form of the *Pythagorean theorem*:

$$
\|f\|^2 \;=\; \langle e,f\rangle^2 + \|f-\langle e,f\rangle e\|^2,
$$

that is, the energy splits into the share along $e$ and the energy of the remainder, and the remainder is orthogonal to $e$. Geometrically: the projection splits off the orthogonal component, and the coefficient $c=\langle
e,f\rangle$ is exactly the share that lies along the direction.[^8]

From the nonnegativity $\|r_K\|^2\ge0$ follows at once the *general Bessel inequality*:

$$
\sum_{k<K}c_k^2 \;\le\; \|f\|^2 \quad(\text{for any ON system and any }K\le K_0).
$$

The energy collected over $K$ directions does not exceed the full energy $\|f\|^2$: projection does not create energy; it only redistributes it.[^9]

## Parseval: A Finite Criterion of Completeness

*Equality* in Bessel, *Parseval’s identity*, holds exactly when the remainder vanishes:

$$
\sum_{k<K}c_k^2=\|f\|^2 \quad\Longleftrightarrow\quad \|r_K\|^2=0
  \quad\Longleftrightarrow\quad \text{the expansion exactly recovers }f .
$$

The last equivalence holds because over ℚ a finite sum of squares equals zero if and only if each term is zero.[^10]

*What “completeness” means here.* Strictly: for a fixed truncation to $N$ coordinates, the first $K$ directions *recover every coordinate* $m<N$. This is a finite criterion of the completeness *of a given expansion at a given truncation*, not a statement about a completed infinite orthonormal basis. Parseval holds exactly for those systems that exhaust the vector at this $N$; an infinite basis ($K,N\to\infty$) and the unconditional equality for a completed ONB are a role-limit (P4).

## Riesz–Fischer: Completeness by Construction

Completeness is the heart of the Riesz–Fischer theorem: every $L^2$-Cauchy sequence $\{f_n\}$ has a limit in $L^2$. Classically the limit is a ready function obtained by choosing a subsequence and taking a limit almost everywhere. ToS *builds* it, and moreover without any choice.

The engine of the construction is the inequality *“one coordinate is no greater than the norm”*: for each
$i<N$ we have $(a_i)^2\le\|a\|^2$ (one term is no greater than a sum of nonnegative terms). Hence, if $\{f_n\}$ is Cauchy in the $L^2$ norm, then *each coordinate* $\bigl(f_n(i)\bigr)_n$ is a Cauchy sequence in ℚ. And a Cauchy sequence in ℚ is exactly a real number as a process: `RealProcess` ($ℕ\toℚ$) with the Cauchy condition `is_Cauchy`. Therefore the limit *is built coordinatewise*: coordinate $i$ is a process real

$$
f_\infty(i)\;:=\;\bigl(n\mapsto f_n(i)\bigr).
$$

No choice at all: the limit is the sequence itself, reread as a vector of process reals. Then the convergence “$\|f_n-f_\infty\|_2\to0$” *unfolds into the Cauchy condition itself*: the stage-$s$ rational approximation of the limit $f_\infty$ is exactly $f_s$.[^11]

**The completeness of $L^2$ is not the existence of a limit but its constructibility.** The limit is not “chosen” from a completed space (Zorn, AC) but *built* as a process from the sequence itself.

*An honest boundary (the most important reservation of the chapter).* The proved theorem works at a *fixed finite truncation* $N$: the square of the norm is a finite sum over $N$ coordinates, and from $L^2$-Cauchy in this finite norm a coordinatewise limit-process is built—this is the constructive *core* of Riesz–Fischer. The full infinite-dimensional Riesz–Fischer theorem for a completed $\ell^2/L^2$, where the norm contains a sum over *all* coordinates ($N\to\infty$), and the limit as a *separate completed* real object remain a role-limit / the P4 boundary. We build the core; the completed infinite-dimensional space we mark.

## E/R/R Analysis: The $L^2$ Space as a System

### Analysis in the Generating Order

The framework of the system was set at the beginning (§ “The E/R/R Framework of the Chapter”); here we unfold it with a table and a check of correctness (well-formedness). The reservation about the level is the same as before: the “space” here is a substantive interpretation of the process carrier, not an object literally typed as `System`. We conduct the analysis in the generating order
Rules $\to$ Roles $\to$ Elements.

**Rules ($\leftrightarrow$ L5).** The geometry of the inner product: Cauchy–Schwarz, polarization, the square-root-free squared estimate of the distance, best approximation (Pythagoras), the general Bessel inequality, the finite Parseval criterion. And the rule of completeness: *completeness is the constructibility of the limit-process* (Riesz–Fischer by construction, at a fixed $N$). The universal layer is L1–L5 and P4, which moves the completed ONB and the infinite-dimensional $\ell^2$ beyond the boundary.

**Roles ($\leftrightarrow$ L4).** The inner product
$\langle f,g\rangle$ is the role-pairing that carries geometry. The norm $\|f\|$ is the role-magnitude (energy). The coefficient $c_k=\langle e_k,f\rangle$ is the role-coordinate (projection onto a direction). The limit $f_\infty$ is a role-limit: the tail of the sequence, reread as a vector of process reals. Completeness is a role-property of the system: the constructibility of the limit, not its choice.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite at
every stage: the rational values $f_i$, the finite sums $\sum_{i<N}$ and $\sum_{k<K}$, the coefficients $c_k$. The completed $\ell^2$, a completed orthobasis, the limit as a ready real number, and the sum over all coordinates ($N\to\infty$) do not belong to the elements.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| Cauchy–Schwarz; square-root-free estimate; Pythagoras / Bessel; Parseval criterion; completeness as constructibility | HOW the geometry and completeness of $L^2$ are organized | Rules ($L5$) |
| inner product; norm; coordinate $c_k$; limit $f_\infty$ | WHAT FOR the bearers are significant: roles of geometry and of the limit | Roles ($L4$) |
| values $f_i$; sums $\sum_{i<N},\sum_{k<K}$; coefficients $c_k$ (finite, at a given $N$) | WHAT exists at each stage (P4) | Elements ($L1$, P4) |

The analysis is well-formed: each component falls into exactly one category, and none refers to itself (P1). The inner product and the norm are roles over value-elements, not elements themselves; completeness is a rule, not an object; the completed $\ell^2$ lies outside the elements.

### What the Analysis Yields

The analysis shows that $L^2$ in ToS is not a completed Hilbert space but a *process geometry* at a fixed finite $N$: the rules (Cauchy–Schwarz, the square-root-free distance, best approximation, Bessel, Parseval) are proved at finite stages without axioms, and completeness is read as the constructibility of the limit—it is built coordinatewise, not chosen. Infinity—the completed basis, the infinite-dimensional
$\ell^2$, the sum over all coordinates—is honestly moved to the P4 boundary and marked as a role-limit. This is the same line of honesty as in Chapters 6.1–6.4: the infinitary step is not hidden in a ready object but named and placed on the boundary.

Having obtained a space with an inner product, a squared distance, best approximation, orthonormal expansions, and completeness by construction, we are ready for its *operators*. The next chapter introduces self-adjoint operators on $L^2$, their spectrum, and the orthogonality of eigendirections—and carries the line through to the canonical commutator, the harmonic oscillator, and Schrödinger evolution, through which the $L^2$ apparatus becomes a bridge to quantum mechanics.

---

[^1]: The supporting files in the directory `src/process/` of the ToS Rocq repository: `ProcessL2CauchySchwarz.v`, `ProcessL2Triangle.v`, `ProcessL2Bessel.v`, `ProcessL2BesselGeneral.v`, `ProcessL2Parseval.v`, `ProcessL2RieszFischer.v`, `ProcessL2Orthonormal.v` (adjoining them are the list proof of Cauchy–Schwarz in `analysis/CauchySchwarz.v`, 17 Qed, 0 axioms, and the tower of finite-dimensional embeddings $ℚ^n \hookrightarrow ℚ^{n+1}$ with orthoprojectors in `ProcessFiniteDim.v`, 30 Qed, 0 axioms; the early synthesis file `ProcessL2HilbertSynthesis.v` linked the old modules before `ProcessL2Orthonormal.v` was introduced and kept in its second bridge the unsatisfiable premise of orthonormality at all indices—see note 9). All seven supporting files have 0 axioms (`Print Assumptions`: `Closed`). The theorem names are in the notes below.
[^2]: The file `ProcessL1Integrable.v` (directory `src/process/`, 83 proved statements, 0 axioms): `L1On` (representatives), `l1_close` (closeness in the integral norm), `on_integral`, `l1_on_equiv` ($\|f-g\|_1\to0$; that this is an equivalence relation is `l1_on_equiv_equivalence`), `step_to_l1_on`. The linear structure and the regular diagonal Riesz–Fischer completeness of `L1On` (`l1_on_add`, `l1_on_scale`, `l1_on_riesz_fischer_complete`), as well as the constructive martingale Radon–Nikodym theorem (`DyadicMeasureTower`, `rn_martingale_property`, `rn_l2_diff_eq_energy_gap`, `radon_nikodym_l2_tower`, `linear_density_rn_is_2x`, `dirac0_singular_not_radon_nikodym`), are proved at 0 axioms in `ProcessLebesgueHaarRadonNikodym.v` (139 Qed + 6 Defined). The former file `L1Space.v` (directory `src/analysis/`, 16 proved statements): the type `L1Process`, for stages on a common partition. Discussed in Chapter 6.3.
[^3]: A direct consequence of `q_sum_cauchy_schwarz` in `ProcessL2CauchySchwarz.v` (0 axioms) with $g\equiv1$ is `l1_sq_le_N_l2_sq` (`ProcessL2Orthonormal.v`), and for seamless dyadic step functions on $[0,1]$ with cell weight $2^{-n}$, the dimensionless form `dyadic_l1_sq_le_l2_sq` ($\|w\|_1^2\le\|w\|_2^2$ in `ProcessLebesgueHaarRadonNikodym.v`, 0 axioms). Written in squared form: the root would arise only in the passage to the process-ℝ.
[^4]: `q_sum_cauchy_schwarz` and `l2_cauchy_schwarz` in `ProcessL2CauchySchwarz.v` (0 axioms); the supporting facts are the nonnegativity of a square, `q_sq_nonneg`, and the expansion of a sum of squares, `sos_identity`. Lagrange’s identity is `lagrange_identity`; in the form of the formula above, `cs_gap_is_sum_of_squares`; the inequality from it, `cauchy_schwarz_via_lagrange` (`ProcessL2Orthonormal.v`, 0 axioms).
[^5]: The symmetry `l2_inner_sym` and the expansion of the squared norm `l2_inner_expand` in `ProcessL2CauchySchwarz.v` (0 axioms); polarization is their direct consequence (`l2_polarization`, `ProcessL2Orthonormal.v`).
[^6]: `l2_dist_sq_triangle` in `ProcessL2Triangle.v` (0 axioms); the squared distance `l2_dist_sq`, its symmetry and nonnegativity; the gap is handled through `q_sq_nonneg` applied to a composite square.
[^7]: Linearity over an expansion is `inner_proj_swap` in `ProcessL2BesselGeneral.v` (through the interchange of sums `q_sum_swap`); the orthogonality of the projection is `proj_ortho_b` (`ProcessL2Orthonormal.v`); the remainder identity for one direction is `seq_inner_residual_identity` in `ProcessL2Bessel.v`. All: 0 axioms.
[^8]: `pythagoras_one` and `bessel_one` in `ProcessL2Bessel.v` (0 axioms); the orthogonality of the remainder is `resid_ortho_one`, the least norm of the remainder among the multiples of $e$ is `best_approx_one` (`ProcessL2Orthonormal.v`, 0 axioms).
[^9]: `bessel_b` in `ProcessL2Orthonormal.v` (0 axioms): from the remainder identity `resid_norm_b` and the nonnegativity of a sum of squares; the premise is the orthonormality of the first $K_0$ vectors, $K\le K_0$. Best approximation is `best_approx_b`: the projection gives the least remainder among all combinations of the first $K$ vectors. The premise is satisfiable: the standard basis (`std_basis_on`) and the rotated rational basis $(3/5,4/5)$, $(-4/5,3/5)$ (`rot_orthonormal`). The former `bessel_general` and `resid_norm` (`ProcessL2BesselGeneral.v`) require orthonormality for all indices $i,j$; on $N$ coordinates such a premise is unsatisfiable (`on_all_indices_unsat`).
[^10]: `parseval_iff_complete_b` in `ProcessL2Orthonormal.v` (0 axioms): `energy_split_b` $\sum c_k^2+\|r_K\|^2=\|f\|^2$, `parseval_iff_resid_zero_b`, and the lemma `q_sum_sq_zero` from `ProcessL2Parseval.v` (a sum of squares is zero $\Rightarrow$ each term is zero, through the integral-domain property of multiplication in ℚ). The equality is attained on the standard basis for every $N$ and every $f$—`parseval_std_all`—and on the rotated basis—`parseval_rot`; a particular witness is `parseval_std_concrete`.
[^11]: `coord_sq_le_normsq`, `l2cauchy_coord_cauchy`, `l2_limit`, and `l2_riesz_fischer` in `ProcessL2RieszFischer.v` (0 axioms). A concrete witness is `const_l2cauchy`. That each coordinate of the limit is a Cauchy process (`is_Cauchy`) is `l2_limit_coord_is_Cauchy`; the three-part form (the coordinates of the limit are Cauchy processes; the distance from $f_n$ to the limit is a Cauchy process; it tends to zero) is `riesz_fischer_process_form` (`ProcessL2Orthonormal.v`, 0 axioms).

---

Part: [[06 Measure and Integration|Part VI. Measure and Integration]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/06 Measure and Integration/04 Convergence Theorems Monotone and Dominated|Chapter 4. Convergence Theorems: Monotone and Dominated]] · [[math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics|Chapter 6. Operators on L²: Self-Adjointness, Spectrum, and the Bridge to Quantum Dynamics]] →
