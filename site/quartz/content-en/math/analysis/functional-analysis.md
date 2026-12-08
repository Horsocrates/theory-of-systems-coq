---
title: "Functional Analysis"
description: "Analysis › Functional Analysis: The spaces L¹ and L²; The Cauchy–Schwarz inequality; Projection, the Pythagorean theorem, Bessel's inequality; Parseval and Riesz–Fischer: completeness; Self-adjoint operators and the spectrum; The position operator and the canonical commutator; Contraction and the fixed point."
translationOf: "math/analysis/functional-analysis.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/analysis/index|Analysis]]: 7 subtopics. The text is assembled from sections of chapters 6.5, 6.6 and 8.3 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-spaces-l-and-l" data-router-ignore data-no-popover="true">The spaces L¹ and L²</a><a href="#the-cauchyschwarz-inequality" data-router-ignore data-no-popover="true">The Cauchy–Schwarz inequality</a><a href="#projection-the-pythagorean-theorem-bessels-inequality" data-router-ignore data-no-popover="true">Projection, the Pythagorean theorem, Bessel's inequality</a><a href="#parseval-and-rieszfischer-completeness" data-router-ignore data-no-popover="true">Parseval and Riesz–Fischer: completeness</a><a href="#self-adjoint-operators-and-the-spectrum" data-router-ignore data-no-popover="true">Self-adjoint operators and the spectrum</a><a href="#the-position-operator-and-the-canonical-commutator" data-router-ignore data-no-popover="true">The position operator and the canonical commutator</a><a href="#contraction-and-the-fixed-point" data-router-ignore data-no-popover="true">Contraction and the fixed point</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The spaces L¹ and L²

### $L^1$: The Result of Chapter 6.3 and Its Place in the Hierarchy

*From the volume — [chapter 6.5, this section](<math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility.md#l1-the-result-of-chapter-63-and-its-place-in-the-hierarchy>).*

The present chapter does not build the space $L^1$ anew: it was built in Chapter 6.3. Let us recall the result: *an integrable function is a limit of step functions in the integral norm* $\|f\|_1=\int|f|$, that is, a Cauchy sequence of step functions. The space $L^1$ itself is the type of such Cauchy processes, up to the relation “to coincide in the mean” ($\|f-g\|_1\to0$, the process reading of “almost everywhere”). The completeness of $L^1$ is then not a separate theorem but a *property of the construction*: $L^1$ *is* the space of Cauchy processes of step functions, and its limit elements are constructible by definition.[^1]

Where, then, is the place of $L^2$ relative to $L^1$? On a finite sample of $N$ points both measure the same function, and the proved Cauchy–Schwarz inequality (§ “The Inner Product and the Cauchy–Schwarz Inequality”) links them at once: taking the constant one as the second argument, we get

$$
\Big(\textstyle\sum_{i<N}|f_i|\Big)^2 \;\le\; \Big(\textstyle\sum_{i<N}|f_i|^2\Big)\cdot N,
  \quad\text{that is,}\quad \|f\|_1^2 \;\le\; N \|f\|_2^2 .
$$

$L^2$ control implies $L^1$ control (on $N$ points): closeness in the mean square gives closeness in the mean.[^2]

*$L^1$ is the background built in 6.3; $L^2$ is the new geometry. Their connection on a finite sample is one application of Cauchy–Schwarz.* On passing to seamless dyadic step functions on $[0,1]$, where the cell width $2^{-n}$ is already built into the integral, the factor $N$ cancels against $2^{-n}$, giving an exact continuum bridge $\|w\|_{L^1([0,1])}^2 \le \|w\|_{L^2([0,1])}^2$ (`dyadic_l1_sq_le_l2_sq`, 0 axioms); the full set-theoretic inclusions $L^2\subset L^1$ of ready, completed spaces lie, for their part, on the common P4 boundary.

#### The Martingale Radon–Nikodym Theorem: From a Tower of Measures to a Density in $L^1$

It is precisely this bridge $\|w\|_1^2 \le \|w\|_2^2$ that makes it possible to prove, with no axioms, the classical culmination of the link between measure and integral—the **constructive Radon–Nikodym theorem** (`ProcessLebesgueHaarRadonNikodym.v`, 0 axioms). In the order of ToS a measure on $[0,1]$ is given by a *projective dyadic tower* $\mu = \{\mu_n(i)\}_{i<2^n}$ (`DyadicMeasureTower`): by nonnegative masses of the binary cells $I_{n,i}=[i2^{-n},(i+1)2^{-n})$, made consistent by the rule of finite additivity $\mu_n(i)=\mu_{n+1}(2i)+\mu_{n+1}(2i+1)$. Dividing the mass of a cell by its length $2^{-n}$, we obtain at each stage $n$ a step density $f_n^\mu(x)=2^n\mu_n(i)$ (`rn_step_fun`), which satisfies the exact **martingale property of conditional expectation** $f_n^\mu(i)=\tfrac12\bigl(f_{n+1}^\mu(2i)+f_{n+1}^\mu(2i+1)\bigr)$ (`rn_martingale_property`) and coincides with the $2^n$-term partial sum of the single Haar series of the measure $\mu$ (`rn_eq_haar_partial_sum`, see Chapter 7.4).

From the martingale orthogonality of the increments it follows that the quadratic Rényi energy $E_n(\mu):=\|f_n^\mu\|_{L^2}^2$ is monotonically nondecreasing (`rn_energy_monotone`) and obeys the exact Pythagorean law $\|f_n^\mu-f_m^\mu\|_{L^2}^2 = E_n(\mu)-E_m(\mu)$ for all $m\le n$ (`rn_l2_diff_eq_energy_gap`). Joining it with the Cauchy–Schwarz bridge $\|f_n^\mu-f_m^\mu\|_{L^1}^2 \le \|f_n^\mu-f_m^\mu\|_{L^2}^2$, we obtain the **constructive Radon–Nikodym theorem** (`radon_nikodym_l2_tower`): *if the Rényi energy $E_n(\mu)$ forms a Cauchy process, then the martingale $(f_n^\mu)$ converges to an integrable Radon–Nikodym derivative $\frac{d\mu}{d\lambda}\in\mathrm{L1On}\ 0\ 1$ (`rn_derivative`), whose integral over each dyadic cell $I_{k,i}$ recovers exactly the original mass $\mu_k(i)$*. The picture is closed from both sides: for the quadratic tower $\mu_n(i)=\frac{2i+1}{4^n}$ the energy equals $E_n=\frac43-\frac{1}{3\cdot 4^n}\to\frac43$, and the density so built coincides, in the sense of `l1_on_equiv`, with the continuous function $f(x)=2x$ (`linear_density_rn_is_2x`); by contrast, for the singular Dirac measure $\delta_0$ the energy blows up as $E_n(\delta_0)=2^n$, and the $L^1$ distance between neighboring stages is exactly $1$ at *every* step (`~ l1_close 0 1 (rn_step_fun dirac0_tower (S n)) (rn_step_fun dirac0_tower n) 1`, thanks to the minimality of the norm, `dyadic_sf_norm_minimal`), so that the singular measure is cut off already in `L1On 0 1` itself (`dirac0_singular_not_radon_nikodym`). Absolutely continuous measures with unbounded $L^2$ energy (such as the density $\tfrac{1}{2\sqrt{x}}\in L^1\setminus L^2$, which requires the Dunford–Pettis criterion of uniform integrability) honestly remain outside the energy $L^2$ criterion.

### The Squared $L^2$ Distance and the Square-Root-Free Estimate

*From the volume — [chapter 6.5, this section](<math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility.md#the-squared-l2-distance-and-the-square-root-free-estimate>).*

The inner product sets the square of the distance $d^2(f,g)=\|f-g\|^2$. The classical *metric* $d=\sqrt{d^2}$ would require extracting a square root—and a root in ToS is not a number but a *process* (ℝ as `RealProcess`, $ℕ\toℚ$): we are not entitled to actualize it as a ready object. Therefore we work with the *square* of the distance, the part of it that lives in ℚ, and prove the square-root-free squared estimate

$$
d^2(f,h)\;\le\;2 d^2(f,g)+2 d^2(g,h),
$$

whose gap is the sum of squares $\sum_i\bigl(f_i-2g_i+h_i\bigr)^2\ge0$, proved exactly and without axioms.[^3]

*An important reservation.* What is proved is *not* the classical triangle inequality
$d(f,h)\le d(f,g)+d(g,h)$ but its square-root-free squared substitute, sufficient for *energy control* (estimates through the square of the norm). The full metric is obtained by extracting the root, that is, by passing to the real / process-real layer; in the ℚ-part that we keep, there is no root. This is the same discipline as in Chapters 6.1–6.4: compute in the rational, without turning the root into a ready number.

**Formalization of the subtopic:** [[math/db/src/analysis/L1Space.v.md|L1Space.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessL1Integrable.v.md|ProcessL1Integrable.v]] · [[math/db/src/process/ProcessL2CauchySchwarz.v.md|ProcessL2CauchySchwarz.v]] · [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]] · [[math/db/src/process/ProcessL2Triangle.v.md|ProcessL2Triangle.v]]

## The Cauchy–Schwarz inequality

### The Inner Product and the Cauchy–Schwarz Inequality

*From the volume — [chapter 6.5, this section](<math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility.md#the-inner-product-and-the-cauchyschwarz-inequality>).*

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

#### Polarization: The Norm Remembers the Product

The inner product is symmetric, $\langle f,g\rangle=\langle g,f\rangle$, and from it, by *polarization*, the whole bilinear structure is recovered: the product is expressed through norms alone,

$$
\langle f,g\rangle \;=\; \tfrac12\bigl(\|f+g\|^2-\|f\|^2-\|g\|^2\bigr).
$$

This identity is pure finite algebra, and it shows that the geometry of $L^2$ is entirely encoded in a single norm.[^5]

**Cauchy–Schwarz is a purely finite-arithmetic fact.** The geometry of $L^2$ (angles, projections, orthogonality) stands not on a completed space but on the nonnegativity of a sum of squares, at every finite stage.

**Formalization of the subtopic:** [[math/db/src/process/ProcessL2CauchySchwarz.v.md|ProcessL2CauchySchwarz.v]] · [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]]

## Projection, the Pythagorean theorem, Bessel's inequality

### Best Approximation: Projection, Pythagoras, Bessel

*From the volume — [chapter 6.5, this section](<math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility.md#best-approximation-projection-pythagoras-bessel>).*

An *orthonormal* (ON) system is a family $\{e_k\}$ with $\langle e_i,e_j\rangle=1$ for $i=j$ and $0$ otherwise. The *projection* of a function $f$ onto the first $K$ directions is the sum $P_K f=\sum_{k<K}c_k e_k$ with coefficients $c_k=\langle e_k,f\rangle$; the *remainder* is $r_K=f-P_K f$. The core of the theory is the *identity for the norm of the remainder*:

$$
\|r_K\|^2 \;=\; \|f\|^2-\sum_{k<K}c_k^2 .
$$

It is proved by induction on $K$ and relies on the *linearity of the inner product over a finite expansion* $\langle h,\sum_{k<K}c_k e_k\rangle=\sum_{k<K}c_k\langle h,e_k\rangle$—and this is an interchange of a double finite sum, a discrete analogue of Fubini’s theorem from Chapter 5.7 (the end of Part V)—plus orthogonality.[^6]

For a single unit direction the identity takes the form of the *Pythagorean theorem*:

$$
\|f\|^2 \;=\; \langle e,f\rangle^2 + \|f-\langle e,f\rangle e\|^2,
$$

that is, the energy splits into the share along $e$ and the energy of the remainder, and the remainder is orthogonal to $e$. Geometrically: the projection splits off the orthogonal component, and the coefficient $c=\langle
e,f\rangle$ is exactly the share that lies along the direction.[^7]

From the nonnegativity $\|r_K\|^2\ge0$ follows at once the *general Bessel inequality*:

$$
\sum_{k<K}c_k^2 \;\le\; \|f\|^2 \quad(\text{for any ON system and any }K).
$$

The energy collected over $K$ directions does not exceed the full energy $\|f\|^2$: projection does not create energy; it only redistributes it.[^8]

**Formalization of the subtopic:** [[math/db/src/process/ProcessFubiniGeneral.v.md|ProcessFubiniGeneral.v]] · [[math/db/src/process/ProcessL2Bessel.v.md|ProcessL2Bessel.v]] · [[math/db/src/process/ProcessL2BesselGeneral.v.md|ProcessL2BesselGeneral.v]] · [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]]

## Parseval and Riesz–Fischer: completeness

### Parseval: A Finite Criterion of Completeness

*From the volume — [chapter 6.5, this section](<math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility.md#parseval-a-finite-criterion-of-completeness>).*

*Equality* in Bessel, *Parseval’s identity*, holds exactly when the remainder vanishes:

$$
\sum_{k<K}c_k^2=\|f\|^2 \quad\Longleftrightarrow\quad \|r_K\|^2=0
  \quad\Longleftrightarrow\quad \text{the expansion exactly recovers }f .
$$

The last equivalence holds because over ℚ a finite sum of squares equals zero if and only if each term is zero.[^9]

*What “completeness” means here.* Strictly: for a fixed truncation to $N$ coordinates, the first $K$ directions *recover every coordinate* $m<N$. This is a finite criterion of the completeness *of a given expansion at a given truncation*, not a statement about a completed infinite orthonormal basis. Parseval holds exactly for those systems that exhaust the vector at this $N$; an infinite basis ($K,N\to\infty$) and the unconditional equality for a completed ONB are a role-limit (P4).

### Riesz–Fischer: Completeness by Construction

*From the volume — [chapter 6.5, this section](<math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility.md#rieszfischer-completeness-by-construction>).*

Completeness is the heart of the Riesz–Fischer theorem: every $L^2$-Cauchy sequence $\{f_n\}$ has a limit in $L^2$. Classically the limit is a ready function obtained by choosing a subsequence and taking a limit almost everywhere. ToS *builds* it, and moreover without any choice.

The engine of the construction is the inequality *“one coordinate is no greater than the norm”*: for each
$i<N$ we have $(a_i)^2\le\|a\|^2$ (one term is no greater than a sum of nonnegative terms). Hence, if $\{f_n\}$ is Cauchy in the $L^2$ norm, then *each coordinate* $\bigl(f_n(i)\bigr)_n$ is a Cauchy sequence in ℚ. And a Cauchy sequence in ℚ is exactly the definition of a real number as a process (`RealProcess`, $ℕ\toℚ$). Therefore the limit *is built coordinatewise*: coordinate $i$ is a process real

$$
f_\infty(i)\;:=\;\bigl(n\mapsto f_n(i)\bigr).
$$

No choice at all: the limit is the sequence itself, reread as a vector of process reals. Then the convergence “$\|f_n-f_\infty\|_2\to0$” *unfolds into the Cauchy condition itself*: the stage-$s$ rational approximation of the limit $f_\infty$ is exactly $f_s$.[^10]

**The completeness of $L^2$ is not the existence of a limit but its constructibility.** The limit is not “chosen” from a completed space (Zorn, AC) but *built* as a process from the sequence itself.

*An honest boundary (the most important reservation of the chapter).* The proved theorem works at a *fixed finite truncation* $N$: the square of the norm is a finite sum over $N$ coordinates, and from $L^2$-Cauchy in this finite norm a coordinatewise limit-process is built—this is the constructive *core* of Riesz–Fischer. The full infinite-dimensional Riesz–Fischer theorem for a completed $\ell^2/L^2$, where the norm contains a sum over *all* coordinates ($N\to\infty$), and the limit as a *separate completed* real object remain a role-limit / the P4 boundary. We build the core; the completed infinite-dimensional space we mark.

**Formalization of the subtopic:** [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]] · [[math/db/src/process/ProcessL2Parseval.v.md|ProcessL2Parseval.v]] · [[math/db/src/process/ProcessL2RieszFischer.v.md|ProcessL2RieszFischer.v]]

## Self-adjoint operators and the spectrum

### Self-Adjoint Operators

*From the volume — [chapter 6.6, this section](<math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md#self-adjoint-operators>).*

An operator $T$ (a matrix over ℚ acting by $(Tf)_i=\sum_j T_{ij}f_j$) is *self-adjoint* if moving it to the other side of the inner product changes nothing:

$$
\langle Tf,g\rangle \;=\; \langle f,Tg\rangle .
$$

A sufficient condition is the symmetry of the matrix, $T_{ij}=T_{ji}$. The proof of this equality is exactly an *interchange of a double sum* (the discrete Fubini theorem from Chapter 5.7) plus symmetry: both sides unfold into $\sum_{i,j}T_{ij}f_j g_i$ and coincide after swapping the indices. Without axioms.[^11]

Self-adjointness is precisely the condition under which $T$ plays the role of an *observable* (a role in the E/R/R analysis, not a separate type in the code). In the current rational layer the eigenvalue in the formulation of an eigenpair already has type ℚ; therefore the chapter proves not the “reality of the spectrum” in the classical complex sense (there is no complex space here) but the rational spectral *structure* for presented eigenpairs: the Rayleigh quotient and orthogonality.

### The Spectrum: The Rayleigh Quotient and Orthogonality

*From the volume — [chapter 6.6, this section](<math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md#the-spectrum-the-rayleigh-quotient-and-orthogonality>).*

Let $Tf=\lambda f$ be an eigenpair. The *Rayleigh quotient* links the eigenvalue with the energy of the direction: $\langle Tf,f\rangle=\lambda\|f\|^2$. Proved by direct computation, without axioms.[^12] The main spectral fact is *orthogonality*: eigendirections for *distinct* eigenvalues are mutually orthogonal. Indeed, for $Tf=\lambda f$, $Tg=\mu g$, and self-adjointness,

$$
\lambda\langle f,g\rangle=\langle Tf,g\rangle=\langle f,Tg\rangle=\mu\langle f,g\rangle,
$$

whence $(\lambda-\mu)\langle f,g\rangle=0$, and for $\lambda\ne\mu$ we get
$\langle f,g\rangle=0$. This is the structural core of the spectral theorem, proved constructively.[^13]

For a *diagonal* (compact) operator the spectrum is *discrete*: the eigenvalues $\lambda_n$ decrease to zero, which is expressed in process form: for every threshold only finitely many of them exceed it.[^14]

**The *structure* of the spectrum—Rayleigh, orthogonality, the discreteness
of the diagonal model—is proved without axioms.** But the *existence* of an eigenvector for an *arbitrary* self-adjoint operator—the attainment of the maximum of the Rayleigh quotient—remains an honest boundary: over ℚ eigenvalues are, as a rule, irrational (the root of the discriminant), and existence requires completeness / compactness—the same boundary as the attainment of a maximum in the analysis of Part V: a finite grid is accessible, while a sup on the continuum requires an additional layer. The structure we build; existence on the continuum we mark (P4).

**Formalization of the subtopic:** [[math/db/src/process/ProcessCompactSpectral.v.md|ProcessCompactSpectral.v]] · [[math/db/src/process/ProcessFubiniGeneral.v.md|ProcessFubiniGeneral.v]] · [[math/db/src/process/ProcessOperatorSpectrumEvolution.v.md|ProcessOperatorSpectrumEvolution.v]] · [[math/db/src/process/ProcessSelfAdjointSpectral.v.md|ProcessSelfAdjointSpectral.v]]

## The position operator and the canonical commutator

### The Position Operator on a Lattice

*From the volume — [chapter 6.6, this section](<math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md#the-position-operator-on-a-lattice>).*

The simplest physical operator is *position* $\hat q$. On a lattice of $N$ sites with positions $x_i$ it is *diagonal* and acts by multiplication:

$$
(\hat q f)_i \;=\; x_i f_i .
$$

That is, position does not mix the sites but only weights each by its position. Its eigendirections are the lattice sites themselves (the basis states $e_j$), and its eigenvalues are the coordinates of the sites:

$$
\hat q e_j \;=\; x_j e_j .
$$

And, being diagonal with rational $x_i$, position is automatically *self-adjoint*.[^15]

*Position is the model observable of ToS:* diagonal, rational, self-adjoint, with an explicit discrete spectrum—the lattice sites. Its companion, momentum $\hat p$ (on a lattice a *difference* operator, not the continuum $-i\hbar\partial_x$), cannot be diagonal—and it is precisely their joint behavior that leads to the next section.

### The Canonical Commutator: Why the Operators Are Unbounded

*From the volume — [chapter 6.6, this section](<math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md#the-canonical-commutator-why-the-operators-are-unbounded>).*

Quantum mechanics stands on the *canonical commutator* of position $\hat q$ and momentum $\hat p$, the relation $[\hat q,\hat p]=i\hbar \mathbf{1}$. It has a purely algebraic consequence that explains *why* $\hat q,\hat p$ must be unbounded (infinite-dimensional). The trace of a commutator is always zero—since
$\mathrm{tr}(AB)=\mathrm{tr}(BA)$ (again an interchange of a double sum)—whereas the trace of $c\cdot\mathbf{1}$ equals $c\cdot N$. Hence:

$$
[A,B]=c\cdot\mathbf{1}\ \text{on $N\ge1$ coordinates}\;\Longrightarrow\;c=0 .
$$

The canonical commutator with $c=i\hbar\ne0$ is *not realizable* by any finite matrices. Proved over ℚ, without axioms.[^16]

On a lattice this is seen explicitly: position $\hat q$ is diagonal (§ “The Position Operator on a Lattice”), and its commutator with the difference momentum has an *identically zero diagonal*—and therefore cannot be $i\hbar\mathbf{1}$. The defect is unavoidable.[^17]

*Finite Actuality (P4) does not accommodate the canonical commutator: it lives only as a process / an infinite-dimensional limit.* The theorem on the absence of a finite realization is itself the rigorous proof of this—a rare case in which the P4 boundary becomes a theorem.

**Formalization of the subtopic:** [[math/db/src/process/ProcessCanonicalCommutator.v.md|ProcessCanonicalCommutator.v]] · [[math/db/src/process/ProcessLadderRational.v.md|ProcessLadderRational.v]] · [[math/db/src/process/ProcessOperatorSpectrumEvolution.v.md|ProcessOperatorSpectrumEvolution.v]] · [[math/db/src/process/ProcessPositionMomentum.v.md|ProcessPositionMomentum.v]]

## Contraction and the fixed point

### The Picard Operator Is a Contraction

*From the volume — [chapter 8.3, this section](<math/Volume/08 Ordinary Differential Equations/03 Picard Lindelof Contraction on Function Space.md#the-picard-operator-is-a-contraction>).*

The central theorem of the chapter: *when the right-hand side is Lipschitz, the Picard operator is a contraction in the sup metric with coefficient $L\cdot T$*. Spelled out: for any two grid functions $y, z$ that differ by at most $D$ at all nodes, the images $\Phi(y), \Phi(z)$ differ by at most $(L\cdot T) D$:

$$
\bigl(\forall k\le N:\ \lvert y_k - z_k\rvert \le D\bigr)
  \quad\Longrightarrow\quad
  \forall k\le N:\ \bigl\lvert \Phi(y)_k - \Phi(z)_k\bigr\rvert \le (L\cdot T) D .
$$

The mechanism is transparent. The difference of the images is the summed difference of the slopes:

$$
\Phi(y)_k - \Phi(z)_k \;=\; h\sum_{j<k}\bigl[f(t_j, y_j) - f(t_j, z_j)\bigr].
$$

Each term obeys the Lipschitz bound: $\lvert f(t_j, y_j) - f(t_j, z_j)\rvert \le L \lvert y_j -
z_j\rvert \le L D$. There are exactly $k$ terms, and since $k\le N$, there are at most $N$ of them; therefore the absolute value of the sum does not exceed $N\cdot L D$, and multiplication by the step gives

$$
\bigl\lvert \Phi(y)_k - \Phi(z)_k\bigr\rvert
  \;\le\; h\cdot N\cdot L D \;=\; (L\cdot N h) D \;=\; (L\cdot T) D .
$$

This is precisely contraction with coefficient $L\cdot T$.[^18] Contraction in the proper sense is when the coefficient is less than one: $L\cdot T < 1$, that is, the interval is short enough ($T < 1/L$).

Let us compare with the scalar layer. The scalar Euler–Picard iteration contracted the distance between *numbers* with coefficient $Lh$ (the step); here the distance between *functions* is contracted with coefficient $LT$ (the whole length of the interval). The first concerns a single step; the second concerns the *whole* operator on the space of candidates. The genuine Picard–Lindelöf theorem is precisely the second, and its process core—contraction on the space of grid functions—is now proved, finitely and over ℚ.

*Contraction is a role-rule: it says that applying the operator *draws together* any two candidate functions by a fixed factor. The coefficient $L\cdot T$ is the role-rate of this drawing-together; the condition $LT<1$ is the role-mode in which the process of iterations is guaranteed to converge.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessPicardGridSolution.v.md|ProcessPicardGridSolution.v]] · [[math/db/src/process/ProcessPicardOperator.v.md|ProcessPicardOperator.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 6.5 and 6.6: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: The $L^2$ Space as a System (chapter 6.5)

*From the volume — [chapter 6.5, this section](<math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility.md#err-analysis-the-l2-space-as-a-system>).*

#### Analysis in the Generating Order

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

#### What the Analysis Yields

The analysis shows that $L^2$ in ToS is not a completed Hilbert space but a *process geometry* at a fixed finite $N$: the rules (Cauchy–Schwarz, the square-root-free distance, best approximation, Bessel, Parseval) are proved at finite stages without axioms, and completeness is read as the constructibility of the limit—it is built coordinatewise, not chosen. Infinity—the completed basis, the infinite-dimensional
$\ell^2$, the sum over all coordinates—is honestly moved to the P4 boundary and marked as a role-limit. This is the same line of honesty as in Chapters 6.1–6.4: the infinitary step is not hidden in a ready object but named and placed on the boundary.

Having obtained a space with an inner product, a squared distance, best approximation, orthonormal expansions, and completeness by construction, we are ready for its *operators*. The next chapter introduces self-adjoint operators on $L^2$, their spectrum, and the orthogonality of eigendirections—and carries the line through to the canonical commutator, the harmonic oscillator, and Schrödinger evolution, through which the $L^2$ apparatus becomes a bridge to quantum mechanics.

### E/R/R Analysis: Operators on $L^2$ as a System (chapter 6.6)

*From the volume — [chapter 6.6, this section](<math/Volume/06 Measure and Integration/06 Operators on L2 Self Adjointness Spectrum and Bridge to Quantum Dynamics.md#err-analysis-operators-on-l2-as-a-system>).*

#### Analysis in the Generating Order

The framework was set at the beginning (§ “The E/R/R Framework of the Chapter”); here we unfold it with a table and a check of correctness (well-formedness), completing the analyses of Part VI. The reservation about the level is the same as before. The generating order is Rules $\to$ Roles $\to$ Elements.

**Rules ($\leftrightarrow$ L5).** Self-adjointness
$\langle Tf,g\rangle=\langle f,Tg\rangle$; the Rayleigh quotient
$\langle Tf,f\rangle=\lambda\|f\|^2$; the orthogonality of eigendirections for distinct $\lambda$; the canonical $[a,a^\dagger]=1$ of the ladder and the absence of a finite realization of the commutator ($[A,B]=c\mathbf{1}\Rightarrow c=0$); the conservation of the norm and of energy under isometric evolution. The universal layer is L1–L5 and P4, which moves the existence of an eigenvector, the exact propagator, and the completed basis beyond the boundary.

**Roles ($\leftrightarrow$ L4).** The operator $T$ is the role-observable (when self-adjoint). The eigenvalue $\lambda$ is the role-value of the observable; an eigendirection is the role-state with a definite value. Position $\hat q$ is the observable of location; the ladder $a,a^\dagger$ are the roles of lowering / raising a quantum. The step $U$ is the role-propagator; $\psi_n$ is the role-state in time. The norm and the energy are role-invariants (conserved quantities).

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite at
every stage: the rational entries of the matrix $T_{ij}$, the coordinates of states, the finite sums $\sum_{i,j<N}$, the levels and steps $n=0,1,2,…$ The exact propagator, irrational eigenvalues, the completed Fock space, and the completed basis do not belong to the elements.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| self-adjointness; Rayleigh; orthogonality; $[a,a^\dagger]=1$; no finite CCR; conservation of norm / energy | HOW operators, spectrum, and evolution are arranged | Rules ($L5$) |
| observable operator; eigenvalue; position; ladder; propagator; invariants | WHAT FOR the bearers are significant: roles of observables and of evolution | Roles ($L4$) |
| $T_{ij}$; coordinates of states; sums $\sum_{i,j<N}$; levels and steps $n$ | WHAT exists at each stage (P4) | Elements ($L1$, P4) |

The analysis is well-formed: each component is in one category, without self-reference (P1). The operator and the propagator are roles over value-elements; the conservation laws are rules, not objects; the completed propagator lies outside the elements.

#### What the Analysis Yields—and How Part VI Closes

The analysis shows that operator theory on $L^2$ in ToS is a process theory: the rules (self-adjointness, Rayleigh, orthogonality, the canonical ladder, the absence of a finite commutator, the conservation of norm and energy) are proved at finite stages without axioms, and the infinitary—the existence of an eigenvector, the exact propagator, the completed basis—is honestly moved to the P4 boundary and marked as a role-limit. The canonical commutator is not merely “moved out”: it is proved that finite actuality does *not accommodate* it—a rare case in which the P4 boundary itself becomes a theorem.

With this Part VI closes. It has gone from measure zero and the Lebesgue integral as processes (6.1–6.3) through the convergence theorems (6.4) to the spaces $L^1$, $L^2$ and their completeness by construction (6.5), and finally to operators, the spectrum, and quantum dynamics (6.6). The through-line is one: infinity is a property of processes, not of completed objects; every infinitary step is either proved as the constructibility of a limit or named and placed on the boundary. The resulting $L^2$ apparatus—the inner product, orthonormal expansions, completeness, self-adjoint operators, the spectrum, position and the oscillator, unitary evolution with the conservation of probability and energy—is a ready mathematical stage for quantum mechanics.

## Formalization of the Topic

28 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/functional-analysis|formalization database]].

[[math/db/src/analysis/CauchySchwarz.v.md|CauchySchwarz.v]] · [[math/db/src/analysis/L1Space.v.md|L1Space.v]] · [[math/db/src/analysis/SpectralTheoremCompact.v.md|SpectralTheoremCompact.v]] · [[math/db/src/process/ProcessCanonicalCommutator.v.md|ProcessCanonicalCommutator.v]] · [[math/db/src/process/ProcessCompactSpectral.v.md|ProcessCompactSpectral.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessEnergyConservation.v.md|ProcessEnergyConservation.v]] · [[math/db/src/process/ProcessFiniteDim.v.md|ProcessFiniteDim.v]] · [[math/db/src/process/ProcessFubiniGeneral.v.md|ProcessFubiniGeneral.v]] · [[math/db/src/process/ProcessHarmonicLadder.v.md|ProcessHarmonicLadder.v]] · [[math/db/src/process/ProcessL1Integrable.v.md|ProcessL1Integrable.v]] · [[math/db/src/process/ProcessL2Bessel.v.md|ProcessL2Bessel.v]] · [[math/db/src/process/ProcessL2BesselGeneral.v.md|ProcessL2BesselGeneral.v]] · [[math/db/src/process/ProcessL2CauchySchwarz.v.md|ProcessL2CauchySchwarz.v]] · [[math/db/src/process/ProcessL2HilbertSynthesis.v.md|ProcessL2HilbertSynthesis.v]] · [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]] · [[math/db/src/process/ProcessL2Parseval.v.md|ProcessL2Parseval.v]] · [[math/db/src/process/ProcessL2RieszFischer.v.md|ProcessL2RieszFischer.v]] · [[math/db/src/process/ProcessL2Triangle.v.md|ProcessL2Triangle.v]] · [[math/db/src/process/ProcessLadderRational.v.md|ProcessLadderRational.v]] · [[math/db/src/process/ProcessOperatorFA.v.md|ProcessOperatorFA.v]] · [[math/db/src/process/ProcessOperatorSpectrumEvolution.v.md|ProcessOperatorSpectrumEvolution.v]] · [[math/db/src/process/ProcessPicardGridSolution.v.md|ProcessPicardGridSolution.v]] · [[math/db/src/process/ProcessPicardOperator.v.md|ProcessPicardOperator.v]] · [[math/db/src/process/ProcessPositionMomentum.v.md|ProcessPositionMomentum.v]] · [[math/db/src/process/ProcessSchrodingerEvolution.v.md|ProcessSchrodingerEvolution.v]] · [[math/db/src/process/ProcessSelfAdjointSpectral.v.md|ProcessSelfAdjointSpectral.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: The file `L1Space.v` (directory `analysis/`, 25 Qed by its header): `L1Process` (representatives), `step_fun_norm`, `l1_integral_approx`, `l1_equiv` ($\|f-g\|_1\to0$), `step_to_l1`. Discussed in Chapter 6.3.
[^2]: A direct consequence of `q_sum_cauchy_schwarz` in `ProcessL2CauchySchwarz.v` (0 axioms) with $g\equiv1$. Written in squared form: the factor $\sqrt N$ would arise only after extracting the root, that is, after passing to the process-ℝ.
[^3]: `l2_dist_sq_triangle` in `ProcessL2Triangle.v` (0 axioms); the squared distance `l2_dist_sq`, its symmetry and nonnegativity; the gap is handled through `q_sq_nonneg` applied to a composite square.
[^4]: `q_sum_cauchy_schwarz` and `l2_cauchy_schwarz` in `ProcessL2CauchySchwarz.v` (0 axioms); the supporting facts are the nonnegativity of a square, `q_sq_nonneg`, and Lagrange’s identity, `sos_identity`.
[^5]: The symmetry `l2_inner_sym` and the expansion of the squared norm `l2_inner_expand` in `ProcessL2CauchySchwarz.v` (0 axioms); polarization is their direct consequence.
[^6]: Linearity over an expansion is `inner_proj_swap` in `ProcessL2BesselGeneral.v` (through the interchange of sums `q_sum_swap`); the orthogonality of the projection is `proj_ortho`; the remainder identity for one direction is `seq_inner_residual_identity` in `ProcessL2Bessel.v`. All: 0 axioms.
[^7]: `pythagoras_one` and `bessel_one` in `ProcessL2Bessel.v` (0 axioms).
[^8]: `bessel_general` in `ProcessL2BesselGeneral.v` (0 axioms): from the remainder identity `resid_norm` and the nonnegativity of a sum of squares.
[^9]: `parseval_iff_complete` in `ProcessL2Parseval.v` (0 axioms): `energy_split` $\sum c_k^2+\|r_K\|^2=\|f\|^2$, `parseval_iff_resid_zero`, and the lemma `q_sum_sq_zero` (a sum of squares is zero $\Rightarrow$ each term is zero, through the integral-domain property of multiplication in ℚ). A concrete witness that the equality is attainable is `parseval_std_concrete` (the standard basis).
[^10]: `coord_sq_le_normsq`, `l2cauchy_coord_cauchy`, `l2_limit`, and `l2_riesz_fischer` in `ProcessL2RieszFischer.v` (0 axioms). A concrete witness is `const_l2cauchy`.
[^11]: `adjoint_inner` in `ProcessSelfAdjointSpectral.v` (0 axioms): through the interchange of sums `q_sum_swap` and the symmetry `op_symmetric`. A diagonal operator is symmetric automatically.
[^12]: `rayleigh_eq` in `ProcessSelfAdjointSpectral.v` (0 axioms).
[^13]: `eigvec_orthogonal` in `ProcessSelfAdjointSpectral.v` (0 axioms): from `adjoint_inner` and the integral-domain property of multiplication in ℚ. A concrete diagonalization of the matrix $\bigl(\begin{smallmatrix}1&2\\2&1\end{smallmatrix}\bigr)$ over ℚ with eigenvalues $3$ and $-1$ and orthogonal eigendirections is checked by computation (`spectral_2x2_concrete`).
[^14]: `diag_spectrum_discrete` in `ProcessCompactSpectral.v` (0 axioms).
[^15]: `position_apply` ($(\hat q f)_i=x_i f_i$), `position_eigenpair` ($\hat q e_j=x_j e_j$, the eigenvalues are the sites), and `position_symmetric` in `ProcessPositionMomentum.v` (0 axioms); the supporting lemma is the extraction of the diagonal from a sum, `q_sum_delta`.
[^16]: `no_finite_ccr` in `ProcessCanonicalCommutator.v` (0 axioms): from `trace_commutator_zero` ($\mathrm{tr}[A,B]=0$, relying on `trace_mul_comm`) and $\mathrm{tr}(c\mathbf{1})=cN$. A concrete witness: $[A,B]=\mathrm{diag}(1,-1)$, trace $0$, not a multiple of $\mathbf{1}$.
[^17]: A concrete commutator $[\hat q, \hat p]$ on the lattice $N=3$ with zero diagonal and trace $0$ is in `ProcessPositionMomentum.v` (0 axioms).
[^18]: `picard_diff_bound` (the bound on the difference of Picard sums, by induction on $k$) and `picard_op_contraction` (contraction with coefficient $L\cdot\texttt{Tlen}$) in `ProcessPicardOperator.v`, 0 axioms. The coefficient is $L\cdot T = L\cdot N h$.
