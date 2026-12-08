---
title: "Harmonic Analysis"
description: "Analysis › Harmonic Analysis: Orthonormal systems and Fourier coefficients; Bessel's inequality and best approximation; Parseval's identity and completeness; The Walsh–Hadamard transform; Walsh functions: characters of the Boolean cube; Energy conservation: the discrete Plancherel theorem; Trigonometry and the complex DFT: where the boundary lies; Fourier series in L²: convergence of truncations; The Haar system; Pointwise convergence and the Gibbs phenomenon; Compression as spectral truncation; The fast transform; Convolution; Rational harmonic analysis: the summary."
translationOf: "math/analysis/harmonic-analysis.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=a5c6f6c1b6" data-mc-css>

A topic of the branch [[math/analysis/index|Analysis]]: 14 subtopics. The text is assembled from sections of chapters 7.1, 7.2, 7.3, 7.4 and 7.5 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#orthonormal-systems-and-fourier-coefficients" data-router-ignore data-no-popover="true">Orthonormal systems and Fourier coefficients</a><a href="#bessels-inequality-and-best-approximation" data-router-ignore data-no-popover="true">Bessel's inequality and best approximation</a><a href="#parsevals-identity-and-completeness" data-router-ignore data-no-popover="true">Parseval's identity and completeness</a><a href="#the-walshhadamard-transform" data-router-ignore data-no-popover="true">The Walsh–Hadamard transform</a><a href="#walsh-functions-characters-of-the-boolean-cube" data-router-ignore data-no-popover="true">Walsh functions: characters of the Boolean cube</a><a href="#energy-conservation-the-discrete-plancherel-theorem" data-router-ignore data-no-popover="true">Energy conservation: the discrete Plancherel theorem</a><a href="#trigonometry-and-the-complex-dft-where-the-boundary-lies" data-router-ignore data-no-popover="true">Trigonometry and the complex DFT: where the boundary lies</a><a href="#fourier-series-in-l-convergence-of-truncations" data-router-ignore data-no-popover="true">Fourier series in L²: convergence of truncations</a><a href="#the-haar-system" data-router-ignore data-no-popover="true">The Haar system</a><a href="#pointwise-convergence-and-the-gibbs-phenomenon" data-router-ignore data-no-popover="true">Pointwise convergence and the Gibbs phenomenon</a><a href="#compression-as-spectral-truncation" data-router-ignore data-no-popover="true">Compression as spectral truncation</a><a href="#the-fast-transform" data-router-ignore data-no-popover="true">The fast transform</a><a href="#convolution" data-router-ignore data-no-popover="true">Convolution</a><a href="#rational-harmonic-analysis-the-summary" data-router-ignore data-no-popover="true">Rational harmonic analysis: the summary</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Orthonormal systems and Fourier coefficients

### The Orthonormal System and Fourier Coefficients

*From the volume — [chapter 7.1, this section](<math/Volume/07 Harmonic Analysis/01 Orthonormal Systems and Fourier Coefficients.md#the-orthonormal-system-and-fourier-coefficients>).*

#### The Inner Product on Processes

The Hilbert geometry of Part VI stands on one finite object, the inner product of vectors on the first $N$ coordinates:

$$
\inner{a}{b}_N \;=\; \sum_{i<N} a_i  b_i, \quad
  \norm{f}^2 \;=\; \inner{f}{f}_N \;=\; \sum_{i<N} f_i^2.
$$

This is a rational finite sum: neither a limit nor a completed infinity.[^1] It is symmetric and linear in each argument: these properties are not postulates but simple identities over ℚ, proved by one step of
`ring` under the summation sign.[^2]

An *orthonormal system* on these $N$ coordinates is a set of vectors
$\{e_k\}$, pairwise orthogonal and of unit norm:

$$
\inner{e_i}{e_j}_N \;=\;
  \begin{cases} 1, & i=j,\\[2pt] 0, & i\neq j.\end{cases}
$$

In the code this is the *hypothesis* `Hon` of the section on orthonormal systems—an explicitly presented condition on a concrete set $e$, not the existence of “some basis.”[^3] The system is finite and rational; no completed infinite basis is present here or required.

#### The Fourier Coefficient and the Projection

The Fourier coefficient of a function $f$ with respect to a vector $e_k$ is its *coordinate* along this direction:

$$
c_k \;=\; \inner{e_k}{f}_N.
$$

The partial sum is the projection of $f$ onto the first $K$ directions:

$$
P_K(m) \;=\; \sum_{k<K} c_k  e_k(m)
         \;=\; \sum_{k<K} \inner{e_k}{f}_N  e_k(m).
$$

The key to the whole theory is the linearity of the inner product over this finite expansion: the pairing of any vector $h$ with a combination $\sum_{k<K} c_k e_k$ splits into a sum of pairings,

$$
\Big\langle h,\ \textstyle\sum_{k<K} c_k e_k\Big\rangle_N
  \;=\; \sum_{k<K} c_k  \inner{h}{e_k}_N .
$$

On the process L<sup>2</sup> this is a statement about the *interchange of a double finite sum* (the discrete Fubini theorem, proved in Part V): bring $h_m$ under the inner sum, swap the order of summation $m\leftrightarrow k$, take $c_k$ out.[^4]

*The Fourier coefficient $c_k$ is not a “part” of the function $f$ and not a self-standing object but a role: the coordinate of $f$ in the direction $e_k$, the value that the rule $\inner{e_k}{\cdot}$ assigns to the function. An expansion is a process of reading off such coordinates, direction by direction.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessBestApproximation.v.md|ProcessBestApproximation.v]] · [[math/db/src/process/ProcessCompactSpectral.v.md|ProcessCompactSpectral.v]] · [[math/db/src/process/ProcessFubiniGeneral.v.md|ProcessFubiniGeneral.v]] · [[math/db/src/process/ProcessL2BesselGeneral.v.md|ProcessL2BesselGeneral.v]] · [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]] · [[math/db/src/process/ProcessL2Parseval.v.md|ProcessL2Parseval.v]] · [[math/db/src/process/ProcessOrthonormalFourier.v.md|ProcessOrthonormalFourier.v]]

## Bessel's inequality and best approximation

### Best Approximation and Bessel’s Inequality

*From the volume — [chapter 7.1, this section](<math/Volume/07 Harmonic Analysis/01 Orthonormal Systems and Fourier Coefficients.md#best-approximation-and-bessels-inequality>).*

#### The Remainder Is Orthogonal to the Carrier of the Projection

Let $r_K = f - P_K$ be the remainder after the first $K$ coordinates have been read off. The geometry of the projection rests on one fact: *the remainder is orthogonal to the subspace onto which we project*. First an intermediate step: the $K$-th vector is orthogonal to the span of the first $K$, since each term $c_k\inner{e_K}{e_k}$ for $k<K$ vanishes by orthonormality.[^5] The consequence: for all directions already read off, $j<K$, we have $\inner{e_j}{r_K}_N = c_j - c_j = 0$—the remainder is “invisible” to every vector along which the expansion has already been made.

#### The Energy Identity: The Pythagorean Theorem for an Expansion

Hence the central identity of the chapter. The norm of the remainder is the full energy minus the sum of the squares of the coefficients read off:

$$
\norm{f - P_K}^2 \;=\; \norm{f}^2 \;-\; \sum_{k<K} c_k^2 .
$$

This is the *Pythagorean theorem* for an orthogonal expansion: the energy of the function splits into the part captured by the projection ($\sum_{k<K} c_k^2$) and the part that remains ($\norm{r_K}^2$), without cross terms.[^6]

#### Best Approximation

Why exactly the coefficients $c_k=\inner{e_k}{f}$ and not some other weights $a_k$? Because they give the *best* approximation of $f$ in norm among all linear combinations of $\{e_k\}$. The norm of the error for any choice of weights splits into an irremovable part and a penalty for deviating from the Fourier coefficients:

$$
\Big\| f - \textstyle\sum_{k<K} a_k e_k \Big\|^2
  \;=\; \norm{f - P_K}^2 + \sum_{k<K} (a_k - c_k)^2 ,
$$

and this is a *proved identity*, not a heuristic: the right-hand side is no less than
$\norm{f-P_K}^2$, with equality if and only if $a_k = c_k$ for all $k<K$—the Fourier coefficients are the *unique* minimum.[^7]

*The partial sum $P_K$ is the role-of-best-approximation: among all ways of describing $f$ through $K$ directions of an orthonormal system, the Fourier coordinates minimize the residual. This is not a choice from a ready set of approximations but a rule that singles out the unique optimum.*

#### Bessel’s Inequality

Since the norm of the remainder is nonnegative, the Pythagorean identity at once gives *Bessel’s inequality*:

$$
\sum_{k<K} c_k^2 \;\le\; \norm{f}^2 .
$$

The energy captured by any number $K$ of directions does not exceed the full energy of the function.[^8] Unlike the classical formulation, where a completed infinite sum stands on the right, here both the left and the right sides are finite rational quantities, and the inequality itself is a theorem about the construction, not a limiting postulate.

*Bessel is a rule of energy bookkeeping: however many coordinates we read off, their total “weight” cannot exceed the weight of the function itself. The expansion creates no “overflow.”*

### Best Approximation and the Completeness Criterion

*From the volume — [chapter 7.4, this section](<math/Volume/07 Harmonic Analysis/04 Convergence of Fourier Series in L2.md#best-approximation-and-the-completeness-criterion>).*

#### The Partial Sum Is Optimal

The decrease of the error would be of little value if the partial sums were not the *best* approximations. But they are: among all $K$-term linear combinations of the system
$\{e_k\}$, the Fourier partial sum $P_K$ minimizes the L<sup>2</sup> error, and this minimum is unique (Chapter 7.1). Therefore the process of truncation does not merely decrease—it decreases *optimally*: at each $K$ one cannot approximate $f$ through $K$ directions better than $P_K$ does.[^9]

#### Parseval as a Criterion of Convergence to Zero

When does the error reach zero? If and only if Parseval’s identity $\sum_{k<K}c_k^2=\norm{f}^2$ holds, that is, when the system *fully* recovers $f$. This is the finite completeness criterion of Chapter 7.1, read as a criterion of convergence: zero tail energy is equivalent to exact recovery.[^10] If the system is complete at the given truncation $N$, the error vanishes for sufficiently large $K$; for the standard complete $N$-directional set it does so exactly at $K=N$: the process of truncation ends with *exact* recovery in a finite number of steps.

*The convergence of a Fourier series to the function is the decrease of the error to zero, and zero error is Parseval, is completeness. For a complete finite system the goal is reached exactly in a finite number of steps; the infinite case is the limit of this process, a boundary.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessL2BesselGeneral.v.md|ProcessL2BesselGeneral.v]] · [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]] · [[math/db/src/process/ProcessL2Parseval.v.md|ProcessL2Parseval.v]] · [[math/db/src/process/ProcessOrthonormalFourier.v.md|ProcessOrthonormalFourier.v]]

## Parseval's identity and completeness

### Parseval as a Finite Criterion of Completeness

*From the volume — [chapter 7.1, this section](<math/Volume/07 Harmonic Analysis/01 Orthonormal Systems and Fourier Coefficients.md#parseval-as-a-finite-criterion-of-completeness>).*

#### The Energy Split

Let us rewrite the Pythagorean identity as an *energy split*:

$$
\underbrace{\sum_{k<K} c_k^2}_{\text{captured}}
  \;+\;
  \underbrace{\norm{r_K}^2}_{\text{defect}}
  \;=\; \norm{f}^2 .
$$

The full energy of the function is divided exactly between what the expansion has grasped and what has remained in the residual.[^11] The norm of the remainder $\norm{r_K}^2$ plays the role of the *completeness defect*: it measures what the expansion lacks for an exact recovery of $f$.

#### Parseval’s Identity and Its Equivalent—Completeness

Parseval’s identity $\sum_{k<K} c_k^2 = \norm{f}^2$ is the statement that the defect is zero. The energy split turns it into an exact equivalence: *Parseval holds if and only if the norm of the remainder is zero*. And over ℚ a finite sum of squares equals zero exactly when every term vanishes; hence a zero defect is equivalent to the expansion *fully recovering* $f$ on all $N$ coordinates:

$$
\sum_{k<K} c_k^2 = \norm{f}^2
  \quad\Longleftrightarrow\quad
  P_K(m) = f(m)\ \text{for all}\ m<N .
$$

This is the honest constructive content of the formula “Parseval $=$ criterion of completeness.”[^12]

*Completeness is not a property of a completed infinite basis but a finite criterion: whether a given system exhausts all the energy of $f$ on $N$ coordinates. Parseval’s identity is a role-equality (no loss of energy), and checking it for a finite system is an exact process-algebraic fact.*

#### The Witness: The Equality Is Attained

So that the criterion does not remain empty, an explicit witness of the attainment of equality is presented: the standard basis on $N=2$ coordinates and the function $f=(3,4)$ give
$\sum_{k<2} c_k^2 = 3^2 + 4^2 = 25 = \norm{f}^2$—completeness on two coordinates.[^13] The smallness of the example matters here: it shows that the criterion *works*, not merely that it can be formulated.

#### Where the Boundary Lies

The boundary lies exactly where completed infinity appears. Parseval for an *infinite* basis ($K,N\to\infty$), the claim that the closed span of the system is the whole space, and the unconditional equality for a completed orthonormal basis—all of these are role-limits: ToS does not build a completed basis.[^14] What is proved is finite: the completeness criterion on $N$ coordinates. This is enough to conduct the theory of Fourier series as a theory of *truncations* (Chapter 7.4) without summoning the completed series into existence.

**Formalization of the subtopic:** [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]] · [[math/db/src/process/ProcessL2Parseval.v.md|ProcessL2Parseval.v]] · [[math/db/src/process/ProcessOrthonormalFourier.v.md|ProcessOrthonormalFourier.v]] · [[math/db/src/stdlib/PythagoreanTriples.v.md|PythagoreanTriples.v]]

## The Walsh–Hadamard transform

### A Concrete Orthogonal System: Walsh–Hadamard

*From the volume — [chapter 7.1, this section](<math/Volume/07 Harmonic Analysis/01 Orthonormal Systems and Fourier Coefficients.md#a-concrete-orthogonal-system-walshhadamard>).*

Everything above was said about an *abstract* orthonormal system given by the hypothesis `Hon`. A natural question arises: is there a concrete *rational* system on which this geometry works? The answer requires one reservation about the level. A rational *orthogonal* system—yes: Walsh–Hadamard gives it, and it will be the heroine of the next chapter. But literal *orthonormality* $\inner{e_i}{e_j}=\delta_{ij}$ requires the normalization
$1/\sqrt N$, and this is already the next layer.

The columns of the Hadamard matrix $H_N$ are vectors of $\pm1$ (purely rational), and they are pairwise orthogonal with squared norm $N$:

$$
\inner{H_i}{H_j}_N \;=\; N\cdot\delta_{ij} .
$$

This is proved *for all* $N=2^k$ as an exact identity over ℚ (by induction on Sylvester’s recursive structure), without axioms.[^15] To obtain from them an orthonormal system in the sense of `Hon` ($\inner{e_i}{e_j}=\delta_{ij}$), one must normalize: $e_k = H_k/\sqrt N$. And here lies the only irrationality: the factor $1/\sqrt N$ is rational only when $N$ is a perfect square (for example, $N=4$, $\sqrt N=2$), and in the general case it is introduced as an *abstract parameter* $s$ with the condition $s^2=N$, in full agreement with the device of Part VI (the root is parametrized and cancels in the observable quantities).

The conservation of energy itself requires no normalization and is proved directly: for the unnormalized Walsh transform

$$
\norm{H f}^2 \;=\; N \norm{f}^2
$$

(a discrete analogue of the Plancherel identity).[^16] Passing to the normalized system divides both sides by $N$ and returns Parseval in the form $\sum_k c_k^2 = \norm{f}^2$.

*The concrete orthogonal system is rational by construction (the Hadamard $\pm1$ vectors, orthogonality as an exact identity over ℚ). The only irrationality on the way to orthonormalization is the factor $1/\sqrt N$; it is separated from orthogonality and honestly moved into a role-limit. “Fourier without transcendentals” is orthogonality and the conservation of energy before normalization.*

### The Hadamard Matrix: Sylvester’s Recursion

*From the volume — [chapter 7.2, this section](<math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals.md#the-hadamard-matrix-sylvesters-recursion>).*

#### Doubling Instead of Oscillation

A trigonometric harmonic is given by *oscillation*: $\cos$ and $\sin$ run through a continuous range of values. A Walsh function is given by the *doubling of a sign table*. The base block is the unit matrix $H_1=[ 1 ]$. Each next level is obtained by Sylvester’s recursion:

$$
H_{2N} \;=\;
  \begin{pmatrix} H_N & H_N \\ H_N & -H_N \end{pmatrix},
$$

so that

$$
H_2 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix},
  \quad
  H_4 = \begin{pmatrix}
    1 & 1 & 1 & 1 \\ 1 & -1 & 1 & -1 \\ 1 & 1 & -1 & -1 \\ 1 & -1 & -1 & 1
  \end{pmatrix}.
$$

Each entry is $+1$ or $-1$, that is, a purely rational number; no passage to the limit, no transcendental values.[^17] The sign of the entry $(i,j)$ is determined by the high-order bits of the indices $i$ and $j$: the upper-left, upper-right, and lower-left blocks repeat $H_N$, and the lower-right one is taken with a minus sign—exactly what the recursive formula encodes.

#### Rows as Walsh Functions

The $i$-th row of the matrix is the *Walsh function* $\mathrm{w}_i$: it assigns to column $j$ the sign $H_{ij}\in\{\pm1\}$. This is a discrete analogue of the $i$-th harmonic: the “higher the frequency,” the more often the function changes sign along the row. The analogy with trigonometry here is literal in structure and diverges only in the *carrier*: instead of a continuous interval, a finite set of $N=2^k$ points; instead of the real values of an oscillation, the signs $\pm1$.

*A Walsh harmonic is not an oscillation but a sign pattern built by doubling. “Frequency” is measured by the number of sign changes, not by the real argument of a sine; the whole spectrum is finite and rational.*

Let us note one technical nuance. Sylvester’s recursion numbers the rows in the so-called *natural* (Hadamard) ordering, which does not coincide with the ordering by an increasing number of sign changes (*sequency*), the true analogue of increasing frequency. The passage to the sequency ordering is a *permutation* of rows; it changes neither orthogonality nor the conservation of energy, so everything proved below does not depend on the choice of ordering.

### Orthogonality: $H_N^{\mathsf T}H_N = N\cdot I$

*From the volume — [chapter 7.2, this section](<math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals.md#orthogonality-h_nmathsf-th_n--ncdot-i>).*

#### An Exact Identity Instead of an Integral

The heart of all harmonic analysis is the orthogonality of the basis functions. In trigonometry it is expressed by the integrals $\int \sin(mx)\sin(nx) dx = 0$ for $m\neq n$—and this is already a transcendental object: an integral of a product of transcendental functions. For Walsh the same orthogonality is a *finite sum of products of signs*:

$$
\sum_{j<N} H_{ij} H_{i'j}
  \;=\;
  \begin{cases} N, & i=i',\\[2pt] 0, & i\neq i', \end{cases}
$$

that is, $H_N^{\mathsf T}H_N = N\cdot I$. Different rows are orthogonal, and each has squared norm $N$. And this is proved *for all* $N=2^k$—by induction on Sylvester’s recursive structure, as an exact identity over ℚ, without a single axiom.[^18]

*Walsh orthogonality is not an integral that has to be “taken” but a finite sum of
$\pm1$ that is *computed*. Where trigonometry relies on the analysis of transcendental functions, Walsh relies on the addition of integers.*

It is precisely this that makes Walsh–Hadamard the point of support of rational harmony: an orthogonal system on which the whole abstract theory of Chapter 7.1 (coefficients, projection, Bessel, Parseval) is literally fulfilled, and each of its premises, $\inner{e_i}{e_j}=N\delta_{ij}$, is not a postulate but a proved equality.

**Formalization of the subtopic:** [[math/db/src/process/ProcessFourierON.v.md|ProcessFourierON.v]] · [[math/db/src/process/ProcessOrthogonalWalsh.v.md|ProcessOrthogonalWalsh.v]] · [[math/db/src/process/ProcessWalshHadamard.v.md|ProcessWalshHadamard.v]]

## Walsh functions: characters of the Boolean cube

### Walsh Functions as Characters of the Boolean Cube

*From the volume — [chapter 7.2, this section](<math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals.md#walsh-functions-as-characters-of-the-boolean-cube>).*

#### What Harmonic Analysis Really Is

Behind all of harmonic analysis stands one idea: to expand a function in the *characters of a group*, the homomorphisms of the group into the multiplicative group of values. For the circle the characters are $x\mapsto e^{2\pi i k x}$, and their key property is turning the addition of arguments into the multiplication of values: $e^{2\pi ik(x+y)} = e^{2\pi ikx} e^{2\pi
iky}$. It is precisely this property that stands behind the convolution theorem, behind the conservation of energy, behind the whole algebra of Fourier.

The Walsh functions have *exactly the same* property—but for a different group and with rational values. The group here is the Boolean cube $(ℤ_2^{ n},\oplus)$ with the operation of bitwise addition modulo 2 (XOR), and the values of the characters are $\pm1$. It is proved:

$$
\mathrm{w}_i(a\oplus b) \;=\; \mathrm{w}_i(a) \mathrm{w}_i(b)
  \quad (i,a,b<2^k),
$$

that is, each Walsh function $\mathrm{w}_i$ is a homomorphism
$(ℤ_2^{ n},\oplus)\to(\{\pm1\},\cdot)$, a *character* of the Boolean cube.[^19]

*A Walsh function is a character of the Boolean cube: it turns the group operation
$\oplus$ into multiplication. The “frequency” $i$ is not a number but a *label of a character*. Walsh harmonic analysis is Fourier analysis on $ℤ_2^{ n}$, where the rational cube has replaced the transcendental circle.*

#### Why This Is the “Real Fourier”

From this one sees in what exact sense Walsh is not a “simplified imitation” of Fourier but its full-fledged sibling. The structure is one and the same: *an orthogonal basis of characters of an abelian group*—and after the normalization $1/\sqrt N$ it becomes orthonormal; in the Walsh layer the orthogonal structure itself is rational, while the normalization is moved out as a separate boundary. Only the group changes: instead of the circle $\mathbb T$ (or $ℤ_N$ with roots of unity), the Boolean cube $ℤ_2^{ n}$. The circle drags transcendence and complexity along with it; the cube remains in ℚ. What in Fourier analysis rests on the character property is the conservation of energy and the convolution theorem. We have already conserved energy; the convolution theorem $H(f\ast g)=(Hf)\cdot(Hg)$ rests on the same character and is proved *for all* $2^k$—through the reindexing of a finite sum under the XOR bijection—and is unfolded in Chapter 7.5.[^20]

**Formalization of the subtopic:** [[math/db/src/process/ProcessMCT.v.md|ProcessMCT.v]] · [[math/db/src/process/ProcessOrthogonalWalsh.v.md|ProcessOrthogonalWalsh.v]] · [[math/db/src/process/ProcessWalshCharacter.v.md|ProcessWalshCharacter.v]] · [[math/db/src/process/ProcessWalshConvolutionGeneral.v.md|ProcessWalshConvolutionGeneral.v]] · [[math/db/src/process/ProcessWalshHadamard.v.md|ProcessWalshHadamard.v]]

## Energy conservation: the discrete Plancherel theorem

### Conservation of Energy and the Hadamard Gate

*From the volume — [chapter 7.2, this section](<math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals.md#conservation-of-energy-and-the-hadamard-gate>).*

#### The Discrete Plancherel Identity

From orthogonality follows the conservation of energy. The Walsh transform of a function $f$ is the vector of its coefficients $(Hf)_i = \sum_{j<N} H_{ij} f_j$. Then

$$
\norm{Hf}^2 \;=\; N \norm{f}^2 ,
$$

a discrete analogue of the Plancherel identity: the energy of the spectrum equals the energy of the signal with a factor $N$.[^21] The transform is, moreover, invertible: applied twice, it only rescales the signal,

$$
H(Hf) \;=\; N f,
$$

so that the inverse transform is $H^{-1} = \tfrac1N H$, again without any transcendence.[^22] Passing to the normalized system divides both sides by $N$ and returns the Parseval of Chapter 7.1 in the form $\sum_i c_i^2=\norm{f}^2$—but the factor
$1/\sqrt N$ that makes $H/\sqrt N$ an isometry is rational only for even $k$ and in the general case remains a role-limit.

#### The Hadamard Gate: A Bridge to Quantum Computing

The case $N=2$ has its own name. The matrix $H_2=\big[\begin{smallmatrix}1&1\\
1&-1\end{smallmatrix}\big]$, normalized by the factor $1/\sqrt2$, is the *quantum Hadamard gate*, the elementary brick of quantum computing (it creates superposition in the algorithms of Grover, Deutsch–Jozsa, and others). Its two defining features are proved as rational facts, with the only transcendence, the normalization, moved out into an abstract parameter.

First, the gate is an *involution*: $H^2=I$; applied twice, it returns the initial state.[^23] Second, it creates an *equal superposition*: from the basis state $\lvert0\rangle$ it makes a vector with equal amplitudes $1/\sqrt2$ on both outcomes.[^24]

*The conservation of energy is an exact rational fact ($\norm{Hf}^2=N\norm{f}^2$); the quantum Hadamard gate is the normalized Walsh transform on two points. The only irrationality, the normalization $1/\sqrt N$, is separated and marked; the structure of the gate (involution, superposition) is rational.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessFourierON.v.md|ProcessFourierON.v]] · [[math/db/src/process/ProcessHadamardGate.v.md|ProcessHadamardGate.v]] · [[math/db/src/process/ProcessHadamardGateSqrt2.v.md|ProcessHadamardGateSqrt2.v]] · [[math/db/src/stdlib/CliffordField.v.md|CliffordField.v]] · [[math/db/src/stdlib/WalshHadamardN.v.md|WalshHadamardN.v]] · [[math/db/src/stdlib/WalshOrthogonality.v.md|WalshOrthogonality.v]] · [[math/db/src/stdlib/WalshQuantum.v.md|WalshQuantum.v]]

## Trigonometry and the complex DFT: where the boundary lies

### Continuous Trigonometry: Orthogonality as an Integral

*From the volume — [chapter 7.3, this section](<math/Volume/07 Harmonic Analysis/03 Trigonometry and Complex Dft Where the Boundary Lies.md#continuous-trigonometry-orthogonality-as-an-integral>).*

#### Where Transcendence Hides

The classical trigonometric system is $\{1,\cos x,\sin x,\cos 2x,\sin
2x,…\}$ on the interval $[-\pi,\pi]$, and its orthogonality is a family of integrals

$$
\int_{-\pi}^{\pi}\cos(mx)\cos(nx) dx = \pi \delta_{mn}
  \quad(m,n\ge1),
$$

while mixed products of sine and cosine integrate to zero:

$$
\int_{-\pi}^{\pi}\sin(mx)\cos(nx) dx = 0 .
$$

Let us compare this with the Walsh orthogonality of [[math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals|Chapter 7.2 “Walsh–Hadamard: A Transform without Transcendentals”]], where there stood a *finite sum of signs* $\sum_{j<N}H_{ij}H_{i'j}=N\delta_{ii'}$. The difference is the boundary. Here transcendence enters by three paths at once: *first*, summation is replaced by an integral over the continuum—a completed object that ToS does not actualize; *second*, the integrand is a product of the transcendental $\sin$ and $\cos$; *third*, the value $\pi$ on the right is itself transcendental.

#### The Integral as a Process, Not as a Taken Object

Within ToS the integral is not a ready number but a *process* of accumulation of Riemann sums over rational grids (this is how it was built in Part V). Therefore continuous orthogonality can be read as a statement about the *limit* of a process of partial sums—and in this reading it is in principle accessible. But this reading runs into the boundary of values: the limit of the diagonal integral is $\pi$ (transcendental), and the values of the integrand at each stage are values of $\sin/\cos$, rational only at exceptional points. Even where the result is rational (the off-diagonal integral equals zero), the *proof* of this zero relies on an antiderivative or on the periodicity of $\sin/\cos$, that is, on transcendental machinery.

*Continuous trigonometric orthogonality is not an exact rational identity, as with Walsh, but the limit of a process with transcendental values. This is an honest boundary: the process can be carried to any precision, but its limit and its terms lie outside ℚ.*

### The Complex DFT: Roots of Unity and the Imaginary Unit

*From the volume — [chapter 7.3, this section](<math/Volume/07 Harmonic Analysis/03 Trigonometry and Complex Dft Where the Boundary Lies.md#the-complex-dft-roots-of-unity-and-the-imaginary-unit>).*

#### Characters of the Circle

The discrete Fourier transform (the $N$-point DFT) discretizes the circle: its characters are the powers of a primitive root of unity $\omega=e^{2\pi i/N}$,

$$
\chi_k(j) = \omega^{kj} = e^{2\pi i kj/N},
  \quad
  (Ff)_k = \sum_{j<N} f_j \omega^{-kj}.
$$

Orthogonality relies on the *vanishing geometric sum*: for $m\not\equiv
0\pmod N$

$$
\sum_{j<N}\omega^{mj} = \frac{\omega^{mN}-1}{\omega^{m}-1} = 0,
$$

since $\omega^{mN}=1$ while $\omega^m\neq1$. Hence $\sum_j\omega^{kj}\omega^{-k'j}=
N\delta_{kk'}$—exactly the same structure of characters as with Walsh, but over a different field.

#### What Exactly Is Transcendental

The boundary here is different from that of continuous trigonometry: the sum is *finite*, and the mechanism of vanishing is *algebraic* (a geometric progression). What is transcendental and complex are the *values* themselves: $\omega=e^{2\pi i/N}$ requires the imaginary unit $i$ and the base $e$; the characters live in $ℂ^N$; ToS does not build a full-fledged field $ℂ$ as an already constructed carrier over the process reals, and the root of unity $\omega^{kj}$ is in general irrational and complex.[^25]

*The complex DFT is the same harmony of characters as Walsh, but on the group
$(ℤ_N,+)$, whose characters are roots of unity. The algebraic skeleton (the vanishing sum) becomes rational if the values of the characters are replaced by abstract rational parameters with the required laws; the *values* $e^{2\pi ik/N}$ themselves and the imaginary unit $i$ are algebraic but not rational (complex) numbers; $\pi$ and the values of $\sin/\cos$ at general points are transcendental.*

### Discrete Sampling: What Becomes Rational

*From the volume — [chapter 7.3, this section](<math/Volume/07 Harmonic Analysis/03 Trigonometry and Complex Dft Where the Boundary Lies.md#discrete-sampling-what-becomes-rational>).*

#### Isolating the Transcendental into One Hypothesis

The previous section showed that what is transcendental is the *values* of the characters, while the mechanism of orthogonality is algebraic. This prompts a precise question: *which properties of the characters are needed for orthogonality, and how many of them are transcendental?* The answer is unexpectedly modest. Let us take the values of the characters $\chi(k,j)$ as *abstract* rational parameters (without building $e^{2\pi ikj/N}$) and require of them only three properties:

- (1) the zero frequency is constant: $\chi(0,j)=1$;
- (2) the character is a homomorphism in frequency: $\chi(k,j) \chi(k',j)=\chi(k+k',j)$;
- (3) the vanishing geometric sum: $\sum_{j<N}\chi(m,j)=0$ for $0<m<N$.

Properties (1)–(2) are purely algebraic; *only* property (3) goes beyond ℚ: it is the abstract form of the fact “the sum of the roots of unity equals zero.” And under these hypotheses discrete orthogonality is a finite theorem over ℚ (in the range
$k+k'<N$):

$$
\sum_{j<N}\chi(k,j) \chi(k',j)
  =
  \begin{cases} N, & k+k'=0,\\[2pt] 0, & 0<k+k'<N, \end{cases}
$$

proved by pure rational algebra.[^26] The full modular DFT formula $k+k'\equiv0\pmod N$ would require arithmetic of indices modulo $N$, which this file deliberately does not build; in the proved range
$k+k'<N$ the condition $k+k'\equiv0$ coincides with $k+k'=0$. In the classical DFT this is read as orthogonality with the inverse character $k'=-k\pmod N$, usually realized by complex conjugation—but the file builds neither the conjugation nor the modular arithmetic of characters: it proves the rational skeleton under explicit hypotheses.

*The boundary file builds nothing transcendental: it shows that the whole orthogonality of the DFT is the rational algebra of characters plus *one* input, the vanishing sum of the roots of unity. The boundary is compressed into a single explicit hypothesis.*

### Diagnosis: The Boundary Runs along the Choice of the Group

*From the volume — [chapter 7.3, this section](<math/Volume/07 Harmonic Analysis/03 Trigonometry and Complex Dft Where the Boundary Lies.md#diagnosis-the-boundary-runs-along-the-choice-of-the-group>).*

Let us bring the three sections together into one diagnosis. Harmonic analysis is always an expansion in the characters of an abelian group; the *idea* does not depend on the group and is rational. All transcendence enters through the *choice of the group*—more precisely, through the field of values of its characters:

| **Group** | **Characters** | **Status** |
|---|---|---|
| Boolean cube $(ℤ_2^{ n},\oplus)$ | $\pm1$ (Walsh) | rational, core ([[math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals\|Chapter 7.2 “Walsh–Hadamard: A Transform without Transcendentals”]]) |
| cyclic $(ℤ_N,+)$ | roots of unity $e^{2\pi ik/N}$ | complex, role-limit |
| circle $(\mathbb{T},+)$ | $e^{2\pi ikx}$, continuum | transcendental, role-limit |

All three are *one and the same* theory of characters; only the group differs, and therefore the field of values. Hence the boundary of ToS runs not between “Fourier” and “non-Fourier” but between groups: rational harmonic analysis is analysis on the Boolean cube, while the cyclic group and the circle drag along roots of unity and the continuum.

*ToS does not lose harmonic analysis: it localizes its rational instance (Walsh) and honestly marks the others as role-limits tied to their groups. Transcendence is a property of the chosen group, not of the very idea of expansion in characters.*

This is the same diagnosis that guided Part IV: where a loss seems to be, there is in fact a renunciation of a completed object (here, of a group with transcendental characters) with all the constructive content preserved.

**Formalization of the subtopic:** [[math/db/src/analysis/FourierBasis.v.md|FourierBasis.v]] · [[math/db/src/analysis/FourierBranchSynthesis.v.md|FourierBranchSynthesis.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessDiscreteCharacters.v.md|ProcessDiscreteCharacters.v]] · [[math/db/src/process/ProcessDiscreteTrig.v.md|ProcessDiscreteTrig.v]] · [[math/db/src/process/ProcessFourierSeriesL2.v.md|ProcessFourierSeriesL2.v]] · [[math/db/src/process/ProcessGaussianQ.v.md|ProcessGaussianQ.v]] · [[math/db/src/process/ProcessIntegral.v.md|ProcessIntegral.v]] · [[math/db/src/process/ProcessWalshHadamard.v.md|ProcessWalshHadamard.v]] · [[math/db/src/stdlib/ChebyshevConnection.v.md|ChebyshevConnection.v]] · [[math/db/src/stdlib/EisensteinMUB.v.md|EisensteinMUB.v]] · [[math/db/src/stdlib/GaussianMUB.v.md|GaussianMUB.v]] · and 2 more in the [[math/db/harmonic-analysis|formalization database]]

## Fourier series in L²: convergence of truncations

### Convergence as a Process of Truncations

*From the volume — [chapter 7.4, this section](<math/Volume/07 Harmonic Analysis/04 Convergence of Fourier Series in L2.md#convergence-as-a-process-of-truncations>).*

#### The Fourier Series as a Process, Not as a Sum

Take an orthonormal system $\{e_k\}$ and a function $f$. Its Fourier coefficients
$c_k=\inner{e_k}{f}$ and partial sums

$$
P_K \;=\; \sum_{k<K} c_k e_k
$$

were introduced in Chapter 7.1. The classical Fourier series is the “sum of all” $\sum_{k=1}^{\infty}
c_k e_k$, an object that exists only as a completed infinity. ToS reads it differently: there is a *process* $K\mapsto P_K$, at each stage a finite rational sum that can be carried to any required precision; the “Fourier series” is the name of this process, not of its completion.

*A Fourier series is not an infinite sum-object but a process of partial sums $P_K$. Each $P_K$ is finite and rational; “convergence” is a property of the process, not an attained state of a completed sum.*

#### An Energy Budget, Not a Guarantee of the Limit

What guarantees that the process of truncations behaves in a controlled way? Bessel’s inequality (Chapter 7.1) gives an *energy budget*:

$$
\sum_{k<K} c_k^2 \;\le\; \norm{f}^2 .
$$

The captured energy cannot exceed the full energy, its partial sums have a common upper bound, and the error $\norm{f-P_K}^2$ does not increase.

But this is *not yet* full L<sup>2</sup> convergence to $f$ itself. For convergence to the function it is necessary that the *tail energy tend to zero*, that is, that completeness (Parseval) hold in the limit sense. At a finite truncation to $N$ coordinates this is checked by a finite criterion (§ “Parseval as a Criterion of Convergence to Zero”): with a complete set of directions the error vanishes. For an infinite system a separate Cauchy process in $K$ and a proof that the tail vanishes are required, and this is already a limit statement, not a consequence of Bessel alone.

Here the Riesz–Fischer of Part VI helps: *if* such a Cauchy process of partial sums has been built, its limit is read as an L<sup>2</sup> process (the space of L<sup>2</sup> processes is Cauchy-complete by construction).[^27] But the Cauchy convergence of the Fourier series to $f$ itself does *not* follow from Bessel alone: it requires the completeness of the system. Riesz–Fischer guarantees the *bearer* of the limit, not that the limit is precisely $f$.

### The Truncation Error Equals the Tail Energy

*From the volume — [chapter 7.4, this section](<math/Volume/07 Harmonic Analysis/04 Convergence of Fourier Series in L2.md#the-truncation-error-equals-the-tail-energy>).*

#### The Energy Split and Its Consequences

The heart of the provable core is the Pythagorean identity of Chapter 7.1, read as the energy balance of a truncation:

$$
\underbrace{\norm{f-P_K}^2}_{\text{error}}
  \;=\;
  \underbrace{\norm{f}^2}_{\text{full}}
  \;-\;
  \underbrace{\sum_{k<K} c_k^2}_{\text{captured}} .
$$

The squared truncation error equals *exactly* the discarded tail energy, the energy that the first $K$ coefficients did not grasp.[^28] Hence three consequences, and each is proved:

*Nonnegativity.* The error $\norm{f-P_K}^2\ge0$; hence $\sum_{k<K}c_k^2\le
\norm{f}^2$ (Bessel’s inequality): the captured energy never exceeds the full energy.[^29]

*Monotone decrease.* As $K$ grows the captured energy does not decrease, hence the error *does not increase*: $K\le K'\Rightarrow\norm{f-P_{K'}}^2\le\norm{f-P_K}^2$. This is convergence at the finite level: each new coefficient decreases (does not increase) the residual.[^30]

*The provable core of L<sup>2</sup> convergence is control of the tail energy: it is nonnegative, does not increase when coefficients are added, and vanishes exactly at Parseval. Each step is an exact rational identity; no completed limit is required for these statements.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessFourierCompression.v.md|ProcessFourierCompression.v]] · [[math/db/src/process/ProcessFourierConvergenceStd.v.md|ProcessFourierConvergenceStd.v]] · [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]] · [[math/db/src/process/ProcessL2RieszFischer.v.md|ProcessL2RieszFischer.v]] · [[math/db/src/process/ProcessOrthonormalFourier.v.md|ProcessOrthonormalFourier.v]]

## The Haar system

### The Multiscale Haar System: A Single Basis on $[0,1]$ with No Rebuilding as $N\to\infty$

*From the volume — [chapter 7.4, this section](<math/Volume/07 Harmonic Analysis/04 Convergence of Fourier Series in L2.md#the-multiscale-haar-system-a-single-basis-on-01-with-no-rebuilding-as-ntoinfty>).*

The Walsh–Hadamard matrices of Chapter 7.2 have one structural limitation: when the resolution is doubled, $N=2^n\mapsto 2^{n+1}$, the space $\mathbb{Q}^N$ itself and the rows of the matrix $H_N$ are built anew. The wavelet system of **Alfréd Haar** (1910), formalized with **0 axioms** in `ProcessLebesgueHaarRadonNikodym.v`, removes this rebuilding directly in the space of seamless step functions on $[0,1]$. The bijective decomposition of the index $k=2^j+m$ ($0\le m<2^j$, `haar_jm_pred`) defines a **single countably indexed family** `haar_step_fun : nat -> SI.StepFun`: the constant $h_0\equiv 1$ and the localized wavelets $h_{j,m}$, equal to $+1$ on the left half $[2m\cdot 2^{-(j+1)},(2m+1)2^{-(j+1)})$, to $-1$ on the right half $[(2m+1)2^{-(j+1)},(2m+2)2^{-(j+1)})$, and to $0$ outside $I_{j,m}$. No function $h_k$ already built depends on the truncation threshold $N$ (`haar_no_N_rebuild_inside`); all of them are pairwise orthogonal with respect to the scale-invariant $L^2$ pairing (`haar_orthogonal`); and the squares of their norms are strictly rational—$\|h_0\|_2^2=1$ and $\|h_{j,m}\|_2^2=2^{-j}$ (`haar_norm_sq`)—which frees the theory entirely from the irrational normalizing factors $\sqrt{2^j}$.

The engine of the multiscale decomposition is the local butterfly identity $\tfrac12(L^2+R^2)=\bigl(\tfrac{L+R}{2}\bigr)^2+\bigl(\tfrac{L-R}{2}\bigr)^2$ (`haar_butterfly_energy`): adding the $2^n$ details of scale $n$ turns the mean over a cell, $\tfrac{L+R}{2}$, into the pair of child means $(L,R)$. From this, for every dyadic signal, three exact theorems follow at once: (1) the $2^n$-term partial sum of the Haar series coincides pointwise on all of $\mathbb{Q}$ with the dyadic conditional expectation of scale $n$ (`haar_partial_sum_is_dyadic_avg`) and at $n=N$ recovers any dyadic step function without remainder (`haar_completeness_dyadic`; and for the projective tower of measures of Chapter 6.5 it gives the single Haar series of the Radon–Nikodym martingale, `rn_eq_haar_partial_sum`); (2) at each scale the **exact rational Parseval equality** $\sum_{k<2^n} c_k^2\,\|h_k\|_2^2 = \|P_n f\|_{L^2}^2$ holds (`haar_parseval_scale_n`, `haar_parseval_exact`); and (3) for every uniformly continuous function $f\in C_{\mathrm{unif}}([0,1])$ its expansion in the Haar system converges to $f$ simultaneously **uniformly on the whole interval $[0,1]$**, **in the $L^2$ norm**, and **in the space of integrable functions `L1On 0 1`**, with the integral coinciding with the Lebesgue–Riemann integral (`haar_converges_ucont`).

## Pointwise convergence and the Gibbs phenomenon

### The Boundary: The Completed Series, Pointwise Convergence, Gibbs

*From the volume — [chapter 7.4, this section](<math/Volume/07 Harmonic Analysis/04 Convergence of Fourier Series in L2.md#the-boundary-the-completed-series-pointwise-convergence-gibbs>).*

Let us outline the boundary exactly, so that the provable core is not passed off as something larger. Three things remain on the other side.

*The completed series and its L<sup>2</sup> limit.* The infinite sum
$\sum_{k=1}^{\infty}c_k e_k$ as a ready object and the equality $\lim_K P_K=f$ for an infinite system are a role-limit. One can approach them as a process (the error decreases, the space is complete by construction), but ToS does not actualize the *completed* limit: building it requires a separate Cauchy process in $K$ and the completeness of the system in the limit, and this is already a limit statement, not a finite identity.

*Pointwise convergence (Dirichlet).* Whether the Fourier series converges to $f$ *at each point* is a question of a different layer. Dirichlet’s theorem on pointwise convergence (to the half-sum of the one-sided limits at a point of discontinuity) speaks of values, not of energy; it lives in the transcendental trigonometry of Chapter 7.3 and does not enter the L<sup>2</sup> core. Convergence in energy and convergence at a point are different statements; to confuse them is a category mistake.

*The Gibbs phenomenon.* The well-known “overshoot” of partial sums near a discontinuity, which does not disappear as $K$ grows, is also a pointwise-uniform phenomenon, not an L<sup>2</sup> effect: in energy it is negligible (the tail energy decreases), but in the maximum norm it is not. It only emphasizes that L<sup>2</sup> convergence and pointwise convergence are not the same.

*L<sup>2</sup> convergence has a provable finite core: the error-energy decreases optimally to zero-at-completeness. The completed series is a role-limit; pointwise convergence and Gibbs are questions of a different, pointwise layer, outside energy and beyond the boundary of 7.3.*

## Compression as spectral truncation

*From the volume — [chapter 7.5, this section](<math/Volume/07 Harmonic Analysis/05 Compression Fast Transform Convolution.md#compression-as-spectral-truncation>).*

### The Compression Error Is the Discarded Energy

Compression of the spectral type is simple: compute the spectrum, keep the first $K$ coefficients, discard the rest. The quality of compression is the reconstruction error, and it is exactly the *discarded tail energy*:

$$
\norm{f}^2
  \;=\;
  \underbrace{\sum_{i<K} c_i^2}_{\text{kept}}
  \;+\;
  \underbrace{\sum_{K\le i<N} c_i^2}_{\text{discarded}} ,
$$

so the error equals the second sum, exactly what the truncation threw away.[^31] The captured energy grows monotonically with $K$ (and the error decreases)—the same property that carried the finite core of convergence in Chapter 7.4. For Walsh all of this is exact over ℚ: both the coefficients and the energies are rational finite sums. A reservation about scale: here $c_i$ are the coefficients in the *normalized* orthonormal scale (Chapter 7.1); for the raw Walsh spectrum $(Hf)_i$ the same formula is read with the scale $N$, since $\sum_i
(Hf)_i^2 = N\norm{f}^2$ (Plancherel, Chapter 7.2).

### A Band-Limited Signal: Lossless Compression

A special case makes the meaning of compression extremely clear. If the spectrum of a signal is *concentrated* in the first $K$ modes (relative to the chosen Walsh ordering)—that is, $c_i=0$ for $i\ge K$—then the discarded energy is zero, and the first $K$ coefficients recover the signal *without loss*: the captured energy coincides with the full energy.[^32] This is exact compaction: where a signal is *poorer* than the full spectrum, compression comes for free.

### An Honest Boundary: The First $K$ versus the Best $K$

Here runs an important boundary that is easy to miss. The proved core is truncation by the *first* $K$ coefficients (indices $0,…,K-1$): it is exact, rational, and finite. *Optimal* compression into $K$ terms—keeping the $K$ coefficients *largest in absolute value*, wherever they stand—requires *comparing and sorting* them, that is, adding a layer of comparison/selection. The proved core does not build this layer; to confuse “the first $K$” with “the best $K$” is an error.

*Compression error = discarded energy is an exact rational identity (for Walsh), and a band-limited signal is compressed without loss. The proved core is truncation by the first $K$; selecting the best $K$ by magnitude is a separate layer of sorting, an honest boundary.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessFourierCompression.v.md|ProcessFourierCompression.v]] · [[math/db/src/process/ProcessOrthonormalFourier.v.md|ProcessOrthonormalFourier.v]] · [[math/db/src/process/ProcessWalshCompaction.v.md|ProcessWalshCompaction.v]] · [[math/db/src/process/ProcessWalshReconstruction.v.md|ProcessWalshReconstruction.v]]

## The fast transform

### The Fast Transform: The Algorithm Equals the Matrix

*From the volume — [chapter 7.5, this section](<math/Volume/07 Harmonic Analysis/05 Compression Fast Transform Convolution.md#the-fast-transform-the-algorithm-equals-the-matrix>).*

The matrix Walsh transform computes $N$ coefficients, each a sum of $N$ terms: $O(N^2)$ operations. But Sylvester’s recursive structure (Chapter 7.2) gives a *butterfly*: a transform of size $2N$ is assembled from two transforms of the halves by additions and subtractions ($\text{lo}+\text{hi}$ and $\text{lo}-\text{hi}$), and this takes $O(N\log N)$ operations. This is how the fast Walsh transform is arranged (an analogue of the fast Fourier transform).

What is proved is the main thing: *the fast butterfly gives exactly the same result as the matrix transform*, for all $N=2^k$.[^33] That is, the optimization does not change the result: the process-algorithm and the matrix-definition coincide as functions.

*Fast Walsh is a process-algorithm provably equal to the matrix transform (exactly over ℚ, all $2^k$). The estimate $O(N\log N)$ itself is an operational property (a count of steps); it is read on top of the proved equality but does not enter the equational core.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessFastWalsh.v.md|ProcessFastWalsh.v]] · [[math/db/src/process/ProcessFastWalshCost.v.md|ProcessFastWalshCost.v]] · [[math/db/src/process/ProcessSelfAdjointSpectral.v.md|ProcessSelfAdjointSpectral.v]]

## Convolution

### Convolution: The Seal of Fourier

*From the volume — [chapter 7.5, this section](<math/Volume/07 Harmonic Analysis/05 Compression Fast Transform Convolution.md#convolution-the-seal-of-fourier>).*

The applications are crowned by the convolution theorem, that very “seal of Fourier” for which transforms are applied to signals in the first place: *convolution turns into a pointwise product*. For Walsh this is the *dyadic* (XOR) convolution

$$
(f\ast g)(n) = \sum_{m<N} f(m) g(n\oplus m),
$$

and the theorem states that its spectrum is the pointwise product of the spectra:

$$
H(f\ast g) = (Hf)\cdot(Hg),
$$

and this is proved *for all* $N=2^k$ over ℚ.[^34] The practical meaning is direct: convolution, an operation of quadratic cost, can be computed as a transform, a pointwise multiplication, and an inverse transform. Since the unnormalized Walsh satisfies $H^2=N\cdot I$, the inverse step is $H/N$: transform $f,g$, multiply the spectra, apply $H$, and divide by $N$; with the fast Walsh all of this takes $O(N\log N)$.

The proof is the culmination of the group view of Chapter 7.2: convolution turns into a product *because* the Walsh functions are characters of the group $(ℤ_2^{ n},\oplus)$, and characters turn the group operation $\oplus$ into multiplication. The seal of Fourier in Walsh is rational.

*The convolution theorem $H(f\ast g)=(Hf)\cdot(Hg)$, the seal of genuine Fourier, holds for Walsh exactly over ℚ for all $2^k$. Its source is the character property of the group; its consequence is fast convolution through the fast transform.*

**Formalization of the subtopic:** [[math/db/src/process/ProcessWalshCharacter.v.md|ProcessWalshCharacter.v]] · [[math/db/src/process/ProcessWalshConvolutionGeneral.v.md|ProcessWalshConvolutionGeneral.v]] · [[math/db/src/process/ProcessWalshReconstruction.v.md|ProcessWalshReconstruction.v]]

## Rational harmonic analysis: the summary

### The Closing of Part VII: Rational Harmonic Analysis

*From the volume — [chapter 7.5, this section](<math/Volume/07 Harmonic Analysis/05 Compression Fast Transform Convolution.md#the-closing-of-part-vii-rational-harmonic-analysis>).*

#### The Arc of the Part

Part VII has gone through harmonic analysis from end to end, and has carried it out while keeping the proved core separate from the honest boundary. *Chapter 7.1* reformulated the L<sup>2</sup> apparatus of Part VI as a theory of Fourier coefficients: an orthonormal system, projection, Bessel, Parseval, best approximation. *Chapter 7.2* presented a concrete rational system, Walsh–Hadamard, with orthogonality $H^{\mathsf T}H=N\cdot I$, the conservation of energy, and the characters of the Boolean cube: “Fourier without transcendentals.” *Chapter 7.3* drew the boundary: trigonometric and complex Fourier are transcendental not by their idea but by the *choice of the group*. *Chapter 7.4* gave the finite core of truncation control: the truncation error equals the tail energy and monotonically does not increase. *Chapter 7.5* drew out the applications: compression, the fast transform, convolution.

#### What Is Proved Rationally and Where the Boundary Lies

The proved rational core of Part VII, over ℚ, without new axioms: Walsh orthogonality for all $2^k$, the discrete conservation of energy (Plancherel), the character property
$\mathrm{w}_i(a\oplus b)=\mathrm{w}_i(a)\mathrm{w}_i(b)$, Bessel’s inequality and the Parseval criterion, best approximation, the finite core of truncation control, compression with an exact error, fast Walsh $=$ matrix, and the convolution theorem. The honest P4 boundaries, marked and not passed off as something larger: the normalization $1/\sqrt N$ (rational only for even $k$), the complex DFT (roots of unity, $i$), continuous trigonometry, the completed infinite series, pointwise convergence and Gibbs, the complexity $O(N\log N)$ as a meta-estimate, and the selection of the best $K$ by sorting.

*Rational harmonic analysis is Fourier analysis on the Boolean cube: characters, orthogonality, the conservation of energy, best approximation, the finite core of truncation control, compression, the fast algorithm, and convolution—all exact over ℚ. Transcendence enters with the normalization $1/\sqrt N$ and especially with the choice of the circle group—and is honestly left as a boundary.*

#### A Bridge to Spectral Methods and Physics

Part VII is not an end in itself: it prepares the spectral language for what follows. The Hadamard gate (Chapter 7.2) is already a bridge to quantum computing; the transform as a self-adjoint operator with the conservation of energy (Part VI) leads to the spectral methods of physics, where eigenvalues, evolution, and observables are read in the same process-finite language. Walsh has given a model: genuine harmonic analysis is possible without a single transcendental if the carrier is chosen rationally. The same device—to keep the finite and rational core and to mark the transcendental as a boundary—will carry physics as well.

With this Part VII is closed. The next part goes beyond harmonic analysis, to differential equations on processes, while keeping the recurring method of the volume: every analytic object is a process that can be carried to any precision, not a completed object.

**Formalization of the subtopic:** [[math/db/src/process/ProcessDiscreteCharacters.v.md|ProcessDiscreteCharacters.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 7.1, 7.2, 7.3, 7.4 and 7.5: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: The Coefficient as a Role-Coordinate (chapter 7.1)

*From the volume — [chapter 7.1, this section](<math/Volume/07 Harmonic Analysis/01 Orthonormal Systems and Fourier Coefficients.md#err-analysis-the-coefficient-as-a-role-coordinate>).*

#### Setup

Let us analyze the constructed system—the expansion of a function in a finite orthonormal system—in terms of E/R/R. A reservation about the level: the “system of expansion” here is a substantive *interpretation* of the construction (the inner product plus orthonormality plus projection), not an object literally declared in the code as `System`. The analysis is an ontological comprehension of the structure of the chapter and a reading of the author’s E/R/R headers of the supporting files,[^35] not an attribution of new formal claims to the code.

Recall the distinction adopted in the volume: the abbreviation E/R/R sets the *epistemic* order (Elements $\to$ Roles $\to$ Rules, from the observable to the deep), while the generating (*ontological*) order is the reverse: Rules $\to$ Roles $\to$ Elements. Epistemically the chapter went from observable quantities (coefficients, norms) to laws; we conduct the analysis in the generating order.

#### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the geometry of the inner product: it is bilinear and symmetric, and orthonormality fixes $\inner{e_i}{e_j}=\delta_{ij}$. Above it are the rule of reading off a coordinate, $c_k=\inner{e_k}{f}$, and the linearity of the pairing over a finite expansion ($\inner{h}{\sum c_k e_k}=\sum c_k\inner{h}{e_k}$). The construction is crowned by the rule of conservation of energy (the Pythagorean identity $\sum c_k^2 + \norm{r_K}^2 = \norm{f}^2$) and the completeness criterion (Parseval $\Leftrightarrow$ the exact recovery of $f$). The universal layer of these rules is the laws L1–L5; the concrete layer is the formula $c_k=\inner{e_k}{f}$ and orthonormality.

**Roles ($\leftrightarrow$ L4).** The rules set the roles. The coefficient
$c_k$ is the role-coordinate: the place that the function occupies along the direction $e_k$. The partial sum $P_K$ is the role-of-best-approximation. The norm of the remainder
$\norm{r_K}^2$ is the role-defect of completeness. “The completeness of the system” is a role-property (whether the expansion exhausts all the energy). And “the complete infinite basis” and the completed Fourier series are a role-limit: a place toward which the truncations tend, not actualized as an object.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The roles select bearers, and the bearers here are finite at every stage: the rational coefficients
$c_k$, the coordinates $e_k(m)$ and the values $f(m)$, the finite sums $\sum_{i<N}$ and
$\sum_{k<K}$. Under P4 no element is a completed infinity: only finite expansions are actual; the “completed basis” is not actualized as an element; what is actualized is the process of truncations toward it.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| $\inner{e_i}{e_j}=\delta_{ij}$; $c_k=\inner{e_k}{f}$; Pythagoras; Parseval $\Leftrightarrow$ completeness | HOW the expansion and the conservation of energy are organized | Rules ($L5$) |
| coordinate $c_k$; best approximation $P_K$; defect $\norm{r_K}^2$; completeness; complete basis | WHAT FOR the bearers are significant: places in the system | Roles ($L4$) |
| $c_k\inℚ$; coordinates $e_k(m)$, $f(m)$; finite sums $\sum_{i<N}$, $\sum_{k<K}$ | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component falls into exactly one E/R/R category, and there is no self-reference (P1). What is essential is what is *absent* here: the expansion does *not* take as its element “the collection of all infinite harmonics” or a completed orthonormal basis. The system is finite, and completeness is checked as a *criterion* on $N$ coordinates, not as the membership of a function in the closure of a completed basis. It is precisely the absence of such self-reference that explains why the theory of Fourier coefficients needs here neither a completed infinite sum nor a postulate about the completeness of the basis: everything substantive is expressed by finite coordinates and the criterion of their sufficiency.

What the analysis yields. It translates the results of the chapter into the language of structure: *the Fourier coefficient is a Role* (a coordinate along a direction), *completeness is a Rule-criterion* (the exhaustion of energy), and the numbers $c_k$ and the values
$f(m)$ themselves are *Elements* (finite at every stage). To take the “Fourier series” as a completed infinite sum-object is to put a role-limit in the place of an Element—a confusion of categories of the same kind as “number as an object” instead of the role-quantity (Part II), “a point as an object” instead of a class (Chapter 4.3), and “uncountability as a property of a set” instead of a rule about processes (Chapter 4.4). The Fourier series begins here as a *family of finite* best approximations; its process convergence is the subject of Chapter 7.4, and as a completed object it is neither needed nor built.

The next chapter presents a concrete rational orthonormal system in full: the Walsh–Hadamard transform. There the abstract hypothesis `Hon` gives way to the proved identity $H_N^{\mathsf T}H_N = N\cdot I$, and the conservation of energy to the discrete Plancherel identity $\norm{Hf}^2 = N\norm{f}^2$: Fourier built without a single transcendental.

### E/R/R Analysis: The Transform as Characters of a Group (chapter 7.2)

*From the volume — [chapter 7.2, this section](<math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals.md#err-analysis-the-transform-as-characters-of-a-group>).*

#### Setup

Let us analyze the constructed system—the Walsh–Hadamard transform—in terms of E/R/R. A reservation about the level: the “Walsh system” here is a substantive *interpretation* of the concrete matrix $H_{2^k}$ and its action, not an object declared in the code as `System`. The analysis is an ontological comprehension of the structure of the chapter and a reading of the author’s E/R/R headers of the supporting files,[^36] not an attribution of new formal claims to the code.

We conduct the analysis in the generating order Rules $\to$ Roles $\to$ Elements (epistemically the chapter went the other way, from the observable matrix to its group meaning).

#### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the generating rule of the matrix: Sylvester’s recursion, which doubles the sign table. Above it are the rules that sustain this table: orthogonality $H_N^{\mathsf T}H_N=N\cdot I$, the character property $\mathrm{w}_i(a\oplus b)=\mathrm{w}_i(a)\mathrm{w}_i(b)$ (a homomorphism into
$\{\pm1\}$), and the conservation of energy $\norm{Hf}^2=N\norm{f}^2$. The universal layer is the laws L1–L5; the concrete layer is precisely Sylvester’s recursion and the group operation $\oplus$.

**Roles ($\leftrightarrow$ L4).** The rules set the roles. The row
$\mathrm{w}_i$ is the role-character: the place that the “frequency” $i$ occupies as a homomorphism of the group. $H$ itself is the role-transform (reading off all coordinates at once). The operation
$\oplus$ is the role of group structure on the set of indices. And the normalization $1/\sqrt N$ is a role-limit: what turns an orthogonal system into an orthonormal one; for square $N$ it is rational, but in the general case it is not actualized over ℚ.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The roles select
bearers, and the bearers are finite and rational: the values $\pm1$ of the entries of the matrix, the indices
$i,j<2^k$, the amplitudes $f_j\inℚ$, the finite sums $\sum_{j<N}$. Under P4 no element is a completed infinity and no value is transcendental: only the finite matrix and finite sums are actual; the completed spectrum and the value
$1/\sqrt N$ for odd $k$ are not actualized.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| Sylvester’s recursion; $H^{\mathsf T}H=N\cdot I$; $\mathrm{w}_i(a\oplus b)=\mathrm{w}_i(a)\mathrm{w}_i(b)$; $\norm{Hf}^2=N\norm{f}^2$ | HOW the transform is built and preserved | Rules ($L5$) |
| character $\mathrm{w}_i$; transform $H$; operation $\oplus$; normalization $1/\sqrt N$ | WHAT FOR the bearers are significant: places in the system | Roles ($L4$) |
| values $\pm1$; indices $i,j<2^k$; $f_j\inℚ$; finite sums $\sum_{j<N}$ | WHAT exists at each stage (finite, rational, P4) | Elements ($L1$, P4) |

#### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component falls into exactly one E/R/R category, and there is no self-reference (P1). What is essential is what is *absent* here: the system takes as its element neither a completed infinite spectrum nor a transcendental value. “Frequency” is not a real number-element but a *role*-character of a finite group; the group $(ℤ_2^{ n},\oplus)$ is finite, it has exactly $N$ characters, and all of them are presented as rows of a concrete matrix.

What the analysis yields. It reveals why Walsh is genuine harmonic analysis and not a surrogate for it: *a Walsh function is a Role* (a character of a group), *the transform is a Rule* (recursion plus orthogonality plus the conservation of energy), and the $\pm1$ values and amplitudes are *Elements* (finite, rational). Transcendence enters classical Fourier not through the *idea* of harmonic analysis but through the *choice of the group*: the circle. Replacing the circle by the Boolean cube, we obtain the same idea in a purely rational execution. To take “frequency” for a real number or the spectrum for a completed infinite object is to put a role-limit in the place of an Element, the same confusion of categories that guided Parts II and IV.

The next chapter outlines the boundary from the other side: what happens when the group taken is *after all* the circle—continuous trigonometry and the complex DFT with roots of unity. There one sees what exactly becomes transcendental and why ToS holds this as an honest P4 boundary, while keeping Walsh–Hadamard as the rational core of harmonic analysis.

### E/R/R Analysis: The Boundary as a Choice of Carrier (chapter 7.3)

*From the volume — [chapter 7.3, this section](<math/Volume/07 Harmonic Analysis/03 Trigonometry and Complex Dft Where the Boundary Lies.md#err-analysis-the-boundary-as-a-choice-of-carrier>).*

#### Setup

Let us analyze what has been built—the demarcation of the boundary and the conditional theorem of discrete orthogonality—in terms of E/R/R. A reservation about the level: there is one formal object here, the conditional theorem `discrete_orthogonality` under explicit hypotheses; everything else (continuous trigonometry, the complex DFT) is present as a *boundary*, marked, not built. The analysis is a comprehension of the structure of the boundary and a reading of the header of
`ProcessDiscreteTrig.v`,[^37] not an attribution of new claims to the code.

#### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the rule of harmonic analysis: expansion in the characters of an abelian group, where orthogonality follows from the homomorphism property of the characters $\chi_k\chi_{k'}=\chi_{k+k'}$ and the vanishing geometric sum $\sum_j\chi_m=0$. Above it is the *boundary* rule: the field of values of the characters is set by the group, and precisely this field determines whether the result is rational or transcendental. The universal layer is L1–L5; the concrete one is the three hypotheses about characters.

**Roles ($\leftrightarrow$ L4).** The character $\chi_k$ is a role (the label of a harmonic as a homomorphism). The group is the role-carrier: its choice sets the field of values. The hypothesis $\sum_j\chi_m=0$ is the role-encapsulation: the only place into which the transcendental content of the roots of unity is drawn. And the values of $\sin/\cos$ themselves, $e^{2\pi
ik/N}$, the imaginary unit $i$, the number $\pi$, and the continuum integral are role-limits: places toward which processes tend but which ToS does not actualize.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite and
rational: the abstract values $\chi(k,j)\inℚ$ (given by a hypothesis), the indices
$k,k',j<N$, the finite sums $\sum_{j<N}$. Under P4 what remains outside the elements are the transcendental values, the field $ℂ$, and the continuum integral: they are role-limits, not actual objects.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| $\chi_k\chi_{k'}=\chi_{k+k'}$; $\sum_j\chi_m=0$; boundary = field of values of the group | HOW orthogonality is arranged and where the boundary runs | Rules ($L5$) |
| character $\chi_k$; group-carrier; hypothesis-encapsulation; $\sin/\cos$, $e^{2\pi ik/N}$, $i$, $\pi$ | WHAT FOR the bearers are significant and what is a role-limit | Roles ($L4$) |
| values $\chi(k,j)\inℚ$; indices $<N$; finite sums $\sum_{j<N}$ | WHAT exists at each stage (finite, rational, P4) | Elements ($L1$, P4) |

#### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component is in one E/R/R category, and there is no self-reference (P1). What is essential is that the transcendental does not substitute for an Element here: it is honestly held either as a role-limit (the values, $ℂ$, the integral) or as an explicit input hypothesis (the vanishing sum). The conditional theorem does not pretend to have built the roots of unity; it shows that *given* their key property the whole orthogonality is rational.

What the analysis yields. It calls the boundary by its exact name: *the boundary runs along the choice of the group*, that is, along the field of values of the characters. The idea of harmonic analysis, the Rule, is rational and does not depend on the group; the character is a Role; the abstract values are Elements. To take $e^{2\pi ik/N}$, $i$, or $\pi$ for a ready Element is to put a role-limit in the place of an actual object, the same confusion of categories as in the previous chapters. This is why Part VII is arranged as it is: the rational core (Walsh, [[math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals|Chapter 7.2 “Walsh–Hadamard: A Transform without Transcendentals”]]) is presented and proved, while the transcendental instances are marked and compressed into explicit hypotheses, without losing a single substantive theorem along the way.

The next chapter returns to the rational core from another side: to the *convergence* of Fourier series in L<sup>2</sup>. There the partial sum is the best approximation (Chapter 7.1), the truncation error equals the tail energy, and all of this is finite and rational; while the passage to the completed infinite series is again an honest P4 boundary.

### E/R/R Analysis: Convergence as the Decrease of a Defect (chapter 7.4)

*From the volume — [chapter 7.4, this section](<math/Volume/07 Harmonic Analysis/04 Convergence of Fourier Series in L2.md#err-analysis-convergence-as-the-decrease-of-a-defect>).*

#### Setup

Let us analyze the constructed system—L<sup>2</sup> convergence as a process of truncations—in terms of E/R/R. A reservation about the level: the “system of convergence” here is a substantive *interpretation* of the process $K\mapsto P_K$ and its finite theorems, not an object declared in the code as `System`. The analysis is a comprehension of the structure of the chapter and a reading of the headers of the supporting files,[^38] not an attribution of new claims to the code.

#### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the rule of truncation: the partial sum $P_K=\sum_{k<K}c_k e_k$. Above it are the rules that sustain convergence: the error identity $\norm{f-P_K}^2=\norm{f}^2-\sum_{k<K}c_k^2$, the monotone decrease of the error in $K$, the optimality of $P_K$ (best approximation), and the zero criterion (error $=0
\Leftrightarrow$ Parseval). The universal layer is L1–L5; the concrete one is the formula for the coefficients and the energy split.

**Roles ($\leftrightarrow$ L4).** The rules set the roles. $P_K$ is the role-approximation (the best on $K$ directions). The tail energy
$\norm{f-P_K}^2$ is the role-defect of completeness. “Convergence” is the role-decrease of this defect. The completed series and the L<sup>2</sup> limit are a role-limit; pointwise convergence and Gibbs are roles of a different, pointwise layer, outside energy.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite and
rational: the coefficients $c_k\inℚ$, the partial sums $P_K$, the finite sums
$\sum_{k<K}$, the indices $K\le N$. Under P4 the completed infinite series is not an element: only finite truncations are actual; the limit is not actualized as a sum; what is actualized is the process toward it.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| $P_K=\sum c_k e_k$; error $=\norm{f}^2-\sum c_k^2$; monotonicity; $P_K$ optimal; zero $\Leftrightarrow$ Parseval | HOW the process of truncations and its convergence are organized | Rules ($L5$) |
| $P_K$ as approximation; tail as defect; convergence as decrease; series/limit as limit; Dirichlet/Gibbs | WHAT FOR the bearers are significant; what is a different layer | Roles ($L4$) |
| $c_k\inℚ$; $P_K$; finite sums $\sum_{k<K}$; $K\le N$ | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

#### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component is in one E/R/R category, and there is no self-reference (P1). What is essential is what is *absent* here: the system does not take as its element the completed infinite series. “Convergence” is not an attained state of a completed sum but the *role*-decrease of the defect, a property of the process of truncations; and the limit itself is a role-limit toward which the process moves without being actualized as a sum.

What the analysis yields. It translates the convergence of Fourier series into the language of structure: *the partial sum is a Role* (the best approximation), *convergence is a Rule-decrease* of the defect, and the coefficients and truncations are *Elements* (finite, rational). To take “the Fourier series converges to $f$” for an equality of two completed objects is to put a role-limit in the place of an Element, the same confusion of categories that guided Parts II and IV. And to confuse L<sup>2</sup> convergence with pointwise convergence (Dirichlet, Gibbs) is to mix the layer of energy with the layer of values: different roles, different bearers.

The next chapter applies this core: compression as truncation by significant coefficients with an error equal to the discarded energy; the fast Walsh transform as a process-algorithm equal to the matrix transform; and convolution—after which Part VII closes with a bridge to spectral methods and physics.

### E/R/R Analysis: Applications as Roles over the Transform (chapter 7.5)

*From the volume — [chapter 7.5, this section](<math/Volume/07 Harmonic Analysis/05 Compression Fast Transform Convolution.md#err-analysis-applications-as-roles-over-the-transform>).*

#### Setup and Analysis

Let us analyze the system of applications—compression, the fast transform, convolution—in terms of E/R/R. A reservation about the level: this is a substantive *interpretation* of three constructions over the already built Walsh transform, not an object `System` in the code; the analysis reads the headers of the supporting files rather than attributing new claims to them.

**Rules ($\leftrightarrow$ L5).** The rules of the applications are built on top of the transform: compression error $=$ discarded energy (monotone in $K$); a band-limited signal $\Rightarrow$ zero tail; fast Walsh $=$ the matrix transform; $H(f\ast g)=(Hf)\cdot(Hg)$. The universal layer is L1–L5; the concrete one is Sylvester’s recursion and the group character.

**Roles ($\leftrightarrow$ L4).** Compression is the role-truncation (keep the first $K$); fast Walsh is the role-algorithm (the same result, lower cost); convolution is the role-product of the group operation through multiplication. $O(N\log N)$ is the role-cost (operational, on top of the equality); “the best $K$” is a role that requires sorting. The completed spectrum is a role-limit.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite and
rational: the coefficients $c_i\inℚ$, the amplitudes $f,g$, XOR indices, finite sums,
$N=2^k$. Under P4 cost as a meta-object and the completed spectrum are not elements: only finite data and finite operations are actual.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| error $=$ discarded energy; band-limited $\Rightarrow$ tail $=0$; fast $=$ matrix; $H(f\ast g)=(Hf)\cdot(Hg)$ | HOW the applications over the transform are arranged | Rules ($L5$) |
| compression-truncation; fast Walsh-algorithm; convolution-product; $O(N\log N)$-cost; best-$K$ | WHAT FOR the bearers are significant; what is operational/boundary | Roles ($L4$) |
| $c_i\inℚ$; $f,g$; XOR indices; finite sums; $N=2^k$ | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

The system is well-formed: each component is in one E/R/R category, and there is no self-reference (P1). What is essential is that the cost $O(N\log N)$ and the selection of “the best $K$” do not substitute for Elements: the first is an operational role on top of the proved equality, the second is a role that requires a separate layer of sorting. The proved core consists of equalities over finite rational data.

## Formalization of the Topic

48 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/harmonic-analysis|formalization database]].

[[math/db/src/analysis/FourierBasis.v.md|FourierBasis.v]] · [[math/db/src/analysis/FourierBranchSynthesis.v.md|FourierBranchSynthesis.v]] · [[math/db/src/process/ProcessBestApproximation.v.md|ProcessBestApproximation.v]] · [[math/db/src/process/ProcessCompactSpectral.v.md|ProcessCompactSpectral.v]] · [[math/db/src/process/ProcessCore.v.md|ProcessCore.v]] · [[math/db/src/process/ProcessDiscreteCharacters.v.md|ProcessDiscreteCharacters.v]] · [[math/db/src/process/ProcessDiscreteTrig.v.md|ProcessDiscreteTrig.v]] · [[math/db/src/process/ProcessFastWalsh.v.md|ProcessFastWalsh.v]] · [[math/db/src/process/ProcessFastWalshCost.v.md|ProcessFastWalshCost.v]] · [[math/db/src/process/ProcessFourierCompression.v.md|ProcessFourierCompression.v]] · [[math/db/src/process/ProcessFourierConvergenceStd.v.md|ProcessFourierConvergenceStd.v]] · [[math/db/src/process/ProcessFourierON.v.md|ProcessFourierON.v]] · [[math/db/src/process/ProcessFourierSeriesL2.v.md|ProcessFourierSeriesL2.v]] · [[math/db/src/process/ProcessFourierSynthesis.v.md|ProcessFourierSynthesis.v]] · [[math/db/src/process/ProcessFubiniGeneral.v.md|ProcessFubiniGeneral.v]] · [[math/db/src/process/ProcessGaussianQ.v.md|ProcessGaussianQ.v]] · [[math/db/src/process/ProcessHadamardGate.v.md|ProcessHadamardGate.v]] · [[math/db/src/process/ProcessHadamardGateSqrt2.v.md|ProcessHadamardGateSqrt2.v]] · [[math/db/src/process/ProcessIntegral.v.md|ProcessIntegral.v]] · [[math/db/src/process/ProcessL1Integrable.v.md|ProcessL1Integrable.v]] · [[math/db/src/process/ProcessL2BesselGeneral.v.md|ProcessL2BesselGeneral.v]] · [[math/db/src/process/ProcessL2Orthonormal.v.md|ProcessL2Orthonormal.v]] · [[math/db/src/process/ProcessL2Parseval.v.md|ProcessL2Parseval.v]] · [[math/db/src/process/ProcessL2RieszFischer.v.md|ProcessL2RieszFischer.v]] · [[math/db/src/process/ProcessMCT.v.md|ProcessMCT.v]] · [[math/db/src/process/ProcessOrthogonalWalsh.v.md|ProcessOrthogonalWalsh.v]] · [[math/db/src/process/ProcessOrthonormalFourier.v.md|ProcessOrthonormalFourier.v]] · [[math/db/src/process/ProcessSelfAdjointSpectral.v.md|ProcessSelfAdjointSpectral.v]] · [[math/db/src/process/ProcessWalshCharacter.v.md|ProcessWalshCharacter.v]] · [[math/db/src/process/ProcessWalshCompaction.v.md|ProcessWalshCompaction.v]] · [[math/db/src/process/ProcessWalshConvolution.v.md|ProcessWalshConvolution.v]] · [[math/db/src/process/ProcessWalshConvolutionGeneral.v.md|ProcessWalshConvolutionGeneral.v]] · [[math/db/src/process/ProcessWalshHadamard.v.md|ProcessWalshHadamard.v]] · [[math/db/src/process/ProcessWalshReconstruction.v.md|ProcessWalshReconstruction.v]] · [[math/db/src/stdlib/ChebyshevConnection.v.md|ChebyshevConnection.v]] · [[math/db/src/stdlib/CliffordField.v.md|CliffordField.v]] · [[math/db/src/stdlib/compression/CompressionPipeline.v.md|CompressionPipeline.v]] · [[math/db/src/stdlib/compression/SpectralCompression.v.md|SpectralCompression.v]] · [[math/db/src/stdlib/compression/VerifiedQuantization.v.md|VerifiedQuantization.v]] · [[math/db/src/stdlib/EisensteinMUB.v.md|EisensteinMUB.v]] · [[math/db/src/stdlib/GaussianMUB.v.md|GaussianMUB.v]] · [[math/db/src/stdlib/NivenRationalCosine.v.md|NivenRationalCosine.v]] · [[math/db/src/stdlib/PiSynthesis.v.md|PiSynthesis.v]] · [[math/db/src/stdlib/PythagoreanTriples.v.md|PythagoreanTriples.v]] · [[math/db/src/stdlib/WalshHadamardN.v.md|WalshHadamardN.v]] · [[math/db/src/stdlib/WalshOrthogonality.v.md|WalshOrthogonality.v]] · [[math/db/src/stdlib/WalshQuantum.v.md|WalshQuantum.v]] · [[math/db/src/TheoryOfSystems_Core_ERR.v.md|TheoryOfSystems_Core_ERR.v]]

<script src="/math/db/assets/math-cards.js?v=4c7eb58b5b" data-mc-boot></script>

---

[^1]: The definition `seq_inner` (file `ProcessCompactSpectral.v`); $\norm{f}^2$ is `seq_inner f f N`.
[^2]: `seq_inner_sym` (symmetry) and `seq_inner_sub_r` (linearity in a difference in the second argument) in `ProcessL2BesselGeneral.v`; both with 0 axioms.
[^3]: `Hypothesis Hon : forall i j, seq_inner (e i) (e j) N == (if Nat.eqb i j then 1 else 0)` in both files. A concrete system satisfying `Hon` (normalized Walsh) is in § “A Concrete Orthogonal System: Walsh–Hadamard.”
[^4]: `inner_proj_swap` in `ProcessL2BesselGeneral.v`: it is proved through `q_sum_swap` (interchanging the order of summation) and `q_sum_scale`. 0 axioms.
[^5]: `proj_ortho`: $\inner{e_K}{\sum_{k<K} c_k e_k}_N = 0$. Hence `coef_e_resid`: $\inner{e_K}{f-P_K}_N = \inner{e_K}{f}_N$—the projection does not touch a coordinate not yet read off. Both in `ProcessL2BesselGeneral.v`, 0 axioms.
[^6]: `resid_norm` in `ProcessL2BesselGeneral.v`: proved by induction on $K$ through the identity $\norm{F-cE}^2 = \norm{F}^2 - 2c\inner{E}{F} + c^2\norm{E}^2$ (`seq_inner_resid`) and the orthogonality of the remainder. 0 axioms.
[^7]: The best-approximation identity is `best_approx_eq`; the minimum corollary $\norm{f-P_K}^2\le\norm{f-\sum a_k e_k}^2$ is `best_approx_ge`; uniqueness (equality $\Leftrightarrow$ $a_k=c_k$) is `best_approx_unique` (through the lemma “a finite sum of squares over ℚ is zero only when each term is zero,” `q_sum_sq_zero`). All in `ProcessBestApproximation.v`, 0 axioms. Uniqueness here is *finite*, on a fixed range $k<K$; the convergence of the infinite series is the subject of Chapter 7.4.
[^8]: `bessel_general` in `ProcessL2BesselGeneral.v`: from `resid_norm` and the nonnegativity of the norm of the remainder in one step of `lra`. 0 axioms. This is the general Bessel inequality for an arbitrary finite orthonormal system, not tied to a concrete basis.
[^9]: `fourier_partial_best` in `ProcessFourierSeriesL2.v` (the same as `best_approx_ge` from `ProcessBestApproximation.v`): $\norm{f-P_K}^2\le\norm{f-\sum_{k<K}a_k e_k}^2$ for any weights $a_k$; the uniqueness of the minimum is `best_approx_unique`. 0 axioms.
[^10]: `fourier_error_zero_iff`: $\norm{f-P_K}^2=0 \Leftrightarrow \sum_{k<K}c_k^2=\norm{f}^2$; it relies on the completeness criterion `parseval_iff_complete` (Chapter 7.1). 0 axioms.
[^11]: `energy_split` in `ProcessL2Parseval.v`: a trivial consequence of `resid_norm` (one `lra`). 0 axioms.
[^12]: `parseval_iff_complete` in `ProcessL2Parseval.v` is the capstone of the file; it relies on `q_sum_sq_zero` (“a sum of squares is zero $\Rightarrow$ each term is zero” over ℚ) and `energy_split`. 0 axioms.
[^13]: `parseval_std_concrete` in `ProcessL2Parseval.v`: checked by `vm_compute`, that is, by exact rational arithmetic. (This is the Pythagorean triple $3,4,5$, read as the conservation of energy; the triple itself is a rational point of the unit circle, the value $t=1/2$ of the stereographic parametrization, derived rather than postulated—`PythagoreanTriples.v`.)
[^14]: The header of `ProcessL2Parseval.v` marks this directly: an infinite basis, closed span $=$ the whole space, and the unconditional equality for a completed basis are role-limits (the P4 boundary); a finite criterion of completeness is proved.
[^15]: `hadamard_orthogonal` in `ProcessWalshHadamard.v`: $\sum_{j<2^k} H_{ij}H_{i'j} = 2^k \delta_{ii'}$, proved by induction on $k$. 0 axioms. In detail, Chapter 7.2.
[^16]: `parseval_walsh` in `ProcessFourierON.v`: $\inner{Hf}{Hf}_N = N \inner{f}{f}_N$, derived from the self-adjointness of the Walsh transform and the identity $H(Hf)=N f$. 0 axioms.
[^17]: In the code the matrix is given recursively: `had k i j` returns the entry $(i,j)$ of the matrix $H_{2^k}$ as a value from $\{+1,-1\}$ (`ProcessWalshHadamard.v`); the size $N=2^k$ is `pow2 k`. The sign nature is fixed by the lemma `had_sq`: each entry squared equals $1$.
[^18]: The central theorem `hadamard_orthogonal` in `ProcessWalshHadamard.v`: $\sum_{j<2^k} H_{ij}H_{i'j} = 2^k \delta_{ii'}$, proved by induction on $k$. The diagonal case ($i=i'$) is `walsh_norm`: each row has squared norm $N$. The concrete $N=2,4$ are `hadamard_2_orthogonal`, `hadamard_4_orthogonal`. All: 0 axioms.
[^19]: The theorem `had_character` in `ProcessWalshCharacter.v`: $\texttt{had }k i (a\oplus b) = \texttt{had }k i a \cdot \texttt{had }k i b$, proved by induction on $k$ with an analysis of the bit structure of `Nat.lxor` (XOR). 0 axioms. XOR here is the operation of the group $ℤ_2^{ n}$.
[^20]: The general convolution is `walsh_convolution` in `ProcessWalshConvolutionGeneral.v`: $H(f\ast g)=(Hf)\cdot(Hg)$ for all $2^k$, through the character (`had_character`) and the lemma `xor_perm_q_sum` (the invariance of `q_sum` under the XOR bijection, proved by Sylvester’s block recursion). 0 axioms.
[^21]: The theorem `parseval_walsh` in `ProcessFourierON.v`: $\inner{Hf}{Hf}_N = N \inner{f}{f}_N$, derived from the self-adjointness of the transform (the Walsh matrix is symmetric, `had_symmetric`) and the identity $H^2=N\cdot I$. 0 axioms.
[^22]: `walsh_HH` in `ProcessFourierON.v`: $H(Hf)=N f$ (Fourier inversion up to $1/N$); it follows from $H_N^{\mathsf T}H_N=N\cdot I$ and the symmetry of $H$.
[^23]: `hgate_involution` in `ProcessHadamardGate.v`: for the normalized gate $\texttt{hgate}(\texttt{hgate } f)=f$. The normalization $1/\sqrt2$ is introduced as an abstract parameter $s$ with the relation $s^2\cdot2=1$; the identity $H(Hf)=2f$ (the special case $N=2$) then gives $s^2\cdot 2\cdot f=f$. The entries of $H_2$ themselves are from $\{\pm1\}$ (`hadamard_2x2`).
[^24]: `hgate_superposition`: $\texttt{hgate} e_0 = (s,s)$, equal amplitudes on two coordinates. This is the passage from a definite state to a superposition performed by the Hadamard gate.
[^25]: The process reals are $ℕ\toℚ$ (Part IV); complex numbers would require pairs of such processes, but the matter is not the pair but the *values*: $e^{2\pi ik/N}$ is transcendental. Therefore the complex DFT is a role-limit, not a built object.
[^26]: In `ProcessDiscreteTrig.v`: `char_sum_full` (the zero frequency sums to $N$, from (1) and the sum of constants) and `discrete_orthogonality` ($\sum_{j<N}\chi(k,j)\chi(k',j)=N$ for $k+k'=0$, otherwise $0$, for $k+k'<N$). The proof: the homomorphism (2) folds the product into $\chi(k+k',j)$, then (1) or (3). 0 axioms: the transcendence is in hypothesis (3), not in an axiom.
[^27]: The process reading of Riesz–Fischer is `l2_riesz_fischer` in `ProcessL2RieszFischer.v` (Part VI): the L<sup>2</sup> space of processes is Cauchy-complete by construction; this is a *bridge* to the bearer of the limit; see § “The Boundary: The Completed Series, Pointwise Convergence, Gibbs.”
[^28]: `fourier_error_eq` in `ProcessFourierSeriesL2.v`: $\norm{f-P_K}^2=\norm{f}^2-\texttt{captured}(c,K)$, where `captured`$(c,K)=\sum_{k<K}c_k^2$. A direct consequence of `resid_norm` (Part VI). 0 axioms.
[^29]: `fourier_error_nonneg`; equivalent to `bessel_general` (Chapter 7.1).
[^30]: `fourier_error_monotone`; it relies on the monotonicity of the captured energy (`captured_mono`, Chapter 7.5). 0 axioms.
[^31]: In `ProcessFourierCompression.v`: `captured`$(c,K)=\sum_{i<K}c_i^2$; `truncation_error_eq` gives the balance `captured`$(c,N)=$`captured`$(c,K)+$ tail; `captured_mono` is the monotonicity in $K$. For Walsh the full energy is $N\norm{f}^2$ (Plancherel), so the error is controlled by Parseval, `walsh_captured_le_energy`. 0 axioms.
[^32]: `walsh_compaction` in `ProcessWalshCompaction.v`: if $c_i=0$ for $K\le i<N$, then `captured`$(c,N)=$`captured`$(c,K)$—the tail is zero. 0 axioms. Exact rational compression of a band-limited signal.
[^33]: `fwht_correct` in `ProcessFastWalsh.v`: `fwht`$ k f i =$`op_apply`$ (\texttt{had} k) f (2^k) i$ for $i<2^k$, by induction on $k$ through Sylvester’s block structure. 0 axioms. “Fast $=$ matrix”: the algorithm as a process equal to the transform.
[^34]: `walsh_convolution` in `ProcessWalshConvolutionGeneral.v`: $H(f\ast g)=(Hf)\cdot(Hg)$ for all $2^k$. The proof relies on the Walsh character property (`had_character`, Chapter 7.2) and on the reindexing of a finite sum under the XOR bijection ($\texttt{xor\_perm\_q\_sum}$, proved by Sylvester’s block recursion). 0 axioms.
[^35]: The headers give the labeling directly: `ProcessL2BesselGeneral.v`—Elements: the coefficients $c_k$, the coordinates $e_k(m)$, finite double sums; Roles: $\inner{h}{\sum c_k e_k}$ distributed over the expansion, Bessel as energy over $K$ directions; Rules: $\inner{h}{\sum c_k e_k}=\sum c_k\inner{h}{e_k}$. `ProcessL2Parseval.v`—Roles: $\inner{e_k}{f}$ is a coordinate, $\norm{r_K}^2$ is the completeness defect; Rules: the energy split and Parseval $\Leftrightarrow$ completeness.
[^36]: The headers give the labeling directly: `ProcessWalshHadamard.v`—Elements: the $\pm1$ matrix, size $2^k$; Rules: Sylvester’s recursion, $H^{\mathsf T}H=N\cdot I$. `ProcessWalshCharacter.v`—Rules: $\mathrm{w}_i(a\oplus b)=\mathrm{w}_i(a)\mathrm{w}_i(b)$; Roles: $\mathrm{w}_i$ is a character $(ℤ_2^{ n},\oplus)\to\{\pm1\}$. `ProcessFourierON.v`—Rules: $\norm{Hf}^2=N\norm{f}^2$.
[^37]: The header of the file: Elements—the abstract values $\chi(k,j)\inℚ$; Roles—$\chi_k$ as a character, the hypotheses as the algebraic content of the roots of unity; Rules—$\chi_0=1$, $\chi_k\chi_{k'}=\chi_{k+k'}$, $\sum_j\chi_m=0$ $\Rightarrow$ orthogonality. The file is called a “boundary formaliser.”
[^38]: The headers: `ProcessFourierSeriesL2.v`—Rules: error $=\norm{f}^2-$ captured, monotone, zero $\Leftrightarrow$ Parseval; Roles: $P_K$ is an approximation, the tail is the completeness defect; $N\to\infty$ is marked as the P4 boundary. `ProcessBestApproximation.v`—Rules: $P_K$ is the unique minimum of the residual.
