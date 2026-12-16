---
title: "Chapter 3. Trigonometry and the Complex DFT: Where the Boundary Lies"
lang: en
translationOf: "math/Том Математика/07 Гармонический анализ/03 Тригонометрия и комплексный DFT где граница.md"
sourceBlob: 3d8c7181ce947d263163233c64bc15f9a084c308
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### The Boundary Chapter

Chapter 7.2 presented the rational core of harmonic analysis, the Walsh–Hadamard transform, and ended with the promise to outline the boundary from the other side: what happens when characters are taken not on the Boolean cube but on the circle. The present chapter does exactly this. Its subject is *not* a new rational result but an honest demarcation: where exactly harmonic analysis goes beyond ℚ, and why.

This is a boundary chapter, and its role in Part VII is special. The previous chapters built and proved; this one draws a line. But the line is drawn not rhetorically but exactly: we name the three ingredients of classical Fourier that lead beyond ℚ (the continuum integral, the values of $\sin/\cos$, the complex roots of unity), show which of them is irremovable, and—importantly—*isolate* the passage beyond ℚ into explicit premises about the values of the characters. The proved result of the chapter is this: discrete orthogonality is a finite theorem about *any* carrier of values in which three properties of the characters hold. Over ℚ itself, for $N\ge3$, only the zero characters satisfy these properties, and this is proved; over the finite extensions ℚ[i] ($N=4$) and ℚ[ω] ($N=3$) pairs of rational numbers satisfy them, and at full scale—for **all** $N\ge1$—a universal cyclotomic carrier $\mathbb{Q}[x]/(\Phi_N(x))$ of dimension $\varphi(N)$ is built, in which, without recourse to the analytic $\mathbb{C}$, Hermitian orthogonality with the conjugation $\overline{a(x)}_N=a(x^{N-1})$, the exact DFT inversion, the Plancherel identity, and cyclic convolution are proved.

### Three Levels and What Is Proved Here

Let us distinguish, as before, the levels of rigor. The *first* is proved: the discrete orthogonality of characters *under explicitly named algebraic hypotheses* (the value at the zero frequency, the character as a homomorphism, the vanishing geometric sum) over any carrier of values, its two-dimensional models for $N=4$ over ℚ[i] and for $N=3$ over ℚ[ω], and its universal realization for all $N\ge1$ over the cyclotomic quotient ring $\mathbb{Q}[x]/(\Phi_N(x))$ (including the recursive construction of all cyclotomic polynomials $\Phi_N\in\mathbb{Q}[x]$ from the identity $\prod_{d\mid N}\Phi_d(x)=x^N-1$); these are finite theorems, 0 axioms.[^1] The *second* is the process readings: continuous orthogonality as the limit of Riemann sums over ℚ-grids (a process, Part V), not a completed integral. The *third* is the honest P4 boundary, which ToS does *not* build: the values of $\sin/\cos$ themselves at general points, the analytic exponential $e^{2\pi ik/N}\in\mathbb{C}$ (which identifies the algebraic root $\zeta_N=[x]\bmod\Phi_N$ with a point of the complex circle), the field $ℂ$ over the process reals, the continuum integral as a ready object, and the completed infinite Fourier series. The imaginary unit $i$, the cube root $\omega$, and the algebraic classes of roots $\zeta_N\in\mathbb{Q}[x]/(\Phi_N(x))$ do not enter this transcendental boundary: they are built as finite tuples of rational coefficients (Part XI: Element-roles of finite order). We treat the first level as proved under explicit hypotheses about characters, the second as a process, and the third as an explicitly marked boundary.

### The E/R/R Framework of the Chapter

The framework in the generating order Rules $\to$ Roles $\to$ Elements; the full analysis is in § “Analysis in the Generating Order.”

**Rules ($\leftrightarrow$ L5).** Harmonic analysis is the expansion in the characters of an abelian group; orthogonality follows from the homomorphism property of the characters and the vanishing geometric sum; the *boundary rule*: transcendence enters not through the idea of the analysis but through the field of values of the characters of the chosen group.

**Roles ($\leftrightarrow$ L4).** The character is a role; the group is the role-carrier of the structure; the hypothesis $\sum_j\chi_m(j)=0$ is the role-encapsulation of the content of the roots of unity; $i$ and $\omega$ are Element-roles of finite order (Part XI); the values of $\sin/\cos$ and $\pi$ are role-limits.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The values of the characters $\chi(k,j)$ in the carrier—in the examples built, pairs of rational numbers (ℚ[i], ℚ[ω])—finite sums, $N$ sample points; transcendental values, $ℂ$, and the continuum integral lie outside the elements (P4).

## Continuous Trigonometry: Orthogonality as an Integral

### Where Transcendence Hides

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

### The Integral as a Process, Not as a Taken Object

Within ToS the integral is not a ready number but a *process* of accumulation of Riemann sums over rational grids (this is how it was built in Part V). Therefore continuous orthogonality can be read as a statement about the *limit* of a process of partial sums—and in this reading it is in principle accessible. But this reading runs into the boundary of values: the limit of the diagonal integral is $\pi$ (transcendental), and the values of the integrand at each stage are values of $\sin/\cos$, rational only at exceptional points. Even where the result is rational (the off-diagonal integral equals zero), the *proof* of this zero relies on an antiderivative or on the periodicity of $\sin/\cos$, that is, on transcendental machinery.

*Continuous trigonometric orthogonality is not an exact rational identity, as with Walsh, but the limit of a process with transcendental values. This is an honest boundary: the process can be carried to any precision, but its limit and its terms lie outside ℚ.*

## The Complex DFT: Roots of Unity and the Imaginary Unit

### Characters of the Circle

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

### What Exactly Is Transcendental

The boundary here is different from that of continuous trigonometry: the sum is *finite*, and the mechanism of vanishing is *algebraic* (a geometric progression). What is nonrational and complex are the *values* themselves: the notation $\omega=e^{2\pi i/N}$ requires the imaginary unit $i$ and the base $e$; the characters live in $ℂ^N$; ToS does not build a full-fledged field $ℂ$ as an already constructed carrier over the process reals, and the root of unity $\omega^{kj}$ is in general irrational and complex. For $N=4$ and $N=3$ pairs of rational numbers in ℚ[i] and ℚ[ω] suffice, and for arbitrary $N\ge1$ the same finite device builds the quotient ring $\mathbb{Q}[x]/(\Phi_N(x))$ by the $N$-th cyclotomic polynomial of degree $\varphi(N)$, where the class $\zeta_N=[x]$ plays the exact algebraic role of a primitive root of unity without a single transcendental function.[^2]

*The complex DFT is the same harmony of characters as Walsh, but on the group $(ℤ_N,+)$, whose characters are roots of unity. The algebraic skeleton (the vanishing sum) does not depend on the carrier: it is proved for any values with the required laws, but for $N\ge3$ there are no rational values with these laws other than zero ones; the *values* $e^{2\pi ik/N}$ themselves and the imaginary unit $i$ are algebraic but not rational (complex) numbers; $\pi$ and the values of $\sin/\cos$ at general points are transcendental.*

## Discrete Sampling: What Becomes Rational

### Isolating the Transcendental into One Hypothesis

The previous section showed that what leads beyond ℚ is the *values* of the characters, while the mechanism of orthogonality is algebraic. This prompts a precise question: *which properties of the characters are needed for orthogonality, and where are they satisfiable?* The answer is unexpectedly modest. Let us take the values of the characters $\chi(k,j)$ as *abstract* elements of some carrier with addition and multiplication (without building $e^{2\pi ikj/N}$) and require of them only three properties:

- (1) the zero frequency is constant: $\chi(0,j)=1$;
- (2) the character is a homomorphism in frequency: $\chi(k,j) \chi(k',j)=\chi(k+k',j)$;
- (3) the vanishing geometric sum: $\sum_{j<N}\chi(m,j)=0$ for $0<m<N$.

Each property separately is satisfiable over ℚ as well; property (3) is the abstract form of the fact “the sum of the roots of unity equals zero.” Together, however, over ℚ for $N\ge3$ they leave only the zero characters: from (2) and (3) follows $\sum_j\chi(1,j)^2=0$. What leads beyond ℚ is therefore the *carrier of values*. And under these hypotheses discrete orthogonality is a finite theorem over any carrier (in the range $k+k'<N$):

$$
\sum_{j<N}\chi(k,j) \chi(k',j)
  =
  \begin{cases} N, & k+k'=0,\\[2pt] 0, & 0<k+k'<N, \end{cases}
$$

proved by pure algebra: only the three hypotheses and the compatibility of addition with equality are needed.[^3] The full modular DFT formula $k+k'\equiv0\pmod N$ would require arithmetic of indices modulo $N$, which the general theorem does not build; in the proved range $k+k'<N$ the condition $k+k'\equiv0$ coincides with $k+k'=0$. In the classical DFT this is read as orthogonality with the inverse character $k'=-k\pmod N$, usually realized by complex conjugation. First for two small sizes—for $N=4$ over ℚ[i] and for $N=3$ over ℚ[ω]—and then in the universal cyclotomic quotient ring $\mathbb{Q}[x]/(\Phi_N(x))$ *for all $N\ge1$* it is proved in full: the characters $\chi_k(j)=\zeta_N^{kj}$ satisfy all three hypotheses for $N\ge2$, the palindromicity of $\Phi_N$ gives the exact Hermitian conjugation $\overline{a(x)}_N=a(x^{N-1})$, and for all $k,k'<N$ there hold $\sum_{j<N}\chi_k(j)\,\overline{\chi_{k'}(j)}_N=N\delta_{kk'}$, the inversion formula, the Plancherel identity, and the cyclic convolution theorem (and this even without using Gauss’s theorem on the irreducibility of $\Phi_N$ over ℚ).[^5]

*The boundary theorem builds nothing transcendental: it shows that the orthogonality of the DFT is the algebra of characters under three explicit hypotheses, while the passage beyond ℚ is concentrated in the carrier of values. For all finite cyclic groups $(\mathbb{Z}_N,+)$ this carrier is finite and algebraic—$\mathbb{Q}[x]/(\Phi_N(x))$; the transcendental boundary begins only with the analytic embedding of the roots into $\mathbb{C}$ through $e^{2\pi ik/N}$ and with the passage to the continuous circle.*

## Diagnosis: The Boundary Runs along the Choice of the Group

Let us bring the three sections together into one diagnosis. Harmonic analysis is always an expansion in the characters of an abelian group; the *idea* does not depend on the group and is rational. All transcendence enters through the *choice of the group*—more precisely, through the field of values of its characters:

| **Group** | **Characters** | **Status** |
|---|---|---|
| Boolean cube $(\mathbb{Z}_2^k,\oplus)$ | $\pm1$ (Walsh) | strictly rational over ℚ, core ([[math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals\|Chapter 7.2 “Walsh–Hadamard: A Transform without Transcendentals”]]) |
| cyclic $(ℤ_N,+)$ | classes $\zeta_N^{kj}\in\mathbb{Q}[x]/(\Phi_N(x))$ (analytically $e^{2\pi ik/N}$) | algebraically built for all $N\ge1$ over $\mathbb{Q}[x]/(\Phi_N(x))$ ($N=3$: ℚ[ω], $N=4$: ℚ[i]); the analytic notation $e^{2\pi ik/N}\in\mathbb{C}$ is outside P4 |
| circle $(\mathbb{T},+)$ | $e^{2\pi ikx}$, continuum | transcendental ($\pi$, $\sin/\cos$, the integral), role-limit |

All three are *one and the same* theory of characters; only the group differs, and therefore the ring of values. Hence the boundary of ToS runs with fine precision: strictly rational analysis is on the Boolean cube $(\mathbb{Z}_2^k,\oplus)$, finite algebraic analysis is on any cyclic group $(\mathbb{Z}_N,+)$ over $\mathbb{Q}[x]/(\Phi_N(x))$, while a genuinely transcendental passage beyond finite algebra arises only on the continuous circle $(\mathbb{T},+)$ and with the analytic parametrization of the roots through $e^{2\pi i/N}$.

*ToS does not lose harmonic analysis: it lays it out along a three-level ladder of carriers—pure arithmetic of ℚ on the Boolean cube (Walsh), the finite cyclotomic quotient rings $\mathbb{Q}[x]/(\Phi_N(x))$ for all cyclic groups $(\mathbb{Z}_N,+)$, and a role-limit for the continuous circle. Transcendence is a property of the continuum circle, not of the very idea of expansion in characters.*

This is the same diagnosis that guided Part IV: where a loss seems to be, there is in fact a renunciation of a completed object (here, of a group with transcendental characters) with all the constructive content preserved.

## E/R/R Analysis: The Boundary as a Choice of Carrier

### Setup

Let us analyze what has been built—the demarcation of the boundary and the conditional theorem of discrete orthogonality—in terms of E/R/R. A reservation about the level: the formal framework here is formed by the conditional theorem of discrete orthogonality under explicit hypotheses, its concrete models over ℚ[ω] ($N=3$) and ℚ[i] ($N=4$), and the universal cyclotomic DFT for all $N\ge1$ over $\mathbb{Q}[x]/(\Phi_N(x))$; the continuous trigonometry of the circle and the analytic exponential $e^{2\pi ik/N}\in\mathbb{C}$, for their part, are present as a *boundary*, marked, not built. The analysis is a comprehension of the structure of the boundary and a reading of the headers of `ProcessDiscreteTrig.v` and `ProcessCyclotomicFFTCompression.v`,[^4] not an attribution of new claims to the code.

### Analysis in the Generating Order

**Rules ($\leftrightarrow$ L5).** At the foundation is the rule of harmonic analysis: expansion in the characters of an abelian group, where orthogonality follows from the homomorphism property of the characters $\chi_k\chi_{k'}=\chi_{k+k'}$ and the vanishing geometric sum $\sum_j\chi_m=0$. Above it is the *boundary* rule: the field of values of the characters is set by the group, and precisely this field determines whether the result is rational or transcendental. The universal layer is L1–L5; the concrete one is the three hypotheses about characters.

**Roles ($\leftrightarrow$ L4).** The character $\chi_k$ is a role (the label of a harmonic as a homomorphism). The group is the role-carrier: its choice sets the field of values. The hypothesis $\sum_j\chi_m=0$ is the role-encapsulation: the place into which the content of the roots of unity is drawn. The imaginary unit $i$, the cube root $\omega$, and in the general case the generating class $\zeta_N=[x]\in\mathbb{Q}[x]/(\Phi_N(x))$ are Element-roles of finite order (Part XI): they are built as finite lists of rational coefficients modulo $\Phi_N$. And the values of $\sin/\cos$, the number $\pi$, the exponential $e^{2\pi ik/N}\in\mathbb{C}$, and the continuum integral are role-limits: places toward which processes tend but which ToS does not actualize as ready elements.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite: the values $\chi(k,j)$ are polynomials over ℚ modulo $\Phi_N(x)$ (in particular, pairs of rational numbers for $N=3,4$), the indices $k,k',j<N$, the finite sums $\sum_{j<N}$. Under P4 what remains outside the elements are the transcendental values, the field $ℂ$, and the continuum integral: they are role-limits, not actual objects.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| $\chi_k\chi_{k'}=\chi_{k+k'}$; $\sum_j\chi_m=0$; $\prod_{d\mid N}\Phi_d=x^N-1$; boundary = ring of values of the group | HOW orthogonality is arranged and where the boundary runs | Rules ($L5$) |
| character $\chi_k$; group-carrier; $i$, $\omega$, $\zeta_N$ are Element-roles; $\sin/\cos$, $\pi$, $e^{2\pi i/N}$ are role-limits | WHAT FOR the bearers are significant and what is a role-limit | Roles ($L4$) |
| values $\chi(k,j)\in\mathbb{Q}[x]/(\Phi_N)$; indices $<N$; finite sums $\sum_{j<N}$ | WHAT exists at each stage (finite, P4) | Elements ($L1$, P4) |

### Well-Formedness Check and What the Analysis Yields

The system is well-formed: each component is in one E/R/R category, and there is no self-reference (P1). What is essential is that the transcendental does not substitute for an Element here: it is honestly held as a role-limit (the values of $\sin/\cos$, $\pi$, $e^{2\pi i/N}\in\mathbb{C}$, the integral), whereas the whole finite algebraic skeleton of the DFT for every $N\ge1$ is presented explicitly over $\mathbb{Q}[x]/(\Phi_N(x))$, where all three properties of the characters and the Hermitian conjugation are proved as theorems.

What the analysis yields. It calls the boundary by its exact name: *the boundary runs along the choice of the group*, that is, along the field of values of the characters. The idea of harmonic analysis, the Rule, is rational and does not depend on the group; the character is a Role; the values in the carrier are Elements. To take $\pi$ or a value of $\sin$ for a ready Element is to put a role-limit in the place of an actual object, the same confusion of categories as in the previous chapters. This is why Part VII is arranged as it is: the rational core (Walsh, [[math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals|Chapter 7.2 “Walsh–Hadamard: A Transform without Transcendentals”]]) is presented and proved, while the transcendental instances are marked and compressed into explicit hypotheses, without losing a single substantive theorem along the way.

The next chapter returns to the rational core from another side: to the *convergence* of Fourier series in L<sup>2</sup>. There the partial sum is the best approximation (Chapter 7.1), the truncation error equals the tail energy, and all of this is finite and rational; while the passage to the completed infinite series is again an honest P4 boundary.

---

[^1]: The supporting files (directory `src/process/`) are `ProcessDiscreteTrig.v` (2 proved statements; the values of the characters are rational), `ProcessDiscreteCharacters.v` (30 statements: a general carrier of values and the models $N=3,4$), and `ProcessCyclotomicFFTCompression.v` (201 statements: constructive cyclotomic polynomials $\Phi_N\in\mathbb{Q}[x]$ and the full cyclotomic DFT for all $N\ge1$, the fast Cooley–Tukey transform, Stechkin compression, and Gray sequency); all have 0 `Admitted`, 0 axioms. This cluster does not build continuous functions $\sin/\cos$ on the process reals, the field $ℂ$ over `RealProcess`, or Euler’s formula (the number $\pi$ itself as a `RealProcess` is built separately in `stdlib/PiSynthesis.v`—through the Leibniz, Machin, and BBP series and Archimedes’ polygons; the aperiodicity of rational Pythagorean rotations after Niven is proved in `stdlib/NivenRationalCosine.v`, and the Chebyshev polynomial recurrences in `stdlib/ChebyshevConnection.v`); here an exact boundary is drawn between the fully constructive cyclotomic DFT over $\mathbb{Q}[x]/(\Phi_N(x))$ and transcendental analysis on the circle.
[^2]: The process reals are $ℕ\toℚ$ (Part IV); complex numbers would require pairs of such processes. The values of the roots of unity are algebraic: for $N=4$ they are $\pm1,\pm i$ (`qi_i` in `ProcessGaussianQ.v`), for $N=3$ they are $1,\omega,\omega^2$ (`omega_is_element`, `fourier_orthogonality` in `EisensteinMUB.v`), and for **arbitrary $N\ge1$** the cyclotomic polynomials `cyclotomic N` over ℚ are built in `ProcessCyclotomicFFTCompression.v`: proved are Euler’s identity $\sum_{d\mid N}\varphi(d)=N$ (`totient_divisor_sum`), the squarefreeness of $x^N-1$ through the formal derivative (`xn_m1_squarefree`), monicity of degree $\varphi(N)\ge1$ and the Gauss–Euler factorization $\prod_{d\mid N}\Phi_d(x)=x^N-1$ (`cyclotomic_master_spec`), the formula $\Phi_{2^{k+1}}(x)=x^{2^k}+1$ (`cyclotomic_pow2_succ`), a catalog for $N\in\{1,2,3,4,5,6,8,12\}$ (`cyclotomic_concrete_catalog`), the palindromicity of $\Phi_N$ for $N\ge2$ (`cyclotomic_palindromic`), and the injectivity of the embedding of scalars $\mathbb{Q}\hookrightarrow\mathbb{Q}[x]/(\Phi_N(x))$ (`cyclo_scalar_inj`). A parallel real spectral route on the 4-cycle $C_4$ is unfolded in the 14-file branch `analysis/FourierBasis.v`–`FourierBranchSynthesis.v` (173 statements, 0 axioms). What remains the boundary is not the algebraic DFT of order $N$ but its transcendental analytic representation through $e^{2\pi ik/N}\in\mathbb{C}$ (as well as the arithmetic irreducibility of $\Phi_N$ over ℚ by Gauss’s lemma, which is neither required nor claimed for the work of the DFT in the quotient ring $\mathbb{Q}[x]/(\Phi_N(x))$).
[^3]: In `ProcessDiscreteTrig.v` (values in ℚ): `char_sum_full` (the zero frequency sums to $N$, from (1) and the sum of constants) and `discrete_orthogonality` ($\sum_{j<N}\chi(k,j)\chi(k',j)=N$ for $k+k'=0$, otherwise $0$, for $k+k'<N$). Over any carrier, `discrete_orthogonality_gen` (`ProcessDiscreteCharacters.v`). The proof: the homomorphism (2) folds the product into $\chi(k+k',j)$, then (1) or (3). Over ℚ for $N\ge3$ the hypotheses leave only the zero characters—`chi_forced_zero` (the same with the homomorphism restricted to $k+k'<N$, `chi_forced_zero_bounded`); for $N=2$ they are satisfied by the Walsh sign character—`chi_w_model`. 0 axioms.
[^4]: The header of `ProcessDiscreteTrig.v` (“boundary formaliser”): Elements—the abstract values $\chi(k,j)\inℚ$; Roles—$\chi_k$ as a character, the hypotheses as the algebraic content of the roots of unity; Rules—$\chi_0=1$, $\chi_k\chi_{k'}=\chi_{k+k'}$, $\sum_j\chi_m=0$ $\Rightarrow$ orthogonality. In `ProcessCyclotomicFFTCompression.v` this framework is supplemented by an explicit cyclotomic carrier `Cyclo = Q[x]/(Phi_N(x))` for all $N\ge1$.
[^5]: The models $N=4$ over ℚ[i] (`chi4_model`, `dft4_bilinear`, `dft4_hermitian`, `chi4_nonzero`) and $N=3$ over ℚ[ω] (`chi3_model`, `dft3_bilinear`, `dft3_hermitian`, `chi3_nonzero`) are in `ProcessDiscreteCharacters.v`. The full theorem for all $N\ge1$ over $\mathbb{Q}[x]/(\Phi_N(x))$ is in `ProcessCyclotomicFFTCompression.v`: the vanishing of the geometric sum $\sum_{j<N}\zeta_N^{mj}\equiv0\pmod{\Phi_N}$ for $N\ge2,\;0<m<N$ (`cyclo_geom_sum_zero`), the direct instantiation of `discrete_orthogonality_gen` (`cyclo_instantiates_discrete_char_gen`), the involutive Hermitian conjugation $\overline{a(x)}_N=a(x^{N-1})$ (`cyclo_conj_compat`, `cyclo_conj_invol`), the full modular Hermitian orthogonality for all $k,k'<N$ (`cyclo_dft_hermitian_orthogonality`), the exact inversion (`cyclo_dft_inversion`), the Hermitian Plancherel identity (`cyclo_dft_plancherel`), cyclic convolution (`cyclo_cyclic_convolution`), and a computational pentagonal demonstration for $N=5$ (`cyclo_dft5_pentagonal_showcase`). 0 axioms (`Print Assumptions`: “closed under the global context”).

---

Part: [[07 Harmonic Analysis|Part VII. Harmonic Analysis]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/07 Harmonic Analysis/02 Walsh Hadamard Transform without Transcendentals|Chapter 2. Walsh–Hadamard: A Transform without Transcendentals]] · [[math/Volume/07 Harmonic Analysis/04 Convergence of Fourier Series in L2|Chapter 4. Convergence of Fourier Series in L²]] →
