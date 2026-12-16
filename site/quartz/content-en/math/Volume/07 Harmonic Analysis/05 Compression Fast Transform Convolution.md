---
title: "Chapter 5. Compression, Fast Transform, Convolution"
lang: en
translationOf: "math/Том Математика/07 Гармонический анализ/05 Сжатие, быстрое преобразование, свёртка.md"
sourceBlob: 50eb2303cce48eaa2480a6ad50f5d047be68ec71
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### Applications and the Closing of Part VII

Chapter 7.4 gave the finite core of truncation control: the truncation error equals the discarded tail energy, does not increase when coefficients are added, and vanishes at Parseval. The present chapter draws three *applications* from this core—the very ones for which the Fourier transform is valued in practice—and shows that for Walsh each of them is purely rational: *compression* (discard the insignificant coefficients), the *fast transform* (compute the spectrum in $O(N\log N)$ instead of $O(N^2)$), and *convolution* (turn the convolution of signals into a pointwise product of spectra). After them Part VII closes: rational harmonic analysis has been built from coefficients to convolution, and transcendental trigonometry has been left as an honest boundary.

### What Is Proved—and What Is the Boundary

Proved over ℚ (and over the cyclotomic rings $\mathbb{Q}[x]/(\Phi_N(x))$), without axioms.[^1] The linear truncation error for the first $K$ coefficients equals the sum of the squares of the discarded ones and is monotone in $K$, and a *band-limited* signal is recovered *without loss*; beyond this, through insertion sort in decreasing order of $c_i^2$, a nonlinear selector of the *best $K$* coefficients is built (`best_K_mask`), its global optimality among all masks of weight $\le K$ is proved, the exact constructive *Stechkin estimate* $\norm{f-f_{M_K^*}}^2\le\frac{\norm{H_k f}_1^2}{4NK}$ is derived, and the universal quantization bound $\lvert x-Q_\Delta(x)\rvert\le\Delta/2$ for all $x\in\mathbb{Q},\;\Delta>0$ is obtained, with the Pythagorean *rate–distortion* formula $\norm{f-\tilde{f}_{K,\Delta}}^2\le\frac{\norm{H_k f}_1^2}{4NK}+\frac{K\Delta^2}{4N}$. The fast Walsh transform gives the same result as the matrix transform in exactly $k\cdot2^k$ additions and subtractions, and the fast cyclotomic *Cooley–Tukey* algorithm (`fft_ct`) coincides with the $2^k$-point cyclotomic DFT over $\mathbb{Q}[x]/(x^{2^{k-1}}+1)$ in exactly $k\cdot2^{k-1}$ butterflies. And the convolution theorem is proved both for the dyadic XOR convolution of Walsh for all $2^k$ and for the cyclic convolution of the cyclotomic DFT for all $N\ge1$.

What the chapter does *not* claim. The asymptotic class $O(N\log N)$ as a meta-statement about models of computation, and lower bounds of circuit complexity, remain outside what is proved: the code presents *exact finite counters* of the operations of concrete recursive algorithms ($k\cdot2^k$ additions/subtractions for the FWHT and $k\cdot2^{k-1}$ twiddle butterflies for Cooley–Tukey). Bit-level entropy coding of indices and quantized levels (Huffman codes, arithmetic coding, and Shannon’s theorems), as well as the continuous integral and analytic complex convolutions on the circle, remain an honest boundary (Chapter 7.3).

### The E/R/R Framework of the Chapter

The framework in the generating order Rules $\to$ Roles $\to$ Elements; the full analysis is in § “Setup and Analysis.”

**Rules ($\leftrightarrow$ L5).** Compression error = the sum of the squares of the discarded coefficients (monotone); a band-limited signal gives a zero tail; fast Walsh $=$ the matrix transform; $H(f\ast g)=(Hf)\cdot(Hg)$.

**Roles ($\leftrightarrow$ L4).** Compression is the role-truncation; fast Walsh is the role-algorithm; convolution is the role-product; $O(N\log N)$ is the role-cost (operational); selection by magnitude is a role that requires sorting.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** Rational
coefficients $c_i$, amplitudes $f,g$, XOR indices, finite sums, $N=2^k$; the completed spectrum and cost as a meta-object lie outside the elements (P4).

## Compression as Spectral Truncation

### The Compression Error Is the Discarded Energy

Compression of the spectral type is simple: compute the spectrum, keep the first $K$ coefficients, discard the rest. The quality of compression is the reconstruction error, and it is exactly the *discarded tail energy*:

$$
\norm{f}^2
  \;=\;
  \underbrace{\sum_{i<K} c_i^2}_{\text{kept}}
  \;+\;
  \underbrace{\sum_{K\le i<N} c_i^2}_{\text{discarded}} ,
$$

so the error equals the second sum, exactly what the truncation threw away.[^2] The captured energy grows monotonically with $K$ (and the error decreases)—the same property that carried the finite core of convergence in Chapter 7.4. For Walsh all of this is exact over ℚ: both the coefficients and the energies are rational finite sums. A reservation about scale: here $c_i$ are the coefficients in the *normalized* orthonormal scale (Chapter 7.1); for the raw Walsh spectrum $(Hf)_i$ the same formula is read with the scale $N$, since $\sum_i (Hf)_i^2 = N\norm{f}^2$ (Plancherel, Chapter 7.2). More precisely: if $f_K$ is the signal recovered from the first $K$ raw coefficients (by the inverse step $H/N$ from the spectrum in which the coefficients with indices $i\ge K$ are replaced by zeros), then $N\norm{f-f_K}^2=\sum_{K\le i<N}(Hf)_i^2$. The normalized scale for Walsh is rational for even $k$, and then the formula holds in it verbatim.

### A Band-Limited Signal: Lossless Compression

A special case makes the meaning of compression extremely clear. If the spectrum of a signal is *concentrated* in the first $K$ modes (relative to the chosen Walsh ordering)—that is, $c_i=0$ for $i\ge K$—then the discarded energy is zero, and the first $K$ coefficients recover the signal *without loss*: the captured energy coincides with the full energy.[^3] This is exact compaction: where a signal is *poorer* than the full spectrum, compression comes for free. In the opposite direction, the Donoho–Stark uncertainty principle (`walsh_sparse_incompressibility` in `ProcessWalshUncertainty.v`) establishes an exact boundary of incompressibility: if a nonzero signal is concentrated in no more than $S$ time samples, then its Walsh spectrum must have at least $\lceil 2^k/S \rceil$ nonzero modes ($2^k \le S\cdot|\mathrm{supp}(Hf)|$)—a signal cannot be sparse both in time and in Walsh frequency.

### The First $K$ versus the Best $K$: Nonlinear Selection, Stechkin’s Theorem, and Quantization

The difference between linear truncation by the *first* $K$ coefficients (indices $0,\dots,K-1$) and the nonlinear adaptive selection of the *best $K$* (the largest in absolute value, wherever they stand) is fundamental: already for $N=4,\;K=1$, on the high-sequency Walsh row $f=\mathrm{w}_3=(1,-1,-1,1)$, truncation by the first coefficient loses all the energy ($\norm{f-f_1}^2=4$), whereas the choice of one largest coefficient recovers the signal without loss (`best_K_strictly_beats_first_K`). In `ProcessCyclotomicFFTCompression.v` this layer of comparison, sorting, and quantization is built entirely over ℚ:

1. **Global optimality of the best $K$.** Insertion sort of the indices $\{0,\dots,N-1\}$ in nonincreasing order of the energy $c_i^2$ singles out a mask $M_K^*$ of weight $K$ that maximizes the captured energy and minimizes the squared error $\norm{f-f_{M_K^*}}^2$ *among all Boolean masks of weight $\le K$* (`best_K_global_optimality`, `walsh_best_K_minimal_error`).
2. **The exact constructive Stechkin theorem.** If the spectrum is sparse in the $\ell^1$ norm $\norm{H_k f}_1=\sum_{i<N}\lvert(H_k f)_i\rvert$, the elementary inequality $4S_1S_2\le(S_1+S_2)^2$ on the sorted tail gives, for all $1\le K\le N=2^k$, the exact rate of decrease of the error of nonlinear approximation (`stechkin_best_K_bound`, `walsh_stechkin_compression_rate`):
   $$
   \norm{f - f_{M_K^*}}^2 \;\le\; \frac{\norm{H_k f}_1^2}{4 N K}.
   $$
3. **The quantized codec and the rate–distortion trade-off.** For the uniform quantizer $Q_\Delta(x)=\lfloor x/\Delta+1/2\rfloor\cdot\Delta$, for all $x\in\mathbb{Q}$ and $\Delta>0$, the universal bound $\lvert x-Q_\Delta(x)\rvert\le\Delta/2$ is proved (`q_floor_spec`, `quant_error_le_half_step`). Since the truncation error outside the mask $M_K^*$ and the quantization noise inside $M_K^*$ are concentrated on disjoint frequencies, the Plancherel identity splits the full distortion by Pythagoras (`walsh_quantized_codec_pythagoras`) and gives the classical two-term rate–distortion estimate of a transform codec (`walsh_quantized_codec_rate_distortion`):
   $$
   \norm{f - \tilde{f}_{K,\Delta}}^2 \;\le\; \frac{\norm{H_k f}_1^2}{4 N K} \;+\; \frac{K\,\Delta^2}{4 N}.
   $$

*Linear truncation by the first $K$ and nonlinear selection of the best $K$ are strictly separated, and both are proved over ℚ: the best $K$ minimize the error among all $K$-term masks, decrease as $1/K$ by Stechkin’s theorem, and under quantization with step $\Delta$ form an exact Pythagorean balance of truncation and quantization noise.*

## The Fast Transform: The Algorithm Equals the Matrix

The matrix Walsh transform computes $N$ coefficients, each a sum of $N$ terms: $O(N^2)$ operations. But Sylvester’s recursive structure (Chapter 7.2) gives a *butterfly*: a transform of size $2N$ is assembled from two transforms of the halves by additions and subtractions ($\text{lo}+\text{hi}$ and $\text{lo}-\text{hi}$), and this takes $O(N\log N)$ operations. This is how the fast Walsh transform is arranged (an analogue of the fast Fourier transform).

What is proved is the main thing: *the fast butterfly gives exactly the same result as the matrix transform*, for all $N=2^k$.[^4] That is, the optimization does not change the result: the process-algorithm and the matrix-definition coincide as functions.

The very same architecture of “split by parity and assemble with butterflies” carries over from the Boolean cube to the cyclic group of order $N=2^k$: in the cyclotomic quotient ring $\mathbb{Q}[x]/(\Phi_{2^k}(x))=\mathbb{Q}[x]/(x^{2^{k-1}}+1)$ the conjugate generator $w=\overline{\zeta}_{2^k}$ satisfies the half identity $w^{2^{k-1}}\equiv -1$, and the recursive decimation-in-time *Cooley–Tukey* algorithm (`fft_ct`) computes exactly the cyclotomic spectrum `cyclo_dft` in a certified number $k\cdot2^{k-1}$ of twiddle butterflies $E_r\pm w^r O_r$ (`cyclo_fft_correct_and_cost`; for $N=8$, 12 butterflies and componentwise agreement at all 8 frequencies).[^4]

*Fast Walsh and the cyclotomic Cooley–Tukey algorithm are process-algorithms provably equal to their matrix transforms for all $N=2^k$: the first over ℚ in $k\cdot2^k$ additions and subtractions, the second over $\mathbb{Q}[x]/(x^{2^{k-1}}+1)$ in $k\cdot2^{k-1}$ twiddle butterflies.*

## Convolution: The Seal of Fourier

The applications are crowned by the convolution theorem, that very “seal of Fourier” for which transforms are applied to signals in the first place: *convolution turns into a pointwise product*. For Walsh this is the *dyadic* (XOR) convolution

$$
(f\ast g)(n) = \sum_{m<N} f(m) g(n\oplus m),
$$

and the theorem states that its spectrum is the pointwise product of the spectra:

$$
H(f\ast g) = (Hf)\cdot(Hg),
$$

and this is proved *for all* $N=2^k$ over ℚ.[^5] The practical meaning is direct: convolution, an operation of quadratic cost, can be computed as a transform, a pointwise multiplication, and an inverse transform. Since the unnormalized Walsh satisfies $H^2=N\cdot I$, the inverse step is $H/N$: transform $f,g$, multiply the spectra, apply $H$, and divide by $N$; with the fast Walsh all of this takes $O(N\log N)$.

The proof is the culmination of the group view of Chapter 7.2: convolution turns into a product *because* the Walsh functions are characters of the group $(\mathbb{Z}_2^k,\oplus)$, and characters turn the group operation $\oplus$ into multiplication. The seal of Fourier in Walsh is rational.

Next to the dyadic XOR convolution on the Boolean cube there now also stands the classical *cyclic convolution* $(f\ast_N g)(n)=\sum_{m<N}f(m)\,g((n-m)\bmod N)$ on the group $(\mathbb{Z}_N,+)$: in the cyclotomic ring $\mathbb{Q}[x]/(\Phi_N(x))$, for **all** $N\ge1$, the exact identity $\mathcal{F}_N(f\ast_N g)_k\equiv(\mathcal{F}_N f)_k\cdot(\mathcal{F}_N g)_k\pmod{\Phi_N}$ is proved (`cyclo_cyclic_convolution`), resting on the bijectivity of the cyclic shift and the multiplicativity of the powers of $\zeta_N$.[^5]

*The convolution theorem, the seal of genuine Fourier, is proved in both finite worlds: the dyadic $H(f\ast g)=(Hf)\cdot(Hg)$ over ℚ for all $2^k$ and the cyclic $\mathcal{F}_N(f\ast_N g)=(\mathcal{F}_N f)\cdot(\mathcal{F}_N g)$ over $\mathbb{Q}[x]/(\Phi_N(x))$ for all $N\ge1$.*

## E/R/R Analysis: Applications as Roles over the Transform

### Setup and Analysis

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

The system is well-formed: each component is in one E/R/R category, and there is no self-reference (P1). What is essential is that the asymptotic class $O(N\log N)$ does not substitute for Elements: the elementary object at each stage is the exact natural-number counter of the operations performed ($k\cdot2^k$ in `fwht_c` and $k\cdot2^{k-1}$ butterflies in `fft_ct`), and the nonlinear selection of “the best $K$” (`best_K_mask`) is realized by a finite insertion sort over the rational energies $c_i^2$.

## The Closing of Part VII: Rational Harmonic Analysis

### The Arc of the Part

Part VII has gone through harmonic analysis from end to end, and has carried it out while keeping the proved core separate from the honest boundary. *Chapter 7.1* reformulated the L<sup>2</sup> apparatus of Part VI as a theory of Fourier coefficients: an orthonormal system, projection, Bessel, Parseval, best approximation. *Chapter 7.2* presented a concrete rational system, Walsh–Hadamard, with orthogonality $H^{\mathsf T}H=N\cdot I$, the conservation of energy, and the characters of the Boolean cube: “Fourier without transcendentals.” *Chapter 7.3* drew the boundary: trigonometric and complex Fourier are transcendental not by their idea but by the *choice of the group*. *Chapter 7.4* gave the finite core of truncation control: the truncation error equals the tail energy and monotonically does not increase. *Chapter 7.5* drew out the applications: compression, the fast transform, convolution.

### What Is Proved Rationally and Where the Boundary Lies

The proved constructive core of Part VII, over ℚ and the finite cyclotomic quotient rings $\mathbb{Q}[x]/(\Phi_N(x))$, without axioms: Walsh orthogonality for all $2^k$ and the exact Walsh–Paley sequency formula through the Gray code and bit reversal (`walsh_sequency_exact`), the discrete conservation of energy (Plancherel) and the Donoho–Stark uncertainty principle, the character property $\mathrm{w}_i(a\oplus b)=\mathrm{w}_i(a)\mathrm{w}_i(b)$, the degeneration of the nonzero characters of the cyclic group over ℚ itself for $N\ge3$ (`chi_forced_zero`) and the universal Hermitian cyclotomic DFT for **all** $N\ge1$ over $\mathbb{Q}[x]/(\Phi_N(x))$ with inversion, Plancherel, and cyclic convolution (`cyclo_dft_hermitian_orthogonality`, `cyclo_dft_inversion`, `cyclo_dft_plancherel`, `cyclo_cyclic_convolution`; the particular models $N=3,4$ are `dft3_hermitian`, `dft4_hermitian`), Bessel’s inequality and the Parseval criterion, linear and globally optimal nonlinear compression by the best $K$ coefficients with the Stechkin estimate $\frac{\norm{H_k f}_1^2}{4NK}$ and the quantized rate–distortion balance (`best_K_global_optimality`, `walsh_stechkin_compression_rate`, `walsh_quantized_codec_rate_distortion`), fast Walsh in $k\cdot2^k$ operations, the fast cyclotomic Cooley–Tukey algorithm in $k\cdot2^{k-1}$ butterflies (`cyclo_fft_correct_and_cost`), and both convolution theorems. The honest P4 boundaries, marked and not passed off as something larger: the normalization $1/\sqrt N$ over ℚ itself for odd $k$, the analytic complex embedding $e^{2\pi ik/N}\in\mathbb{C}$ and the field $\mathbb{C}$ over the process reals, the continuous trigonometry of the circle, the completed infinite series, pointwise convergence and the Gibbs phenomenon, asymptotic lower bounds of circuit complexity, and Shannon’s bit-level entropy coding.

*Rational harmonic analysis is Fourier analysis on the Boolean cube: characters, orthogonality, the conservation of energy, best approximation, the finite core of truncation control, compression, the fast algorithm, and convolution—all exact over ℚ. Transcendence enters with the normalization $1/\sqrt N$ and especially with the choice of the circle group—and is honestly left as a boundary.*

### A Bridge to Spectral Methods and Physics

Part VII is not an end in itself: it prepares the spectral language for what follows. The Hadamard gate (Chapter 7.2) is already a bridge to quantum computing; the transform as a self-adjoint operator with the conservation of energy (Part VI) leads to the spectral methods of physics, where eigenvalues, evolution, and observables are read in the same process-finite language. Walsh has given a model: genuine harmonic analysis is possible without a single transcendental if the carrier is chosen rationally. The same device—to keep the finite and rational core and to mark the transcendental as a boundary—will carry physics as well.

With this Part VII is closed. The next part goes beyond harmonic analysis, to differential equations on processes, while keeping the recurring method of the volume: every analytic object is a process that can be carried to any precision, not a completed object.

---

[^1]: The supporting files (directory `src/process/`): `ProcessFourierCompression.v` (6 statements), `ProcessFourierSynthesis.v` (3), `ProcessWalshCompaction.v` (2), `ProcessFastWalsh.v` (2), `ProcessWalshConvolution.v` (1: the example `walsh_convolution_4` for $N=4$; alongside it, the definition of the dyadic convolution `dconv` itself), `ProcessWalshConvolutionGeneral.v` (7), `ProcessWalshReconstruction.v` (16), `ProcessFastWalshCost.v` (10), `ProcessWalshUncertainty.v` (30: the Donoho–Stark uncertainty principle and the bound of spectral incompressibility of sparse signals `walsh_sparse_incompressibility`), and `ProcessCyclotomicFFTCompression.v` (201 statements: nonlinear selection of the best $K$, Stechkin’s theorem, the universal quantization bound $\le\Delta/2$, the Pythagorean rate–distortion estimate, the cyclotomic Cooley–Tukey algorithm in $k\cdot2^{k-1}$ butterflies, and cyclic convolution for all $N\ge1$); the applied continuation with a quantization step (the six-stage pipeline `DFT → truncation → quantization into ℤ → dequantization → IDFT`, `compress_pipeline`; on a sample signal of four samples with step $\tfrac12$ it returns the signal exactly—`pipeline_lossless`) is the cluster `stdlib/compression/` (`SpectralCompression.v`, `VerifiedQuantization.v`, `CompressionPipeline.v`, 27 statements in all); all have 0 `Admitted`, 0 axioms.
[^2]: In `ProcessFourierCompression.v`: `captured`$(c,K)=\sum_{i<K}c_i^2$; `truncation_error_eq` gives the balance `captured`$(c,N)=$`captured`$(c,K)+$tail for any sequence $c$; `captured_mono` is monotonicity in $K$. That the tail is the reconstruction error is proved in `ProcessWalshReconstruction.v`: `walsh_rec` is the signal $f_K$ recovered from the first $K$ raw coefficients (`walsh_rec_partial_sum`); `walsh_compression_error` is $N\norm{f-f_K}^2=\sum_{K\le i<N}(Hf)_i^2$; `walsh_tail_eq`: this sum equals $N\norm{f}^2-$`captured`$(Hf,K)$; `walsh_compression_error_mono` is monotonicity in $K$; in the normalized scale, `fourier_error_is_tail_b` (Chapter 7.4), `walsh_normalized_error_is_tail`, `walsh_4j_error_is_tail`. The nonlinear generalization to arbitrary Boolean masks, sorting, and quantization are in `ProcessCyclotomicFFTCompression.v`: the error of an arbitrary mask `walsh_mask_error_eq`, insertion sort `sort_idx_desc` and the selector `best_K_mask`, global optimality `best_K_global_optimality` and `walsh_best_K_minimal_error` (the separation from the first $K$, `best_K_strictly_beats_first_K`), the exact Stechkin estimate on the sorted tail `stechkin_sorted_tail_bound`, `stechkin_best_K_bound`, and `walsh_stechkin_compression_rate`, the universal specification of the integer part `q_floor_spec` and the quantization bound `quant_error_le_half_step` ($\lvert x-Q_\Delta(x)\rvert\le\Delta/2$ for all $x\in\mathbb{Q},\;\Delta>0$), the Pythagorean decomposition `walsh_quantized_codec_pythagoras` and the rate–distortion estimate `walsh_quantized_codec_rate_distortion` (the summary theorem is `cyclotomic_fft_compression_synthesis`). All: 0 axioms.
[^3]: `walsh_bandlimited_lossless` in `ProcessWalshReconstruction.v`: if $(Hf)_i=0$ for $K\le i<N$, then $f_K(m)=f(m)$ for all $m<N$; the converse is `walsh_lossless_iff`: the recovery is exact if and only if the discarded coefficients are zero. The equality of energies is `walsh_compaction` in `ProcessWalshCompaction.v`: if $c_i=0$ for $K\le i<N$, then `captured`$(c,N)=$`captured`$(c,K)$—the tail is zero. 0 axioms. Exact rational compression of a band-limited signal.
[^4]: `fwht_correct` in `ProcessFastWalsh.v`: `fwht`$ k f i =$`op_apply`$ (\texttt{had} k) f (2^k) i$ for $i<2^k$, by induction on $k$ through Sylvester’s block structure. The count of Walsh steps is in `ProcessFastWalshCost.v` (10 statements, 0 axioms): `fwht_c` performs exactly $k\cdot2^k$ additions and subtractions (`fwht_c_ops`, `fwht_c_cost_and_value`; for $N=8$, 24 operations, `fwht_c_8`). The fast decimation-in-time Cooley–Tukey cyclotomic transform is in `ProcessCyclotomicFFTCompression.v`: `fft_ct` over $\mathbb{Q}[x]/(\Phi_{2^k}(x))=\mathbb{Q}[x]/(x^{2^{k-1}}+1)$ (`cyclotomic_pow2_succ`, `cyclo_pow2_twiddle_valid`), the butterfly count `fft_ct_butterflies` ($k\cdot2^{k-1}$ for $k\ge1$), general correctness `fft_ct_correct_gen`, the main theorem `cyclo_fft_correct_and_cost`, and a computational check for $N=8$ (12 butterflies, `cyclo_fft_8_showcase`). Operations on lists and the cost of polynomial arithmetic are not counted; lower bounds of complexity are not claimed. 0 axioms.
[^5]: The dyadic Walsh convolution is `walsh_convolution` in `ProcessWalshConvolutionGeneral.v`: $H(f\ast g)=(Hf)\cdot(Hg)$ for all $2^k$ (through `had_character` and `xor_perm_q_sum`); the inverse step is `walsh_convolution_inverse` and `convolution_via_fwht` in `ProcessWalshReconstruction.v`. The universal cyclic convolution of the cyclotomic DFT is `cyclo_cyclic_convolution` in `ProcessCyclotomicFFTCompression.v`: $\mathcal{F}_N(f\ast_N g)_k\equiv(\mathcal{F}_N f)_k\cdot(\mathcal{F}_N g)_k\pmod{\Phi_N}$ for all $N\ge1$ and $k<N$ (through the permutability of the cyclic shift, `cyclic_shift_perm`). All: 0 axioms.

---

Part: [[07 Harmonic Analysis|Part VII. Harmonic Analysis]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/07 Harmonic Analysis/04 Convergence of Fourier Series in L2|Chapter 4. Convergence of Fourier Series in L²]] · [[math/Volume/08 Ordinary Differential Equations/01 Cauchy Problem and Solution as Process|Chapter 1. The Cauchy Problem and the Solution as a Process—Part VIII]] →
