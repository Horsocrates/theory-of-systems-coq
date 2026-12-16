---
title: "Chapter 6. Operators on L²: Self-Adjointness, Spectrum, and the Bridge to Quantum Dynamics"
lang: en
translationOf: "math/Том Математика/06 Меры и интегрирование/06 Операторы на L^2 самосопряжённость, спектр и мост в квантовую динамику.md"
sourceBlob: 14803434842340148909008d7315bce467ea9ff8
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### From the Space to Its Operators

Chapter 6.5 assembled $L^2$: a space with an inner product, a squared distance, best approximation, orthonormal expansions, and completeness by construction. The present chapter, the last in Part VI, studies its *operators*: linear maps $T$ of the space into itself, and three questions about them—*self-adjointness*
($\langle Tf,g\rangle=\langle f,Tg\rangle$), the *spectrum* (eigenvalues and eigendirections), and *evolution* (how a state changes in time under the action of an operator). These three topics are the mathematical apparatus on which quantum mechanics stands; the chapter carries the line of Part VI to its natural exit into physics, leaving the physical payoff itself to physics.

### What Is Proved—and Where the Honest Boundary Lies

Let us stress the level: everything proved is the operator geometry of *finite rational truncations* (matrices over ℚ, finite sums, fixed $N$), the process core of a future $L^2$ theory; the completed $\ell^2/L^2$, the exact propagator, and an arbitrary compact operator are role-limits. Three levels of rigor, as everywhere in Part VI. *Proved without axioms* (on a finite support, at every stage): self-adjointness as the commutativity of a double sum; the Rayleigh identity $\langle Tf,f\rangle=\lambda\|f\|^2$; the orthogonality of eigendirections for distinct eigenvalues; the canonical $[a,a^\dagger]=1$ for the oscillator ladder and its infinite spectrum; the absence of a finite-dimensional realization of the canonical commutator; the conservation of the norm (probability) under isometric evolution, and of energy when the step also commutes with the Hamiltonian. *Remains an honest boundary* (P4): the *existence* of an eigenvector for an arbitrary operator (“the supremum is attained”—over ℚ eigenvalues are in general irrational); the exact propagator $e^{-i\hat H t}$ (the complex exponential, continuous time); a complete orthobasis of an arbitrary compact operator. These are role-limits, not actualizable objects.[^1]

### The E/R/R Framework of the Chapter

We set out the framework of the system in the generating order Rules $\to$ Roles $\to$ Elements; the full analysis with a table and a check of correctness is in § “E/R/R Analysis: Operators on $L^2$ as a System.” The chapter introduces the system of operators on $L^2$.

**Rules ($\leftrightarrow$ L5).** Self-adjointness $\langle Tf,g\rangle=\langle f,Tg\rangle$; the Rayleigh quotient; the orthogonality of eigendirections for distinct $\lambda$; the absence of a finite realization of the canonical commutator; the conservation of the norm under isometric evolution, and of energy when the step commutes with the Hamiltonian.

**Roles ($\leftrightarrow$ L4).** The operator $T$ is an observable (when self-adjoint); the eigenvalue $\lambda$ is a value of the observable; an eigendirection is a state with a definite value; the step $U$ is the propagator; $\psi_n$ is the state in time; the norm and the energy are invariants.

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The rational entries
of the matrix $T_{ij}$, the coordinates of states, the finite sums $\sum_{i,j<N}$, the steps $n$; the exact propagator, irrational eigenvalues, and the completed basis lie outside the elements.

The subsequent sections fill in the framework: § “Self-Adjoint Operators”—self-adjointness; § “The Spectrum: The Rayleigh Quotient and Orthogonality”—the spectrum; § “The Position Operator on a Lattice”—position; § “The Canonical Commutator: Why the Operators Are Infinite-Dimensional”—the commutator; § “The Harmonic Oscillator: The Ladder and the Spectrum”—the oscillator; § “Evolution as a Process: Conservation of Probability and Energy”—evolution.

## Self-Adjoint Operators

An operator $T$ (a matrix over ℚ acting by $(Tf)_i=\sum_j T_{ij}f_j$) is *self-adjoint* if moving it to the other side of the inner product changes nothing:

$$
\langle Tf,g\rangle \;=\; \langle f,Tg\rangle .
$$

A sufficient condition is the symmetry of the matrix, $T_{ij}=T_{ji}$. The proof of this equality is exactly an *interchange of a double sum* (the discrete Fubini theorem from Chapter 5.7) plus symmetry: both sides unfold into $\sum_{i,j}T_{ij}f_j g_i$ and coincide after swapping the indices. Without axioms.[^2]

Self-adjointness is precisely the condition under which $T$ plays the role of an *observable* (a role in the E/R/R analysis, not a separate type in the code). In the current rational layer the eigenvalue in the formulation of an eigenpair already has type ℚ; therefore the chapter proves not the “reality of the spectrum” in the classical complex sense (there is no complex space here) but the rational spectral *structure* for presented eigenpairs: the Rayleigh quotient and orthogonality.

## The Spectrum: The Rayleigh Quotient and Orthogonality

Let $Tf=\lambda f$ be an eigenpair. The *Rayleigh quotient* links the eigenvalue with the energy of the direction: $\langle Tf,f\rangle=\lambda\|f\|^2$. Proved by direct computation, without axioms.[^3] The main spectral fact is *orthogonality*: eigendirections for *distinct* eigenvalues are mutually orthogonal. Indeed, for $Tf=\lambda f$, $Tg=\mu g$, and self-adjointness,

$$
\lambda\langle f,g\rangle=\langle Tf,g\rangle=\langle f,Tg\rangle=\mu\langle f,g\rangle,
$$

whence $(\lambda-\mu)\langle f,g\rangle=0$, and for $\lambda\ne\mu$ we get
$\langle f,g\rangle=0$. This is the structural core of the spectral theorem, proved constructively.[^4]

For a *diagonal* operator whose diagonal $\lambda_n$ tends to zero (a model of a compact operator: for every threshold only finitely many $\lambda_n$ exceed it), the spectrum is *discrete*: the eigenvalues are exactly the numbers $\lambda_n$ themselves; every nonzero one occurs among them finitely many times, and its eigenvectors have only finitely many nonzero coordinates; and the operator itself is approximated arbitrarily closely by operators of finite rank.[^5]

**The *structure* of the spectrum—Rayleigh, orthogonality, the discreteness of the diagonal model—is proved without axioms.** But the *existence* of an eigenvector for an *arbitrary* self-adjoint operator—the attainment of the maximum of the Rayleigh quotient—remains an honest boundary: over ℚ eigenvalues are, as a rule, irrational (the root of the discriminant)[^15], and existence requires completeness / compactness—the same boundary as the attainment of a maximum in the analysis of Part V: a finite grid is accessible, while a sup on the continuum requires an additional layer. The structure we build; existence on the continuum we mark (P4).

## The Position Operator on a Lattice

The simplest physical operator is *position* $\hat q$. On a lattice of $N$ sites with positions $x_i$ it is *diagonal* and acts by multiplication:

$$
(\hat q f)_i \;=\; x_i f_i .
$$

That is, position does not mix the sites but only weights each by its position. Its eigendirections are the lattice sites themselves (the basis states $e_j$), and its eigenvalues are the coordinates of the sites:

$$
\hat q e_j \;=\; x_j e_j .
$$

And, being diagonal with rational $x_i$, position is automatically *self-adjoint*.[^6]

*Position is the model observable of ToS:* diagonal, rational, self-adjoint, with an explicit discrete spectrum—the lattice sites. Its companion, momentum $\hat p$ (on a lattice a *difference* operator, not the continuum $-i\hbar\partial_x$), cannot be diagonal—and it is precisely their joint behavior that leads to the next section.

## The Canonical Commutator: Why the Operators Are Infinite-Dimensional

Quantum mechanics stands on the *canonical commutator* of position $\hat q$ and momentum $\hat p$, the relation $[\hat q,\hat p]=i\hbar \mathbf{1}$. It has a purely algebraic consequence that explains *why* $\hat q,\hat p$ must be infinite-dimensional; unboundedness is the next, stronger classical fact, and of it a trace is proved here: in the oscillator ladder one of the two weights grows without bound.[^14] The trace of a commutator is always zero—since $\mathrm{tr}(AB)=\mathrm{tr}(BA)$ (again an interchange of a double sum)—whereas the trace of $c\cdot\mathbf{1}$ equals $c\cdot N$. Hence:

$$
[A,B]=c\cdot\mathbf{1}\ \text{on $N\ge1$ coordinates}\;\Longrightarrow\;c=0 .
$$

The canonical commutator with $c=i\hbar\ne0$ is *not realizable* by any finite matrices. Proved over ℚ, without axioms: both for a rational constant and for a complex one written as a pair of rational numbers.[^7]

On a lattice this is seen explicitly: position $\hat q$ is diagonal (§ “The Position Operator on a Lattice”), and its commutator with the difference momentum has an *identically zero diagonal*—and therefore cannot be $i\hbar\mathbf{1}$. The defect is unavoidable.[^8]

*Finite Actuality (P4) does not accommodate the canonical commutator: it lives only as a process / an infinite-dimensional limit.* The theorem on the absence of a finite realization is itself the rigorous proof of this—a rare case in which the P4 boundary becomes a theorem.

## The Harmonic Oscillator: The Ladder and the Spectrum

The first *infinite-dimensional* quantum object, the harmonic oscillator, realizes the canonical algebra with *ladder* operators, creation $a^\dagger$ and annihilation $a$, whose canonical relation is

$$
[a,a^\dagger] \;=\; 1 .
$$

The number operator $N=a^\dagger a$ counts quanta, and the Hamiltonian of the oscillator $H=a^\dagger a+\tfrac12$ has a spectrum growing without bound:

$$
E_n \;=\; n+\tfrac12,\quad n=0,1,2,…
$$

with ground energy $\tfrac12$ (not zero: the irremovable zero-point oscillation) and a constant step $1$ between levels. The spectrum is *infinite and unbounded*: the oscillator does not fit into any finite dimension, which agrees with the obstruction of § “The Canonical Commutator: Why the Operators Are Infinite-Dimensional.”[^9]

Here “infinite spectrum” means the *formula for the levels* $E_n=n+\tfrac12$ as a process in $n$ (for every bound there is a higher level), not the spectral theorem for a completed self-adjoint operator on the full Fock space.

The state space of the oscillator, *Fock space*, is held as a process: as a process of finite truncations (the first $K$ levels), actual at every stage. On a truncation the commutator equals one at all levels below the top, and at the top level it equals $-(K-1)$: the defect of truncation sits at its edge and moves upward as $K$ grows. The irrational factor $\sqrt n$ that enters the familiar notation of the ladder operators is not introduced in ToS: over ℚ there is no number $s$ with $s^2=2$. Its place is taken by two rational weights with the product $\alpha_n\beta_n=n$—lowering multiplies by $\alpha_n$, raising by $\beta_n$; the simplest choice is $\alpha_n=n$, $\beta_n=1$. This is a notation in unnormalized states, $\langle n|n\rangle=n!$: in the inner product with weights $n!$ the operators $a$ and $a^\dagger$ are mutually adjoint. The ladder algebra does not depend on the choice of weights, and in the observables—the levels, the step, the commutator—only rational quantities stand.

**The oscillator is a model of an infinite-dimensional observable in ToS:** the canonical algebra
$[a,a^\dagger]=1$ and the level formula (with unboundedness) are proved over ℚ without axioms; the completed operator on the full Fock space is a role-limit (a process of truncations), not an actualizable object.

## Evolution as a Process: Conservation of Probability and Energy

The Schrödinger equation $i\hbar \partial_t\psi=\hat H\psi$ sets a *unitary* evolution: the total probability is conserved. The exact propagator $e^{-i\hat H t}$, a complex exponential of continuous time, is unattainable over ℚ; ToS keeps its constructive core: the *discrete* evolution $\psi_{n+1}=U\psi_n$. If the step $U$ is an *isometry* ($\|U\psi\|=\|\psi\|$, discrete unitarity), then the norm is conserved at every step, $\|\psi_n\|^2=\|\psi_0\|^2$ for all $n$, proved by induction on the number of steps.[^10] The norm $\|\psi_n\|^2$ is the total probability; its constancy is the law of its conservation.

The second conservation law is *energy* $E(\psi)=\langle\psi,\hat H\psi\rangle$. If the step conserves energy (a discrete analogue of commuting with $\hat H$), then $E(\psi_n)=E(\psi_0)$ for all $n$, by the same induction.[^11] In general form this is the germ of Noether’s theorem: a symmetry of the evolution (commuting with an observable) implies the conservation of that observable—a line naturally continued in physics. Its first step is proved: an isometric step that commutes with $\hat H$ conserves energy—and isometry alone is not enough for this.[^12]

**Both conservation laws of quantum mechanics—of probability and of energy—are proved as process facts, without axioms.** The continuum unitary Stone group $e^{-i\hat H t}$ for an arbitrary unbounded operator on the complete $L^2$ remains a role-limit; but on each energy eigenmode $E\inℚ$ the rational $(N+1)$-step Cayley–Crank–Nicolson propagator with half-step $\tau=-Et/(2(N+1))$ not only exactly conserves both the probability $\|\psi^{(N)}\|^2$ and the energy $\langle\psi^{(N)},\hat H\psi^{(N)}\rangle$ at every stage $N$, but also, at 0 axioms, approximates the cubic local propagator with an estimate $O(1/N^4)$ in the squared norm (that is, with second-order accuracy $O(1/N^2)$ in amplitude) and converges componentwise to the Taylor series of the wave function $e^{-iEt}\psi_0$.[^13]

## E/R/R Analysis: Operators on $L^2$ as a System

### Analysis in the Generating Order

The framework was set at the beginning (§ “The E/R/R Framework of the Chapter”); here we unfold it with a table and a check of correctness (well-formedness), completing the analyses of Part VI. The reservation about the level is the same as before. The generating order is Rules $\to$ Roles $\to$ Elements.

**Rules ($\leftrightarrow$ L5).** Self-adjointness $\langle Tf,g\rangle=\langle f,Tg\rangle$; the Rayleigh quotient $\langle Tf,f\rangle=\lambda\|f\|^2$; the orthogonality of eigendirections for distinct $\lambda$; the canonical $[a,a^\dagger]=1$ of the ladder and the absence of a finite realization of the commutator ($[A,B]=c\mathbf{1}\Rightarrow c=0$); the conservation of the norm under isometric evolution, and of energy when the step commutes with the Hamiltonian. The universal layer is L1–L5 and P4, which moves the existence of an eigenvector, the exact propagator, and the completed basis beyond the boundary.

**Roles ($\leftrightarrow$ L4).** The operator $T$ is the role-observable (when self-adjoint). The eigenvalue $\lambda$ is the role-value of the observable; an eigendirection is the role-state with a definite value. Position $\hat q$ is the observable of location; the ladder $a,a^\dagger$ are the roles of lowering / raising a quantum. The step $U$ is the role-propagator; $\psi_n$ is the role-state in time. The norm and the energy are role-invariants (conserved quantities).

**Elements ($\leftrightarrow$ L1${}+{}$P4).** The bearers are finite at
every stage: the rational entries of the matrix $T_{ij}$, the coordinates of states, the finite sums $\sum_{i,j<N}$, the levels and steps $n=0,1,2,…$ The exact propagator, irrational eigenvalues, the completed Fock space, and the completed basis do not belong to the elements.

| **Component** | **What it determines** | **E/R/R** |
|---|---|---|
| self-adjointness; Rayleigh; orthogonality; $[a,a^\dagger]=1$; no finite CCR; conservation of norm / energy | HOW operators, spectrum, and evolution are arranged | Rules ($L5$) |
| observable operator; eigenvalue; position; ladder; propagator; invariants | WHAT FOR the bearers are significant: roles of observables and of evolution | Roles ($L4$) |
| $T_{ij}$; coordinates of states; sums $\sum_{i,j<N}$; levels and steps $n$ | WHAT exists at each stage (P4) | Elements ($L1$, P4) |

The analysis is well-formed: each component is in one category, without self-reference (P1). The operator and the propagator are roles over value-elements; the conservation laws are rules, not objects; the completed propagator lies outside the elements.

### What the Analysis Yields—and How Part VI Closes

The analysis shows that operator theory on $L^2$ in ToS is a process theory: the rules (self-adjointness, Rayleigh, orthogonality, the canonical ladder, the absence of a finite commutator, the conservation of norm and energy) are proved at finite stages without axioms, and the infinitary—the existence of an eigenvector, the exact propagator, the completed basis—is honestly moved to the P4 boundary and marked as a role-limit. The canonical commutator is not merely “moved out”: it is proved that finite actuality does *not accommodate* it—a rare case in which the P4 boundary itself becomes a theorem.

With this Part VI closes. It has gone from measure zero and the Lebesgue integral as processes (6.1–6.3) through the convergence theorems (6.4) to the spaces $L^1$, $L^2$ and their completeness by construction (6.5), and finally to operators, the spectrum, and quantum dynamics (6.6). The through-line is one: infinity is a property of processes, not of completed objects; every infinitary step is either proved as the constructibility of a limit or named and placed on the boundary. The resulting $L^2$ apparatus—the inner product, orthonormal expansions, completeness, self-adjoint operators, the spectrum, position and the oscillator, unitary evolution with the conservation of probability and energy—is a ready mathematical stage for quantum mechanics.

---

[^1]: The supporting files in the directory `src/process/`: `ProcessSelfAdjointSpectral.v`, `ProcessCompactSpectral.v`, `ProcessHarmonicLadder.v`, `ProcessLadderRational.v`, `ProcessCanonicalCommutator.v`, `ProcessPositionMomentum.v`, `ProcessSchrodingerEvolution.v`, `ProcessEnergyConservation.v`, `ProcessOperatorSpectrumEvolution.v`, `ProcessEulerCayleyUnification.v` (adjoining them are the algebra of operator processes in the Frobenius norm `ProcessOperatorFA.v`, 18 Qed, 0 axioms, and the square-root-free decomposition into rank-1 projectors in `analysis/SpectralTheoremCompact.v`, 18 Qed, 0 axioms; the early synthesis file `ProcessL2HilbertSynthesis.v` belongs to the pre-revision layer—see Chapter VI.5, note 1). All ten supporting files have 0 axioms (`Print Assumptions`: `Closed`).
[^2]: `adjoint_inner` in `ProcessSelfAdjointSpectral.v` (0 axioms): through the interchange of sums `q_sum_swap` and the symmetry `op_symmetric`. A diagonal operator is symmetric automatically.
[^3]: `rayleigh_eq` in `ProcessSelfAdjointSpectral.v` (0 axioms).
[^4]: `eigvec_orthogonal` in `ProcessSelfAdjointSpectral.v` (0 axioms): from `adjoint_inner` and the integral-domain property of multiplication in ℚ. A concrete diagonalization of the matrix $\bigl(\begin{smallmatrix}1&2\\2&1\end{smallmatrix}\bigr)$ over ℚ with eigenvalues $3$ and $-1$ and orthogonal eigendirections is checked by computation (`spectral_2x2_concrete`).
[^5]: That every $\lambda_n$ is an eigenvalue is `diag_eigenvalue` in `ProcessCompactSpectral.v`; that there are no others, `diag_eigen_is_entry`; the finite multiplicity of a nonzero value, `diag_nonzero_value_finitely_often` and `diag_eigenspace_finite`; the approximation by operators of finite rank, `diag_finite_rank_approx` (the file `ProcessOperatorSpectrumEvolution.v`, 0 axioms). That the diagonal tends to zero is a premise here; `diag_spectrum_discrete` (`ProcessCompactSpectral.v`, 0 axioms) writes it out in expanded form.
[^6]: `position_apply` ($(\hat q f)_i=x_i f_i$), `position_eigenpair` ($\hat q e_j=x_j e_j$, the eigenvalues are the sites), and `position_symmetric` in `ProcessPositionMomentum.v` (0 axioms); the supporting lemma is the extraction of the diagonal from a sum, `q_sum_delta`.
[^7]: `no_finite_ccr` in `ProcessCanonicalCommutator.v` (0 axioms): from `trace_commutator_zero` ($\mathrm{tr}[A,B]=0$, relying on `trace_mul_comm`) and $\mathrm{tr}(c\mathbf{1})=cN$; the constant $c$ here is rational. For complex matrices and a constant $c=c_1+ic_2$, written as pairs of rational parts, it is `no_finite_ccr_complex`: $c_1=c_2=0$. A concrete witness: $[A,B]=\mathrm{diag}(1,-1)$ (`commutator_concrete_entries`), trace $0$ (`trace_commutator_concrete` in `ProcessCanonicalCommutator.v`), not a multiple of $\mathbf{1}$ (`commutator_concrete_not_scalar`). The new theorems are in `ProcessOperatorSpectrumEvolution.v`, 0 axioms.
[^8]: A concrete commutator $[\hat q, \hat p]$ on the lattice $N=3$ with zero diagonal and trace $0$ is in `ProcessPositionMomentum.v` (0 axioms). In general form, for any lattice and any matrix $B$: $[\hat q,B]_{ij}=(x_i-x_j)B_{ij}$, so that the diagonal of the commutator is zero—`position_commutator_entry`, `position_commutator_zero_diagonal` (`ProcessOperatorSpectrumEvolution.v`, 0 axioms).
[^9]: The ladder with rational weights is the file `ProcessLadderRational.v` (0 axioms): `commutator_canonical_rational` ($[a,a^\dagger]=1$), `number_operator_rational` ($N=a^\dagger a$), `ham_rational_eigen` ($(a^\dagger a+\tfrac12)|n\rangle=(n+\tfrac12)|n\rangle$—the formula of the levels as a consequence of the ladder), `ladder_adjoint_factorial` (the adjointness of $a$ and $a^\dagger$ with weights $n!$); for any weights with $\alpha_n\beta_n=n$, `gcommutator_canonical`, `gham_from_ladder`. Truncations: `truncated_commutator_below_top` and `truncated_commutator_top`. The properties of the formula of the levels are `energy_spacing` (step $1$), `ground_energy` ($\tfrac12$), and `energy_unbounded` (the spectrum is unbounded) in `ProcessHarmonicLadder.v` (0 axioms). The former `commutator_canonical` and `cre_ann_eq_num` of the same file stand under the premise “a rational $s$ with $s(n)^2=n$ for all $n$,” and there is no such $s$ (`ladder_premise_unsatisfiable`).
[^10]: `evolution_conserves_norm` in `ProcessSchrodingerEvolution.v` (0 axioms). A concrete rational unitary is the $3\text{-}4\text{-}5$ rotation ($c=3/5,\ s=4/5,\ c^2+s^2=1$), `rotation_isometry`.
[^11]: `evolution_conserves_energy` in `ProcessEnergyConservation.v` (0 axioms); the witness is the sign flip $\mathrm{diag}(1,-1)$, which conserves the energy of any diagonal $\hat H$ and the norm. The link between both laws for one evolution is in `ProcessL2HilbertSynthesis.v`.
[^12]: `isometry_commuting_preserves_energy` and `commuting_isometric_evolution_conserves_both` in `ProcessOperatorSpectrumEvolution.v` (0 axioms); the supporting fact is that an isometry also preserves the inner product (`isometry_polarization`). That isometry alone is not enough is `isometry_not_energy_preserving`: the $3\text{-}4\text{-}5$ rotation changes the energy for $\hat H=\mathrm{diag}(1,0)$.
[^13]: `cayley_step_isometry` (the Cayley step is an isometry for every rational $t$), `cayley_step_equation` (it solves the implicit midpoint scheme $w-v=tJ(w+v)$), `cayley_half_is_345` (the $3\text{-}4\text{-}5$ rotation is the Cayley step at $t=1/2$), `cayley_evolution_conserves_both`—in `ProcessOperatorSpectrumEvolution.v` (0 axioms). The closure of the estimate of closeness to the exponential at **0 axioms** is in `ProcessEulerCayleyUnification.v` (62 Qed): the contractivity of the cubic Taylor polynomial $|T_3(h)|^2 = 1 - h^4(3-h^2)/36 \le 1$ for $|h|\le 1$ (`t3_rot_contraction`), the local sixth-order estimate in the squared norm (`cayley_vs_t3_local_h6`), the division-free telescope of contractions (`q2_contraction_pow_diff_norm2`), the global rate $O(1/N^4)$ in the squared norm / $O(1/N^2)$ in amplitude (`cayley_vs_taylor3_rate_N4`, `cayley_schrodinger_quartic_l2_bound`), and the simultaneous conservation of probability and energy with convergence to the Schrödinger series $e^{-iEt}\psi_0$ (`cayley_schrodinger_conserves_and_converges`). The infinitary Stone group $e^{-i\hat H t}$ for an unbounded operator on the complete $L^2$ is not claimed (a role-limit).
[^14]: `ladder_weights_unbounded` in `ProcessLadderRational.v` (0 axioms): in every ladder with $\alpha_n\beta_n=n$ one of the weights is unbounded. The general theorem on the unboundedness of operators with $[A,B]=c\mathbf{1}$ (Wintner–Wielandt) requires an operator norm and is not formalized here.
[^15]: An example: the symmetric matrix $\bigl(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\bigr)$ has not a single rational eigenvector—its eigenvalues are $\pm\sqrt2$ (`symmetric_without_rational_eigenvector`, `ProcessOperatorSpectrumEvolution.v`, 0 axioms).

---

Part: [[06 Measure and Integration|Part VI. Measure and Integration]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/06 Measure and Integration/05 L1 and L2 Spaces as Processes Completeness as Constructibility|Chapter 5. L¹ and L²: Spaces as Processes, Completeness as Constructibility]] · [[math/Volume/07 Harmonic Analysis/01 Orthonormal Systems and Fourier Coefficients|Chapter 1. Orthonormal Systems and Fourier Coefficients—Part VII]] →
