---
title: "Chapter 3. The Reduction Atlas"
lang: en
translationOf: "math/Том Математика/20 Заключительный синтез/03 Редукционный атлас.md"
sourceBlob: f88f4c6606858a531d867e678b5df405eb1f3fc0
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

The two previous chapters outlined the finitization boundary and refined it. The first fixed the question itself: is the process equal to a finite datum—then it is an Element—or, as is proved, equal to none, and then it remains a role-limit. The second refined the role-limit side—it is an unbounded process, not a cutoff of the substrate. Both chapters spoke of the boundary *in general*.

Meanwhile, this boundary was established not abstractly but on a multitude of particular cases. In geometry: the integer lattice has no equilateral triangle, and among the regular polygons only the square embeds. In dynamics: a rational rotation closes into a finite cycle only for a few angles, while the “three-four-five” rotation never closes. In number theory: a square root has a rational value only for a perfect square. In information theory: the signs of the Walsh basis are only $\pm1$. Each such case was proved separately, by its own device; dozens of such facts accumulated, scattered across different areas.

The present chapter shows what they have in common. Behind the domain facts stand *five engines*; and the five engines are five readings of *one* integer $2\times2$ matrix. The compression proceeds in two steps: many domain facts $\to$ five numerical engines $\to$ one matrix with two gates[^1]. A gate here is a question about the matrix whose answer is computed from its four numbers. There are two gates, they are independent, and both are decidable.

## What the Chapter Establishes and What It Does Not

Honesty is needed here too. The following is *machine-checked*: each of the five engines is an identity in the ring of integers or an elementary fact about integers, and the connecting loop—“there is a rational eigenvalue if and only if the discriminant is a perfect square”—rests on one identity of completing the square[^2]. Each engine names its domain dichotomy by one integer invariant, and this naming is checkable.

What is *not* asserted is a new universal theorem about the world. “Five engines,” “one matrix” is a *structural synthesis*, an organizing observation on top of the accumulated particular cases, not a single meta-theorem running over all conceivable areas. Its value is compression and clarity: to show that in the atlas cases the boundary is read off the integer invariants of one matrix. That the matrix itself decides two questions, and how it decides them, are theorems; that a given domain fact reduces to it is checked for each fact separately. This is the level of a generalizing *observation* backed by a checked core, not a new claim.

A second caveat is also needed. Four engines out of five are, in the direct sense, invariants of the $2\times2$ matrix—its determinant, trace, characteristic polynomial, and the squareness of its discriminant. The fifth—parity—is not an invariant of the eigenvalues but the *reduction of the matrix modulo two*, its combinatorial shadow on the Element side. It enters the overall picture as a coordinate of another kind, and this is said directly below.

## Five Engines

Each engine names a domain dichotomy by *one integer held at a special value*. Let us list them in order of increasing structure.

**I. The surd index.** The process $\sqrt D$ terminates in a rational Element if and only if $D$ is a perfect square; otherwise it is a role-limit. The locking integer is the “scaled square”: for a non-square $D$ there is no equality $m^2 = D k^2$ with $k\ge1$. This is an engine in *obstructive* form—it names what does *not* occur[^3].

**II. The unimodular determinant.** The integer determinant $ad-bc$, held at the value $\pm1$, means *adjacency*: the neighborliness of Farey fractions, the tangency of Ford circles, the irreducibility of the descendants in the tree enumerating the rationals, the primitivity of a lattice triangle. The generating move—adding one column to another—preserves the determinant; it is an elementary generator of the group $\mathrm{SL}_2(ℤ)$[^4].

**III. The norm form.** The expression $x^2 - D y^2$ is the norm in the ring $ℤ[\sqrt D]$, and the norm is *multiplicative* (Brahmagupta’s identity). This engine carries *both* sides of the boundary at once: held at $\pm1$, the norm generates a tower of approximations to $\sqrt D$ (the side of approximation); never becoming zero, it gives an integer floor (the side of obstruction, as in the previous chapter)[^5].

**IV. The integer trace.** Twice the cosine of the angle, $2\cos\theta$, is the trace of a unimodular transformation. A rotation *with a rational trace* has finite order if and only if this trace is an integer and lies in $\{-2,-1,0,1,2\}$; the order is then $2,3,4,6$ or $1$. A rotation of the fifth order has an irrational trace: it is a root of the equation $x^2+x=1$. The trace runs through an integer recurrence, and its growth or return decides periodicity[^6].

**V. Parity.** The sign of the Walsh basis is the parity character—$(-1)^{ \text{popcount}(i\wedge j)}$, minus one raised to the parity of the number of common one-bits. It is a homomorphism from addition to multiplication of $\pm1$; from it follow both that all entries are $\pm1$ and the orthogonality of the whole construction. This is the *purely Element* side: no role-limit, except in the normalization[^7].

Five engines, five integer invariants at special values. It remains to show that these are not five scattered devices but five readings of one structure.

## One Matrix

Take an integer $2\times2$ matrix

$$
M \;=\; \begin{pmatrix} a & b \\ c & d \end{pmatrix}, \quad a,b,c,d \in ℤ.
$$

It has two basic invariants: the *determinant* $\det M = ad-bc$—engine II—and the *trace* $\operatorname{tr} M = a+d$—engine IV. Its characteristic polynomial is $x^2 - (\operatorname{tr} M) x + (\det M)$, and its *discriminant* is

$$
\Delta \;=\; (\operatorname{tr} M)^2 - 4\det M \;=\; (a-d)^2 + 4bc.
$$

The connecting link is completing the square. For any integer $x$

$$
4\bigl(x^2 - t x + e\bigr) \;=\; (2x - t)^2 - \bigl(t^2 - 4e\bigr).
$$

Setting $t=\operatorname{tr} M$ and $e=\det M$, we obtain: if $x$ is an integer *eigenvalue* of the matrix, that is, a root of its characteristic polynomial, then the right-hand side reduces to its first term, and

$$
\Delta \;=\; (2x - \operatorname{tr} M)^2
$$

is a *perfect square*. The converse is also true: if the discriminant is a perfect square, then there is a rational eigenvalue, and it is an integer. No parity condition is needed for this—the trace and the discriminant always have the same parity[^8].

Thus three engines converge in one matrix: the determinant (II) and the trace (IV) are its coefficients, and the surd (I) is the squareness of their discriminant. The fourth, the norm form (III), is the determinant of the regular representation—a determinant of the same breed. And the fifth, parity (V), reads the reduction of the matrix modulo two; and the Hadamard matrix $\bigl(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\bigr)$, whose entries are values of the parity character, connects it with the rest: its discriminant equals $8$.

To each engine there corresponds an explicit matrix, on which its invariant is seen directly[^9]:

$$
\begin{array}{llll}
    \text{(II)} & \begin{pmatrix}1&1\\1&0\end{pmatrix}
      & \det = -1 & \text{unimodular, adjacency;} \\[1.6ex]
    \text{(IV)} & \begin{pmatrix}1&-1\\1&0\end{pmatrix}
      & \operatorname{tr}=1,\ \det=1,\ \Delta=-3 & \text{elliptic, order six;} \\[1.6ex]
    \text{(III)} & \begin{pmatrix}3&4\\2&3\end{pmatrix}
      & \det=1,\ \Delta=32 & \text{Pell unit, } \sqrt2; \\[1.6ex]
    \text{(V)} & \begin{pmatrix}1&1\\1&-1\end{pmatrix}
      & \det=-2,\ \Delta=8 & \text{Hadamard, } \sqrt2.
  \end{array}
$$

The discriminant $\Delta=8$ is *not* a perfect square—there is no integer square between $2^2=4$ and $3^2=9$—and therefore the Hadamard matrix has no rational eigenvalue: its eigenvalues $\pm\sqrt2$ are a role-limit.

The elliptic case (engine IV, $\Delta=-3$) stands apart: the discriminant is negative and not a square, but the eigenvalues are complex roots of unity, and the rotation is of *finite order* (here, six). Closure here is decided by the determinant and the trace (engines II and IV), while the discriminant is silent; the matrix $\bigl(\begin{smallmatrix}1&-1\\1&0\end{smallmatrix}\bigr)$ is a representative in $GL_2(ℤ)$, not the standard orthogonal rotation matrix. This is the first sign that the questions to the matrix are not one but two.

## Two Gates

Now let us reduce everything to one matrix. Two things are asked about it, and the answer to each is computed from its four numbers.

*The first gate: does the matrix have a rational eigenvalue?*—It does if and only if $\Delta = (\operatorname{tr} M)^2 - 4\det M$ is a perfect square[^8]. If it is a square, the eigenvalues are integers, and the object lands rationally: it is an *Element*. If $\Delta>0$ is not a square, the eigenvalue is the non-terminating process $\sqrt\Delta$: it is a *role-limit*.

*The second gate: do the powers of the matrix return to the identity?*—They return in exactly two cases. For $\det M=1$: if $-1\le\operatorname{tr} M\le 1$ or $M=\pm I$. For $\det M=-1$: if $\operatorname{tr} M=0$[^11]. Return is a finite cycle, an *Element*; non-return is an orbit that does not close.

The gates are independent: all four combinations occur[^12]. The identity matrix and the shear have the same determinant and trace, but the answers of the second gate differ: at trace $\pm2$ one must look at the matrix itself.

| **Matrix** | **$\Delta$** | **Rational eigenvalue** | **The powers return** |
|---|---|---|---|
| identity | $0$ | yes | yes |
| shear $\bigl(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\bigr)$ | $0$ | yes | no |
| $\bigl(\begin{smallmatrix}1&-1\\1&0\end{smallmatrix}\bigr)$ | $-3$ | no | yes, order six |
| $\bigl(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\bigr)$ | $5$ | no | no |

To the *first* gate come the obstructions of the root. There is no equilateral triangle on the lattice—$\sqrt3$. A rotation of the fifth order is ruled out—$\sqrt5$. The correlation optimum is rationally unreachable—$\sqrt8$. There is no rational bisection of the right angle, as in the Hadamard normalization—$\sqrt2$[^10]. Each of these roots has its own matrix, and it is built in the same way: $\bigl(\begin{smallmatrix}0&D\\1&0\end{smallmatrix}\bigr)$ has the eigenvalues $\pm\sqrt D$ and the discriminant $4D$, and it has a rational eigenvalue if and only if $D$ is a perfect square[^13].

To the *second* gate comes periodicity: which integer transformations close, and with what order. For a $2\times2$ matrix the powers return exactly when the twelfth power is the identity[^11]. For the period matrix of a continued fraction both gates are closed at once[^12]. And both gates work not only at size $2\times2$: for an integer matrix of every size each of the two questions is decided from finite data[^11].

*Dozens of domain facts—five engines—one matrix with two gates.*

This is the deepest compression available at the present level. The role-limit remains, as everywhere in this work, the *process* $\sqrt\Delta$—not a completed number but an unbounded approximation; the gate only says on which side of the boundary the object stands, without turning the irrational into a ready object.

## E/R/R Analysis: The Atlas as a System

The atlas itself is a *system* in the sense of ToS, and it should be analyzed by E/R/R. Epistemically we went from particular facts (Elements) to their common law (Rules); ontologically the structure is generated in the reverse, generating order: Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *rule of reading*: the status of an object is read off its $2\times2$ matrix through integer invariants. Completing the square connects the trace and the determinant with the surd: the squareness of the discriminant decides whether there is a rational eigenvalue. Whether the powers return is decided by the determinant and the trace, and at trace $\pm2$ by the matrix itself. This rule stands above all the particular matrices and sets their status.

**Roles (L4).** Each gate hands out its own pair of roles. By the first, a matrix *lands rationally* (the discriminant is a perfect square, the eigenvalue is an Element) or *carries a role-limit* ($\Delta>0$ is not a square, the eigenvalue is the non-terminating process $\sqrt\Delta$; for $\Delta<0$ there is no real eigenvalue). By the second, it *returns* or *does not return*. The positions are grounded by structure: the role is defined not by the “nature” of the object—whether it is a circle, a rotation, a fraction, or a correlation—but by the integers of its matrix, that is, by its relation to the Rules.

**Elements (L1 + P4).** The bearers are explicit integer $2\times2$ matrices and their integer invariants: the determinant, the trace, the discriminant. Actualization under P4 is finite: the matrices and their integer coordinates are actual; the eigenvalue of the non-square side, $\sqrt\Delta$, is *not* actualized as an Element—only approximations to it are actual. The fifth coordinate, parity, is the reduction of the matrix modulo two—the combinatorial shadow of the same structure on the Element side.

**Well-formedness check.** Each gate answers its own question, and its answer is one: it is computed from the four numbers of the matrix. The answer of one gate is not passed off as the answer of the other—the shear and the matrix of order six show that they diverge in both directions. There is no self-application, which P1 rules out: the rule of reading stands one level above the matrices it sorts and does not sort itself as a matrix.

**What the analysis yields.** First, it shows what geometry, dynamics, number theory, and information theory have in common: in the atlas cases they speak of one matrix in different languages. Second, it distinguishes two questions that are easy to merge into one: “does the matrix have a rational eigenvalue?” and “do its powers return?”. Each of them is a decidable arithmetic question about integers.

With this the synthesis of the finitization boundary (Chapters 20.1–20.3) is complete. The boundary, which the first chapter fixed and the second refined as an unbounded process, appears here, on top of the atlas cases, as two questions about one $2\times2$ matrix: is the discriminant a square, and do the powers return. From here on the work uses this atlas as a ready map—reducing a domain dichotomy to its matrix where such a matrix has been constructed.

---

[^1]: Six files make up this atlas: one for each engine (`src/stdlib/ReductionAtlasSurd.v`, 11 `Qed`; `src/stdlib/ReductionAtlasUnimodular.v`, 9 `Qed`; `src/stdlib/ReductionAtlasPell.v`, 12 `Qed`; `src/stdlib/ReductionAtlasNiven.v`, 10 `Qed`; `src/stdlib/ReductionAtlasParity.v`, 10 `Qed`) and one synthesizing file—`reduction_atlas_synthesis` (in `src/stdlib/ReductionAtlasSynthesis.v`, 9 `Qed`). Below we refer to the individual engines by their synthesis theorems. All statements are checked without axioms.
[^2]: All theorems of the chapter are checked as “Closed under the global context”: without the Law of Excluded Middle and without additional witness axioms. The connecting loop is `the_eigenvalue_gate` (in `src/stdlib/TwoGatesOfTheMatrix.v`, 19 `Qed`); its direct half is `eigenvalue_forces_square_disc`, which relies on the identity `char_poly_complete_square` (both in `src/stdlib/ReductionAtlasSynthesis.v`, 9 `Qed`).
[^3]: The synthesis of the engine is `surd_atlas` (in `src/stdlib/ReductionAtlasSurd.v`, 11 `Qed`). One and the same question, “is it a perfect square?”, put to different $D$ explains why there is no equilateral triangle on the lattice ($D=3$), why a rotation of the fifth order is ruled out ($D=5$), and why the correlation optimum is a role-limit ($D=8$).
[^4]: The synthesis is `unimodular_atlas` (in `src/stdlib/ReductionAtlasUnimodular.v`, 9 `Qed`). The mediant, Ford tangency, lowest terms, Pick’s area—one identity about columns and one invariant $|\det|=1$.
[^5]: The synthesis is `pell_atlas` (in `src/stdlib/ReductionAtlasPell.v`, 12 `Qed`). The norm is the determinant of the regular representation of the number $x+y\sqrt D$—which directly connects engine III with engine II.
[^6]: The synthesis is `niven_trace_atlas` (in `src/stdlib/ReductionAtlasNiven.v`, 10 `Qed`); all rational traces that return—`closing_trace_values`; the orders—`trace_orders_exactly` (both in `src/stdlib/CrystallographicOrders.v`, 49 `Qed`). The trace is the second invariant of the $2\times2$ matrix—a full sibling of the determinant of engine II; together they exhaust its characteristic polynomial.
[^7]: The synthesis is `parity_atlas` (in `src/stdlib/ReductionAtlasParity.v`, 10 `Qed`); the orthogonality of the construction for any number of bits—`walsh_orthogonality` (in `src/stdlib/WalshOrthogonality.v`, 14 `Qed`). The whole Element side of the Walsh constructions rests on this character; its only contact with the role-limit is the normalization factor $\sqrt2$.
[^8]: `the_eigenvalue_gate` (in `src/stdlib/TwoGatesOfTheMatrix.v`, 19 `Qed`): there is a rational eigenvalue $\Leftrightarrow$ $\Delta$ is a perfect square $\Leftrightarrow$ there is an integer eigenvalue (for integer matrices of every size $n\times n$: there is a rational eigenvalue exactly when there is an integer one, and the question is decided from finite data—`rational_iff_integer`, `rational_spectrum_element_drawn` in `src/foundation/RationalSpectrumDecidable.v`, 6 `Qed`, over `src/foundation/DeterminantModB.v`, 10 `Qed`). The parity of the trace and of the discriminant coincides because $\Delta=t^2-4e$. The identity of the discriminant $\Delta=(a-d)^2+4bc$ is `disc_eq` (in `src/stdlib/ReductionAtlasSynthesis.v`, 9 `Qed`). Machine-checked, 0 axioms.
[^9]: The four witnesses are `instance_unimodular`, `instance_finite_order`, `instance_pell`, `instance_hadamard`; the impossibility of $m^2=8$ is `no_square_8` (all in `src/stdlib/ReductionAtlasSynthesis.v`, 9 `Qed`).
[^10]: Here the line joins the application to physics of the previous chapter: $\sqrt2$ in the Hadamard normalization, $\sqrt8$ in the correlation optimum—these are the same role-limits, now read as non-square discriminants of explicit $2\times2$ matrices. The physical images serve as an illustration of a single numerical form, not as the subject of the volume.
[^11]: `the_return_gate`; that the question is decided for every $2\times2$ matrix—`the_return_gate_is_decided` (both in `src/stdlib/TwoGatesOfTheMatrix.v`, 19 `Qed`); moreover, at size $2\times2$ return is equivalent to $M^{12}=I$ (`gl2z_returns_iff_pow12_0ax`), and the minimal order is computed by the procedure `exact_order_2x2` (`exact_order_2x2_spec_0ax`). For an arbitrary size $n\times n$ Minkowski’s theorem on the absence of torsion in the congruence subgroup modulo 3 (`minkowski_glnz_torsion_free_mod3_0ax`) gives a bound: a matrix that returns does so no later than step $3^{n^2}$ (`return_gate_nxn_bounded_0ax`; the bound is not sharp), so the second gate—and with it both—is decided from finite data (`ElementDrawn`) at every size $n\times n$ (`return_gate_nxn_element_drawn_0ax`, `both_matrix_gates_nxn_element_drawn_0ax` in `src/stdlib/MinkowskiMatrixGatesAndVolumeSynthesis.v`, 53 `Qed`). Machine-checked, 0 axioms.
[^12]: `the_two_gates_are_independent`. Both gates are open at once, for $\det M=\pm1$, only for $\pm I$ and for matrices with determinant $-1$ and trace $0$—`both_gates_open` (both in `src/stdlib/TwoGatesOfTheMatrix.v`, 19 `Qed`). By contrast, for the matrix of every nonempty positive period of a continued fraction both gates are closed at once, and for every non-square $D>0$ there is a Pell matrix with the same property (`periodic_cf_closes_both_matrix_gates_0ax`, `nonsquare_surd_has_pell_matrix_closing_both_gates_0ax` in `src/numbertheory/ContinuedFractionTerminationAndLagrange.v`, 47 `Qed`; individual examples are in `src/stdlib/LagrangeTheorem.v`, 12 `Qed`).
[^13]: `every_root_has_its_matrix`; for $D=2,3,5,8$—`the_four_indices_have_no_rational_eigenvalue` (both in `src/stdlib/TwoGatesOfTheMatrix.v`, 19 `Qed`).

---

Part: [[20 Final Synthesis|Part XX. The Final Synthesis]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/20 Final Synthesis/02 Finitization without Cutoff|Chapter 2. Finitization without Cutoff]] · [[math/Volume/20 Final Synthesis/04 Construct or Name|Chapter 4. Construct or Name]] →
