---
title: "Chapter 4. One Discriminant: The Reduction Atlas and the Decidable Side"
lang: en
translationOf: "math/Том Математика/15 Вычисления и граница финитизации/04 Один дискриминант редукционный атлас и разрешимая сторона.md"
sourceBlob: 688474bd9028b229ecda6319afda04982e54551b
translated: 2026-12-16
status: draft
---

## The Mirror of the Diagonal

Chapter 15.3 gave the *negative* master structure: one diagonal *rules out* a decider where the boundary is a role-limit. The boundary has two sides, and the second has its own master structure, a *positive* one:

> **where the boundary is decidable, it is drawn by a terminating criterion; its pattern is the discriminant.**

In short: *undecidability is one diagonal, decidability is one terminating criterion*. And these are one boundary, not two topics: the decidable (Element) face and the undecidable (role-limit) faces stand in *the same* extended capstone about the four faces of the boundary (15.3)—number is decidable; program / set / complexity are not. This chapter unfolds the Element face: what draws it, why by one criterion, and why choice on it is free of the Axiom of Choice.

## The Discriminant: A Rational Eigenvalue

Take a $2\times2$ matrix with integer entries, trace $\trace$, and determinant $\det$. Its eigenvalues are the roots of the characteristic quadratic, and everything is decided by the *discriminant*

$$
\Delta \;=\; \trace^{2} - 4\det,
  \quad
  \lambda_{1,2} \;=\; \frac{\trace \pm \sqrt{\Delta}}{2}.
$$

Mathematically (for an integer $2\times2$ matrix) an eigenvalue is *rational* if and only if $\sqrt{\Delta}$ is rational, that is, when $\Delta$ is a *perfect square*:

$$
\lambda \in ℚ
  \quad\Longleftrightarrow\quad
  \sqrt{\Delta}\inℚ
  \quad\Longleftrightarrow\quad
  \Delta = r^{2}\ \text{for some integer } r.
$$

The bridge is machine-checked in both directions. An integer root of the characteristic polynomial *forces* a square discriminant ($\Delta=(2x-\trace)^2$), and a square discriminant gives a root. And the question “is $\Delta$ a perfect square?” itself is **decidable** by a *terminating* computation (take the integer part of the root and check the square), and the answer exists for *any* $\Delta$: the Element boundary is drawn—the presence of a rational characteristic root is decided in a finite number of steps. Let us distinguish two layers here. The *question* about the spectrum is always on the Element side; *square* or non-square divides the eigenvalue itself—whether it is rational or a role-limit.[^1]

Examples from the atlas itself: $\Delta=9$ is a perfect square, there is a rational characteristic root (Element); $\Delta=8$ (Hadamard) and $\Delta=32$ (Pell) are not squares, there is no rational root ($\sqrt2$), and this is a role-limit. Here a role-limit means *not* the uncomputability of a process (as with the diagonal) but *going beyond the rational Element layer*: $\sqrt{\Delta}$ requires an extension of the carrier—exactly the rational / irrational barrier that divided Part IV, now as a decidable *test*.

## The Reduction Atlas: Different Engines, One Matrix

The strength of the positive side is that one $2\times2$ matrix carries a great deal. Several seemingly unrelated “engines” are read off it through three integers—the trace, the determinant, and $\Delta=\trace^2-4\det$. Quadratic surds and Pell’s equation ask whether $\Delta$ is *a perfect square*. Unimodularity looks at the determinant: $|\det|=1$. Niven’s theorem (rational values of the cosine at rational angles) looks at the trace: an orthogonal rotation closes up only for $2\cos\theta=\trace\in\{0,\pm1,\pm2\}$, and this is proved for all rational traces (among the integer matrices with $\det A=1$ and trace $\pm 2$ only $\pm I$ return—`the_return_gate`; the shift `shear` with the same trace does not return—`the_two_gates_are_independent`). Parity reads the values of the character in the cells themselves. This is the **reduction atlas**: different surfaces, one carrier, and a finite check on each.[^2]

Structurally, this is the *mirror* of 15.3. There one diagonal ($b\neq\negb b$) turned out to be the root of many negative results; here many *positive*, decidable results have one form—a terminating criterion. The discriminant is its pattern: a question about the infinite (is there a root among all fractions?) reduces to checking one integer. The two sides are incompatible by a proved theorem: a boundary drawn by a terminating criterion admits no self-negating witness.

## Choice without the Axiom of Choice

On the decidable side one more thing is given for free—*choice*. If a predicate over a finite list is decidable, then the *first witness* is a canonical, *terminating* choice: run through the list and take the first suitable element. The Axiom of Choice is not needed—choice is *computed*.[^3]

This is the same line as in our set theory without AC (deterministic choice: argmax-by-index, the first witness): where the role-limit side would require an *oracle* (an unreachable choice from all at once), the Element side *computes* the choice in a finite number of steps—on a finite ordered carrier with a decidable predicate. Choice as a process, not as an oracle—P4 in action.

And this is not the ceiling of the finite. The same device—a decidable criterion plus a canonical order (the least element of $ℕ$)—rises as a *ladder*: from a countable carrier (countable choice) to a countable chain (dependent choice) and to an infinite tree with finite branching, where it is decidable whether the branch under a given node is infinite (Kőnig’s lemma). At every rung, as long as the criterion is decidable and the carrier is ordered, choice remains *computable*, and the Axiom of Choice is not required. Kőnig’s step—“an infinite node has an infinite child”—is moreover also a theorem, not a premise. The synthesis is single: four levels of the ladder—the finite, the countable, the dependent, and Kőnig’s—are proved without the Axiom of Choice; the fifth, where the predicate is undecidable, is named as the boundary, and on it choice becomes an assumption. Ramsey’s theorem sits on the same boundary: finite Ramsey is *decidable* ($R(3,3)=6$ is computed by exhaustive search), while infinite Ramsey is a role-limit (one must choose a color that repeats infinitely). The same Element/role-limit face on which the whole chapter stands.[^4]

## The Discriminant as a Decision Procedure

Let us gather the positive side into one. The diagonal (15.3) *rules out* a decider for role-limit boundaries; the discriminant *gives* a decider for the Element boundary. This is the mirror:

$$
\underbrace{\text{diagonal}}_{\text{no decider}}\ (\text{15.3})
  \quad\bigm|\quad
  \underbrace{\text{discriminant}}_{\text{a decider exists}}\ (\text{here}).
$$

And both stand in one theorem about the faces of the boundary: number is *Element*-drawn (the discriminant), program / set / complexity are role-limit-drawn (the diagonal).[^5] One boundary, two master structures: the *diagonal* (negative) $\oplus$ the *terminating criterion* (positive; its pattern is the discriminant). This is the spine of the part.

## Any Size: One Procedure

The discriminant answers the question of a rational spectrum for $2\times2$ matrices. For higher sizes one discriminant no longer suffices, but the *terminating criterion* itself remains, and it is the same for all sizes. Let $A$ be an integer $n\times n$ matrix. Its rational eigenvalue is necessarily an *integer*, and an integer eigenvalue *divides* $\det(-A)$: modulo this value the matrices $xI-A$ and $-A$ coincide. Therefore one must search among finitely many integers:

$$
\lambda\inℚ\ \text{is an eigenvalue of } A
  \quad\Longrightarrow\quad
  \lambda\inℤ,\ \ \lambda \mid \det(-A),
$$

and when $\det(-A)=0$, zero itself is an eigenvalue. The search is finite, an answer always exists—the rationality of the spectrum is decidable *for any* $n$, 0 axioms.[^6]

The same principle of a terminating criterion also settles the full factorization of the characteristic polynomial into factors irreducible over $ℚ$. For $n\le 3$ the absence of a rational root is equivalent to irreducibility (`quadratic_irreducible_iff_no_root`, `cubic_irreducible_iff_no_root`), while starting from $n=4$ a search for roots alone is not enough (`no_root_criterion_fails_at_degree_4`, the example $x^4-4=(x^2-2)(x^2+2)$): Gauss’s lemma reduces reducibility over $ℚ[x]$ to monic factors in $ℤ[x]$ (`monic_reducible_Q_iff_Z`), and a finite search over tuples of integer divisors with Newton interpolation in Kronecker’s algorithm gives a deciding test of irreducibility (`kronecker_irreducible_b_iff`, `monic_irreducibility_Q_element_drawn`) and the full factorization of $\det(xI-A)$ for an integer matrix of any size $n\times n$ (`char_poly_full_Q_factorization`, **0 axioms**).

## E/R/R Analysis and What the Chapter Has Prepared

**Rules (L5).** The discriminant $\Delta=\trace^2-4\det$ is a *rule* that draws the Element boundary: “$\Delta$ is a perfect square $\Rightarrow$ rational spectrum $\Rightarrow$ Element.” Its terminating realization is the perfect-square test; the reduction atlas is a rule that reads many engines off one matrix.

**Roles (L4).**  “Rational spectrum / Element” versus “irrational / role-limit” are two roles of the spectral datum; the decider (the square test) is a role-criterion; the first witness is the role of *choice-as-computation* (not an oracle).

**Elements (L1${}+{}$P4).** Concrete matrices, values of $\Delta$, finite lists of witnesses. *Not* an element: an irrational eigenvalue is a role-limit, which has a rule but no rational number.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| discriminant $\Delta=\trace^2-4\det$; the atlas of engines | the drawing of the Element boundary | Rule (L5) |
| rational / irrational spectrum; decider-test; first witness | roles and the criterion-choice | Role (L4) |
| matrices; values of $\Delta$; lists of witnesses | finitely actual bearers | Element (L1${}+{}$P4) |

**P4 diagnostics.**  The decidable side is exactly the *finitizable* side: the boundary folds into a terminating test, and this is what “Element” means. The discriminant is the *positive* face of the finitization boundary, the diagonal the *negative* one; together they are the very boundary that divides the computable from the uncomputable.

**What the chapter has prepared.** The second master structure of the part has been presented: decidability is one terminating criterion; its pattern is the discriminant, the reduction atlas reads many engines off one matrix, the rationality of the spectrum is decided for any size, and choice on this side is free of the Axiom of Choice. Everything proved here is 0-axiom and machine-checked. Next comes Chapter 15.5: *type safety through fuel*, where a chain of reductions is finitized into a finite run—one more face of the same boundary; and the finale, 15.7, will bring both master structures together: *diagonal $\oplus$ terminating criterion—one finitization boundary*.

---

[^1]: Machine-checked, **0 axioms**: `src/cs/BoundaryDecidability.v`—`is_square` (the perfect-square test via the integer root), `rational_split` ($\Delta$ is a square), `discriminant_element_drawn` (the Element-drawnness of the criterion). The bridge and the discriminant: `src/stdlib/ReductionAtlasSynthesis.v`—`disc` / `tr2` / `det2`, `disc_eq` ($\Delta=\trace^2-4\det=(a{-}d)^2{+}4bc$), `char_poly_complete_square`, and the directing `eigenvalue_forces_square_disc` (an integer root $\Rightarrow$ a square $\Delta$). The full iff is in `src/cs/BoundaryDichotomy.v`: `integer_eigenvalue_iff_disc_square_Z`, `matrix_boundary_element_drawn`; the same for a rational trace and determinant is `src/foundation/DiscriminantCompleteEigenvalue.rational_eigenvalue_iff_disc_square`.
[^2]: Machine-checked, **0 axioms**: the capstone `src/stdlib/ReductionAtlasSynthesis.v` (9 `Qed`, `reduction_atlas_synthesis`—the bridge “an integer root $\Rightarrow$ a square $\Delta$” and five sample matrices); Niven’s theorem for any rational trace is `src/stdlib/CrystallographicRestriction.v` (14 `Qed`, `crystallographic_restriction`); the independence of the gate of the rational spectrum and the gate of periodic return $A^k=I$ for $\det A=1$ (return takes place only for $\trace\in\{0,\pm 1\}$, or for $A=\pm I$ itself with trace $\pm 2$, whereas a nontrivial shift with trace $2$ is not periodic) is `src/stdlib/TwoGatesOfTheMatrix.v` (19 `Qed`, **0 axioms**: `the_eigenvalue_gate`, `the_return_gate`, `the_two_gates_are_independent`, `one_matrix_two_gates`); the incompatibility of the two sides is `BoundaryDichotomy.element_drawn_excludes_self_reflective`; the five engines are `ReductionAtlasPell.v`, `ReductionAtlasNiven.v`, `ReductionAtlasSurd.v`, `ReductionAtlasParity.v`, `ReductionAtlasUnimodular.v` (additional quadratic lemmas are in `QuadraticDiscriminant.v`).
[^3]: Machine-checked, **0 axioms**: `src/cs/DecidableSelection.v` (7 `Qed`)—`first_witness` (the first witness in a list) with `first_witness_sound`, `first_witness_complete`, `first_witness_first`, and `decidable_list_choice` (choice under a decidable finite predicate).
[^4]: Machine-checked, **0 axioms**: `src/cs/CountableSelectionFree.v` (7 `Qed`, `countable_selection_free`, `dec_family_choice`); `src/cs/CountableDependentChoiceFree.v` (7 `Qed`, `countable_dependent_choice_free`, `dc_chain_step`); `src/cs/DecidableKonig.v` (8 `Qed`, `decidable_konig`—the path given the step); `src/cs/KonigLemma.v` (4 `Qed`, `konig_step_proved`—the step itself, `konig_lemma`); the synthesis `src/cs/SelectionWithoutChoiceSynthesis.v` (8 `Qed`, `selection_without_choice_synthesis`); the boundary is `src/cs/RamseyBoundary.v` (15 `Qed`, `R33_upper`, `R33_lower`, `ramsey_3_3`, $R(3,3)=6$), and the logical price of the infinite pigeonhole and the infinite Ramsey theorem is `src/combinatorics/InfinitePigeonholePrice.v` (19 `Qed`, **0 axioms**: `infinite_pigeonhole_is_LPO`—the infinite pigeonhole is equivalent to the limited principle of omniscience (LPO) given a rule that writes the “yes—no” answers into one sequence; `infinite_ramsey_gives_LPO`—the infinite Ramsey theorem gives LPO; the summary is `pigeonhole_and_ramsey_across_the_boundary`).
[^5]: The Element face and the role-limit faces together: `BoundaryDecidability.one_boundary_three_faces` and `KolmogorovRoleLimit.one_boundary_four_faces` (**0 axioms**): `discriminant_element_drawn` stands in one conjunction with `halting_role_limit_drawn` and Cantor. The same pair without premises is `ComputationBoundary.computation_boundary`.
[^6]: Machine-checked, **0 axioms**: `src/foundation/RationalSpectrumDecidable.v` (6 `Qed`)—`eigenvalue_divides_det`, `rational_spectrum_element_drawn`; the integrality of a rational eigenvalue for any $n$ is `DeterminantModB.rational_eigenvalue_nxn_is_integer` (`src/foundation/DeterminantModB.v`, 10 `Qed`). The failure of the no-rational-root criterion at degree $4$ is set out in `src/algebra/IrreducibilityQ.v` (33 `Qed`, **0 axioms**: `quadratic_irreducible_iff_no_root`, `cubic_irreducible_iff_no_root`, `no_root_criterion_fails_at_degree_4`), and Gauss’s lemma, the constructive Kronecker algorithm over $ℚ[x]$, and the full factorization of the characteristic polynomial $\det(xI-A)$ of any integer $n\times n$ matrix into factors irreducible over $ℚ$ are proved in `src/foundation/KroneckerCharPolyFactorization.v` (114 `Qed`, **0 axioms**: `monic_reducible_Q_iff_Z`, `kronecker_irreducible_b_iff`, `monic_irreducibility_Q_element_drawn`, `kronecker_factorize_spec`, `char_zpoly_eval`, `char_zpoly_monic`, `char_poly_full_Q_factorization`, `quartic_x4_plus_1_irreducible_Q`).

---

Part: [[15 Computation and the Finitization Boundary|Part XV. Computation and the Finitization Boundary]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/15 Computation and the Finitization Boundary/03 One Diagonal Halting Rice Cantor Kolmogorov|Chapter 3. One Diagonal: Halting, Rice, Cantor, Kolmogorov]] · [[math/Volume/15 Computation and the Finitization Boundary/05 Type Safety as Fuel Finitization|Chapter 5. Type Safety as Fuel Finitization]] →
