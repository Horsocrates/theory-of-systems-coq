---
title: "Decidability and Reductions"
description: "Theory of Computation › Decidability and Reductions: The discriminant: a rational eigenvalue; The reduction atlas; Choice without the axiom of choice; The discriminant as a decision procedure."
translationOf: "math/computation/decidability.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/computation/index|Theory of Computation]]: 4 subtopics. The text is assembled from sections of chapters 15.4 and 20.3 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#the-discriminant-a-rational-eigenvalue" data-router-ignore data-no-popover="true">The discriminant: a rational eigenvalue</a><a href="#the-reduction-atlas" data-router-ignore data-no-popover="true">The reduction atlas</a><a href="#choice-without-the-axiom-of-choice" data-router-ignore data-no-popover="true">Choice without the axiom of choice</a><a href="#the-discriminant-as-a-decision-procedure" data-router-ignore data-no-popover="true">The discriminant as a decision procedure</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## The discriminant: a rational eigenvalue

### The Mirror of the Diagonal

*From the volume — [chapter 15.4, this section](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-mirror-of-the-diagonal>).*

Chapter 15.3 gave the *negative* master structure: one diagonal *rules out* a decider where the boundary is a role-limit. The boundary has two sides, and the second has its own master structure, a *positive* one:

> **where the boundary is decidable, it is drawn by one terminating criterion—the discriminant.**

In short: *undecidability is one diagonal, decidability is one discriminant*. And these are one boundary, not two topics: the decidable (Element) face and the undecidable (role-limit) faces stand in *the same* extended capstone about the four faces of the boundary (15.3)—number is decidable; program / set / complexity are not. This chapter unfolds the Element face: what draws it, why by one criterion, and why choice on it is free of the Axiom of Choice.

### The Discriminant: A Rational Eigenvalue

*From the volume — [chapter 15.4, this section](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-discriminant-a-rational-eigenvalue>).*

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

The *key directing* side of this bridge is singled out by machine: an integer root of the characteristic polynomial *forces* a square discriminant ($\Delta=(2x-\trace)^2$); the contrapositive: $\Delta$ is not a square $\Rightarrow$ there is no rational root $\Rightarrow$ role-limit. And the question “is $\Delta$ a perfect square?” itself is **decidable** by a *terminating* computation (take the integer part of the root and check the square): the Element boundary is drawn—the presence of a rational characteristic root is decided in a finite number of steps.[^1]

Examples from the atlas itself: $\Delta=9$ is a perfect square, there is a rational characteristic root (Element); $\Delta=8$ (Hadamard) and $\Delta=32$ (Pell) are not squares, there is no rational root ($\sqrt2$), and this is a role-limit. Here a role-limit means *not* the uncomputability of a process (as with the diagonal) but *going beyond the rational Element layer*: $\sqrt{\Delta}$ requires an extension of the carrier—exactly the rational / irrational barrier that divided Part IV, now as a decidable *test*.

**Formalization of the subtopic:** [[math/db/src/cs/BoundaryDecidability.v.md|BoundaryDecidability.v]] · [[math/db/src/stdlib/ReductionAtlasSynthesis.v.md|ReductionAtlasSynthesis.v]]

## The reduction atlas

### The Reduction Atlas: Different Engines, One Question

*From the volume — [chapter 15.4, this section](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-reduction-atlas-different-engines-one-question>).*

The strength of the positive side is that this *one* criterion covers a great deal. Several seemingly unrelated “engines”—Pell’s equation, Niven’s theorem (rational values of the cosine at rational angles), quadratic surds, parity, unimodular matrices—all *reduce to the same question*: “is the discriminant a perfect square?” This is the **reduction atlas**: different surfaces, one underlying criterion.[^2]

Structurally, this is the *mirror* of 15.3. There one diagonal ($b\neq\negb b$) turned out to be the root of many negative results; here one discriminant (is $\Delta$ a square?) turns out to be the root of many *positive*, decidable ones. The finitization boundary has two axes of symmetry, and each is unique.

### Five Engines

*From the volume — [chapter 20.3, this section](<math/Volume/20 Final Synthesis/03 Reduction Atlas.md#five-engines>).*

Each engine names a domain dichotomy by *one integer held at a special value*. Let us list them in order of increasing structure.

**I. The surd index.** The process $\sqrt D$ terminates in a rational Element if and only if $D$ is a perfect square; otherwise it is a role-limit. The locking integer is the “scaled square”: for a non-square $D$ there is no equality $m^2 = D k^2$ with $k\ge1$. This is an engine in *obstructive* form—it names what does *not* occur[^3].

**II. The unimodular determinant.** The integer determinant $ad-bc$, held at the value $\pm1$, means *adjacency*: the neighborliness of Farey fractions, the tangency of Ford circles, the irreducibility of the descendants in the tree enumerating the rationals, the primitivity of a lattice triangle. The generating move—adding one column to another—preserves the determinant; it is an elementary generator of the group $\mathrm{SL}_2(ℤ)$[^4].

**III. The norm form.** The expression $x^2 - D y^2$ is the norm in the ring $ℤ[\sqrt D]$, and the norm is *multiplicative* (Brahmagupta’s identity). This engine carries *both* sides of the boundary at once: held at $\pm1$, the norm generates a tower of approximations to $\sqrt D$ (the side of approximation); never becoming zero, it gives an integer floor (the side of obstruction, as in the previous chapter)[^5].

**IV. The integer trace.** Twice the cosine of the angle, $2\cos\theta$, is the trace of a unimodular transformation. A rotation has finite order if and only if this trace is an integer and lies in $\{-2,-1,0,1,2\}$; outside this set the order is infinite. The trace runs through an integer recurrence, and its growth or return decides periodicity[^6].

**V. Parity.** The sign of the Walsh basis is the parity character—$(-1)^{ \text{popcount}(i\wedge j)}$, minus one raised to the parity of the number of common one-bits. It is a homomorphism from addition to multiplication of $\pm1$; from it follow both that all entries are $\pm1$ and the orthogonality of the whole construction. This is the *purely Element* side: no role-limit, except in the normalization[^7].

Five engines, five integer invariants at special values. It remains to show that these are not five scattered devices but five readings of one structure.

### One Matrix

*From the volume — [chapter 20.3, this section](<math/Volume/20 Final Synthesis/03 Reduction Atlas.md#one-matrix>).*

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

is a *perfect square*[^8].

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

The elliptic case (engine IV, $\Delta=-3$) stands apart: the discriminant is negative and not a square, but the eigenvalues are complex roots of unity, and the rotation is of *finite order* (here, six). Closure here is decided not by a real $\sqrt\Delta$ but by the integer trace in the set $\{-2,…,2\}$ (engine IV); the matrix $\bigl(\begin{smallmatrix}1&-1\\1&0\end{smallmatrix}\bigr)$ is a representative in $GL_2(ℤ)$, not the standard orthogonal rotation matrix.

### The Discriminant as a Gate

*From the volume — [chapter 20.3, this section](<math/Volume/20 Final Synthesis/03 Reduction Atlas.md#the-discriminant-as-a-gate>).*

Now let us reduce everything to one thing. In the atlas instances reduced to such a matrix, the status of an object—a finitely actual Element or a role-limit—is read off its $2\times2$ matrix by *one* question:

*Is the discriminant $\Delta = (\operatorname{tr} M)^2 - 4\det M$ a perfect square?*

If yes (and $\Delta\ge0$), the eigenvalues are rational ($\lambda=(t\pm\sqrt\Delta)/2\inℚ$), and the object lands rationally: it is an *Element*. If $\Delta>0$ is not a square, the eigenvalue is the non-terminating process $\sqrt\Delta$: it is a *role-limit*. And for $\Delta<0$ the case is *elliptic* (complex roots): termination there is decided not by $\sqrt\Delta$ but by the integer trace (engine IV), and the finite order closes. Thus *one decidable arithmetic question for a given matrix* separates a rational landing from an irrational one, and the elliptic case adds the trace.

It is to this gate that the sixty-eight particular cases converge. There is no equilateral triangle on the lattice—because the discriminant corresponding to it leads to $\sqrt3$. A rotation of the fifth order is ruled out—$\sqrt5$. The correlation optimum is rationally unreachable—$\sqrt8$. There is no rational bisection of the right angle, as in the Hadamard normalization—$\sqrt2$[^9]. In each case, its own matrix, its own discriminant, one and the same question.

*Sixty-eight domain facts—five engines—one matrix with one gate.*

This is the deepest compression available at the present level. The role-limit remains, as everywhere in this work, the *process* $\sqrt\Delta$—not a completed number but an unbounded approximation; the gate only says on which side of the boundary the object stands, without turning the irrational into a ready object.

**Formalization of the subtopic:** [[math/db/src/stdlib/QuadraticDiscriminant.v.md|QuadraticDiscriminant.v]] · [[math/db/src/stdlib/ReductionAtlasNiven.v.md|ReductionAtlasNiven.v]] · [[math/db/src/stdlib/ReductionAtlasParity.v.md|ReductionAtlasParity.v]] · [[math/db/src/stdlib/ReductionAtlasPell.v.md|ReductionAtlasPell.v]] · [[math/db/src/stdlib/ReductionAtlasSurd.v.md|ReductionAtlasSurd.v]] · [[math/db/src/stdlib/ReductionAtlasUnimodular.v.md|ReductionAtlasUnimodular.v]]

## Choice without the axiom of choice

*From the volume — [chapter 15.4, this section](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#choice-without-the-axiom-of-choice>).*

On the decidable side one more thing is given for free—*choice*. If a predicate over a finite list is decidable, then the *first witness* is a canonical, *terminating* choice: run through the list and take the first suitable element. The Axiom of Choice is not needed—choice is *computed*.[^10]

This is the same line as in our set theory without AC (deterministic choice: argmax-by-index, the first witness): where the role-limit side would require an *oracle* (an unreachable choice from all at once), the Element side *computes* the choice in a finite number of steps—on a finite ordered carrier with a decidable predicate. Choice as a process, not as an oracle—P4 in action.

And this is not the ceiling of the finite. The same device—a decidable criterion plus a canonical order (the least element of $ℕ$)—rises as a *ladder*: from a countable carrier (countable choice) to a countable chain (dependent choice) and to an infinite tree with decidable branching (Kőnig’s lemma). At every rung, as long as the criterion is decidable and the carrier is ordered, choice remains *computable*, and the Axiom of Choice is not required. The synthesis is one: of the five levels of the ladder, four are free of the Axiom of Choice—the finite, the countable, the dependent, and Kőnig’s—and its price falls exactly on the fifth, where the predicate becomes undecidable. Ramsey’s theorem sits on the same boundary: finite Ramsey is *decidable* ($R(3,3)=6$ is computed by exhaustive search), while infinite Ramsey is a role-limit (one must choose a color that repeats infinitely). The same Element/role-limit face on which the whole chapter stands.[^11]

**Formalization of the subtopic:** [[math/db/src/cs/CountableDependentChoiceFree.v.md|CountableDependentChoiceFree.v]] · [[math/db/src/cs/CountableSelectionFree.v.md|CountableSelectionFree.v]] · [[math/db/src/cs/DecidableKonig.v.md|DecidableKonig.v]] · [[math/db/src/cs/DecidableSelection.v.md|DecidableSelection.v]] · [[math/db/src/cs/RamseyBoundary.v.md|RamseyBoundary.v]] · [[math/db/src/cs/SelectionWithoutChoiceSynthesis.v.md|SelectionWithoutChoiceSynthesis.v]]

## The discriminant as a decision procedure

### The Discriminant as a Decision Procedure

*From the volume — [chapter 15.4, this section](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-discriminant-as-a-decision-procedure>).*

Let us gather the positive side into one. The diagonal (15.3) *rules out* a decider for role-limit boundaries; the discriminant *gives* a decider for the Element boundary. This is the exact mirror:

$$
\underbrace{\text{diagonal}}_{\text{no decider}}\ (\text{15.3})
  \quad\Longleftrightarrow\quad
  \underbrace{\text{discriminant}}_{\text{a decider exists}}\ (\text{here}).
$$

And both stand in one theorem about the faces of the boundary: number is *Element*-drawn (the discriminant), program / set / complexity are role-limit-drawn (the diagonal).[^12] One boundary, two master structures: the *diagonal* (negative) $\oplus$ the *discriminant* (positive). This is the spine of the part.

### The Horizon: General Degree

*From the volume — [chapter 15.4, this section](<math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side.md#the-horizon-general-degree>).*

Let us be exact about scale. The discriminant criterion is carried out in our system *concretely*—for the quadratic case ($2\times2$, $\Delta=\trace^2-4\det$) and for the five engines of the atlas, all by machine and 0-axiom. A *fully general* procedure—deciding the rationality of the spectrum *in any degree* ($n\times n$, the rational roots of an arbitrary characteristic polynomial)—is a natural *continuation* of the same criterion (the rational root test and the factorization of the characteristic polynomial; for higher degrees one discriminant no longer suffices). In our system it has so far been developed case by case (the quadratic atlas), not closed into *one* procedure of general degree; this is the nearest horizon of the positive side, not a claimed result.

The distinction is honest and of the same kind as in 15.2–15.3 (in 15.3 four faces are assembled by machine, in 15.2 the top of the ladder is a standard reading): here the quadratic discriminant and the atlas are assembled by machine, and the general degree is named as a direction.

## E/R/R Analysis

The E/R/R analysis of chapter 20.3: this is its home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: The Atlas as a System (chapter 20.3)

*From the volume — [chapter 20.3, this section](<math/Volume/20 Final Synthesis/03 Reduction Atlas.md#err-analysis-the-atlas-as-a-system>).*

The atlas itself is a *system* in the sense of ToS, and it should be analyzed by E/R/R. Epistemically we went from particular facts (Elements) to their common law (Rules); ontologically the structure is generated in the reverse, generating order: Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is the *rule of reading*: the status of an object is read off its $2\times2$ matrix through the discriminant. Completing the square connects the trace and the determinant with the surd; the squareness of the discriminant is the deciding criterion—a perfect square separates a rational eigenvalue from an irrational one. This rule stands above all the particular matrices and sets their status.

**Roles (L4).** The roles that a matrix plays: *Element* (the discriminant is a perfect square, $\Delta\ge0$, a rational eigenvalue, the process terminates) and *role-limit* ($\Delta>0$ is not a square, the eigenvalue is the non-terminating process $\sqrt\Delta$); the *elliptic* case ($\Delta<0$) stands apart, where the role is decided by the integer trace (engine IV). The positions are grounded by structure: the role is defined not by the “nature” of the object—whether it is a circle, a rotation, a fraction, or a correlation—but by one integer, the discriminant of its matrix, that is, by its relation to the Rules.

**Elements (L1 + P4).** The bearers are explicit integer $2\times2$ matrices and their integer invariants: the determinant, the trace, the discriminant. Actualization under P4 is finite: the matrices and their integer coordinates are actual; the eigenvalue of the non-square side, $\sqrt\Delta$, is *not* actualized as an Element—only approximations to it are actual. The fifth coordinate, parity, is the reduction of the matrix modulo two—the combinatorial shadow of the same structure on the Element side.

**Well-formedness check.** In this atlas classification every matrix receives a role by its integer invariants (the discriminant and the trace): a perfect square is a rational landing, $\Delta>0$ not a square is a role-limit, $\Delta<0$ is the elliptic case. For integer invariants this is decidable; there is no third *status* after classification. There is no self-application, which P1 rules out: the rule of reading stands one level above the matrices it sorts and does not sort itself as a matrix.

**What the analysis yields.** First, it shows that the diversity of the sixty-eight cases is only apparent: geometry, dynamics, number theory, and information theory spoke of one matrix in different languages. Second, it names the gate of the boundary: the question “is the object finitely actual?” is exactly “does its $2\times2$ matrix have a rational eigenvalue?”, that is, “is its discriminant a perfect square?”—one decidable arithmetic question.

With this the synthesis of the finitization boundary (Chapters 20.1–20.3) is complete. The finitization boundary, which the first chapter fixed and the second refined as an unbounded process, appears here, on top of all the particular cases, as one arithmetic gate: the squareness of the discriminant of a $2\times2$ matrix. From here on the work uses this atlas as a ready map—reducing every new domain dichotomy to its matrix and to one question about an integer.

## Formalization of the Topic

14 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/decidability|formalization database]].

[[math/db/src/cs/BoundaryDecidability.v.md|BoundaryDecidability.v]] · [[math/db/src/cs/CountableDependentChoiceFree.v.md|CountableDependentChoiceFree.v]] · [[math/db/src/cs/CountableSelectionFree.v.md|CountableSelectionFree.v]] · [[math/db/src/cs/DecidableKonig.v.md|DecidableKonig.v]] · [[math/db/src/cs/DecidableSelection.v.md|DecidableSelection.v]] · [[math/db/src/cs/RamseyBoundary.v.md|RamseyBoundary.v]] · [[math/db/src/cs/SelectionWithoutChoiceSynthesis.v.md|SelectionWithoutChoiceSynthesis.v]] · [[math/db/src/stdlib/QuadraticDiscriminant.v.md|QuadraticDiscriminant.v]] · [[math/db/src/stdlib/ReductionAtlasNiven.v.md|ReductionAtlasNiven.v]] · [[math/db/src/stdlib/ReductionAtlasParity.v.md|ReductionAtlasParity.v]] · [[math/db/src/stdlib/ReductionAtlasPell.v.md|ReductionAtlasPell.v]] · [[math/db/src/stdlib/ReductionAtlasSurd.v.md|ReductionAtlasSurd.v]] · [[math/db/src/stdlib/ReductionAtlasSynthesis.v.md|ReductionAtlasSynthesis.v]] · [[math/db/src/stdlib/ReductionAtlasUnimodular.v.md|ReductionAtlasUnimodular.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: Machine-checked, **0 axioms**: `src/cs/BoundaryDecidability.v`—`is_square` (the perfect-square test via the integer root), `rational_split` ($\Delta$ is a square), `discriminant_element_drawn` (the Element-drawnness of the criterion). The bridge and the discriminant: `src/stdlib/ReductionAtlasSynthesis.v`—`disc` / `tr2` / `det2`, `disc_eq` ($\Delta=\trace^2-4\det=(a{-}d)^2{+}4bc$), `char_poly_complete_square`, and the directing `eigenvalue_forces_square_disc` (a rational root $\Rightarrow$ a square $\Delta$). The full iff is a standard mathematical reading for an integer $2\times2$.
[^2]: Machine-checked, **0 axioms**: the capstone `src/stdlib/ReductionAtlasSynthesis.reduction_atlas_synthesis` (all engines reduced to `disc`); the five engines are `ReductionAtlasPell.v`, `ReductionAtlasNiven.v`, `ReductionAtlasSurd.v`, `ReductionAtlasParity.v`, `ReductionAtlasUnimodular.v` (additional quadratic lemmas are in `QuadraticDiscriminant.v`).
[^3]: The synthesis of the engine is `surd_atlas`. One and the same question, “is it a perfect square?”, put to different $D$ explains why there is no equilateral triangle on the lattice ($D=3$), why a rotation of the fifth order is ruled out ($D=5$), and why the correlation optimum is a role-limit ($D=8$).
[^4]: The synthesis is `unimodular_atlas`. The mediant, Ford tangency, lowest terms, Pick’s area—one identity about columns and one invariant $|\det|=1$.
[^5]: The synthesis is `pell_atlas`. The norm is the determinant of the regular representation of the number $x+y\sqrt D$—which directly connects engine III with engine II.
[^6]: The synthesis is `niven_trace_atlas`. The trace is the second invariant of the $2\times2$ matrix—a full sibling of the determinant of engine II; together they exhaust its characteristic polynomial.
[^7]: The synthesis is `parity_atlas`. The whole Element side of the Walsh constructions rests on this character; its only contact with the role-limit is the normalization factor $\sqrt2$.
[^8]: The core proves the necessary direction: an integer root of the characteristic polynomial implies a square discriminant (`eigenvalue_forces_square_disc`). The converse—“a square $\Delta\ge0$ $\Rightarrow$ a rational eigenvalue”—follows from the quadratic formula $\lambda=(t\pm\sqrt\Delta)/2$ (an integer one under a parity condition). The identity of the discriminant $\Delta=(a-d)^2+4bc$ is `disc_eq`.
[^9]: Here the line joins the application to physics of the previous chapter: $\sqrt2$ in the Hadamard normalization, $\sqrt8$ in the correlation optimum—these are the same role-limits, now read as non-square discriminants of explicit $2\times2$ matrices. The physical images serve as an illustration of a single numerical form, not as the subject of the volume.
[^10]: Machine-checked, **0 axioms**: `src/cs/DecidableSelection.v` (7 Qed)—`first_witness` (the first witness in a list) with `first_witness_sound / complete / first`, `decidable_list_choice` (choice under a decidable finite predicate).
[^11]: Machine-checked, **0 axioms**: `src/cs/CountableSelectionFree.v` (6 Qed, `countable_selection_free`, `dec_family_choice`); `CountableDependentChoiceFree.v` (7 Qed, `countable_dependent_choice_free`, `dc_chain_step`); `DecidableKonig.v` (7 Qed, `decidable_konig`); the synthesis `SelectionWithoutChoiceSynthesis.v` (8 Qed, `selection_without_choice_synthesis`: `count_free_4` are free, `count_priced_1` comes with a price); the boundary is `RamseyBoundary.v` (15 Qed, `R33_upper` / `R33_lower` /  `ramsey_3_3`, $R(3,3)=6$).
[^12]: The Element face and the role-limit faces together: `src/cs/BoundaryDecidability.one_boundary_three_faces` and `KolmogorovRoleLimit.one_boundary_four_faces` (**0 axioms**): `discriminant_element_drawn` stands in one conjunction with `halting_role_limit_drawn` and Cantor.
