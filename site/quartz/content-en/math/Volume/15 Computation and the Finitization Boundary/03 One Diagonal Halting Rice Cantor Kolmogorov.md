---
title: "Chapter 3. One Diagonal: Halting, Rice, Cantor, Kolmogorov"
lang: en
translationOf: "math/Том Математика/15 Вычисления и граница финитизации/03 Одна диагональ halting, Райс, Кантор, Колмогоров.md"
sourceBlob: 169994c91fd2c25fee655f5a3fd667f0bf469a64
translated: 2026-12-16
status: draft
---

## One Engine: The Fixed Point

The heart of the part is a claim that at first sight seems out of proportion to its consequences:

> **the key negative results of computation—halting, Rice, Cantor, Kolmogorov—rest
> on one self-reference: an object substituted into itself.**

There is no universal halting decider; there is no decider of nontrivial semantic properties; the Boolean space of predicates is not enumerable; complexity is uncomputable. The connection between these four results is exact and machine-checked. Halting and Cantor are cases of *one table lemma*: a diagonal in which every cell is changed is not a row of the table. Rice *reduces* to halting. Kolmogorov takes the same self-reference in Berry’s form: a program doubles the bound given to it and therefore turns out shorter than it. The root form of the lemma is *Lawvere’s theorem*.

Its form is simple. If a map $\varphi\colon A \to (A\to B)$ is *point-surjective* (every function $A\to B$ is $\varphi(a)$ for some $a$), then *every* endomorphism $f\colon B\to B$ has a fixed point:

$$
\varphi\colon A \to (A\to B)\ \text{point-surjective}
  \quad\Longrightarrow\quad
  \forall  f\colon B\to B,\ \exists  b,\ f(b)=b .
$$

The contrapositive is the working tool: *if some $f$ has NO fixed point, there can be no point-surjection*. And the simplest endomorphism without a fixed point is Boolean negation:

$$
\forall  b\in\BB\colon\quad b \neq \negb b .
$$

This single fact is the seed of *every* diagonal below. Each time, the diagonal object is built so as to become a fixed point of negation—and there is none; the contradiction closes off the decider.[^1]

This is the **first master structure of the part**: *undecidability rests on one self-reference*. Below are its four faces; the mirror, *positive* master structure (a terminating criterion, whose pattern is the discriminant) awaits in 15.4.

## The Program: There Is No Universal Halting Decider

Suppose the contrary—there is a *total* decider $D(p,q)$ answering “yes / no” to the question “does the program $p$ halt on the input $q$?” Let us build a *diagonal* program $\Delta$: on the input $p$ it asks $D(p,p)$ and does the *opposite*—it halts exactly when $D$ says “will not halt”:

$$
\Delta(p)\ \text{halts}\quad\iff\quad D(p,p)=\mathrm{false}.
$$

Let us substitute $\Delta$ into itself. We obtain $\Delta(\Delta)\ \text{halts}\iff\Delta(\Delta)\ \text{does not
halt}$—exactly the sought fixed point of negation, which does not exist. Hence a total decider $D$ does not exist.[^2]

This reasoning is carried out in our system for a *concrete* language—programs over binary trees with a loop, where the code of a program is itself a tree. The decider there is *a program of the same language*, and the diagonal program $\Delta$ is built explicitly: double the input, ask the decider, and on the answer “yes” go into an infinite loop. The result stands without a single premise: no program of the language decides whether a given program halts on a given input (`no_program_decides_halting`).

Let us compare with 15.1. There *bounded* halting was decidable (Element). What is ruled out here is a *total* decider “for all programs at once,” not a separate run. The diagonal rules out precisely the *reification* of a role-limit into an Element decider: not “we failed to compute,” but “there is no such Element object.”

## The Set: The Boolean Space Is Not Enumerable (Cantor)

The same construction over sets. No $g\colon A \to (A\to\BB)$ is surjective: the predicate

$$
d(a) := \negb \bigl(g(a)(a)\bigr)
  \quad\text{differs from every } g(a)\ \text{at the point } a,
$$

since $d(a)=\negb(g(a)(a))\neq g(a)(a)$. Hence $d$ is none of the $g(a)$—there is no enumeration of all predicates $A\to\BB$. This is again $b\neq\negb b$, now along the diagonal $a\mapsto g(a)(a)$.[^3]

**The most important distinction (an honest price).**  This diagonal—over the space of *Boolean predicates* $A\to\BB$—is fully **constructive**: neither the Law of Excluded Middle, nor choice, nor a single axiom. The uncountability of the interval is proved without assumptions in the same way—both over binary processes and in the trisection version over $[0,1]$. But the statement about the *structure* of the completed continuum—the dichotomy “at most countable or contains a perfect subset”—is a *different and stronger* one: it rests on the classical layer (L3, classic) together with L4 and lives separately. Our system does *not mix* them: the diagonal is 0-axiom, while the classification of the completed side pays the classical price.[^4]

## Semantics: There Is No Decider of Nontrivial Properties (Rice)

The third face concerns the *meaning* of a program, not its text. *Trivial* semantic properties (always true or always false) are decidable—this is the Element side. But any *nontrivial* semantic property (one that depends only on the computed function, and that some programs have and others do not) has *no* decider. The proof is a reduction to halting: from a program $p$ and an input $x$ a program is assembled—“run $p$ on $x$, forget the answer, then behave like the sample”; a decider of the property, applied to it, would answer whether $p$ halts on $x$. For the programs of a concrete language this is proved without premises (`no_program_decides_semantics`).[^5]

Rice is “halting in general form”: not only halting, but *any* nontrivial property of behavior cannot be finitized into a total decider. The boundary is the same: the trivial (degenerate) is an Element; the substantively semantic is a role-limit.

## Complexity: The Kolmogorov Face (Berry/Chaitin)

The fourth face is the *complexity* of an object (its shortest description). Like halting, it has two sides. The *Element side* is incompressibility *by counting*: for any budget $n$ there are *finitely* many short programs, so some object is not described within $n$; 0 axioms. The *role-limit side* is a decider of the question “is the shortest description of $x$ longer than the bound $d$?” Having it, a program would enumerate objects and output the first one whose description is longer than the bound. But this program is itself a description of the object it outputs. Let it obtain the bound by doubling: then, as the bound grows, the length of the program grows half as fast, and from some point on the description turns out *shorter* than the bound. This is exactly the Berry / Chaitin self-reference, and there is no decider (`no_program_outputs_complex`, `no_program_decides_complexity`).[^6]

**The honest domain and invariance.** The Berry / Chaitin construction in `WhileLanguage.v` is carried out in a concrete language of programs over trees. In `UniversalWhileAndInvariance.v` (47 `Qed`, **0 axioms**), through an explicit self-interpreter `Univ` (`univ_universal`), the *additive invariance* of description length inside the language is proved: a description under any decoder $D$ written as a program of the language is translated into a description for `Univ` with an added constant $c_D$ (`kolmogorov_invariance_univ`, `kolmogorov_invariance_code`), and any two universal decoders are translated into each other with a single constant (`universal_decoders_bi_invariant`). The transfer of description length to other machines is not written out as a separate statement—it is a horizon; the classes of the decidable and the semi-decidable coincide for `WhileLanguage.v` and for the single-tape Turing machine (`TuringWhileEquivalence.v`). Kolmogorov is the *fourth* face.

## One Diagonal, Four Faces (and Beyond)

Let us gather the faces into one:

| **Face** | **Role-limit (ruled out by self-reference)** | **How obtained** | **Machine anchor** |
|---|---|---|---|
| set | a surjection $A\to(A\to\BB)$ (Cantor) | the table lemma | `cantor_from_the_table` |
| program | a halting decider | the table lemma | `halting_from_the_table` |
| semantics | a decider of a nontrivial property (Rice) | reduction to halting | `no_program_decides_semantics` |
| complexity | a decider of the complexity criterion (Berry / Chaitin) | doubling the bound | `no_program_decides_complexity` |

The table lemma itself is short: for a relation $R$ on $A$ no row $a_0$ satisfies $R(a_0,a)\iff\neg R(a,a)$ for all $a$—substitute $a=a_0$ (`negated_diagonal_is_not_a_row`).

*Element contrast (number):* the discriminant `rational_split` is *decidable* (`discriminant_element_drawn`)—a bridge to 15.4.

These faces are also assembled into one machine result of general form: number (Element), program, set, and complexity are *one* boundary, four faces, a single engine $b\neq\negb b$, where the self-negating witness stands as a premise.[^7] The *decidable* face (number, the discriminant) deliberately stands in the same theorem—it is the very mirror that 15.4 unfolds.

**Faces beyond the four.** “And beyond” means *the same diagonal scheme* extended to the classical *paradoxes*, not new faces in the capstone of this chapter (it gathers exactly four CS faces, `one_boundary_four_faces`): there is no set of all sets that do not contain themselves (Russell), and, given separation, no set of all sets either; a language able to negate its formulas does not express a predicate of its own truth (Tarski); the “liar” and “Grelling” are impossible. This is the same table lemma, with *its own* machine proofs.[^8] Thus the diagonal unites not only uncomputability but also the paradoxes of reasoning—a bridge to the taxonomy of paradoxes of the Architecture of Reasoning.

## E/R/R Analysis and What the Chapter Has Prepared

**Rules (L5).**  The diagonal is a *rule* that does not admit the reification of a role-limit into an Element decider; the atomic rule is $b\neq\negb b$ (and its Prop twin $(\neg P)\neq P$); Lawvere’s theorem *names* why this rule holds for all the faces at once.

**Roles (L4).**  The decider / oracle is a role-oracle; “halts,” “is complex,” “is true,” “is in the diagonal set” are role-limit predicates. Their Element twins (bounded halting, a trivial property, incompressibility-by-counting, the discriminant) are decidable—this is a different role.

**Elements (L1${}+{}$P4).**  Concrete programs, finite runs, Boolean negation itself, the counting argument of the pigeonhole. *Not* an element: a total halting oracle, a total $K$-decider, a truth predicate, a universal set—the diagonal rules out each of them.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| diagonal; $b\neq\negb b$; $(\neg P)\neq P$; Lawvere’s theorem | the exclusion of reifying a role-limit | Rule (L5) |
| decider-oracle; “halts / complex / true” as role-limit predicates | roles and limits | Role (L4) |
| programs; runs; `negb`; the pigeonhole count | finitely actual bearers | Element (L1${}+{}$P4) |

**P4 diagnostics.** Each face is one and the same category mistake: an attempt to reify a role-limit (a process / limit) into a completed Element decider. The table lemma is the *exact formulation* of the impossibility. The boundary does not “hinder computation”—it *names the scale*: what is captured by a decider, and what is a limit.

**What the chapter has prepared.** The *first* master structure of the part has been presented: undecidability is one diagonal, its root is the fixed point (Lawvere), four faces (halting / Cantor / Rice / Kolmogorov) plus the paradoxes (Russell / Tarski). Everything is 0-axiom and machine-checked; the only *classical* price is the dichotomy of the completed continuum, and it is set apart. Next comes the *mirror*: Chapter 15.4 will present the *positive* master structure—a *terminating criterion*, which draws the decidable (Element) side, and its pattern, the discriminant.

---

[^1]: `src/cs/LawvereFixedPoint.v` (5 `Qed`, **0 axioms**): `point_surjective`, `lawvere_fixed_point`; the theorem `cs_diagonals_are_lawvere` formally assembles the root—`lawvere_fixed_point`, `negb_no_fixpoint`, and the Cantor face; halting / Rice / Kolmogorov use the same $\negb$ engine via `diagonal_defeats_decider`. The general lemma and its cases (Lawvere, Cantor, Russell, halting, Tarski) are in `src/cs/OneDiagonal.v` (10 `Qed`): `negated_diagonal_is_not_a_row`, `lawvere_from_the_table`; the ladder of reflections between `lawvere_fixed_point` and the escape of the twisted diagonal is `src/cs/ReflectionLadder.v` (11 `Qed`, **0 axioms**: `reflection_ladder`). The seed is `HaltingRoleLimit.negb_no_fixpoint` ($b\neq\negb b$). The universal engine is `BoundaryDecidability.diagonal_defeats_decider`: if against every decider there is a self-negating witness, the criterion is role-limit-drawn.
[^2]: `src/cs/HaltingRoleLimit.v` (13 `Qed`, **0 axioms**): `no_halting_decider` (there is no decider of self-application under self-programmability, `SelfProgrammable`), `no_total_halting_oracle`. For the programs of a concrete language, without premises: `src/cs/WhileLanguage.v` (33 `Qed`, **0 axioms**): `prog`, `exec`, `code`, `no_program_decides_halting`. The self-interpreter `Univ`, the theorem `smn_spec`, Kleene’s second recursion theorem, the separation of `RE` from `co-RE`, and Post’s theorem (the pointwise determinacy of the predicate stands in its statement) are proved inside the same language in `src/cs/UniversalWhileAndInvariance.v` (47 `Qed`, **0 axioms**: `univ_universal`, `kleene_second_recursion_code`, `re_neq_co_re`, `post_theorem`); a parallel grounding in the untyped $\lambda$-calculus and the fixed-point combinator is `src/cs/LambdaGrounding.v` (7 `Qed`, `diverges_Omega`) and `src/cs/LambdaRecursion.v` (7 `Qed`, `fixpoint`). The Element twin is `bounded_halting_decidable` from 15.1.
[^3]: `src/cs/HaltingRoleLimit.cantor_no_surjection` (**0 axioms**); as a particular case of Lawvere: `LawvereFixedPoint.cantor_via_lawvere`, `nat_fun_not_enumerable`.
[^4]: Uncountability is `ProcessDiagonal.binary_processes_not_enumerable` and `ShrinkingIntervals_ERR.unit_interval_uncountable_trisect_v2`: 0 axioms (`Print Assumptions`: “Closed under the global context”). The dichotomy of the completed side is `ProcessContinuumHypothesis.process_continuum_hypothesis`: the layer L3 (classic)${}+{}$L4, separate and stronger (cf. Part IV). The contrast is honest: `cantor_no_surjection` and halting do NOT require classic—this is what “the Element side is constructive” means.
[^5]: `src/cs/RiceRoleLimit.v` (5 `Qed`, **0 axioms**): `trivial_property_element_drawn` (the trivial is an Element, decidable), `RiceDiagonal` and `rice_diagonal_exists` (the self-negating witness), `rice_role_limit`, `rice_no_semantic_decider`—the general form, where the witness stands as a premise; the trivial cases are `trivial_property_element_drawn`, `empty_property_element_drawn` (the derivation of Rice’s diagonal from the abstract and the semantic recursion theorems is `src/cs/RecursionTheorem.v`, 4 `Qed`, and `src/cs/SemanticRecursion.v`, 4 `Qed`, **0 axioms**). Without premises: `WhileLanguage.no_program_decides_semantics`.
[^6]: `src/cs/KolmogorovRoleLimit.v` (5 `Qed`, **0 axioms**): `incompressible_exists` (Element / counting: for a budget $n$ there is an indescribable object), `kolmogorov_role_limit_drawn`—the general engine under a premise about the witness; the process of decreasing upper estimates of the length of the shortest description and the impossibility of a uniform stabilization bound are in `src/cs/DescriptionLength.v` (32 `Qed`, **0 axioms**: `no_code_shortens_every_string`, `description_length_is_a_role_limit`). The Berry / Chaitin construction itself is in `src/cs/WhileLanguage.v` (33 `Qed`): `no_program_outputs_complex`, `no_program_decides_complexity`; the additive invariance of description length relative to the self-interpreter `Univ` and between any universal decoders of `WhileLanguage.v` is proved in `src/cs/UniversalWhileAndInvariance.v` (47 `Qed`, **0 axioms**: `kolmogorov_invariance_univ`, `kolmogorov_invariance_code`, `universal_decoders_bi_invariant`).
[^7]: The formal capstone of the section is `src/cs/KolmogorovRoleLimit.v` (`one_boundary_four_faces`); it extends `src/cs/BoundaryDecidability.v` (`one_boundary_three_faces`); **0 axioms**.
[^8]: `src/cs/RussellViaLawvere.v` (6 `Qed`: `russell_no_universal_set`, `liar`, `grelling`, `paradoxes_one_diagonal`; the seed is `not_no_fixpoint`: $(\neg P)\neq P$); `src/cs/OneDiagonal.v` (10 `Qed`: `russell_from_the_table`, `no_set_of_all_sets`—with the separation premise; `tarski_from_the_table`, the premise is satisfiable—`tarski_hypothesis_is_satisfiable`); `src/cs/TarskiUndefinability.v` (6 `Qed`: `tarski_no_truth_predicate`, `tarski_from_lawvere`—for the transformations the language expresses), and the premise-free internal version for the programs of `WhileLanguage.v` is `src/cs/UniversalWhileAndInvariance.v` (47 `Qed`: `while_tarski_no_total_truth_prog`). **0 axioms**.

---

Part: [[15 Computation and the Finitization Boundary|Part XV. Computation and the Finitization Boundary]] · Volume: [[math/index|“Mathematics”]]

Concepts: [[Paradox]]

Navigation: ← [[math/Volume/15 Computation and the Finitization Boundary/02 Finite Memory and the Chomsky Hierarchy|Chapter 2. Finite Memory and the Chomsky Ladder]] · [[math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side|Chapter 4. One Discriminant: The Reduction Atlas and the Decidable Side]] →
