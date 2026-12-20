---
title: "Chapter 7. Synthesis: One Diagonal, One Discriminant"
lang: en
translationOf: "math/Том Математика/15 Вычисления и граница финитизации/07 Синтез одна диагональ, один дискриминант.md"
sourceBlob: 2c6b9cf31d770796d46d5d52ab5153e5df07d53d
translated: 2026-12-16
status: draft
---

## One Boundary, Both Sides

The part has gone through six chapters but has described *one* thing: the finitization boundary made algorithmic. Let us take it in at one glance.

- **Is it possible?** (15.1, 15.3) The central cut: the bounded is an Element, decidable; the unbounded *as a universal recognition problem* is a role-limit. The negative side is held by *one diagonal*: negation has no fixed point, so there is no total decider (of halting, semantics, enumeration, complexity).
- **How to finitize?** (15.2, 15.4, 15.5) The positive side is held by a *terminating criterion*. Its pattern is the discriminant: the question of a rational root is reduced to a check of the square; for matrices of any size the same work is done by a search over divisors. The Chomsky ladder grades memory, fuel makes every run finite, and the type makes every typed program finite.
- **How much does it cost?** (15.6) On the positive side there remains the *price*—a metric of the finitized process; $\mathrm{P}$ vs $\mathrm{NP}$ is posed, not solved.

Not six topics but **one boundary under three angles**: whether, how, and at what cost. And it has two *master structures*—the diagonal and the terminating criterion—while price is the measure of distance within its positive side.

## The Capstone: Computation = the Finitization Boundary

All of this is assembled into *one* theorem. It has four parts:

- (1) *Element*: the run of a program with a budget of steps and the rationality of the spectrum of an integer matrix of any size are drawn by a terminating criterion;
- (2) *removing the budget*: a program halts if and only if it halts within *some* budget;
- (3) *role-limit*: among the programs of the language there is no halting decider, no decider of a nontrivial property of behavior, no complexity decider;
- (4) *the root*: the diagonal with negation is not a row of the table.

Both master structures stand in one statement: the terminating criterion in (1), the diagonal in (3) and (4), and (2) shows where the boundary between them runs. That is, “diagonal $\oplus$ terminating criterion—one boundary” is literally *one conjunction*, not a metaphor. The theorem carries no premises about the language: the language is defined, and the deciders it speaks of are programs of that same language.[^1]

This is the thesis of the part: *computation is the finitization boundary made algorithmic*—one arena carries both sides.

## The Map of Boundaries of the Part

Where exactly the honest tiers run—just as in the finales of the previous parts.

**0 axioms (dominant).** The diagonal side (halting, Rice, Cantor over Boolean predicates, Kolmogorov with the invariance of description length between decoders of the language, the self-interpreter, Kleene recursion, Post’s theorem ${}+{}$ the Lawvere root); Element decidability (bounded halting, the regular languages with Kleene’s theorem, the languages of noncontracting grammars, the discriminant atlas, the rational spectrum and the full factorization of the characteristic polynomial by Kronecker at any size, choice without AC); the strict four-rung Chomsky ladder; type safety, decidable Curry type inference, termination of typed programs, and fuel; the complexity framework and the polynomial equivalence of `WhileLanguage.v` with bit cost to single-tape Turing machines. Everything is machine-checked and 0-axiom.

**classic (L3)${}+{}$L4 — only one face.**  *The dichotomy of the completed continuum*—“at most countable or contains a perfect subset” (a separate, stronger layer; cf. Part IV). The contrast is the point: halting, Cantor-over-predicates, and the uncountability of the interval itself do *not* require classic—the Element side is constructive.

**Zero domain axioms.**  As in Part XIV: not a single subject-matter axiom. The logical price appears only in the layer of the completed continuum (Part IV), not in the computational core of XV.

**Honest non-results and horizons.** $\mathrm{P}$ vs $\mathrm{NP}$ is a posing, not a solution. Halting / Rice: *un*decidability is proved without premises for the programs of `WhileLanguage.v`; the classes of decidable and semi-decidable languages coincide for these programs and for single-tape Turing machines (`re_tm_iff_while`, `decidable_tm_iff_while`); for an arbitrary language undecidability stands under the premise of self-applicability. For the step count `runs` a single inclusion is proved—from the Turing machine to programs; the reverse one is a horizon. The invariance of description length is proved between decoders of the language; the transfer to other machines is a horizon. In the Chomsky ladder the automaton characterizations of the rungs remain a reading. The factorization of the characteristic polynomial goes by Kronecker’s method, by a finite search; a fast algorithm is not claimed. Complexity theory is an applied metric and is not retold.

## E/R/R Analysis of the Whole Part

**Rules (L5).** The boundary “terminates${}\Leftrightarrow{}$Element”; the diagonal (no fixed point ${}\Rightarrow$ no universal decider); the terminating criterion (its pattern is the quadratic discriminant); reduction ${}+{}$ fuel.

**Roles (L4).**  Element / role-limit are roles of computations (decidable / undecidable); the decider versus the diagonalizer; memory (control / stack / tape) is the role of a tier; the type is a role; price is a metric of the positive side.

**Elements (L1${}+{}$P4).** Finite computations, fuel runs, DFA runs and finite runs of a single-tape Turing machine, inferred types, Kronecker factorizations of characteristic polynomials, concrete programs / matrices / certificates. *Not* an element (role-limit): a total halting oracle, a $K$-oracle of complexity, a completed infinite reduction, an unbounded search.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| the cut “terminates${}\Leftrightarrow{}$Element”; diagonal; discriminant; fuel | the constitution of computability | Rule (L5) |
| Element / role-limit; decider / diagonalizer; memory; type; price | roles and metrics | Role (L4) |
| finite computations; runs; programs; matrices; certificates | finitely actual bearers | Element (L1${}+{}$P4) |

**P4 diagnostics.**  Uncomputability / nontermination is a role-limit (a process), not a completed object; “we have solved halting” would be a level confusion. Finitization is the systemic answer: do not solve the role-limit (that cannot be done) but take an Element approximation with a process parameter. This is what binds all six chapters into one boundary.

## Bridges

**To Part XVII (the discrete, probability, information).**  The Kolmogorov face (15.3) is a bridge to Shannon: information as a structural quantity, $K$ its model-relative, uncomputable limit. The dyadic / trit representation and counting estimates will continue the finitization line in the informational arena.

**To physics (quantum computation).**  The same Element / role-limit cut applies to quantum processes: a finite circuit depth is an Element, the idealized limit is a role-limit.

**To Part IV (uncountability).**  The ring closes: the uncountability of the interval is *the same* diagonal as halting and Cantor, and likewise without assumptions. This is *one diagonal pattern*; the classical layer (L3${}+{}$L4) begins in IV one step further—with the dichotomy of the completed continuum.

**To Part XIV (the category).**  Computation is the finitization kernel of the categorical metalanguage: limits-as-processes (P4) and decidability at a finite stage are its algorithmic face.

## What the Part Has Established

Part XV has given computation a home in our system. The thesis: *computation is the finitization boundary made algorithmic*. Two master structures—**one diagonal** (undecidability as a fixed point) and **one terminating criterion** (decidability as a finite check; its pattern is the discriminant)—the positive face of fuel and type safety, price as a metric; everything is assembled into one capstone and is 0-axiom, except for the honestly set-apart dichotomy of the completed continuum.

And the flagship of the part, worth taking away:

> **undecidability is one diagonal; decidability is one terminating criterion; and these are two sides
> of one finitization boundary.**

What is not proved is named honestly ($\mathrm{P}$ vs $\mathrm{NP}$, the reverse inclusion for the step count, the automaton characterizations of the rungs, the transfer of description length to other machines). The part is closed; next come Part XVI (function as process) and Part XVII, where the same boundary arises in the discrete, the probabilistic, and the informational.

---

[^1]: Machine-checked, **0 axioms**: `src/cs/ComputationBoundary.v` (2 `Qed`, `computation_boundary`)—the conjunction of (1) `bounded_run_element_drawn` and `rational_spectrum_element_drawn`; (2) `halts_iff_by`; (3) `no_program_decides_halting`, `no_program_decides_semantics`, `no_program_decides_complexity`; (4) `negated_diagonal_is_not_a_row`. The general form, where the self-negating witness stands as a premise, is `ComputationModel.computation_is_finitization_boundary`. In the second pass of the part the layer was supplemented with five axiom-free modules (528 `Qed`, 906 declarations, all closed by `Print Assumptions`): `src/cs/UniversalWhileAndInvariance.v` (47 `Qed`: the self-interpreter `Univ`, `smn_spec`, Kleene recursion, Post’s theorem, and the invariance of description length), `src/cs/TypeInferenceDecidable.v` (48 `Qed`: the completeness of Church checking and decidable Curry type inference for `ToS-Lang`), `src/cs/KleeneRegexChomskyFull.v` (163 `Qed`: the subset construction, Kleene’s theorem, and the strict four-rung Chomsky ladder), `src/cs/TuringWhileEquivalence.v` (156 `Qed`: the two-way polynomial equivalence of single-tape Turing machines and the bit-cost `WhileLanguage.v`), and `src/foundation/KroneckerCharPolyFactorization.v` (114 `Qed`: Gauss’s lemma, Kronecker’s algorithm, and the full factorization of the characteristic polynomial $\det(xI-A)$ over $ℚ$).

---

Part: [[15 Computation and the Finitization Boundary|Part XV. Computation and the Finitization Boundary]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/15 Computation and the Finitization Boundary/06 Complexity as the Price of Finitization|Chapter 6. Complexity as the Price of Finitization]] · [[math/Volume/16 Function as Process/01 Finitization Boundary at the Level of Functions|Chapter 1. The Finitization Boundary at the Level of Functions—Part XVI]] →
