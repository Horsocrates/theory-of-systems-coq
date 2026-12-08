---
title: "Register of Results"
description: "Selected results of the formalization: what is obtained, in which part of the volume it is set out, and which files it rests on."
translationOf: "math/results.md"
generatedBy: "math-cards"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

Results selected from the HIGHLIGHTS records — the project’s log of results — and checked for the site. Each carries the part of the volume where it is set out and the cards of the formalization files it rests on; the stars of a file give its uniqueness per the analytic database (preliminary until the card’s audit). The number H is the number of the record in the log.

<details class="mc-uq-scale"><summary>How to read the rating</summary><ul><li><span class="mc-stars" role="img" aria-label="5 of 5"><span class="mc-s-on">★★★★★</span></span> — flagship: the root or mainstay of a distinctive line of the project</li><li><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span> — known parts brought into a new whole; a load-bearing foundation or a bridge between areas</li><li><span class="mc-stars" role="img" aria-label="3 of 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span> — a known result read in the E/R/R structure, through element and role-limit</li><li><span class="mc-stars" role="img" aria-label="2 of 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span> — an unusual formalization of standard content</li><li><span class="mc-stars" role="img" aria-label="1 of 5"><span class="mc-s-on">★</span><span class="mc-s-off">★★★★</span></span> — standard content, clearly set out; examples</li><li><span class="mc-uq0">no stars</span> — service files of the build (infrastructure)</li></ul><p>The word next to the stars names the kind of novelty: exposition, methods, new framing, synthesis, synthesis and observation. The rating comes from the project’s analytic database; the card’s audit confirms or corrects it and writes in this section what in the file is new and what is taken from the classics.</p></details>

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#foundations-without-zfc" data-router-ignore data-no-popover="true">Foundations without ZFC</a><a href="#decidable-boundaries" data-router-ignore data-no-popover="true">Decidable boundaries</a><a href="#algebra-fields-galois" data-router-ignore data-no-popover="true">Algebra, fields, Galois</a><a href="#analysis-and-number-theory" data-router-ignore data-no-popover="true">Analysis and number theory</a><a href="#discrete-mathematics-and-combinatorics" data-router-ignore data-no-popover="true">Discrete mathematics and combinatorics</a></div></nav>

## Foundations without ZFC

<h3 class="mc-res-h" id="h68"><span class="mc-res-n">H68</span> Finite Actuality and Order—mathematics without the axioms of ZFC</h3>

The least choice by Order is given in the model as the μ-operator of computability theory; over decidable structures, by the thesis of the volume, it carries, together with Finite Actuality, the classical body of these structures—without the Axiom of Choice and without completed infinity.

**Part of the volume:** [[10 Set Theory without the Axiom of Choice|Part X]]

**Formalization files:** [[math/db/src/cs/MuRecursion.v.md|MuRecursion.v]] <span class="mc-uq-cell" title="Uniqueness: 2 of 5 · methods"><span class="mc-stars" role="img" aria-label="2 of 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span>

<h3 class="mc-res-h" id="h49"><span class="mc-res-n">H49</span> Choice by Order without the Axiom of Choice</h3>

The roles “first,” “least,” and “point of maximum” are given by Order; for decidable families over ℕ the whole ladder passes without the Axiom of Choice—finite choice, countable, dependent, and the path given by Kőnig’s lemma, when the test for an infinite branch is decidable.

**Part of the volume:** [[10 Set Theory without the Axiom of Choice|Part X]]

**Formalization files:** [[math/db/src/cs/DecidableSelection.v.md|DecidableSelection.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/CountableSelectionFree.v.md|CountableSelectionFree.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/CountableDependentChoiceFree.v.md|CountableDependentChoiceFree.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/DecidableKonig.v.md|DecidableKonig.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/SelectionWithoutChoiceSynthesis.v.md|SelectionWithoutChoiceSynthesis.v]] <span class="mc-uq-cell" title="Uniqueness: 5 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="5 of 5"><span class="mc-s-on">★★★★★</span></span></span>

## Decidable boundaries

<h3 class="mc-res-h" id="h41"><span class="mc-res-n">H41</span> For the square root of a rational number the boundary is computable over ℚ</h3>

A complete procedure (soundness and completeness) decides whether the number is the square of a rational number; irrationality is *derived* from its answer (for example, √(1/2) ∉ ℚ).

**Part of the volume:** [[15 Computation and the Finitization Boundary|Part XV]]

**Formalization files:** [[math/db/src/foundation/DecidableBoundary.v.md|DecidableBoundary.v]] <span class="mc-uq-cell" title="Uniqueness: 3 of 5 · new framing"><span class="mc-stars" role="img" aria-label="3 of 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/foundation/DecidableBoundaryQ.v.md|DecidableBoundaryQ.v]] <span class="mc-uq-cell" title="Uniqueness: 3 of 5 · new framing"><span class="mc-stars" role="img" aria-label="3 of 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span>

<h3 class="mc-res-h" id="h1"><span class="mc-res-n">H1</span> One diagonal</h3>

The halting problem, Rice’s theorem, and Cantor’s uncountability are one and the same diagonal construction at the boundary of levels; the uncomputability of Kolmogorov complexity is a kindred argument on the pattern of Berry’s paradox.

**Part of the volume:** [[15 Computation and the Finitization Boundary|Part XV]]

**Formalization files:** [[math/db/src/cs/ComputationModel.v.md|ComputationModel.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/KolmogorovRoleLimit.v.md|KolmogorovRoleLimit.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/cs/RiceRoleLimit.v.md|RiceRoleLimit.v]] <span class="mc-uq-cell" title="Uniqueness: 3 of 5 · new framing"><span class="mc-stars" role="img" aria-label="3 of 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span>

<h3 class="mc-res-h" id="h1-2"><span class="mc-res-n">H1</span> The uncountability of [0,1], the extreme value and intermediate value theorems—without the axioms of infinity and choice</h3>

Uncountability and the intermediate value are proved without assumptions, the extreme value with the excluded middle; no enumeration exhausts the continuum, and analysis rests on processes over ℚ.

**Part of the volume:** [[05 Topology and Analysis of Processes|Part V]]

**Formalization files:** [[math/db/src/ShrinkingIntervals_ERR.v.md|ShrinkingIntervals_ERR.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/IVT_ERR.v.md|IVT_ERR.v]] <span class="mc-uq-cell" title="Uniqueness: 2 of 5 · methods"><span class="mc-stars" role="img" aria-label="2 of 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/EVT_idx.v.md|EVT_idx.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span>

## Algebra, fields, Galois

<h3 class="mc-res-h" id="h12"><span class="mc-res-n">H12</span> The Galois correspondence for ℚ[√2, √3]</h3>

Four explicit automorphisms form the group V₄, √3 ∉ ℚ[√2] (hence the degree of the extension is 4); the algebraic closure of ℚ is an ascending process with no maximal rung.

**Part of the volume:** [[11 Algebra Fields Galois|Part XI]]

**Formalization files:** [[math/db/src/algebra/GaloisQ23.v.md|GaloisQ23.v]] <span class="mc-uq-cell" title="Uniqueness: 5 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="5 of 5"><span class="mc-s-on">★★★★★</span></span></span> · [[math/db/src/algebra/GaloisDegreeQ23.v.md|GaloisDegreeQ23.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/algebra/IndependenceQ23.v.md|IndependenceQ23.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/algebra/SplittingFieldQ23.v.md|SplittingFieldQ23.v]] <span class="mc-uq-cell" title="Uniqueness: 3 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="3 of 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/algebra/FiniteFieldFp.v.md|FiniteFieldFp.v]] <span class="mc-uq-cell" title="Uniqueness: 2 of 5 · methods"><span class="mc-stars" role="img" aria-label="2 of 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/algebra/RationalRootTest.v.md|RationalRootTest.v]] <span class="mc-uq-cell" title="Uniqueness: 3 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="3 of 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/algebra/SolvableGroup.v.md|SolvableGroup.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/algebra/AlgebraicClosureProcess.v.md|AlgebraicClosureProcess.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span>

**Folders:** <a href="math/db/src/algebra/"><span>src/algebra</span></a>

## Analysis and number theory

<h3 class="mc-res-h" id="h73"><span class="mc-res-n">H73</span> The zeta function is a process</h3>

Partial sums are a Cauchy process, analytic continuation a new process; the Euler product is the analytic expression of the uniqueness of prime factorization; the Riemann Hypothesis is the statement that every nontrivial zero is a fixed point of the reflection s ↦ 1 − s̄: a research line of the volume, not a solution.

**Part of the volume:** [[13 Zeta Function and Number Theory|Part XIII]]

**Formalization files:** [[math/db/src/zeta/ZetaProcess.v.md|ZetaProcess.v]] <span class="mc-uq-cell" title="Uniqueness: 2 of 5 · new framing"><span class="mc-stars" role="img" aria-label="2 of 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/zeta/EulerProduct.v.md|EulerProduct.v]] <span class="mc-uq-cell" title="Uniqueness: 1 of 5 · exposition"><span class="mc-stars" role="img" aria-label="1 of 5"><span class="mc-s-on">★</span><span class="mc-s-off">★★★★</span></span></span>

**Folders:** <a href="math/db/src/zeta/"><span>src/zeta</span></a>

<h3 class="mc-res-h" id="h74"><span class="mc-res-n">H74</span> Nonstandard analysis over processes</h3>

Berkeley’s paradox is not formed: δ is a process, “o = 0” is a shadow; and a zero divisor in the ring of germs of sequences (modulo the Fréchet filter) is the trace of a missing ultrafilter.

**Part of the volume:** [[19 Nonstandard Analysis over Processes|Part XIX]]

**Formalization files:** [[math/db/src/nonstandard/GermInfinitesimal.v.md|GermInfinitesimal.v]] <span class="mc-uq-cell" title="Uniqueness: 3 of 5 · new framing"><span class="mc-stars" role="img" aria-label="3 of 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/nonstandard/StandardPart.v.md|StandardPart.v]] <span class="mc-uq-cell" title="Uniqueness: 3 of 5 · new framing"><span class="mc-stars" role="img" aria-label="3 of 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span> · [[math/db/src/nonstandard/UltrafilterRoleLimit.v.md|UltrafilterRoleLimit.v]] <span class="mc-uq-cell" title="Uniqueness: 4 of 5 · synthesis and observation"><span class="mc-stars" role="img" aria-label="4 of 5"><span class="mc-s-on">★★★★</span><span class="mc-s-off">★</span></span></span> · [[math/db/src/nonstandard/DerivativeViaInfinitesimal.v.md|DerivativeViaInfinitesimal.v]] <span class="mc-uq-cell" title="Uniqueness: 3 of 5 · new framing"><span class="mc-stars" role="img" aria-label="3 of 5"><span class="mc-s-on">★★★</span><span class="mc-s-off">★★</span></span></span>

**Folders:** <a href="math/db/src/nonstandard/"><span>src/nonstandard</span></a>

## Discrete mathematics and combinatorics

<h3 class="mc-res-h" id="h61"><span class="mc-res-n">H61</span> Catalan numbers—three independent derivations</h3>

The formula and the recurrence are obtained constructively in three ways—the cycle lemma (Dvoretzky and Motzkin, 1947), the reflection principle (Aebly and Mirimanoff, 1923; traditionally attributed to André), and decomposition by first return—and checked against one another by machine.

**Part of the volume:** [[17 Discrete Mathematics Probability Information|Part XVII]]

**Formalization files:** [[math/db/src/Catalan.v.md|Catalan.v]] <span class="mc-uq-cell" title="Uniqueness: 2 of 5 · methods"><span class="mc-stars" role="img" aria-label="2 of 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/Catalan_recurrence.v.md|Catalan_recurrence.v]] <span class="mc-uq-cell" title="Uniqueness: 2 of 5 · methods"><span class="mc-stars" role="img" aria-label="2 of 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span> · [[math/db/src/Andre_reflection.v.md|Andre_reflection.v]] <span class="mc-uq-cell" title="Uniqueness: 2 of 5 · methods"><span class="mc-stars" role="img" aria-label="2 of 5"><span class="mc-s-on">★★</span><span class="mc-s-off">★★★</span></span></span>

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>
