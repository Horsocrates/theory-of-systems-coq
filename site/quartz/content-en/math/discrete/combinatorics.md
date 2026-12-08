---
title: "Combinatorics"
description: "Discrete Mathematics › Combinatorics: Counting as a process; The pigeonhole principle; Generating functions; The finite is an element, the infinite is a role-limit; Well-quasi-ordering (wqo)."
translationOf: "math/discrete/combinatorics.md"
status: "draft"
generatedBy: "math-topics"
---

<link rel="stylesheet" href="/math/db/assets/math-cards.css?v=ff19423258" data-mc-css>

A topic of the branch [[math/discrete/index|Discrete Mathematics]]: 5 subtopics. The text is assembled from sections of chapters 10.6, 17.1 and 18.4 of the volume; each section says where it comes from. The footnotes come with the sections: they name the formalization files and statements.

<nav class="mc-toc" data-mc-toc aria-label="Page sections"><div class="mc-toc-in"><a href="#counting-as-a-process" data-router-ignore data-no-popover="true">Counting as a process</a><a href="#the-pigeonhole-principle" data-router-ignore data-no-popover="true">The pigeonhole principle</a><a href="#generating-functions" data-router-ignore data-no-popover="true">Generating functions</a><a href="#the-finite-is-an-element-the-infinite-is-a-role-limit" data-router-ignore data-no-popover="true">The finite is an element, the infinite is a role-limit</a><a href="#well-quasi-ordering-wqo" data-router-ignore data-no-popover="true">Well-quasi-ordering (wqo)</a><a href="#err-analysis" data-router-ignore data-no-popover="true">E/R/R Analysis</a><a href="#formalization-of-the-topic" data-router-ignore data-no-popover="true">Formalization of the Topic</a></div></nav>

## Counting as a process

*From the volume — [chapter 17.1, this section](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md#counting-as-a-process>).*

The factorial, the binomial coefficients, and the numbers of combinations are *computable functions*, not “existing” quantities: processes that yield a finite result on a finite input[^1]. A permutation is taken here in the *computational mode*—as a *list without repetitions*; the list is primary, and the group (symmetric) structure appears later as an additional role-organization of these lists. “The set of permutations” is only a mode of considering the list. A combination is also a mode: one and the same finite carrier is counted now as ordered (a list), now as unordered (a multiset-role).

The basic identities confirm the process character of counting. Pascal’s identity is a *step of recursion* (the value of a row of the triangle through the previous one), and the sum of a row gives a power of two:

$$
\sum_{k} \binom{n}{k} = 2^{ n},
$$

and this is a *proved* equality, not an observation[^2]. The symmetry $\binom{n}{k}=\binom{n}{n-k}$ is the identity of *two ways* of counting one and the same thing—exactly operational divisibility: the quantity does not depend on which role (the chosen / the discarded) we count it by.

## The pigeonhole principle

### The Pigeonhole Principle—the Common Finite Engine

*From the volume — [chapter 17.1, this section](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md#the-pigeonhole-principlethe-common-finite-engine>).*

At the foundation of discrete mathematics lies one modest but universal engine—*the pigeonhole principle* (Dirichlet’s box principle): if $n+1$ objects are distributed among $n$ boxes, some box receives two. In our ontology it is *constructive*: on a finite carrier the coincidence is found *by enumeration*—a pure Element operation, without any recourse to infinity[^3].

What is essential is that this is *the same* engine that works in the pumping of automata and in the Chinese remainder theorem: one finite combinatorial principle manifesting itself in different domains. Its infinite relative (if infinitely many objects are distributed among finitely many boxes, some box holds infinitely many of them) lives already on the role-limit side—we will return to it in the flagship of the chapter.

**Formalization of the subtopic:** [[math/db/src/stdlib/CombinatoricsExt.v.md|CombinatoricsExt.v]]

## Generating functions

### Generating Functions as Processes

*From the volume — [chapter 17.1, this section](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md#generating-functions-as-processes>).*

A generating function is a bridge between counting and analysis, and in our ontology it is a *process*: a sequence of coefficients unfolded on demand, not a completed analytic object (exactly the “function as process” of Part XVI). The brightest example is the Catalan numbers.

The Catalan numbers admit a closed form through binomial coefficients,

$$
C_n = \binom{2n}{n} - \binom{2n}{n+1}
$$

(equivalent to the classical form $C_n = \tfrac{1}{n+1}\binom{2n}{n}$), giving $C_0,… = 1,1,2,5,14,42,132,…$—and this is *computed*, step by step[^4]. But deeper lies the *recurrence* as a process rule,

$$
C_{n+1} = \sum_{i=0}^{n} C_i   C_{n-i},
$$

which corresponds to the *formal* generating equation $C(x) = 1 + x C(x)^2$ (at the level of coefficient processes, not of an analytic equality) and is proved by the *first-return bijection* on Dyck paths—a structural argument, not a formulaic one[^5]. The Motzkin numbers obtain their closed form by the same device[^6].

The lesson is a process one: a generating function does not “exist” somewhere as a whole—it *generates* its coefficients by a rule, and a combinatorial identity is a proved property of this rule, not a coincidence of ready series.

**Formalization of the subtopic:** [[math/db/src/stdlib/CombinatoricsExt.v.md|CombinatoricsExt.v]]

## The finite is an element, the infinite is a role-limit

### The Flagship: The Finite Is an Element, the Infinite a Role-Limit

*From the volume — [chapter 17.1, this section](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md#the-flagship-the-finite-is-an-element-the-infinite-a-role-limit>).*

The finitization boundary in combinatorics is seen most sharply in Ramsey theory. The Ramsey number $R(3,3)$ is the least $N$ for which every two-coloring of the edges of the complete graph on $N$ vertices contains a monochromatic triangle.

**$R(3,3)=6$—and this is an Element.** The upper bound is proved *by enumeration*: checking *all* colorings of the $15$ edges of the complete graph on six vertices reveals that a monochromatic triangle *always* arises[^7]. The lower bound is a *witness*: a coloring of the pentagon (the five-vertex cycle) without a monochromatic triangle[^8]. Together they give $R(3,3)=6$—*decidably*, without any completed infinity.

*Finite Ramsey theory is an Element: the number $R(3,3)$ is found by enumeration, on the side of the terminating process.*

**Infinite Ramsey theory is a role-limit.** The infinite Ramsey theorem (in every two-coloring of the infinite complete graph there is an infinite monochromatic subset) requires surveying a *completed* infinite object and is proved through Kőnig’s lemma / compactness—the role-limit side[^9]. Formally, the infinite Ramsey theorem itself is *not* proved here—the classification is fixed: the finite version is an Element (exhaustive search and a witness), the infinite one requires the limit / compactness tier. And here the pigeonhole principle is at work again—but its *infinite* version, which is what carries counting across the boundary.

*One and the same Ramsey theory is cut by the finitization boundary: the finite number $R(3,3)$ is enumerable (Element), the infinite analogue is a role-limit. One engine (the pigeonhole principle), two sides.*

## Well-quasi-ordering (wqo)

### The Base Rung: Over $ℕ$ There Is No Bad Sequence

*From the volume — [chapter 18.4, this section](<math/Volume/18 Process Hierarchy/04 Well Ordering as Process over the Decidable.md#the-base-rung-over-ℕ-there-is-no-bad-sequence>).*

The purest case is $ℕ$ with the usual order. Here well-quasi-ordering needs no choice and no tower whatsoever: it *is* well-foundedness.

Suppose a sequence $f:ℕ\toℕ$ is “bad”—not a single good pair, that is, for all $i<j$ we have $f(i)>f(j)$. Then $f$ strictly decreases: $f(0)>f(1)>\cdots$. But a strictly decreasing process on $ℕ$ must *terminate*—it cannot descend below zero. Hence there *is no* bad sequence[^10].

*“A minimal bad sequence is impossible over $ℕ$” is not an appeal to a completed tower but a **terminating descent**: that very P4 process.*

What classical mathematics sees as a subtle set-theoretic theorem is, on the base rung, simply the absence of an infinite descent—the Element side of the finitization boundary.

### Closure: An $ℕ$-Measure Gives wqo as a Process

*From the volume — [chapter 18.4, this section](<math/Volume/18 Process Hierarchy/04 Well Ordering as Process over the Decidable.md#closure-an-ℕ-measure-gives-wqo-as-a-process>).*

From the base rung we climb higher—but as a process, not as an object. *Measurability in $ℕ$* suffices: if a structure has a monotone measure $h$ with values in $ℕ$ that *reflects* the order ($h(a)\le h(b)$ implies $a\preceq b$), then the structure is automatically well-quasi-ordered. The good pair is found by the same descent in $ℕ$: we apply the well-quasi-ordering of $ℕ$ to the measured sequence $h\circ f$ and carry the pair back[^11].

This is exactly the device by which the foundations obtain wqo for trees of bounded depth: the number of descendants serves as their measure, and the descent in $ℕ$ does the rest. The decidable, $ℕ$-measurable part of the “high” theorem *is reached—and reached as a process*, not as a completed object.

### The Method: Minimal Bad Choice Is a Process over the Decidable

*From the volume — [chapter 18.4, this section](<math/Volume/18 Process Hierarchy/04 Well Ordering as Process over the Decidable.md#the-method-minimal-bad-choice-is-a-process-over-the-decidable>).*

What remains is the main thing—the Nash-Williams *method* itself, that very dependent choice for which classical mathematics needs an axiom. Let us show that over a *decidable* order it is a process.

Let the admissible continuation at each step be determined by a *decidable* condition, and let at least one continuation always exist. Then a *deterministic step* is defined: take the *least* admissible continuation. Its trajectory is the required chain—and it is built *without* Dependent Choice: the rule “the least admissible” makes each step unambiguous, and the chain *canonical* and *unique*[^12].

*The choice for which classical mathematics needs an axiom is, over a decidable order, *not* a choice but a rule: “the least admissible successor.” The chain is one, and it is a process.*

The boundary is honest: *drop* the decidability or the witnessability of the continuations, and the step ceases to be unambiguous, and then genuine Dependent Choice (or the Law of Excluded Middle) is needed. Over the decidable lies the Element side; over the undecidable, the role-limit. It is the same finitization boundary, now running through the *method*.

### What Else Is Provable without Choice: wqo and Finite Determinacy

*From the volume — [chapter 10.6, this section](<math/Volume/10 Set Theory without the Axiom of Choice/06 Synthesis What Is Provable without Choice and Map of Boundaries.md#what-else-is-provable-without-choice-wqo-and-finite-determinacy>).*

Besides the core (countability, the diagonal, Schröder–Bernstein, Cantor), the `settheory/` cluster carries out some “higher” results without choice as well. *Higman’s lemma*: lists over a finite alphabet form a well-quasi-ordering (wqo)—proved for concrete alphabets (one-letter, Boolean, $ℕ$) with Dickson’s lemma at the base.[^13] *Kruskal’s theorem*: finite trees are wqo under homeomorphic embedding—proved for concrete families (chains, forks, growing sequences, trees of depth $\le 1$).[^14] *Cantor–Bendixson*: the derivative of a closed set as a process; the $\omega$-limit is the perfect kernel.[^15] And the *determinacy of finite games* (Zermelo, 1913): every finite game is determined.[^16]

The honest measure is the same everywhere. These results are classically considered “high” (the full Kruskal theorem has great ordinal strength); ToS carries out their *constructive cores for concrete families* without choice—but *not* in full generality. This is what leads to the map of boundaries.

*Without choice, the wqo results (Higman, Kruskal—for concrete families) and finite (Zermelo) determinacy are provable too. These are the constructive cores of “high” theorems, not their full generality.*

**Formalization of the subtopic:** [[math/db/src/cs/CountableDependentChoiceFree.v.md|CountableDependentChoiceFree.v]] · [[math/db/src/foundation/FiniteGameDeterminacy.v.md|FiniteGameDeterminacy.v]] · [[math/db/src/foundation/WqoProcessDecidable.v.md|WqoProcessDecidable.v]] · [[math/db/src/settheory/BorelDeterminacy.v.md|BorelDeterminacy.v]] · [[math/db/src/settheory/CantorBendixsonFull.v.md|CantorBendixsonFull.v]] · [[math/db/src/settheory/FiniteTreeEmbedding.v.md|FiniteTreeEmbedding.v]] · [[math/db/src/settheory/HigmanLemma.v.md|HigmanLemma.v]] · [[math/db/src/settheory/KruskalFull.v.md|KruskalFull.v]] · [[math/db/src/settheory/KruskalTree.v.md|KruskalTree.v]] · [[math/db/src/settheory/ZermeloDeterminacy.v.md|ZermeloDeterminacy.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

## E/R/R Analysis

The E/R/R analysis of chapters 17.1 and 18.4: this is their home topic — its subtopics take up most of the chapter.

### E/R/R Analysis: Combinatorics as a System (chapter 17.1)

*From the volume — [chapter 17.1, this section](<math/Volume/17 Discrete Mathematics Probability Information/01 Combinatorics Process Counting.md#err-analysis-combinatorics-as-a-system>).*

Let us analyze combinatorics by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rules are the rules of counting: the product of independent choices, the sum of incompatible ones, Pascal’s recursion, the Catalan recurrence $C_{n+1}=\sum C_i C_{n-i}$. Above them stands the common finite engine, the pigeonhole principle. These rules stand one level above the counted objects and give the quantities.

**Roles (L4).** Quantity is a *role-measure* of a finite carrier. “The set of combinations” and “the set of permutations” are *modes* (different roles) of one list, not different objects (operational divisibility). The generating function plays the role of a *process-thread* that generates the coefficients; on the infinite side counting plays the role of a *limit* (infinite Ramsey).

**Elements (L1 + P4).** The bearers are finite lists: permutations (lists without repetitions), edge colorings, lattice paths. Under P4 it is precisely they that are actual; “the set of all colorings” of a finite graph is finite and enumerable (Element), whereas the infinite complete graph is a role-limit, not a completed object.

**Well-formedness check.** The rules of counting are Rules; quantity-as-measure and the modes are Roles; finite lists are Elements; there are no overlaps. There is no self-application: the rule of counting stands above the lists and is not one of them.

**What the analysis yields.** It shows why discrete mathematics fits so comfortably into P4: its bearers are *finite* and *enumerable* by construction, and quantity is the value of a process, not a property of a completed set. And it names its only boundary: the passage to the *completed* infinite (infinite Ramsey, the infinite pigeonhole principle) is the role-limit side—exactly the same finitization boundary that the whole volume carries, not an exclusion.

Counting is in place; in the next chapter the same finite structures acquire edges—we pass to graph theory: connectivity, cycles, and discrete curvature, still on the 0-axiom Element side.

### E/R/R Analysis: The wqo Ascent as a System (chapter 18.4)

*From the volume — [chapter 18.4, this section](<math/Volume/18 Process Hierarchy/04 Well Ordering as Process over the Decidable.md#err-analysis-the-wqo-ascent-as-a-system>).*

The analysis by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is *well-founded descent*: on $ℕ$ a strictly decreasing process terminates, so there is no bad sequence. Adjoining it are the rule of transfer (a monotone $ℕ$-measure transfers wqo to a measurable structure) and the rule of choice-as-step (the *least admissible successor* over a decidable order—in place of Dependent Choice).

**Roles (L4).** The good pair plays the role of the *witness of wqo*. The least successor is a role *assigned by a rule*, not by free choice. The $ℕ$-measure has the role of the spine of the rung, along which the descent runs.

**Elements (L1 + P4).** The bearers are the terms of the sequence $f:ℕ\to(\cdots)$ and the values of the measure in $ℕ$. Under P4 the finite segments of the descent are actual; the good pair is a finitely actual witness, not the limit of a ready tower.

**Well-formedness check.** Descent, transfer, and choice-as-step are Rules; the witness-pair, the least successor, and the $ℕ$-measure are Roles; the terms and values are Elements; there are no overlaps. There is no self-application: the rule of choice stands above the chain and is not a term of it.

**What the analysis yields.** It shows that “is the axiom of Choice needed for wqo?” is formulated too coarsely. Over the decidable it is not: both the theorem (wqo is transferred by an $ℕ$-measure) and the method (minimal bad choice) are processes. The completed tower and Dependent Choice were packaging; what remains necessary is only what lies over the *undecidable*—an honest horizon.

Two “walls”—determinacy and wqo—have been rolled back by one device: the bottom is reached as a process, nonconstructivity is localized, the height is declared a horizon. In the concluding chapter we will tie all the stages into one hierarchy and see what stitches them into a single process ascent.

## Formalization of the Topic

12 files: cited by the sections of the topic, plus the common files of its chapters. Descriptions and audit marks are in the [[math/db/combinatorics|formalization database]].

[[math/db/src/cs/CountableDependentChoiceFree.v.md|CountableDependentChoiceFree.v]] · [[math/db/src/foundation/FiniteGameDeterminacy.v.md|FiniteGameDeterminacy.v]] · [[math/db/src/foundation/WqoProcessDecidable.v.md|WqoProcessDecidable.v]] · [[math/db/src/settheory/BorelDeterminacy.v.md|BorelDeterminacy.v]] · [[math/db/src/settheory/CantorBendixsonFull.v.md|CantorBendixsonFull.v]] · [[math/db/src/settheory/FiniteTreeEmbedding.v.md|FiniteTreeEmbedding.v]] · [[math/db/src/settheory/HigmanLemma.v.md|HigmanLemma.v]] · [[math/db/src/settheory/KruskalFull.v.md|KruskalFull.v]] · [[math/db/src/settheory/KruskalTree.v.md|KruskalTree.v]] · [[math/db/src/settheory/ZermeloDeterminacy.v.md|ZermeloDeterminacy.v]] · [[math/db/src/stdlib/CombinatoricsExt.v.md|CombinatoricsExt.v]] · [[math/db/src/ToS_Axioms.v.md|ToS_Axioms.v]]

<script src="/math/db/assets/math-cards.js?v=e361d79dfb" data-mc-boot></script>

---

[^1]: The factorial, the binomial coefficients, and Pascal’s identity are formalized as computable functions with proved recurrence properties; machine-checked, 0 axioms.
[^2]: `row_sum_pow2`: the sum of the $n$-th row of Pascal’s triangle equals $2^n$; `binomial_sym`: $\binom{n}{k}=\binom{n}{n-k}$. Machine-checked, 0 axioms.
[^3]: `finite_pigeonhole_engine` (in `CombinatoricsExt`); the same finite engine as the pumping lemma for regular languages (Part XV) and the Chinese remainder theorem (Part XIII). Machine-checked, 0 axioms.
[^4]: `catalan` (in `CombinatoricsExt`) with the concrete values `catalan_0..6` ($1,1,2,5,14,42,132$); zero-indexing is a technical convention of Rocq. Machine-checked, 0 axioms.
[^5]: The recurrence $C_{n+1}=\sum C_i C_{n-i}$ is proved via the “first-return” bijection on lattice paths; André’s reflection gives an independent cross-verification of the closed form. Machine-checked, 0 axioms.
[^6]: $M_n=\sum_k \binom{n}{2k}C_k$ is obtained by F-extraction with a binomial transform and the collapse of the odd terms; machine-checked, 0 axioms.
[^7]: `enum_forces_triangle`: `forallb mono15 (all_vectors 15) = true`—all $2^{15}$ colorings are checked by `vm_compute`; hence `R33_upper`: every coloring yields a triangle. A pure Element operation: decidable by finite exhaustive search, 0 axioms.
[^8]: `R33_lower`: `hasmono5 c5 = false`—an explicit coloring $c_5$ of the pentagon without a monochromatic triangle. Together with the upper bound: `ramsey_3_3` ($R(3,3)=6$) and `ramsey_decidable`.
[^9]: `ramsey_boundary` fixes the cut: finite Ramsey is decidable by enumeration (Element), infinite Ramsey is a role-limit (via König). Machine-checked, 0 axioms: what is asserted is the *cut*, not the infinite theorem.
[^10]: `no_bad_seq_nat`: over ℕ there exists no bad sequence. A direct consequence of `wqo_nat_le`, proved by well-founded descent on $f(0)$. 0 axioms.
[^11]: `wqo_pullback_nat`: a monotone ℕ-measure that reflects the order implies wqo. The good pair is the image of the pair found by the descent `wqo_nat_le`. 0 axioms.
[^12]: `minimal_selection_is_process`: over a decidable total relation the least-successor trajectory is a chain, and each step is minimal—deterministically, without Dependent Choice. It relies on `CountableDependentChoiceFree`. 0 axioms.
[^13]: `HigmanLemma.v`: `is_wqo`, `wqo_nat_le`, `dickson_pair`, `higman_unit`, with the outcome `higman_synthesis`. 15 Qed, uses `classic` (L3).
[^14]: `KruskalFull.v`/`KruskalTree.v`: `chain_wqo`, `fork_wqo`, `growing_wqo`, `depth1_wqo`, with the outcome `L5_from_kruskal`. 15 Qed, 0 new axioms.
[^15]: `CantorBendixsonFull.v`: `CB_deriv` (removal of isolated points), `CB_omega` (the $\omega$-limit); a perfect-or-empty kernel, finite sets are scattered. 20 Qed, 0 axioms.
[^16]: `BorelDeterminacy.v`: `weak_determinacy`, `zero_game_determined`. 15 Qed, 1 axiom (`classic`). NB: contrary to the file name, what is proved is precisely *finite* (Zermelo) determinacy, *not* Borel (Martin) determinacy.
