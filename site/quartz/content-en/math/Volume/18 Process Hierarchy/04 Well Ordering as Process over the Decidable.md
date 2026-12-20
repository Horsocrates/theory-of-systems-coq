---
title: "Chapter 4. Well-Quasi-Ordering as a Process over the Decidable"
lang: en
translationOf: "math/Том Математика/18 Процессная иерархия/04 Вполне-упорядоченность как процесс над разрешимым.md"
sourceBlob: 21b85a4f59622eb4e5af9576c7c9be66d3d062f7
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 3 rolled back one “wall”—determinacy. The same technique applies to the second: to the *minimal bad sequence*, the engine of Kruskal’s tree embedding theorem.

Recall the classical construction of Nash-Williams. To prove that a certain quasi-ordering is a *well-quasi-ordering* (wqo)—that is, that every infinite sequence contains a “good pair” $i<j$ with $f(i)\preceq f(j)$—one assumes the contrary (there is a “bad” sequence without good pairs) and builds a *minimal* bad sequence, choosing at each step the least bad continuation. This choice is *dependent*, and for it classical mathematics needs the axiom of Dependent Choice, stretching along a completed tower; the full Kruskal theorem has real proof-theoretic strength. Again a “wall.”

The thesis of the chapter is the same rollback: the well-quasi-ordering of $ℕ$ is a *terminating process*, and the Nash-Williams method is a *rule*; choice is not needed in it, and what has a price is the question that the rule poses at each step.

*Where this question is decided, the minimal bad sequence is not an axiom but a deterministic least-continuation process; and the wqo $ℕ$ itself is a well-founded descent, already a process.*

## What the Chapter Establishes and What It Does Not

*Proved exactly and without axioms*: over ℕ there is no bad sequence, and a good pair stands no further than a known stage; every structure with an ℕ-measure that reflects the order is a wqo; the minimal bad sequence is built by the least continuation, without Dependent Choice, when a rule answers the question of the step[^1]. The price is measured as well: the question “does the sequence have a good pair” over decidable orders is exactly LPO, and an answer to the question of the step gives WLPO.

*Proved outside this chapter, at the price of L3*: the *full* Kruskal theorem for arbitrary finite trees (`kruskal_full`, file `settheory/KruskalTheorem.v`). It relies on Higman’s lemma over arbitrary wqo alphabets (`higman_rule`) and on a general minimal bad sequence along the structure of the tree; in the proof such a sequence is a rule over finite beginnings, and in place of Dependent Choice stands a single fixed order on trees (L5). Closed without axioms are the *ℕ-measurable part* (including trees of depth at most one via the number of descendants), tuples of $d$ numbers (Dickson’s lemma), words over a finite alphabet and over every decidable order in which a good pair is found by an inductive witness (Higman’s lemma), and trees of every given depth (Kruskal’s theorem under a depth bound); what remains a *horizon* is the form of the full theorem—without a bound on depth—without axioms. The least-successor device itself is standard; our contribution is to separate, in the method, the rule from the question and to name the price of the question.

## The Base Rung: Over $ℕ$ There Is No Bad Sequence

The purest case is $ℕ$ with the usual order. Here well-quasi-ordering needs no choice and no tower whatsoever: it *is* well-foundedness.

Suppose a sequence $f:ℕ\toℕ$ is “bad”—not a single good pair, that is, for all $i<j$ we have $f(i)>f(j)$. Then $f$ strictly decreases: $f(0)>f(1)>\cdots$. But a strictly decreasing process on $ℕ$ must *terminate*—it cannot descend below zero. Hence there *is no* bad sequence[^2]. The stage is known as well: adjacent places $i$, $i+1$ with $f(i)\le f(i+1)$ are found already for $i\le f(0)$[^5].

*“A minimal bad sequence is impossible over $ℕ$” is not an appeal to a completed tower but a **terminating descent**: that very P4 process.*

What classical mathematics sees as a subtle set-theoretic theorem is, on the base rung, simply the absence of an infinite descent—the Element side of the finitization boundary.

## Closure: An $ℕ$-Measure Gives wqo as a Process

From the base rung we climb higher—but as a process, not as an object. *Measurability in $ℕ$* suffices: if a structure has a measure $h$ with values in $ℕ$ that *reflects* the order ($h(a)\le h(b)$ implies $a\preceq b$), then the structure is automatically well-quasi-ordered. The good pair is found by the same descent in $ℕ$: we apply the well-quasi-ordering of $ℕ$ to the measured sequence $h\circ f$ and carry the pair back[^3].

This is exactly the device by which the foundations obtain wqo for trees of depth at most one: the number of descendants serves as their measure, and the descent in $ℕ$ does the rest[^6]. The $ℕ$-measurable part of the “high” theorem *is reached—and reached as a process*, not as a completed object.

The boundary of the device is seen at once: a measure that reflects the order makes *any* two elements comparable. An order with incomparable elements—already pairs of numbers compared in both coordinates—cannot be taken by any such measure[^7]. Its well-quasi-ordering is proved by another path, and also without axioms: for tuples of $d$ numbers this is Dickson’s lemma, for words over a finite alphabet, Higman’s lemma[^8].

## The Method: Minimal Bad Choice Is a Process over the Decidable

What remains is the main thing—the Nash-Williams *method* itself, that very dependent choice for which classical mathematics needs an axiom. Let us show that choice is not needed in it, and name what is needed.

At each step the method poses a single question: *does the given finite beginning extend to a bad sequence?* Let a rule answer it. Then a *deterministic step* is defined: take the *least* number with which the beginning still extends. The trajectory of this step is a bad sequence, and it is minimal: no bad sequence with the same beginning takes a smaller number at the next place[^4]. There is no Dependent Choice here: the rule “the least admissible” makes each step unambiguous, and the minimal bad sequence *unique*[^9].

*The choice for which classical mathematics needs an axiom is not a choice but a rule: “the least admissible continuation.” There is a single chain, and it is a process.*

Where, then, is the price? In the question itself. The decidability of the *order* decides every finite stretch of the sequence. The question about the *whole* sequence—“does it have a good pair, or is it bad”—is equivalent over decidable orders to LPO: this is again the question of storey 1[^10]. And an answer to the question of the step for all decidable orders gives WLPO, already when the beginning is empty; more than that, it gives LPO and the rungs of depth 2 and 3 from Chapter 2. The exact price is found for a single case: when the next term is taken from a finite list of candidates, the question of the step costs exactly WLPO. Without this restriction lower bounds are proved, and the exact price remains a horizon[^11]. The same finitization boundary now runs through the *method*: its rule is on the Element side, its condition on the role-limit side.

## E/R/R Analysis: The wqo Ascent as a System

The analysis by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is *well-founded descent*: on $ℕ$ a strictly decreasing process terminates, so there is no bad sequence. Adjoining it are the rule of transfer (an $ℕ$-measure that reflects the order transfers wqo to a measurable structure) and the rule of choice-as-step (the *least admissible continuation*—in place of Dependent Choice).

**Roles (L4).** The good pair plays the role of the *witness of wqo*. The least successor is a role *assigned by a rule*, not by free choice. The $ℕ$-measure has the role of the spine of the rung, along which the descent runs.

**Elements (L1 + P4).** The bearers are the terms of the sequence $f:ℕ\to(\cdots)$ and the values of the measure in $ℕ$. Under P4 the finite segments of the descent are actual; the good pair is a finitely actual witness, not the limit of a ready tower.

**Well-formedness check.** Descent, transfer, and choice-as-step are Rules; the witness-pair, the least successor, and the $ℕ$-measure are Roles; the terms and values are Elements; there are no overlaps. There is no self-application: the rule of choice stands above the chain and is not a term of it.

**What the analysis yields.** It shows that “is the axiom of Choice needed for wqo?” is formulated too coarsely. Choice itself is not needed: the method is a rule. What is needed is an answer to the question that the rule poses, and it is this answer that has a price. The completed tower and Dependent Choice were packaging; for trees the price is named—L3: the full Kruskal theorem is proved at the price of the excluded middle (`kruskal_full`), and Dependent Choice in it is replaced by a single fixed order. What remains an honest horizon is its form without axioms.

Two “walls”—determinacy and wqo—have been rolled back by one device: the bottom is reached as a process, nonconstructivity is localized, the height is declared a horizon. In the concluding chapter we will tie all the stages into one hierarchy and see what stitches them into a single process ascent.

---

[^1]: The files `src/foundation/WqoProcessDecidable.v` (5 `Qed`), `src/settheory/WqoOverDecidable.v` (24 `Qed`), `src/settheory/NashWilliamsStepPriceAndKleeneBrouwer.v` (61 `Qed`), and `src/settheory/ConstructiveHigmanAndBoundedKruskal.v` (52 `Qed`); machine-checked, 0 axioms. They rely on the basic `wqo_nat_le` (the well-quasi-ordering of ℕ; `src/settheory/KruskalTree.v`, 19 `Qed`) and on the least successor from `src/cs/CountableDependentChoiceFree.v` (7 `Qed`).
[^2]: `no_bad_seq_nat` (in `src/foundation/WqoProcessDecidable.v`, 5 `Qed`): over ℕ there exists no bad sequence. A direct consequence of `wqo_nat_le` (in `src/settheory/KruskalTree.v`, 19 `Qed`), proved by well-founded descent on $f(0)$. 0 axioms.
[^3]: `wqo_pullback_nat` (in `src/foundation/WqoProcessDecidable.v`, 5 `Qed`): an ℕ-measure that reflects the order implies wqo. The good pair is the image of the pair found by the descent `wqo_nat_le`. 0 axioms.
[^4]: `minimal_bad_sequence_from_a_rule`: a rule that answers the question of the step (`goes_on_bad`) and some bad sequence give a minimal bad one (in `src/settheory/WqoOverDecidable.v`, 24 `Qed`). 0 axioms.
[^5]: `descent_ends_by_a_known_step`; for a structure with a measure, `measured_good_pair_by_a_known_step` (in `src/settheory/WqoOverDecidable.v`, 24 `Qed`). 0 axioms.
[^6]: Trees are `FTree` with the embedding `tree_embed` (`src/settheory/FiniteTreeEmbedding.v`, 18 `Qed`). The families of chains and stars are `kruskal_chains`, `kruskal_forks` (`src/settheory/KruskalTree.v`, 19 `Qed`); trees of depth at most one are `depth_le1_wqo` (`src/settheory/KruskalFull.v`, 12 `Qed`). Tree embedding is decided by a Boolean check (`tree_embed_b_spec`, `tree_embed_dec`), and Kruskal’s theorem is proved under every given depth bound $D$—by induction on $D$ through Higman’s lemma on the lists of descendants (`bar_good_kruskal_bounded_depth`, `kruskal_bounded_depth_wqo`; `src/settheory/ConstructiveHigmanAndBoundedKruskal.v`, 52 `Qed`). 0 axioms. Constructive proofs of Higman’s lemma and of the full Kruskal theorem are known and machine-checked outside the corpus (in Coq—Larchey-Wendling); in the corpus the full theorem stands on `classic`.
[^7]: `a_reflecting_measure_makes_all_comparable`, `no_measure_reflects_the_order_of_pairs` (in `src/settheory/WqoOverDecidable.v`, 24 `Qed`). 0 axioms.
[^8]: For tuples of $d$ numbers—`dickson_general_d` (`src/settheory/DicksonGeneral.v`, 17 `Qed`); for words over a finite alphabet of size $k$—`higman_fin_k` (`src/settheory/HigmanGeneralAlphabet.v`, 58 `Qed`). Higman’s lemma is also proved for every decidable relation in which a good pair is found by an inductive witness (a bar), including over an infinite alphabet: `bar_good_higman_dec`, `higman_decidable_wqo`; the special cases are words over $(\mathbb{N},\le)$ (`higman_nat_le_words_0ax`), words over tuples (`higman_ntuple_words_0ax`), and lists of words over $(\mathbb{N},\le)$ (`higman_nested_words_0ax`). The support is almost-fullness `AF`, equivalent to the bar (`af_iff_bar_good`), and its preservation under intersection and product when one of the two relations is decidable (`bar_good_inter_dec`, `wqo_prod_dec`). File `src/settheory/ConstructiveHigmanAndBoundedKruskal.v` (52 `Qed`). 0 axioms.
[^9]: `the_minimal_bad_sequence_is_unique` (`src/settheory/WqoOverDecidable.v`, 24 `Qed`). The rule “the least admissible” itself, for a decidable relation that always has a successor: `minimal_selection_is_process` (`src/foundation/WqoProcessDecidable.v`, 5 `Qed`) and `dc_chain_unique` (`src/cs/CountableDependentChoiceFree.v`, 7 `Qed`). 0 axioms.
[^10]: `good_or_bad_is_LPO`; the finite stretches are `every_finite_stretch_is_settled`; the question “the order is a wqo or it has a bad sequence” costs no less: `wqo_or_a_bad_sequence_gives_LPO` (in `src/settheory/WqoOverDecidable.v`, 24 `Qed`). 0 axioms.
[^11]: `the_condition_on_a_step_gives_WLPO` (`src/settheory/WqoOverDecidable.v`, 24 `Qed`) is a lower bound. In `src/settheory/NashWilliamsStepPriceAndKleeneBrouwer.v` (61 `Qed`) it is raised, and under one restriction the price is found exactly. When the next term is taken from a finite list of candidates, an answer to the question of the step for all decidable orders is equivalent to `WLPO`: for a tree with a single branch—with no premises (`deterministic_step_condition_iff_WLPO`), for all such trees—under the premise `YesNoChoice` (`finitely_branching_step_iff_WLPO`). Without a restriction on the candidates, an answer already for the empty beginning gives `LPO` (`empty_step_gives_LPO`), `LPO_omega` (`empty_step_gives_LPO_omega`), and the rung of depth 3 (`empty_step_gives_rung_3`)—without a premise of choice, and under `YesNoChoice` the rung of every depth (`step_decided_with_choice_gives_every_rung`). These are lower bounds: no upper bound is proved, and the exact price of the question of the step without the restriction is not established here. The link with trees: a branch of a decidable tree gives a bad sequence for its Kleene–Brouwer order (`infinite_path_gives_kb_bad`), and for a tree with a bar there is no such sequence (`barred_tree_has_no_kb_bad`); the summary is `nash_williams_step_calibration_capstone`. 0 axioms.

---

Part: [[18 Process Hierarchy|Part XVIII. The Process Hierarchy]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/18 Process Hierarchy/03 Determinacy Up the Hierarchy|Chapter 3. Determinacy Up the Hierarchy]] · [[math/Volume/18 Process Hierarchy/05 Synthesis the Hierarchy Is a Process|Chapter 5. Synthesis: The Hierarchy Is a Process]] →
