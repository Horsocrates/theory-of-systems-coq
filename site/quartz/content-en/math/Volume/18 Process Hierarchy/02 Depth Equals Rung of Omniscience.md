---
title: "Chapter 2. Depth = Rung of Omniscience"
lang: en
translationOf: "math/Том Математика/18 Процессная иерархия/02 Глубина = рунг всеведения.md"
sourceBlob: 31b69432555814d6a48b99514ea0ca1387b8d3c7
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Chapter 1 showed that the role-limit side is an ascending tower of role-types: no storey covers the next one, there is no top, the ascent proceeds along ordinal-processes. It was found there as well that the *width* of a storey depends on the price paid for a decision about a thread. The present chapter measures this price. A question about a process requires a definite measure of “completed infinity”—and this measure grows with the *depth* of the question: with the number of alternating “there is” and “for every.”

*To each depth of a question there corresponds a **rung of omniscience**—as much completed infinity as the questions of this depth require. The ascent is graded by depth.*

And here is the main observation of the chapter, one the classical view does not see: *this gradation is constructive*. Under the Law of Excluded Middle all the rungs collapse into one, the ladder becomes flat, and depth disappears. It shows through *only* in the constructive, P4 optics. In other words, “the depth of the hierarchy” is a phenomenon of *our* view of processes, not a property visible to classical logic.

## What the Chapter Establishes and What It Does Not

Let us outline the contribution honestly. *Proved exactly and without axioms*: the lowest storey is decidable (rung 0); the question about a thread “fires or never” is exactly the *limited principle of omniscience*; there is a rung for every depth, and it is equivalent to every game of this length having a winner; under the Law of Excluded Middle all the rungs hold—the gradation is constructive[^1].

*Borrowed, not new*: the ascending implications between the rungs themselves ($\text{LPO}\to\text{WLPO}\to\text{LLPO}$ and others) are standard constructive reverse mathematics (Bishop, Ishihara); the ladder of the Law of Excluded Middle by quantifier depth is also known (Akama, Berardi, Hayashi, Kohlenbach, 2004). *Not proved here*: the *strictness* of the rungs—that the implications are irreversible, that the rungs are really distinct—requires model-theoretic constructions (realizability, Kripke models) and is not built in our foundation; this is stated honestly, and here we stop[^2]. Our own contribution is modest and exact: *to gather the rungs into one ladder where the depth of a question is the length of a game*, and to record by machine *the constructivity of the gradation itself*.

## The Zeroth Storey: Decidability without Omniscience

The zeroth storey is the carrier ℕ. Here the question of the equality of two elements is *decidable*: for any $m,n$ one can establish in finitely many steps whether they are equal or not[^3]. No omniscience is required: the answer is given by a finite procedure, a pure Element. This is rung 0—the base of the ladder, the Element side of the finitization boundary.

It is essential that decidability here is *not* postulated but simply is: natural numbers are compared by a finite process. Everything that lies on the zeroth storey is free of completed infinity by its very arrangement.

## The Storey of Predicates Is Exactly LPO

Let us go up one storey: predicates over ℕ are Boolean threads $g:ℕ\to\{\text{yes},\text{no}\}$. Of such a thread it is natural to ask: *does it ever fire, or does it never fire?* That is:

$$
\bigl(\exists n:\ g(n)=\text{yes}\bigr)\quad\text{or}\quad
  \bigl(\forall n:\ g(n)=\text{no}\bigr).
$$

This is not an innocent question. To answer “never,” one must *survey the whole infinite process* of the thread—that is, complete infinity. The statement that this question always has an answer bears a name: the *limited principle of omniscience* (LPO).

*The question of the storey of predicates—“fires or never”—is exactly LPO.*

And this is not an analogy: the question of storey 1 and LPO are *the same formula*[^4]. The content shows when *one and the same* question is posed on two storeys. Let us ask about equality. On storey 0 it is decided by a finite count. On storey 1 the answer “two threads diverge at some place or are equal everywhere” is equivalent to LPO, and the answer “equal everywhere or not everywhere,” without indicating the place, to the weaker WLPO[^8]. Thus storey 1 receives an exact rung: $\Sigma^0_1$-omniscience, exactly one step of completed infinity above the decidable base.

Here the ontology of the finitization boundary is visible in miniature. “Fires somewhere” is a *terminating* search (the stage is found—stop: an Element). “Never fires” is a *non-terminating* process, a role-limit: no finite stage confirms it. LPO is precisely the demand to decide *which* of the two roles the thread has—and this is already a demand concerning one completed infinity.

## Higher Does Not Mean Deeper

A continuation suggests itself: the higher the storey, the harder its question. This is not so. Take a decision about a thread—a point of storey 2—and ask the same about it: *is there a thread on which the decision says “yes,” or does it say “no” on every one?* A decision that reads a finite beginning distinguishes threads only by this beginning, and the beginnings of a given length are finitely many. The search ends, and the answer is obtained without any omniscience; the equality of two such decisions is decided in the same way[^9]. Storey 2 behaves here like the zeroth. One storey higher the price returns: when all decisions read a finite beginning, the equality of two points of storey 3—those that do not distinguish equal decisions—costs as much as the equality of two threads: LPO if the decision on which the points diverge has to be indicated, and WLPO without it. This is proved for the storeys from the zeroth through the third; about the following ones there is no theorem.

*The height of a storey does not set the depth. The depth is set by the question.*

## The Ladder of Omniscience

The question of storey 1 gives the first nontrivial rung, but not the only one. Next to it there are weaker and stronger principles, and they line up into a *ladder* by *how much* completed infinity the question requires:

$$
\text{LPO}_\omega\ \to\ \text{LPO}\ \to\ \text{WLPO}\ \to\ \text{LLPO} .
$$

LLPO is an ultra-weak fork principle (“if two events cannot both fire, then one of them never fires”); WLPO decides the truth-value of “never” without a witness; LPO is our storey 1, a decision with a witness; and $\text{LPO}_\omega$ is the *cascade* rung: “do infinitely many threads fire, or only finitely many”—the boundary of boundaries.

The implications are proved: a higher rung implies a lower one[^5]. In particular, the cascade is no weaker than a single question: $\text{LPO}_\omega\to\text{LPO}$ is proved directly[^6]; that it is *strictly* stronger is not proved here.

## The Depth of a Question Is the Length of a Game

The ladder does not end at $\text{LPO}_\omega$. Let two players name natural numbers in turn, $d$ moves in all, and after the last move a “yes/no” table says who has won. “The player to move has a win” means: *there is* a move after which *for every* reply *there is* a move—and so on until all $d$ moves are made. The length of the game is the depth of the question.

> *Every game of $d$ moves has a winner—this is exactly the rung of depth $d$.*

The equivalence is proved for each $d$[^10]. The rung of depth 0 is given without any premise; the rung of depth 1 is LPO, the rung of depth 2 is $\text{LPO}_\omega$; each rung implies the lower one, and there is a rung for every depth[^11]. LPO and $\text{LPO}_\omega$ are the first two steps of a single ladder, and it has no last step.

When at each step there are finitely many moves, the winner is computed for any length, and the rung is not needed[^12]. As long as the game is finite, what requires omniscience is not the number of moves but an *infinite choice* at a step.

## The Gradation Is Constructive (and Visible Only through P4)

Now for the observation for the sake of which the chapter was written.

Take the Law of Excluded Middle. Under it the question of storey 1 is decided *for free*: “either the thread fires somewhere, or it does not” is simply an instance of “either $A$ or not $A$”[^7]. The same holds higher up the ladder: classically *all* the rungs hold, whatever the depth. Hence, under the Law of Excluded Middle, *the ladder is flat*—all the principles are theorems, and there is no depth.

*The depth of questions is visible only without the Law of Excluded Middle. This is a constructive, P4 phenomenon: classical logic does not distinguish it.*

This is the exact sense in which “the P4 optics is finer than the classical one.” It is neither a new theorem nor a dispute with classical mathematics; it is a known meta-fact—*classically flat, constructively graded*—made explicit by machine. For us it matters in principle: *the depth of the process hierarchy is a property of processes, readable only by a processual view*. Whoever accepts completed infinity for free (through the Law of Excluded Middle) does not see that questions of different depth require different measures of it—for them everything is already completed. P4, by declining completedness for free, makes the measure visible.

## E/R/R Analysis: The Ladder as a System

The ladder of rungs is itself a *system*, and its analysis by E/R/R—in the generating order Rules $\to$ Roles $\to$ Elements—clarifies what distinguishes “depth” from “width.”

**Rules (L5).** The holding rules are the ascending implications between the rungs (a higher one implies a lower one; proved constructively) and the *collapsing* rule: the Law of Excluded Middle implies every rung. Adjoining them is the boundary of the method: the strictness of the rungs (irreversibility) is *not* established by the rules of this level—it needs a model, and here we stop.

**Roles (L4).** Each rung plays the role of a *measure*: “how much completed infinity the question requires.” The quantifier depth of the question is the index of the rung. The Law of Excluded Middle plays the role of an *oracle* that collapses all the measures into one. The positions are grounded by structure: a rung is defined not by the “nature” of the question but by its relation to the rules—by which implications enter it and leave it.

**Elements (L1 + P4).** The bearers are the Boolean threads $g:ℕ\to\{\cdots\}$ and the finite prefixes that can be surveyed. Under P4 only finite prefixes are actual; the answer “fires” is actualized by a finite stage (an Element), while the answer “never” remains a role-limit—and it is precisely for it that the rung of omniscience is charged.

**Well-formedness check.** Each component is in one category: the implications and the collapse are Rules, the rung-as-measure is a Role, the threads and prefixes are Elements. There is no self-application: the rule that sorts the rungs stands above them and is not one of the rungs.

**What the analysis yields.** It shows that the “depth” of the hierarchy is not a second “width” but a *relation to completed infinity*: a question is the deeper, the more of it the question requires. And it explains why depth is invisible classically: the oracle L3 equalizes all the measures, erasing the very relation by which depth is measured.

Chapter 1 gave the ascent; this chapter has given its *scale of depth*. In the next chapter the scale will go to work on a concrete problem—the determinacy of games: we will see that nonconstructivity enters the ascent not as a wall but *at one precisely localized point*, and this point is exactly the LPO rung from storey 1.

---

[^1]: The files `src/foundation/HierarchyDepthLadder.v` (7 `Qed`), `src/foundation/RoleLimitLadder.v` (14 `Qed`), and `src/foundation/QuantifierDepthLadder.v` (25 `Qed`); machine-checked, 0 axioms. The principles of omniscience are *hypothesis-propositions* (`Prop`) here, not axioms: none of them is declared true; what is proved is only the implications between them and their collapse under the Law of Excluded Middle.
[^2]: The irreversibility of the implications cannot be asserted without a model; invoking the Law of Excluded Middle, on the contrary, would *flatten* the ladder. Therefore the strictness of the rungs is cited as a known result rather than proved.
[^3]: `level0_decidable` (in `src/foundation/HierarchyDepthLadder.v`, 7 `Qed`): equality on the zeroth storey is decidable. 0 axioms.
[^4]: `the_level1_question_is_the_LPO_formula` and `level1_decision_is_LPO` (in `src/foundation/HierarchyDepthLadder.v`, 7 `Qed`, the summary `hierarchy_depth_is_omniscience_grading`): the question “fires or never” on the storey of predicates and `LPO` are the same formula. Machine-checked, 0 axioms.
[^5]: The summary theorem `role_limit_ladder` (in `src/foundation/RoleLimitLadder.v`, 14 `Qed`): `LPO_omega` $\to$ `LPO` $\to$ `WLPO` $\to$ `LLPO` (and `LPO` $\to$ Markov’s principle `MP`, `lpo_mp`). Machine-checked, 0 axioms.
[^6]: `lpo_omega_lpo` (in `src/foundation/RoleLimitLadder.v`, 14 `Qed`): the ability to decide “finitely or infinitely many firings” implies the ability to decide “does a single thread fire.” 0 axioms.
[^7]: `lem_decides_level1` (in `src/foundation/HierarchyDepthLadder.v`, 7 `Qed`): the Law of Excluded Middle implies the decidability of the question of storey 1 (that is, `LPO`); `lem_lpo_omega` (in `src/foundation/RoleLimitLadder.v`, 14 `Qed`) is the same for `LPO_omega`, `excluded_middle_gives_every_rung` (in `src/foundation/QuantifierDepthLadder.v`, 25 `Qed`) for every depth. Every rung is also given by two premises together—`YesNoChoice` and `LPO`: `yes_no_choice_and_LPO_give_every_rung` (in `src/settheory/NashWilliamsStepPriceAndKleeneBrouwer.v`, 61 `Qed`). Machine-checked, 0 axioms.
[^8]: `equality_on_level1_with_a_witness_is_LPO`, `equality_on_level1_without_a_witness_is_WLPO` (in `src/foundation/HierarchyDepthLadder.v`, 7 `Qed`). 0 axioms.
[^9]: `the_question_about_a_reading_is_decided`, `equality_of_readings_is_decided`: for decisions that read a finite beginning of a thread (`src/foundation/TowerOfFloors.v`, 24 `Qed`). One storey higher, under the premise `DecisionsReadBeginnings`: a thread is read as a point of storey 3 (`eval_at_thread`), and two threads are equal if and only if their points coincide on all the rows of the table of decisions `table` (`eval_at_thread_injective_on_table`). For points of storey 3 that do not distinguish equal decisions, the alternative “there is a decision on which they diverge, or they are equal on all decisions” is equivalent to `LPO` (`equality_on_floor3_with_witness_iff_LPO`), and without indicating the decision—to `WLPO` (`equality_on_floor3_without_witness_iff_WLPO`); the summary for storeys 0–3 is `floor_equality_periodicity_0_to_3` (`src/foundation/TransfiniteTowerAndFloorWidth.v`, 49 `Qed`). About the following storeys there are no theorems. Machine-checked, 0 axioms.
[^10]: `games_of_d_moves_are_determined_iff_rung`: for each $d$. Win and loss are given by the words “there is a move” and “for every move” (`outcome`), without negations (in `src/foundation/QuantifierDepthLadder.v`, 25 `Qed`). 0 axioms.
[^11]: `depth_0_is_free`, `depth_1_is_LPO`, `depth_2_is_LPO_omega`, `rung_gives_the_lower_one`; the summary is `depth_is_the_length_of_the_game` (in `src/foundation/QuantifierDepthLadder.v`, 25 `Qed`). 0 axioms. That the rungs are distinct is not proved: that requires a model.
[^12]: `bounded_games_are_determined_freely`: the winner is computed (`winner_below`, in `src/foundation/QuantifierDepthLadder.v`, 25 `Qed`). 0 axioms.

---

Part: [[18 Process Hierarchy|Part XVIII. The Process Hierarchy]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/18 Process Hierarchy/01 Ascending Tower of Role Types|Chapter 1. The Ascending Tower of Role-Types]] · [[math/Volume/18 Process Hierarchy/03 Determinacy Up the Hierarchy|Chapter 3. Determinacy Up the Hierarchy]] →
