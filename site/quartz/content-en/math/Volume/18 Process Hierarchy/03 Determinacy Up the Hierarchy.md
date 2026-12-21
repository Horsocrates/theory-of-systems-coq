---
title: "Chapter 3. Determinacy Up the Hierarchy"
lang: en
translationOf: "math/Том Математика/18 Процессная иерархия/03 Детерминированность вверх по иерархии.md"
sourceBlob: 7722f641bd21951384b7368aac19ee654584462f
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

The ascent has been built (Chapter 1) and supplied with a scale of depth (Chapter 2). Now the scale will go to work on a concrete classical “wall”—*the determinacy of games*.

Classically the matter looks like this. Martin’s theorem states: every Borel game is determined—one of the players has a winning strategy. But its proof *climbs a completed tower* of iterated power sets, and this tower has real proof-theoretic strength: it requires iterating the power-set operation up to $\omega_1$. Seen from the familiar packaging, this is exactly the blank “wall”: determinacy is *supposedly* inseparable from a completed infinite tower.

The thesis of the chapter is a P4 rollback: the wall turns out to be an *ascent*, and nonconstructivity enters it *not as a wall but at one precisely localized point*.

*Determinacy is an ordinal-process ascent: the lowest rung is free of the oracle, while all the “infinity” gathers in one step—and this step is exactly the LPO rung from storey 1.*

## What the Chapter Establishes and What It Does Not

*Proved exactly and without axioms*: on a finite game tree the winner is *computable* by backward induction; an open game without a last move, with a finite number of moves at every step—two or any other, even one that changes from step to step—is determined, that is, one of the players has a winning *strategy*, exactly at the price of LPO; a closed game has the same price; a game decided by a given number of first moves is determined without any price; and under the Law of Excluded Middle this rung collapses[^1].

*Not proved here (the horizon)*: the determinacy of open games with an *infinite choice* at every step, and still less Martin’s full Borel determinacy. They remain a *horizon-ascent*—honestly localized, but not fully built. For the former a lower bound is proved: their determinacy gives the rung of every depth from Chapter 2. The theorem on open games itself belongs to Gale and Stewart (1953). In constructive reverse mathematics it is known that, with finitely many moves at a step, three formulations of open determinacy that are classically equivalent correspond to three different principles—Markov’s principle, LLPO and LPO (Sato, 2021). Our contribution is to *place* this step on the ascent, to build both strategies by machine, and to name the price of each.

## The Lowest Rung: Backward Induction without an Oracle

Let us begin with a finite game—a finite tree of positions in which at every leaf it is known whether the one to move wins. The outcome for “the one to move” is computed by *backward induction*: a position is won if there is a move after which the opponent loses. This is a *total computable function* on a finite tree: the answer always exists, is obtained by finite computation, and is correct—the win belongs exactly to the side that the computation named[^2].

*On a finite tree determinacy is rung 0: pure backward induction, without any completed tower and without an oracle.*

No hierarchy of power sets arises here: a finite game is the Element side of the finitization boundary. The completed tower one might have expected *was not needed*.

## The Step to the Infinite Is LPO Again

Now let us raise the game to an infinite horizon. Two players move in turn, with two moves at every step; player I strives for a position marked by a decidable condition, player II keeps the game outside it. Such a game is *open*: if player I wins, this happens at a finite stage. The game has no last move.

We present it as a *process of finite truncations*. At horizon $K$ the game is cut down to a finite tree, and one of the players has a computed strategy for the first $K$ moves (rung 0, without an oracle)[^7]. We obtain an *outcome thread*: at each stage, “does player I force a win within $K$ moves.”

Let us ask about the whole game: *will player I ever force a win*—that is, does the outcome thread fire at some stage, or does it never fire? But this is *exactly* the question of storey 1 from Chapter 2—“fires or never”—and it is LPO.

The answer gives not only the name of the winner but also a *strategy*:

- if player I forces a win within $K$ moves, the strategy of player I is computed by backward induction, and the number of moves is known in advance;
- if player I forces no win within any number of moves, player II keeps to positions that are never forced. At every step player II asks: “is this position never forced?”—and this is the rung WLPO[^8].

And the equality here is complete: the determinacy of *all* such games is equivalent to LPO[^3]. LPO follows from determinacy without any premise; the converse direction needs in addition a rule that records the “yes—no” answers in one sequence—for a strategy is a function.

Here is the exact localization for the sake of which the chapter was written:

*The finite horizons are free (backward induction, without an oracle); all the “infinity” gathers in **one** step—from “within $K$ moves” to “sometime or never”—and this step is exactly the LPO rung.*

Nonconstructivity, then, enters the ascent not as a solid wall but *at one point*, and the point is named—the LPO rung. Let us stress: we do *not postulate* it—the theorem is an equivalence (the step and LPO are one and the same), and we only name the rung where the Law of Excluded Middle would be needed. And, like every rung (Chapter 2), it collapses classically: the Law of Excluded Middle decides the outcome dichotomy for every game[^4]—the depth of this step is visible only under P4.

## An Ascent, Not a Wall

Let us assemble the picture. The ascent of determinacy goes along two paths. With an *infinite* choice at a step, the length of the game grows: every game of $d$ number-moves has a winner exactly at the price of the rung of depth $d$ (Chapter 2); there is a rung for every length, and there is no last one[^5]. With a *finite* choice, every finite length is free, and the price appears when there is no last move: with any finite number of moves at a step it is LPO—both for an open game and for a closed one. And when the choice at a step is infinite and there is no last move, the determinacy of open games gives the rung of every depth at once[^6].

What lies above—open games with an infinite choice and Martin’s Borel tower with its proof-theoretic strength—remains a *horizon*. But this horizon is *not a wall*: it is a *graded ascent* on which we know exactly how far we have climbed, and above lies an open path, not a locked door.

*The “wall” of determinacy has turned out to be an ascent: the reachable bottom is reached as a process, the price of each step is named, and the height is honestly declared a horizon.*

## E/R/R Analysis: The Ascent of Determinacy as a System

Let us analyze the ascent by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rule is *backward induction*: on a finite tree the winner is determined by the move “there is a reply after which the opponent loses.” Adjoining it is the rule of passage to the limit—stitching the finite truncations into an outcome thread—and it is precisely this passage that charges the LPO rung. The third rule is the collapsing one: the Law of Excluded Middle decides the dichotomy for free.

**Roles (L4).** A strategy plays the role of a *process*—a rule leading from a position to a move. The rung plays the role of the *measure of omniscience* of the step (rung 0 for a finite game, LPO for the open horizon). The height of the ascent has the role of an *ordinal-process*.

**Elements (L1 + P4).** The bearers are the finite trees of the truncations and their computable winners. Under P4 the finite truncations are actual; “wins at stage $K$” is a completed search (an Element), while “never wins” is a role-limit, and it is for this that LPO is charged.

**Well-formedness check.** Backward induction, passage-to-the-limit, and the collapse are Rules; the strategy, the rung, and the height are Roles; the finite truncations are Elements; there are no overlaps. There is no self-application: the rule of passage stands above the truncations and is not one of them.

**What the analysis yields.** It shows that “is completed infinity needed for determinacy?” is formulated too coarsely: on the finite rung it is not (backward induction), on the open rung exactly one dose is needed, LPO, and above that lies an honest horizon. The completed tower was packaging, not necessity; what turned out to be necessary is one precisely named rung.

The chapter has given the rollback of one “wall.” In the next chapter the same device is applied to the second—to the minimal bad sequence of Kruskal’s theorem: there too “choice along a completed tower” will turn into a *rule*, and the price will gather in the question that this rule poses.

---

[^1]: The files `src/foundation/DeterminacyAscent.v` (14 `Qed`), `src/foundation/OpenGameStrategies.v` (18 `Qed`), and `src/foundation/FinitelyBranchingAndClosedGames.v` (40 `Qed`); machine-checked, 0 axioms (`LPO` and L3 are hypothesis-propositions). They rely on the finite determinacy of `src/foundation/FiniteGameDeterminacy.v` (9 `Qed`) and on the ladder of omniscience `src/foundation/RoleLimitLadder.v` (14 `Qed`) from Chapter 2.
[^2]: `finite_game_strategically_determined` (in `src/foundation/FiniteGameDeterminacy.v`, 9 `Qed`): on a finite tree the win belongs to exactly one side, and backward induction `mover_wins` names it. 0 axioms. Outside this chapter the determinacy of plays of a given length $K$ with strategies is proved classically: `zermelo_determinacy` (`src/settheory/ZermeloDeterminacy.v`, 6 `Qed`)—at the price of `classic` and `L4_witness`; the weak form `weak_determinacy` (`src/settheory/BorelDeterminacy.v`, 19 `Qed`)—at the price of `classic`.
[^3]: With two moves at a step—`determinacy_of_open_games_is_LPO` (the premise `YesNoChoice` is a rule that records the “yes—no” answers in one sequence) and `determinacy_of_open_games_gives_LPO` without the premise (`src/foundation/OpenGameStrategies.v`, 18 `Qed`); the outcome dichotomy over the truncations is `the_eventual_dichotomy_over_truncations_of_open_games_is_LPO` (`src/foundation/DeterminacyAscent.v`, 14 `Qed`). With any finite number of moves $b(n)\ge 1$, which may change from step to step (`valid_branching`): the determinacy of open games is equivalent to `LPO` (`determinacy_of_fb_open_games_iff_LPO`), and the same holds for closed games (`determinacy_of_fb_closed_games_iff_LPO`)—both under the premise `YesNoChoice`; from the determinacy of open games to `LPO` the premise is not needed (`determinacy_of_fb_open_games_gives_LPO`). A game decided by its first $N$ moves for a given $N$ is determined with no premises (`clopen_fb_game_determined_0ax`). File `src/foundation/FinitelyBranchingAndClosedGames.v` (40 `Qed`). Machine-checked, 0 axioms.
[^4]: `eventual_decided_classical` (in `src/foundation/DeterminacyAscent.v`, 14 `Qed`): the Law of Excluded Middle implies the decidability of the outcome dichotomy (through $\text{LEM}\to\text{LPO}$). 0 axioms.
[^5]: `games_of_d_moves_are_determined_iff_rung`, `rung_gives_the_lower_one` (in `src/foundation/QuantifierDepthLadder.v`, 25 `Qed`). 0 axioms.
[^6]: `bounded_games_are_determined_freely` (`src/foundation/QuantifierDepthLadder.v`, 25 `Qed`); `open_games_capstone` (`src/foundation/OpenGameStrategies.v`, 18 `Qed`); `determinacy_is_ordinal_process_ascent` (`src/foundation/DeterminacyAscent.v`, 14 `Qed`); the summary on games with a finite and with a countable number of moves at a step is `games_hierarchy_capstone` (`src/foundation/FinitelyBranchingAndClosedGames.v`, 40 `Qed`). For open games with a countable number of moves at a step a lower bound is proved: their determinacy gives the rung of every depth $d$ and `LPO_omega`—with no premises (`countably_branching_open_determinacy_gives_all_rungs`, `countably_branching_open_determinacy_gives_LPO_omega`); no upper bound is proved. Machine-checked, 0 axioms.
[^7]: `every_finite_horizon_is_free` (`src/foundation/OpenGameStrategies.v`, 18 `Qed`) and, with any finite number of moves $b(n)\ge 1$ at a step, `fb_every_finite_horizon_is_free` (`src/foundation/FinitelyBranchingAndClosedGames.v`, 40 `Qed`): either player I has a strategy leading to a win no later than move $K$, or player II has a strategy holding the game for $K$ moves; both are computed. 0 axioms.
[^8]: With two moves at a step—`a_forced_game_is_won_in_n_moves` and `the_second_player_holds_under_WLPO` (the premises `YesNoChoice` and `WLPO`; `src/foundation/OpenGameStrategies.v`, 18 `Qed`). With any finite number of moves $b(n)\ge 1$ at a step—`fb_forced_won_in_n_moves` and `fb_second_player_holds_under_WLPO` (the same premises; the common bound for a finite list of moves is in double-negation form, `force_fb_list_common_horizon`). In closed games the roles change places: the escape of player II within a known number of moves is `fb_closed_escaped_in_n_moves`, the holding by player I is `fb_closed_first_player_holds_under_WLPO` (the premises `YesNoChoice` and `WLPO`). File `src/foundation/FinitelyBranchingAndClosedGames.v` (40 `Qed`). Machine-checked, 0 axioms.

---

Part: [[18 Process Hierarchy|Part XVIII. The Process Hierarchy]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/18 Process Hierarchy/02 Depth Equals Rung of Omniscience|Chapter 2. Depth = Rung of Omniscience]] · [[math/Volume/18 Process Hierarchy/04 Well Ordering as Process over the Decidable|Chapter 4. Well-Quasi-Ordering as a Process over the Decidable]] →
