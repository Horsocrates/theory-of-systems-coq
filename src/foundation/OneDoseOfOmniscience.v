(** * OneDoseOfOmniscience.v — one price met in five places, and one index for depth and for length

    Elements: a thread of yes/no values; a game of one move; an open game with two moves at each step; a
              sequence over a decidable quasi-order; a colouring of the numbers by two colours
    Roles:    each question = "does it happen at some stage, or at none"; LPO = the price of all of them
    Rules:    the questions are tied by equivalences proved in their own files; here they are put together
    P4:       the finite part of every question is free; one and the same dose is paid for the step from
              "by stage n" to "at some stage or never".

    Two of the five (strategies in open games, the infinite pigeonhole principle) need the rule that writes
    yes/no answers into one sequence (YesNoChoice); it stands as a premise.

    STATUS: 4 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool List.
From ToS Require Import foundation.Ordinal foundation.ProcessHierarchyCore foundation.HierarchyDepthLadder.
From ToS Require Import foundation.RoleLimitLadder foundation.DeterminacyAscent.
From ToS Require Import foundation.TowerOfFloors foundation.QuantifierDepthLadder foundation.OpenGameStrategies.
From ToS Require Import combinatorics.InfinitePigeonholePrice settheory.WqoOverDecidable.
Import ListNotations.

(** ★ Five questions, one price. *)
Theorem five_questions_one_price : YesNoChoice ->
  (decide_level1 <-> LPO) /\
  ((forall g, outcome 1 true g [] \/ outcome 1 false g []) <-> LPO) /\
  ((forall W, open_condition W -> determined W) <-> LPO) /\
  ((forall r f, quasi_order r -> good r f \/ bad r f) <-> LPO) /\
  (InfinitePigeonhole <-> LPO).
Proof.
  intro AC. split; [ exact level1_decision_is_LPO | ].
  split; [ exact games_of_one_move_are_LPO | ].
  split; [ exact (determinacy_of_open_games_is_LPO AC) | ].
  split; [ exact good_or_bad_is_LPO | exact (infinite_pigeonhole_is_LPO AC) ].
Qed.

(** The finite part of the three questions about processes is free. *)
Theorem the_finite_part_is_free :
  (forall (g : nat -> bool) N, (exists k, k < N /\ g k = true) \/ (forall k, k < N -> g k = false)) /\
  (forall W n, (exists s, forall t, exists k, k <= n /\ W (play s t k) = true) \/
               (exists t, forall s k, k <= n -> W (play s t k) = false)) /\
  (forall r (f : nat -> nat) N, (exists i j, i < j /\ j < N /\ r (f i) (f j) = true) \/
                  (forall i j, i < j -> j < N -> r (f i) (f j) = false)).
Proof.
  split; [ exact finite_search | ].
  split; [ exact every_finite_horizon_is_free | exact every_finite_stretch_is_settled ].
Qed.

(** The index d of the ladder is read twice: as the depth of a question and as the length of a game. *)
Theorem one_index_for_depth_and_length : forall d,
  ((forall g, outcome d true g [] \/ outcome d false g []) <-> rung d) /\ (rung (S d) -> rung d).
Proof. intro d. split; [ apply games_of_d_moves_are_determined_iff_rung | apply rung_gives_the_lower_one ]. Qed.

(** ★ The hierarchy is an ascent, not a completed object: no finite floor covers all finite floors taken
    together, and over them the ascent goes on. *)
Theorem the_hierarchy_is_not_one_of_its_floors :
  (forall n (F : Floor (nat_to_ord n) -> Floor omega), exists p, forall x, F x <> p) /\
  (forall F : Floor omega -> Floor (OSucc omega), exists g : Floor (OSucc omega), forall x, g x <> F x x).
Proof. exact the_ascent_passes_omega. Qed.

Print Assumptions five_questions_one_price.
