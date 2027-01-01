(** * GenerationsSynthesis.v — Summary: 3 generations: the lower bound and the selection of the least
    Elements: three_generations_derived (values), generations_forced_open_selected (general statement)
    Roles:    synthesis: CP count (proved) + L4 read as: take the least (premise) → 3 gen
    Rules:    3 = minimum for CP (proved); L4 stops here (the reading: a premise)
    Status:   Foundation File 13 of 14; what the formulas hold: the closing note at the end of the file
    STATUS: 8 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.

From ToS Require Import foundation.GenerationsFromL4.

(** ★★★ WHY 3 GENERATIONS: COMPLETE ANSWER ★★★

    QUESTION: Why does the SM have 3 fermion generations?

    STANDARD ANSWER: Unknown. "Just empirical."

    ToS ANSWER:
    1. Matter-antimatter asymmetry requires CP violation
       (balance_impossible: MatterAsymmetry.v (removed on 2027-01-01); not imported here, used by no formula)
    2. CP violation requires n_cp_phases >= 1
    3. n_cp_phases(n) = (n-1)(n-2)/2
    4. Minimum n with n_cp_phases >= 1: n = 3
    5. L4 (Sufficient Reason): stop at minimum sufficient (a premise: no formula derives it)
    6. Therefore: exactly 3 generations (given step 5: generations_forced_open_selected)

    BONUS: this also explains WHY not 2:
    With 2 generations, no CP violation, no matter asymmetry,
    no stable universe → 2 is INSUFFICIENT (L4).

    And WHY not 4:
    3 already gives CP → 4 adds no new QUALITATIVE reason.
    L4: existence without sufficient reason = prohibited (the reading; the count admits 4). *)

(* ================================================================== *)
(*  THE VALUES OF THE COUNT (the general statement: end of the file)   *)
(* ================================================================== *)

Theorem three_generations_derived :
  min_generations_for_cp = 3%nat /\
  n_cp_phases 3 = 1%nat /\
  n_cp_phases 2 = 0%nat.
Proof. repeat split; reflexivity. Qed.

(** The derivation chain *)
Theorem generation_derivation_chain :
  (* Step 1: 1 gen → no CP *)
  n_cp_phases 1 = 0%nat /\
  (* Step 2: 2 gen → no CP *)
  n_cp_phases 2 = 0%nat /\
  (* Step 3: 3 gen → 1 CP phase *)
  n_cp_phases 3 = 1%nat /\
  (* Step 4: 3 is the minimum *)
  has_cp_violation 2 = false /\
  has_cp_violation 3 = true.
Proof.
  split; [|split; [|split; [|split]]].
  all: reflexivity.
Qed.

(** ★ What 3 generations gives physically (in the formula: one phase and the sum 1 + 3 = 4) *)
Theorem three_gen_physics :
  (* 1 CP phase → Jarlskog invariant J ≠ 0 *)
  n_cp_phases 3 = 1%nat /\
  (* 3 mixing angles *)
  (* n_mixing_angles 3 = 3 — not imported, but computable *)
  (* CKM matrix: 3 angles + 1 phase = 4 real parameters *)
  (1 + 3 = 4)%nat.
Proof. split; reflexivity. Qed.

(** ★ Why NOT 2 generations *)
Theorem two_gen_insufficient :
  has_cp_violation 2 = false /\
  n_cp_phases 2 = 0%nat.
Proof. split; reflexivity. Qed.

(** ★ Why NOT 4 generations (3 already has CP; the formula shows that 4 has it too) *)
Theorem four_gen_unnecessary :
  (* 4 has CP (3 phases), but 3 already has CP (1 phase) *)
  has_cp_violation 3 = true /\
  has_cp_violation 4 = true /\
  (* 3 is sufficient → 4 has no new qualitative reason *)
  n_cp_phases 3 = 1%nat /\
  n_cp_phases 4 = 3%nat.
Proof.
  split; [|split; [|split]].
  all: reflexivity.
Qed.

(** ★ COMPARISON WITH EXPERIMENT *)
(** SM: 3 generations observed *)
(** LEP: N_nu = 2.984 ± 0.008 *)
(** No 4th generation found *)
(** Our derivation: 3 = minimum for CP; L4 stops here (premise). The formula: the constant is 3 *)

Theorem experimental_match :
  min_generations_for_cp = 3%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  SUMMARY                                                            *)
(* ================================================================== *)

Theorem generations_complete :
  (* the constant is 3 (by definition) *)
  min_generations_for_cp = 3%nat /\
  (* Below 3: no CP *)
  (has_cp_violation 1 = false /\ has_cp_violation 2 = false) /\
  (* At 3: CP exists *)
  has_cp_violation 3 = true /\
  (* Exact counts *)
  (n_cp_phases 1 = 0%nat /\ n_cp_phases 2 = 0%nat /\ n_cp_phases 3 = 1%nat).
Proof.
  split; [|split; [|split]].
  - reflexivity.
  - split; reflexivity.
  - reflexivity.
  - repeat split; reflexivity.
Qed.

Definition generations_synthesis_theorem_count := 8%nat.

(* ================================================================== *)
(*  THE SYNTHESIS AS A GENERAL STATEMENT: FORCED, OPEN, SELECTED      *)
(* ================================================================== *)

(** (December 2026.)  The three parts of the answer, each as a
    formula:

      forced    CP violation needs at least 3 generations;
      open      the count excludes no number from 3 on;
      selected  if the number of generations is the least one with
                CP violation, it is 3.

    The premise of the third part -- the least is taken -- is step 5
    of the chain at the head of the file (L4 read as: stop at the
    least sufficient).  It is a premise of the statement; it is not
    derived here.  The same selection for the replicated count:
    GenerationsPositReduction.v, generations_unique. *)
Theorem generations_forced_open_selected :
  (forall n, has_cp_violation n = true -> (3 <= n)%nat) /\
  (forall n, (3 <= n)%nat -> has_cp_violation n = true) /\
  (forall g, has_cp_violation g = true ->
     (forall n, has_cp_violation n = true -> (g <= n)%nat) ->
     g = min_generations_for_cp).
Proof.
  assert (Hlow : forall n, has_cp_violation n = true -> (3 <= n)%nat).
  { intros n H. destruct (Nat.le_gt_cases n 2) as [Hc | Hc].
    - rewrite (no_cp_below_3 n Hc) in H. discriminate.
    - lia. }
  split; [ exact Hlow | split ].
  - intros n H. unfold has_cp_violation. apply Nat.ltb_lt.
    pose proof (cp_from_3 n H). lia.
  - intros g Hg Hmin.
    pose proof (Hmin 3%nat yes_cp_3gen) as Hle.
    pose proof (Hlow g Hg) as Hge.
    unfold min_generations_for_cp. lia.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (The notes stand at the end so that the lines above keep their
    numbers.)

    1. The seven statements above the counter are values of the count
       at n = 1, 2, 3, 4 and the constant min_generations_for_cp,
       which is the number 3 by definition (GenerationsFromL4.v).
       three_generations_derived and experimental_match are names:
       the first holds 3 = 3 and two values, the second holds 3 = 3.

    2. The chain at the head of the file has six steps.  Steps 2-4
       are proved (GenerationsFromL4.v: no_cp_below_3, cp_from_3).
       Step 1 (matter-antimatter asymmetry requires CP violation) and
       step 5 (L4: stop at the least sufficient) enter no formula of
       this file; step 6 (exactly 3) holds given step 5:
       generations_forced_open_selected.

    3. four_gen_unnecessary shows that 3 already has CP violation and
       that 4 has it too.  A prohibition of a fourth generation is not
       a formula: the count admits 4.

    4. three_gen_physics holds n_cp_phases 3 = 1 and the sum
       1 + 3 = 4.  The number of mixing angles and the Jarlskog
       invariant are not computed in this file.

    5. The observed number of generations (LEP) stands in the
       comments and enters no formula.

    PRICE: all 8 statements are closed (no axioms). *)
