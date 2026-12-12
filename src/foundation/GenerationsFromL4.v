(** * GenerationsFromL4.v — Why 3 fermion generations: the least number with CP violation
    Elements: has_cp_violation, min_generations_for_cp
    Roles:    L4 (sufficient reason) read as: stop at minimum sufficient -- a reading, in no formula
    Rules:    CP violation exactly from 3 generations on (cp_violation_iff_at_least_3); 3 is the least
    Status:   Foundation File 12 of 14; what the formulas hold: the closing note at the end of the file
    STATUS: 14 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.

From ToS Require Import foundation.LawsFromDistinction.

(** Replicated from ProcessCPViolation.v to avoid stale .vo chain *)
Definition n_cp_phases (n_gen : nat) : nat :=
  (n_gen - 1) * (n_gen - 2) / 2.

(** ★★★ WHY EXACTLY 3 FERMION GENERATIONS ★★★

  L4: Sufficient Reason.
  Each generation = one level of distinction within matter.
  More generations = deeper distinction.
  L4 says: distinction continues WHILE THERE IS REASON.
  L4 also says: distinction STOPS when reason is sufficient.

  WHAT IS THE "REASON" FOR GENERATIONS?
  Answer: CP violation (matter-antimatter asymmetry).
  Without CP: eta = 0 (but balance_impossible!).
  → Need >= 1 CP phase for eta > 0.

  n_cp_phases(n_gen) = (n-1)(n-2)/2
  n=1: 0 phases → no CP → insufficient
  n=2: 0 phases → no CP → insufficient
  n=3: 1 phase  → CP EXISTS → SUFFICIENT ← L4 stops here (the reading; proved: 3 is the least such n)
  n=4: 3 phases → more CP → unnecessary (1 was sufficient); the count itself does not exclude 4 *)

(* ================================================================== *)
(*  CP VIOLATION AS CRITERION                                          *)
(* ================================================================== *)

(** Does n generations give CP violation? *)
Definition has_cp_violation (n_gen : nat) : bool :=
  Nat.ltb 0 (n_cp_phases n_gen).

Lemma no_cp_1gen : has_cp_violation 1 = false.
Proof. reflexivity. Qed.

Lemma no_cp_2gen : has_cp_violation 2 = false.
Proof. reflexivity. Qed.

Lemma yes_cp_3gen : has_cp_violation 3 = true.
Proof. reflexivity. Qed.

Lemma yes_cp_4gen : has_cp_violation 4 = true.
Proof. reflexivity. Qed.

(** ★ MINIMUM generations for CP violation = 3 (written by hand; proved: min_generations_is_least) *)
Definition min_generations_for_cp : nat := 3%nat.

Theorem three_is_minimum :
  has_cp_violation 2 = false /\
  has_cp_violation 3 = true.
Proof. split; reflexivity. Qed.

(* ================================================================== *)
(*  L4 STOPS AT 3                                                      *)
(* ================================================================== *)

(** ★ L4 (Sufficient Reason): stop at MINIMUM sufficient *)
(** 3 generations gives 1 CP phase → sufficient for eta > 0 *)
(** 4 generations gives 3 CP phases → no new QUALITATIVE feature *)
(** L4: no sufficient reason for 4th generation (the reading; the formula below holds five values) *)

Theorem L4_stops_at_3 :
  (* 3 is first with CP *)
  has_cp_violation 3 = true /\
  (* All previous: no CP *)
  has_cp_violation 1 = false /\
  has_cp_violation 2 = false /\
  (* 3 is sufficient: gives >= 1 phase *)
  (1 <= n_cp_phases 3)%nat /\
  (* 4th adds quantity not quality *)
  (n_cp_phases 3 < n_cp_phases 4)%nat.
Proof.
  split; [|split; [|split; [|split]]].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold n_cp_phases. simpl. lia.
  - unfold n_cp_phases. simpl. lia.
Qed.

(** No CP below 3 generations *)
Theorem no_cp_below_3 : forall n,
  (n <= 2)%nat -> has_cp_violation n = false.
Proof.
  intros n Hn.
  destruct n as [|[|[|n']]]; try reflexivity; lia.
Qed.

(** CP from 3 generations onward *)
Theorem cp_from_3 : forall n,
  (3 <= n)%nat -> (1 <= n_cp_phases n)%nat.
Proof.
  intros n Hn.
  unfold n_cp_phases.
  (* (n-1)*(n-2)/2 >= 1 when n >= 3 *)
  assert (H1 : (2 <= n - 1)%nat) by lia.
  assert (H2 : (1 <= n - 2)%nat) by lia.
  assert (H3 : (2 <= (n - 1) * (n - 2))%nat).
  { apply Nat.le_trans with (2 * 1)%nat; [lia|].
    apply Nat.mul_le_mono; assumption. }
  apply Nat.div_le_lower_bound; lia.
Qed.

(** The phase count formula gives exact values *)
Theorem phase_counts :
  n_cp_phases 1 = 0%nat /\
  n_cp_phases 2 = 0%nat /\
  n_cp_phases 3 = 1%nat /\
  n_cp_phases 4 = 3%nat /\
  n_cp_phases 5 = 6%nat.
Proof. repeat split; reflexivity. Qed.

(** Phases grow with generations *)
Theorem phases_grow : forall n,
  (3 <= n)%nat -> (n_cp_phases n <= n_cp_phases (S n))%nat.
Proof.
  intros n Hn.
  unfold n_cp_phases.
  apply Nat.div_le_mono; [lia|].
  replace (S n - 1)%nat with n by lia.
  replace (S n - 2)%nat with (n - 1)%nat by lia.
  (* Goal: (n-1)*(n-2) <= n*(n-1) *)
  nia.
Qed.

(* ================================================================== *)
(*  COMPARISON WITH EXPERIMENT                                         *)
(* ================================================================== *)

(** SM: 3 generations observed *)
(** No 4th generation found (LEP: N_nu = 2.984 +/- 0.008) *)
(** Our derivation: 3 = minimum for CP (proved); L4 stops here (the reading: a premise) *)
(** = MATCHES experiment (the observed number stands in these comments, not in the formula) *)

Theorem three_generations_match_experiment :
  (* the constant is 3 (by definition) *)
  min_generations_for_cp = 3%nat /\
  (* 3 gives exactly 1 CP phase *)
  n_cp_phases 3 = 1%nat /\
  (* 2 gives no CP phases *)
  n_cp_phases 2 = 0%nat /\
  (* 4 gives more than needed *)
  (n_cp_phases 3 < n_cp_phases 4)%nat.
Proof.
  split; [|split; [|split]].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold n_cp_phases. simpl. lia.
Qed.

(* ================================================================== *)
(*  SUMMARY                                                            *)
(* ================================================================== *)

Theorem generations_summary :
  (* 1. Below 3: no CP *)
  (has_cp_violation 1 = false /\ has_cp_violation 2 = false) /\
  (* 2. At 3: CP exists *)
  has_cp_violation 3 = true /\
  (* 3. the constant is 3 (by definition) *)
  min_generations_for_cp = 3%nat /\
  (* 4. n_cp_phases(3) = 1 *)
  n_cp_phases 3 = 1%nat.
Proof.
  split; [|split; [|split]].
  - split; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Definition generations_theorem_count := 14%nat.

(* ================================================================== *)
(*  THE COUNT IN ONE FORMULA; THE CONSTANT TIED TO ITS NAME           *)
(* ================================================================== *)

(** (December 2026.)  The whole count of this file in one statement:
    n generations have CP violation exactly when n is at least 3.
    Left to right it is the lower bound (no_cp_below_3).  Right to
    left it says that the count excludes no number from 3 on
    (cp_from_3): 4, 5, ... pass as well. *)
Theorem cp_violation_iff_at_least_3 : forall n,
  has_cp_violation n = true <-> (3 <= n)%nat.
Proof.
  intro n. split.
  - intro H. destruct (Nat.le_gt_cases n 2) as [Hc | Hc].
    + rewrite (no_cp_below_3 n Hc) in H. discriminate.
    + lia.
  - intro H. unfold has_cp_violation. apply Nat.ltb_lt.
    pose proof (cp_from_3 n H). lia.
Qed.

(** The constant min_generations_for_cp is the number 3 written by
    hand.  This statement ties it to its name: it has CP violation,
    and it is at most every n that has. *)
Theorem min_generations_is_least :
  has_cp_violation min_generations_for_cp = true /\
  forall n, has_cp_violation n = true -> (min_generations_for_cp <= n)%nat.
Proof.
  split.
  - exact yes_cp_3gen.
  - intros n H. apply cp_violation_iff_at_least_3 in H. exact H.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (The notes stand at the end so that the lines above keep their
    numbers.)

    1. The formula n_cp_phases n = (n-1)(n-2)/2 is taken from physics
       by definition (the number of CP phases of the quark mixing
       matrix); the file computes with it.

    2. What is proved: no CP violation for n <= 2 (no_cp_below_3), at
       least one phase for n >= 3 (cp_from_3), the number of phases
       does not decrease (phases_grow).
       In one formula: cp_violation_iff_at_least_3.
       So the count gives a lower bound and leaves every number from 3
       on open; yes_cp_4gen is the case of four.

    3. min_generations_for_cp is the number 3 by definition, so the
       conjunct min_generations_for_cp = 3 is 3 = 3.
       That 3 is the least number with CP violation:
       min_generations_is_least.

    4. L4 (sufficient reason), read as: stop at the least sufficient
       number, stands in the comments.  No formula of this file
       contains it: L4_stops_at_3 is a name; its formula holds five
       computed values, and the import of LawsFromDistinction is used
       by no statement.  As a named premise (the least number with CP
       violation) it stands in GenerationsPositReduction.v: under it
       the number is 3 (generations_unique).  So: exactly three = the
       lower bound (proved) + the least is taken (premise).

    5. The comparison with experiment stands in the comments: the
       observed number (LEP) enters no formula.
       three_generations_match_experiment is a name; its formula holds
       the constant and three values of the count.

    6. three_is_minimum, L4_stops_at_3,
       three_generations_match_experiment and generations_summary are
       made of the same computed values; the general statements are
       no_cp_below_3, cp_from_3, phases_grow and the two above.

    PRICE: all 14 statements are closed (no axioms). *)
