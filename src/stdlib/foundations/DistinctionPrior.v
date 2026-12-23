(* DistinctionPrior.v *)
(* Elements: S_0 = 0, the name natural_nail, three assigned numbers *)
(* Roles: natural_nail is PH_nail by definition; the numbers are compared *)
(* Rules: 0 < 1 and 0 < 2; the grounds for the numbers are not formalized *)

From Coq Require Import QArith Lia Lqa.
From ToS Require Import stdlib.foundations.NailedSets.

Open Scope Q_scope.

(* ===== Distinction Prior: Process Starts at Zero ===== *)

(* The initial state: no distinction = S_0 *)
Definition S_0 : Q := 0.

(* S_0 is 0 by definition; no process and no entropy are defined here *)
Lemma process_starts_at_zero : S_0 == 0.
Proof. vm_compute. reflexivity. Qed.

(* natural_nail is a second name for PH_nail, set by definition *)
Definition natural_nail : NailedSet := PH_nail.

Lemma natural_nail_is_PH : natural_nail = PH_nail.
Proof. reflexivity. Qed.

(* Numbers of extra assumptions, assigned by definition *)
Definition PH_extra_assumptions : nat := 0%nat.
Definition BB_extra_assumptions : nat := 1%nat.
Definition TwoNail_extra_assumptions : nat := 2%nat.

Lemma PH_extra_zero : PH_extra_assumptions = 0%nat.
Proof. reflexivity. Qed.

Lemma BB_extra_one : BB_extra_assumptions = 1%nat.
Proof. reflexivity. Qed.

(* The number assigned to PH is less than each of the other two *)
Lemma occam_prefers_PH_over_BB :
  (PH_extra_assumptions < BB_extra_assumptions)%nat.
Proof. unfold PH_extra_assumptions, BB_extra_assumptions. lia. Qed.

Lemma occam_prefers_PH_over_TwoNail :
  (PH_extra_assumptions < TwoNail_extra_assumptions)%nat.
Proof. unfold PH_extra_assumptions, TwoNail_extra_assumptions. lia. Qed.

(* The number assigned to PH_nail is the least of the three assigned numbers *)
Lemma PH_is_minimal : forall n : NailedSet,
  (extra_assumptions PH_nail <= extra_assumptions n)%nat.
Proof.
  destruct n; simpl; lia.
Qed.

(* natural_nail = PH_nail holds by definition; the premise S_0 == 0 is not used *)
Lemma distinction_prior_implies_PH :
  S_0 == 0 -> natural_nail = PH_nail.
Proof.
  intros _. reflexivity.
Qed.

(* Two equalities to zero: the number assigned to PH, and S_0 *)
Lemma no_past_hypothesis_needed :
  PH_extra_assumptions = 0%nat /\ S_0 == 0.
Proof.
  split.
  - reflexivity.
  - vm_compute. reflexivity.
Qed.

(* The number assigned to BB is 1, and 0 < 1 *)
Lemma assigned_bb_one_and_ph_lt_bb :
  BB_extra_assumptions = 1%nat /\
  (PH_extra_assumptions < BB_extra_assumptions)%nat.
Proof.
  split.
  - reflexivity.
  - unfold PH_extra_assumptions, BB_extra_assumptions. lia.
Qed.
