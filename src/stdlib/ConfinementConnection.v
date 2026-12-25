(** * ConfinementConnection.v -- a number classified by the thresholds 1/4 and 1/2
    Elements: ConfinementClass, classify_confinement, mass_gap_289_384
    Roles:    Names a class for a rational number; particles are not modelled here
    Rules:    All Q arithmetic, no Admitted
    Status:   Stdlib
    STATUS: 12 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs ZArith.
From Stdlib Require Import Lqa.

(** Confinement classification *)
Inductive ConfinementClass : Set :=
  | Free       (* gap < 1/4: electron-like *)
  | Transition (* 1/4 <= gap < 1/2: intermediate *)
  | Confined.  (* gap >= 1/2: quark-like *)

(** Classification function using Qle_bool. Defined BEFORE Q_scope. *)
Definition classify_confinement (gap : Q) : ConfinementClass :=
  if Qle_bool gap (1#4) then Free
  else if Qle_bool gap (1#2) then Transition
  else Confined.

Open Scope Q_scope.

(* ================================================================== *)
(*  CLASSIFICATION LEMMAS                                               *)
(* ================================================================== *)

Lemma classify_free_val : classify_confinement (186#1000) = Free.
Proof. vm_compute. reflexivity. Qed.

Lemma classify_transition_val : classify_confinement (371#1000) = Transition.
Proof. vm_compute. reflexivity. Qed.

Lemma classify_confined_val : classify_confinement (658#1000) = Confined.
Proof. vm_compute. reflexivity. Qed.

(** 186/1000 is classified Free: the statement of classify_free_val again *)
Lemma classify_186_of_1000_is_Free : classify_confinement (186#1000) = Free.
Proof. vm_compute. reflexivity. Qed.

(** 658/1000 is classified Confined: the statement of classify_confined_val again *)
Lemma classify_658_of_1000_is_Confined : classify_confinement (658#1000) = Confined.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  SIGNS AND ORDER OF GIVEN NUMBERS                                    *)
(* ================================================================== *)

(** 289/384 > 0; the number is gap_M0 1, see gap_at_beta_1 in gauge/ExactMassGap.v *)
Lemma mass_gap_289_384 : (289#384) > 0.
Proof. lra. Qed.

(** 5/36 < 3/4; the numbers were H_gap_23 and H_gap_12 of AtomicClassification.v (removed 2026-12-25) *)
Lemma ratio_5_36_lt_3_4 : (5#36) < (3#4).
Proof. lra. Qed.

(** 3/4 > 0 *)
Lemma ratio_3_4_pos : (3#4) > 0.
Proof. lra. Qed.

(** 5/36 > 0 *)
Lemma hydrogen_gap_2_positive : (5#36) > 0.
Proof. lra. Qed.

(** Gap ratio at strong confinement exceeds 1/2 (and thus is confined) *)
Lemma confinement_exceeds_half : (658#1000) > (1#2).
Proof. lra. Qed.

(** Transition boundary: 1/4 < 1/2 *)
Lemma transition_bounds : (1#4) < (1#2).
Proof. lra. Qed.

(* ================================================================== *)
(*  SUMMARY                                                             *)
(* ================================================================== *)

(** Two values of the classifier and two inequalities between given numbers *)
Theorem two_classes_and_two_inequalities :
  classify_confinement (186#1000) = Free /\
  classify_confinement (658#1000) = Confined /\
  (289#384) > 0 /\
  (5#36) < (3#4).
Proof.
  split; [| split; [| split]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - lra.
  - lra.
Qed.
