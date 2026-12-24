(** * BandwidthUncertainty.v — A typed-in table of five numbers growing with bandwidth
    Elements: max_uncertainty, hbar_eff, bandwidth_monotone
    Roles:    Each number is meant as the largest eigenvalue for its bandwidth
    Rules:    Comparisons of the typed-in values for bandwidth 1..5; 0 for 0 and above 5
    Status:   complete
    STATUS: 16 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Maximum Uncertainty by Bandwidth                           *)
(* ================================================================== *)

(** Typed-in values, meant as the largest eigenvalue for each bandwidth b:
    bandwidth=1: nearest-neighbor only (chain).
    bandwidth=2: next-nearest-neighbor included; and so on up to 5. For the 20x20
    matrix with 1/2 at distances 1..b recomputation gives 0.989, 1.947, 2.861,
    3.719 (the table has 3.702), 4.515: numerical values, not theorems. *)

Definition max_uncertainty (bandwidth : nat) : Q :=
  match bandwidth with
  | O => 0
  | S O => 989#1000
  | S (S O) => 1947#1000
  | S (S (S O)) => 2861#1000
  | S (S (S (S O))) => 3702#1000
  | S (S (S (S (S O)))) => 4515#1000
  | _ => 0
  end.

(* ================================================================== *)
(*  Part II: Concrete Values                                           *)
(* ================================================================== *)

Lemma max_uncertainty_1 : max_uncertainty 1 == 989#1000.
Proof. vm_compute. reflexivity. Qed.

Lemma max_uncertainty_2 : max_uncertainty 2 == 1947#1000.
Proof. vm_compute. reflexivity. Qed.

Lemma max_uncertainty_3 : max_uncertainty 3 == 2861#1000.
Proof. vm_compute. reflexivity. Qed.

Lemma max_uncertainty_4 : max_uncertainty 4 == 3702#1000.
Proof. vm_compute. reflexivity. Qed.

Lemma max_uncertainty_5 : max_uncertainty 5 == 4515#1000.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Monotonicity                                             *)
(* ================================================================== *)

Lemma bandwidth_monotone_12 : max_uncertainty 1 < max_uncertainty 2.
Proof. vm_compute. reflexivity. Qed.

Lemma bandwidth_monotone_23 : max_uncertainty 2 < max_uncertainty 3.
Proof. vm_compute. reflexivity. Qed.

Lemma bandwidth_monotone_34 : max_uncertainty 3 < max_uncertainty 4.
Proof. vm_compute. reflexivity. Qed.

Lemma bandwidth_monotone_45 : max_uncertainty 4 < max_uncertainty 5.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part IV: Effective hbar                                            *)
(* ================================================================== *)

(** hbar_eff = max_uncertainty / 2 *)
Definition hbar_eff (bandwidth : nat) : Q :=
  max_uncertainty bandwidth / 2.

Lemma hbar_eff_1 : hbar_eff 1 == 989#2000.
Proof. vm_compute. reflexivity. Qed.

Lemma hbar_eff_2 : hbar_eff 2 == 1947#2000.
Proof. vm_compute. reflexivity. Qed.

Lemma hbar_eff_3 : hbar_eff 3 == 2861#2000.
Proof. vm_compute. reflexivity. Qed.

Lemma local_minimal : hbar_eff 1 < hbar_eff 2.
Proof. vm_compute. reflexivity. Qed.

Lemma local_minimal_23 : hbar_eff 2 < hbar_eff 3.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part V: Bandwidth Ratio                                            *)
(* ================================================================== *)

(** Ratio of bandwidth-5 to bandwidth-1 uncertainty *)
Lemma bandwidth_ratio_gt_4 : max_uncertainty 5 / max_uncertainty 1 > 4.
Proof.
  unfold max_uncertainty. vm_compute. reflexivity.
Qed.

(** The ratio 4515/989 is approximately 4.57 *)
Lemma bandwidth_ratio_concrete :
  max_uncertainty 5 / max_uncertainty 1 == 4515#989.
Proof. vm_compute. reflexivity. Qed.
