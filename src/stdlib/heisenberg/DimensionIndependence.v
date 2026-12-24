(** * DimensionIndependence.v — Mean square per site for d = 1, 2, 3 at K = 10 and K = 5
    Elements: tr_comm_sq_1d/2d/3d, total_sites, rms_per_site
    Roles:    Higher-dim formulas are the 1d formula times K or K^2, by definition
    Rules:    mean per site 9/20 at K = 10 and 2/5 at K = 5, for d = 1, 2, 3
    Status:   complete
    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Trace of Commutator Squared in d Dimensions                *)
(* ================================================================== *)

(** 1d: the formula (K-1)/2, typed in; the matrix is not defined here *)
Definition tr_comm_sq_1d (K : nat) : Q :=
  (inject_Z (Z.of_nat K) - 1) / 2.

(** 2d: one direction, (K-1)/2 on each of K rows: K * (K-1)/2;
    counting all d directions would add a factor d *)
Definition tr_comm_sq_2d (K : nat) : Q :=
  inject_Z (Z.of_nat K) * tr_comm_sq_1d K.

(** 3d: K^2 * (K-1)/2 *)
Definition tr_comm_sq_3d (K : nat) : Q :=
  inject_Z (Z.of_nat K) * inject_Z (Z.of_nat K) * tr_comm_sq_1d K.

(* ================================================================== *)
(*  Part II: Total Sites                                               *)
(* ================================================================== *)

Definition total_sites_1d (K : nat) : Q := inject_Z (Z.of_nat K).
Definition total_sites_2d (K : nat) : Q := inject_Z (Z.of_nat (K * K)).
Definition total_sites_3d (K : nat) : Q := inject_Z (Z.of_nat (K * K * K)).

Lemma sites_2d_10 : total_sites_2d 10 == 100.
Proof. vm_compute. reflexivity. Qed.

Lemma sites_3d_10 : total_sites_3d 10 == 1000.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Concrete Trace Values                                    *)
(* ================================================================== *)

Lemma dim_1d_concrete : tr_comm_sq_1d 10 == 9#2.
Proof. vm_compute. reflexivity. Qed.

Lemma dim_2d_concrete : tr_comm_sq_2d 10 == 45.
Proof. vm_compute. reflexivity. Qed.

Lemma dim_3d_concrete : tr_comm_sq_3d 10 == 450.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part IV: Mean Square per Site for d = 1, 2, 3                     *)
(* ================================================================== *)

(** mean square per site = formula / total_sites; no root is taken *)
Definition rms_per_site_1d (K : nat) : Q :=
  tr_comm_sq_1d K / total_sites_1d K.

Definition rms_per_site_2d (K : nat) : Q :=
  tr_comm_sq_2d K / total_sites_2d K.

Definition rms_per_site_3d (K : nat) : Q :=
  tr_comm_sq_3d K / total_sites_3d K.

Lemma rms_per_site_1d_10 : rms_per_site_1d 10 == 9#20.
Proof. vm_compute. reflexivity. Qed.

Lemma rms_per_site_2d_10 : rms_per_site_2d 10 == 9#20.
Proof. vm_compute. reflexivity. Qed.

Lemma rms_per_site_3d_10 : rms_per_site_3d 10 == 9#20.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part V: The Same Value for d = 1, 2, 3 (K = 10)                   *)
(* ================================================================== *)

(** At K = 10 the value per site is 9/20 for d = 1, 2 and 3 *)
Theorem dimension_independence_10 :
  rms_per_site_1d 10 == 9#20 /\
  rms_per_site_2d 10 == 9#20 /\
  rms_per_site_3d 10 == 9#20.
Proof.
  split; [exact rms_per_site_1d_10|].
  split; [exact rms_per_site_2d_10|].
  exact rms_per_site_3d_10.
Qed.

(** Also verify for K=5 *)
Lemma rms_per_site_1d_5 : rms_per_site_1d 5 == 2#5.
Proof. vm_compute. reflexivity. Qed.

Lemma rms_per_site_2d_5 : rms_per_site_2d 5 == 2#5.
Proof. vm_compute. reflexivity. Qed.

Lemma rms_per_site_3d_5 : rms_per_site_3d 5 == 2#5.
Proof. vm_compute. reflexivity. Qed.

Theorem dimension_independence_5 :
  rms_per_site_1d 5 == 2#5 /\
  rms_per_site_2d 5 == 2#5 /\
  rms_per_site_3d 5 == 2#5.
Proof.
  split; [exact rms_per_site_1d_5|].
  split; [exact rms_per_site_2d_5|].
  exact rms_per_site_3d_5.
Qed.
