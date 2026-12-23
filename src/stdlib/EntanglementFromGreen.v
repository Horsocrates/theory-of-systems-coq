(* EntanglementFromGreen.v *)
(* Elements: eigenvalue ratios, entanglement probabilities, entropy approximations *)
(* Roles: qpow_ent computes powers, p_entangle gives mixture probability *)
(* Rules: the ratio 28/37 is given; no Green function occurs in this file *)

From Stdlib Require Import QArith.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

(** * Local Qpow *)

Fixpoint qpow_ent (q : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S m => q * qpow_ent q m
  end.

(** * Eigenvalue ratio for 1D Ising at beta=1: 28/37 = (7/3)/(37/12), see ratio_value in IsingAsZeta.v *)

Definition eigen_ratio : Q := 28#37.

Definition ising_ratio_b1 : Q := 28#37.

(** * Entanglement probability from ratio *)
(* p(L) = (1 + ratio^L) / 2: probability of even parity *)

Definition p_entangle (ratio : Q) (L : nat) : Q :=
  (1 + qpow_ent ratio L) / 2.

(** * Concrete values *)

Lemma qpow_ent_0 : forall q, qpow_ent q O == 1.
Proof. intros. simpl. reflexivity. Qed.

Lemma qpow_ent_1 : forall q, qpow_ent q (S O) == q * 1.
Proof. intros. simpl. reflexivity. Qed.

Lemma p_L1 : p_entangle ising_ratio_b1 (S O) == 65#74.
Proof. unfold p_entangle, ising_ratio_b1. vm_compute. reflexivity. Qed.

Lemma p_L2 : p_entangle ising_ratio_b1 (S (S O)) == 2153#2738.
Proof. unfold p_entangle, ising_ratio_b1. vm_compute. reflexivity. Qed.

(** * Entropy with a second-order Taylor polynomial in place of ln *)
(* S_ent = -p*ln(p) - (1-p)*ln(1-p) *)
(* ln(p) ~ (p-1) - (p-1)^2/2 for p near 1; used here also for 1-p, far from 1 *)
(* We compute S for specific p values as existentials *)

Definition pade_ln_approx (p : Q) : Q :=
  let x := p - 1 in
  x - (x * x) / 2.

Definition entanglement_entropy (p : Q) : Q :=
  let q := 1 - p in
  -(p * pade_ln_approx p) - q * pade_ln_approx q.

(** * S(L=1) exists and is positive *)

Lemma S_L1 : exists S1 : Q, S1 == entanglement_entropy (65#74) /\ 0 < S1.
Proof.
  exists (entanglement_entropy (65#74)).
  split.
  - reflexivity.
  - unfold entanglement_entropy, pade_ln_approx, Qlt.
    vm_compute. reflexivity.
Qed.

(** * S(L=2) is a rational number: 0.4200, against 0.2671 at L=1 (numerical value, not a theorem) *)

Lemma S_L2 : exists S2 : Q, S2 == entanglement_entropy (2153#2738).
Proof.
  exists (entanglement_entropy (2153#2738)).
  reflexivity.
Qed.

(** * Ratio is between 0 and 1 *)

Lemma eigen_ratio_pos : 0 < eigen_ratio.
Proof. unfold eigen_ratio, Qlt. vm_compute. reflexivity. Qed.

Lemma eigen_ratio_lt_1 : eigen_ratio < 1.
Proof. unfold eigen_ratio, Qlt. vm_compute. reflexivity. Qed.

(** * p_entangle at 28/37 and L = 1 is between 1/2 and 1 *)

Lemma p_L1_gt_half : (1#2) < p_entangle ising_ratio_b1 (S O).
Proof. unfold p_entangle, ising_ratio_b1, Qlt. vm_compute. reflexivity. Qed.

Lemma p_L1_le_1 : p_entangle ising_ratio_b1 (S O) < 1.
Proof. unfold p_entangle, ising_ratio_b1, Qlt. vm_compute. reflexivity. Qed.

(** * The second power of 28/37 is below the first *)

Lemma qpow_ratio_decreases :
  qpow_ent ising_ratio_b1 (S (S O)) < qpow_ent ising_ratio_b1 (S O).
Proof. unfold ising_ratio_b1, Qlt. vm_compute. reflexivity. Qed.

(** * Summary *)

Theorem ratio_28_37_entropy_summary :
  (* Ratio is in (0,1) *)
  0 < eigen_ratio /\ eigen_ratio < 1 /\
  (* p(L=1) is concrete *)
  p_entangle ising_ratio_b1 (S O) == 65#74 /\
  (* Entropy at L=1 exists and is positive *)
  (exists S1 : Q, S1 == entanglement_entropy (65#74) /\ 0 < S1).
Proof.
  split. { unfold eigen_ratio, Qlt. vm_compute. reflexivity. }
  split. { unfold eigen_ratio, Qlt. vm_compute. reflexivity. }
  split. { unfold p_entangle, ising_ratio_b1. vm_compute. reflexivity. }
  exact S_L1.
Qed.
