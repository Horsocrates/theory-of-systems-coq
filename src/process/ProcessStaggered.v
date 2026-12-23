(** * ProcessStaggered.v - Staggered Fermions in 3+1D

    Theory of Systems - Phase 35: 3+1D Fermion Doubling (File 3)

    Elements: n_tastes, taste_splitting, sm_quarks, sm_leptons
    Roles:    number of tastes, taste splitting, count of components
    Rules:    n_tastes D = 2^(D/2); splitting 1/(K+1)^2 decreases in K
    Status:   complete

    Background, not formalized here: the 4 Dirac spinor components are
    distributed across 2^D = 16 lattice sites (in 3+1D), one component
    per site. Result: 16 doublers -> 4 tastes.

    STATUS: 11 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessFermion3D.
From ToS Require Import process.ProcessNielsenNinomiya.

(* ================================================================== *)
(*  Part I: Staggered Transformation  (~6 lemmas)                     *)
(* ================================================================== *)

(** Number of tastes: in D dimensions, staggering reduces 2^D -> 2^{D/2} *)
Definition n_tastes (D : nat) : nat := Nat.pow 2 (D / 2).

(** In 1D: 1 taste *)
Lemma tastes_1D : n_tastes 1 = 1%nat.
Proof. unfold n_tastes. simpl. reflexivity. Qed.

(** In 2D: 2 tastes *)
Lemma tastes_2D : n_tastes 2 = 2%nat.
Proof. unfold n_tastes. simpl. reflexivity. Qed.

(** In 3+1D: 4 tastes *)
Lemma tastes_4D : n_tastes 4 = 4%nat.
Proof. unfold n_tastes. simpl. reflexivity. Qed.

(** Reduction factor at D = 4: 2^4 / n_tastes 4 = 4 *)
Lemma staggered_reduction_4D :
  (Nat.pow 2 4 / n_tastes 4 = 4)%nat.
Proof. unfold n_tastes. simpl. reflexivity. Qed.

(** Tastes are always at least 1 *)
Lemma tastes_pos : forall D, (1 <= n_tastes D)%nat.
Proof.
  intros D. unfold n_tastes. apply Nat.le_trans with (Nat.pow 2 0).
  - simpl. lia.
  - apply Nat.pow_le_mono_r. lia. lia.
Qed.

(* ================================================================== *)
(*  Part II: Taste Splitting  (~4 lemmas)                             *)
(* ================================================================== *)

(** Taste splitting: mass difference between tastes *)
(** On lattice of size K: taken as 1/(K+1)^2 by definition *)
Definition taste_splitting (K : nat) : Q :=
  1 / inject_Z (Z.of_nat (S K * S K)).

(** Splitting is positive *)
Lemma splitting_positive : forall K, 0 < taste_splitting K.
Proof.
  intros K. unfold taste_splitting.
  apply Qlt_shift_div_l.
  - unfold Qlt, inject_Z. simpl.
    assert (H : (1 <= S K * S K)%nat) by lia. lia.
  - lra.
Qed.

(** Splitting decreases with K *)
Lemma splitting_decreases : forall K,
  taste_splitting (S K) < taste_splitting K.
Proof.
  intros K. unfold taste_splitting.
  apply Qlt_shift_div_l.
  - unfold Qlt, inject_Z. simpl.
    assert (H : (1 <= S (S K) * S (S K))%nat) by lia. lia.
  - rewrite Qmult_comm. unfold Qdiv.
    rewrite Qmult_assoc.
    apply Qlt_shift_div_r.
    + unfold Qlt, inject_Z. simpl.
      assert (H : (1 <= S K * S K)%nat) by lia. lia.
    + unfold Qlt, inject_Z. simpl.
      assert (H : (S K * S K < S (S K) * S (S K))%nat) by nia. lia.
Qed.

(** Concrete: splitting at K=4 *)
Lemma splitting_K4 : taste_splitting 4 == 1 # 25.
Proof. unfold taste_splitting. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Connection to Standard Model  (~4 lemmas)               *)
(* ================================================================== *)

(** In lattice QCD with staggered fermions: *)
(** 3 colors x 4 tastes x N_f flavors *)
(** Physical: 3 colors x 1 x N_f (take fourth root) *)

(** SM fermion count *)
Definition sm_quarks : nat := 6%nat.    (* u,d,s,c,b,t *)
Definition sm_leptons : nat := 6%nat.   (* e,mu,tau + 3 neutrinos *)
Definition sm_fermions : nat := (sm_quarks + sm_leptons)%nat.

Lemma sm_fermion_count : sm_fermions = 12%nat.
Proof. unfold sm_fermions, sm_quarks, sm_leptons. reflexivity. Qed.

Theorem sm_on_lattice :
  (* 6 quarks x 3 colors x 4 tastes = 72 staggered components *)
  (* 6 leptons x 1 color x 4 tastes = 24 staggered components *)
  (* Total: 96 components per lattice hypercube *)
  (* Without the factor 4 for tastes the count is 24 *)
  (* The fourth root and the SM content itself are not modelled here *)
  (sm_quarks * 3 * n_tastes 4 + sm_leptons * 1 * n_tastes 4 = 96)%nat.
Proof.
  unfold sm_quarks, sm_leptons, n_tastes. simpl. reflexivity.
Qed.

Theorem pow_2_4_is_16_and_3_times_4_is_12 :
  (* 3+1D doubling: 16 species per naive fermion *)
  (* The Nielsen-Ninomiya obstruction is not part of this statement *)
  (* Nor are the Wilson, staggered and domain wall constructions *)
  (* 3 * 4 = 12 is stated as bare numbers; the statement does not name the factors *)
  (* The count 6 + 6 = 12 of SM fermions is sm_fermion_count *)
  (Nat.pow 2 4 = 16)%nat /\ (3 * 4 = 12)%nat.
Proof. split; reflexivity. Qed.
