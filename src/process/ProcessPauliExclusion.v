(** * ProcessPauliExclusion.v — R(e,e) = 0 from Antisymmetry

    Theory of Systems — Step 4 Phase 21: Fermions from E/R/R (File 2)

    Elements: pauli_exclusion, occupation bounds, fermionic path weight
    Roles:    R(e,e) = -R(e,e) -> 2R(e,e) = 0 -> R(e,e) = 0
    Rules:    antisymmetric Rules force exclusion (derived, not postulated)
    Status:   complete

    For antisymmetric Rule: R(e,e) = -R(e,e) -> 2R(e,e) = 0 -> R(e,e) = 0.
    Proved: an antisymmetric Rule is zero on the diagonal, R(i,i) = 0.
    Reading: the Pauli principle; particles do not occur in the statement.

    STATUS: 16 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessERRSymmetry.
From ToS Require Import process.ProcessERRFermion.

(* ================================================================== *)
(*  Part I: The Core Result  (~7 lemmas)                              *)
(* ================================================================== *)

(** THE PAULI EXCLUSION FROM ANTISYMMETRY *)
Theorem pauli_exclusion : forall sys i,
  is_fermionic sys ->
  (i < err_nsites sys)%nat ->
  err_rule sys i i == 0.
Proof.
  intros sys i Hferm Hi.
  (* R(i,i) = -R(i,i) by antisymmetry *)
  specialize (Hferm i i Hi Hi).
  (* Hferm : err_rule sys i i == - err_rule sys i i *)
  (* => 2 * R(i,i) = 0 => R(i,i) = 0 *)
  lra.
Qed.

(** R(i,i) equals itself; a nonzero value is given by constant_self_nonzero *)
Lemma boson_diagonal_refl : forall sys i,
  is_bosonic sys ->
  (i < err_nsites sys)%nat ->
  err_rule sys i i == err_rule sys i i.
Proof.
  intros. reflexivity.
Qed.

(** Concrete example: constant rule R(i,j) = 1 is bosonic *)
Definition constant_err (n : nat) : ERRSystem := {|
  err_nsites := n;
  err_nroles := 1;
  err_role := fun _ => 0%nat;
  err_rule := fun _ _ => 1;
  err_role_valid := fun i Hi => Nat.lt_0_succ 0
|}.

Lemma constant_is_bosonic : forall n, is_bosonic (constant_err n).
Proof.
  intros n i j Hi Hj. unfold constant_err. simpl. reflexivity.
Qed.

Lemma constant_self_nonzero : forall n,
  (0 < n)%nat ->
  ~ (err_rule (constant_err n) 0 0 == 0).
Proof.
  intros n Hn Habs. simpl in Habs.
  unfold Qeq in Habs. simpl in Habs. lia.
Qed.

(** The asymmetry: bosons can pile up, fermions cannot *)
Theorem boson_fermion_contrast :
  (* Bosonic R(e,e) can be nonzero (no constraint from symmetry) *)
  ~ (err_rule (constant_err 1) 0 0 == 0) /\
  (* Fermionic R(e,e) = 0 always (forced by antisymmetry) *)
  (forall sys i, is_fermionic sys -> (i < err_nsites sys)%nat ->
    err_rule sys i i == 0).
Proof.
  split.
  - apply constant_self_nonzero. lia.
  - intros. apply pauli_exclusion; auto.
Qed.

(** Pauli exclusion as an inequality: |R(e,e)| = 0 *)
Lemma pauli_abs : forall sys i,
  is_fermionic sys ->
  (i < err_nsites sys)%nat ->
  Qabs (err_rule sys i i) == 0.
Proof.
  intros sys i Hf Hi.
  rewrite (pauli_exclusion sys i Hf Hi).
  unfold Qabs. simpl. reflexivity.
Qed.

(* ================================================================== *)
(*  Part II: Occupation Numbers  (~7 lemmas)                          *)
(* ================================================================== *)

(** At each site: how many same-Role elements can coexist? *)
(** Fermionic: the bound is defined as the number of Roles, not derived *)
(** Bosonic: no bound is defined *)

Definition max_occupation_fermionic (sys : ERRSystem) : nat :=
  err_nroles sys.

(** For 2 Roles (like spin up/down): max 2 fermions per site *)
Lemma two_role_max_two : forall sys,
  err_nroles sys = 2%nat ->
  max_occupation_fermionic sys = 2%nat.
Proof.
  intros sys H. unfold max_occupation_fermionic. exact H.
Qed.

(** For n Roles: max n fermions per site *)
Lemma n_role_max_n : forall sys,
  max_occupation_fermionic sys = err_nroles sys.
Proof.
  intros. unfold max_occupation_fermionic. reflexivity.
Qed.

(** Occupation is bounded by nroles *)
Lemma occupation_bounded : forall sys,
  (max_occupation_fermionic sys <= err_nroles sys)%nat.
Proof.
  intros. unfold max_occupation_fermionic. lia.
Qed.

(** Shell structure: n_roles determines max occupancy *)
Theorem max_occupation_is_nroles :
  (* For atomic orbitals: Role = (n, l, ml, ms) quantum numbers *)
  (* n Roles at each site -> max n fermions per site *)
  (* The statement unfolds the definition; the periodic table is a reading *)
  forall sys, max_occupation_fermionic sys = err_nroles sys.
Proof. intros. apply n_role_max_n. Qed.

(** Proved: the constant Rule is nonzero on the diagonal. Below: a reading *)
Theorem constant_rule_diagonal_nonzero :
  (* For bosonic systems: R(e,e) != 0 in general *)
  (* No exclusion, unlimited occupation *)
  (* Example: photons in a laser cavity *)
  ~ (err_rule (constant_err 1) 0 0 == 0).
Proof. apply constant_self_nonzero. lia. Qed.

(* ================================================================== *)
(*  Part III: Fermionic Path Sum  (~6 lemmas)                         *)
(* ================================================================== *)

(** Consecutive pairs from a list *)
Fixpoint consecutive_pairs (l : list nat) : list (nat * nat) :=
  match l with
  | [] => []
  | [_] => []
  | x :: ((y :: _) as rest) => (x, y) :: consecutive_pairs rest
  end.

(** Path weight: product of Rules along path *)
Definition fermionic_path_weight (sys : ERRSystem) (path : list nat) : Q :=
  fold_left (fun acc p =>
    match p with
    | (i, j) => acc * err_rule sys i j
    end) (consecutive_pairs path) 1.

(** Empty path has weight 1 *)
Lemma path_weight_empty : forall sys,
  fermionic_path_weight sys [] == 1.
Proof.
  intros. unfold fermionic_path_weight. simpl. reflexivity.
Qed.

(** Single site has weight 1 *)
Lemma path_weight_single : forall sys x,
  fermionic_path_weight sys [x] == 1.
Proof.
  intros. unfold fermionic_path_weight. simpl. reflexivity.
Qed.

(** Two-site path *)
Lemma path_weight_two : forall sys x y,
  fermionic_path_weight sys [x; y] == err_rule sys x y.
Proof.
  intros. unfold fermionic_path_weight. simpl. ring.
Qed.

(** The weight of a two-site path is the value of the Rule *)
Theorem path_weight_two_restated :
  (* Not proved here: if a loop has an odd number of edge reversals, *)
  (* its weight is negative, if even, positive; *)
  (* the sign = (-1)^(number of exchanges) *)
  (* The fermionic determinant of lattice QFT does not occur here *)
  forall sys x y,
  fermionic_path_weight sys [x; y] == err_rule sys x y.
Proof. intros. apply path_weight_two. Qed.

(** Connection to lattice fermion determinant *)
Theorem path_weight_empty_restated :
  (* Proved: the weight of the empty path is 1 *)
  (* A sum over paths is not defined in this file *)
  (* The discrete fermionic path integral is a reading *)
  forall sys, fermionic_path_weight sys [] == 1.
Proof. intros. apply path_weight_empty. Qed.
