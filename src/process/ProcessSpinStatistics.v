(** * ProcessSpinStatistics.v — Symmetric and Antisymmetric Rules in E/R/R

    Theory of Systems — Process Physics (Wave 4, Phase G4)

    Elements: exchange_sign, bosonic_partition, fermionic_partition
    Roles:    bosonic ↔ symmetric rules, fermionic ↔ antisymmetric rules
    Rules:    decomposition of a rule into two parts; spin is not defined here
    Status:   complete

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessERRSymmetry.
From ToS Require Import process.ProcessERRFermion.
From ToS Require Import process.ProcessPauliExclusion.

(* ================================================================== *)
(*  Part I: Exchange Sign (~8 Qed)                                    *)
(* ================================================================== *)

(** Symmetric part minus antisymmetric part: a fraction, not a sign +1 or -1 *)
Definition exchange_sign (sys : ERRSystem) (i j : nat) : Q :=
  rule_symmetric sys i j - rule_antisymmetric sys i j.

(** For bosonic systems: exchange sign = full rule *)
Lemma exchange_bosonic : forall sys i j,
  is_bosonic sys -> (i < err_nsites sys)%nat -> (j < err_nsites sys)%nat ->
  exchange_sign sys i j == err_rule sys i j.
Proof.
  intros sys i j Hb Hi Hj. unfold exchange_sign.
  assert (Ha := bosonic_antisymmetric_zero sys i j Hb Hi Hj).
  assert (Hd := rule_decomposition sys i j).
  lra.
Qed.

(** For fermionic systems: exchange sign = -full rule *)
Lemma exchange_fermionic : forall sys i j,
  is_fermionic sys -> (i < err_nsites sys)%nat -> (j < err_nsites sys)%nat ->
  exchange_sign sys i j == - err_rule sys i j.
Proof.
  intros sys i j Hf Hi Hj. unfold exchange_sign.
  assert (Hs := fermionic_symmetric_zero sys i j Hf Hi Hj).
  assert (Hd := rule_decomposition sys i j).
  lra.
Qed.

(** Symmetric part is symmetric *)
Lemma exchange_sym_part : forall sys i j,
  rule_symmetric sys i j == rule_symmetric sys j i.
Proof. intros. apply symmetric_is_symmetric. Qed.

(** Antisymmetric part flips *)
Lemma exchange_anti_part : forall sys i j,
  rule_antisymmetric sys i j == - rule_antisymmetric sys j i.
Proof. intros. apply antisymmetric_is_antisymmetric. Qed.

(** Decomposition: rule = sym + antisym *)
Lemma spin_stat_decomposition : forall sys i j,
  err_rule sys i j == rule_symmetric sys i j + rule_antisymmetric sys i j.
Proof. intros. apply rule_decomposition. Qed.

(* ================================================================== *)
(*  Part II: Pauli Principle Connection (~8 Qed)                     *)
(* ================================================================== *)

(** Pauli: fermionic self-interaction vanishes *)
Lemma pauli_from_antisymmetry : forall sys i,
  is_fermionic sys -> (i < err_nsites sys)%nat ->
  err_rule sys i i == 0.
Proof. intros. apply pauli_exclusion; assumption. Qed.

(** Bosonic case: the statement has the form x == x, true for every rule *)
Lemma bosonic_diagonal_reflexive : forall sys i,
  is_bosonic sys -> (i < err_nsites sys)%nat ->
  err_rule sys i i == err_rule sys i i.
Proof. intros. reflexivity. Qed.

(** Self-exchange sign for fermions *)
Lemma self_exchange_fermionic : forall sys i,
  is_fermionic sys -> (i < err_nsites sys)%nat ->
  exchange_sign sys i i == 0.
Proof.
  intros sys i Hf Hi. unfold exchange_sign.
  assert (Hs := fermionic_symmetric_zero sys i i Hf Hi Hi).
  assert (Ha : rule_antisymmetric sys i i == 0).
  { assert (Haa := antisymmetric_is_antisymmetric sys i i).
    lra. }
  lra.
Qed.

(** Self-exchange for bosons: equal to the rule itself *)
Lemma self_exchange_bosonic : forall sys i,
  is_bosonic sys -> (i < err_nsites sys)%nat ->
  exchange_sign sys i i == err_rule sys i i.
Proof.
  intros sys i Hb Hi. apply exchange_bosonic; assumption.
Qed.

(** Pauli absolute value *)
Lemma pauli_abs_zero : forall sys i,
  is_fermionic sys -> (i < err_nsites sys)%nat ->
  Qabs (err_rule sys i i) == 0.
Proof. intros. apply pauli_abs; assumption. Qed.

(* ================================================================== *)
(*  Part III: Partition Function (~9 Qed)                             *)
(* ================================================================== *)

(** Two short sums in the place of partition functions; no energy enters.
    For bosons: the first terms of the geometric series in x
    For fermions: 1 + x, at most one particle per site *)

(** Bosonic partition: at most the three terms 1 + x + x² *)
Definition bosonic_partition (x : Q) (n_terms : nat) : Q :=
  match n_terms with
  | 0%nat => 0
  | 1%nat => 1
  | 2%nat => 1 + x
  | _ => 1 + x + x * x
  end.

(** Fermionic partition: only 0 or 1 particle → 1 + x *)
Definition fermionic_partition (x : Q) : Q := 1 + x.

(** Bosonic partition at 1 term *)
Lemma bosonic_1 : forall x, bosonic_partition x 1 == 1.
Proof. intros. unfold bosonic_partition. ring. Qed.

(** Bosonic partition at 2 terms *)
Lemma bosonic_2 : forall x, bosonic_partition x 2 == 1 + x.
Proof. intros. unfold bosonic_partition. ring. Qed.

(** Fermionic partition is bosonic at 2 terms *)
Lemma fermion_boson_2 : forall x,
  fermionic_partition x == bosonic_partition x 2.
Proof. intros. unfold fermionic_partition, bosonic_partition. ring. Qed.

(** The bosonic sum of 3 terms is greater than the fermionic sum *)
Lemma bosonic_more_states : forall x,
  0 < x ->
  fermionic_partition x < bosonic_partition x 3.
Proof.
  intros x Hx. unfold fermionic_partition, bosonic_partition.
  assert (H : 0 < x * x).
  { apply Qmult_lt_0_compat; lra. }
  lra.
Qed.

(** Partition function positive *)
Lemma fermionic_partition_pos : forall x,
  0 < x ->
  0 < fermionic_partition x.
Proof. intros. unfold fermionic_partition. lra. Qed.

(** Bosonic partition positive *)
Lemma bosonic_partition_pos : forall x n,
  0 <= x -> (1 <= n)%nat ->
  0 < bosonic_partition x n.
Proof.
  intros x n Hx Hn. unfold bosonic_partition.
  destruct n; [lia|]. destruct n; [lra|]. destruct n; [lra|].
  assert (H : 0 <= x * x) by (apply Qmult_le_0_compat; lra).
  lra.
Qed.

(* ================================================================== *)
(*  Part IV: Summary                                                    *)
(* ================================================================== *)

Theorem symmetric_antisymmetric_rule_summary :
  (* Decomposition: rule = symmetric + antisymmetric *)
  (forall sys i j, err_rule sys i j ==
    rule_symmetric sys i j + rule_antisymmetric sys i j) /\
  (* Pauli exclusion for fermions *)
  (forall sys i, is_fermionic sys -> (i < err_nsites sys)%nat ->
    err_rule sys i i == 0) /\
  (* Bosonic sum of 3 terms > fermionic sum *)
  (forall x, 0 < x -> fermionic_partition x < bosonic_partition x 3).
Proof.
  split; [|split].
  - exact rule_decomposition.
  - exact pauli_exclusion.
  - exact bosonic_more_states.
Qed.

Theorem phase_G4_complete :
  (* Exchange sign for bosons = full rule *)
  (forall sys i j, is_bosonic sys ->
    (i < err_nsites sys)%nat -> (j < err_nsites sys)%nat ->
    exchange_sign sys i j == err_rule sys i j) /\
  (* Exchange sign for fermions = -full rule *)
  (forall sys i j, is_fermionic sys ->
    (i < err_nsites sys)%nat -> (j < err_nsites sys)%nat ->
    exchange_sign sys i j == - err_rule sys i j) /\
  (* Pauli from antisymmetry *)
  (forall sys i, is_fermionic sys -> (i < err_nsites sys)%nat ->
    err_rule sys i i == 0).
Proof.
  split; [|split].
  - exact exchange_bosonic.
  - exact exchange_fermionic.
  - exact pauli_exclusion.
Qed.
