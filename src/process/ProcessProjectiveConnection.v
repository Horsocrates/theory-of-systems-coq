(* ProcessProjectiveConnection.v — Reflexivity of equality of projective elements *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import projective.ProjectiveSystem.
From ToS Require Import projective.ConnectionTheorems.
Open Scope Q_scope.

(** Reading: a P4 process as an element of a projective system *)
(** The correspondence RealProcess f <-> ProjElem P is not proved here *)
(** Nor is a statement about CauchySeq; see cauchy_is_proj_elem in projective/ProjectiveSystem.v *)

Theorem p4_projective_refl : forall P (x : ProjElem P), proj_elem_eq x x.
Proof. exact proj_elem_eq_refl. Qed.

(** Vocabulary, not statements of this file: *)
(** RealProcess = nat -> Q; a ProjElem is a compatible choice at every level *)
(** observe_at n = the element at level n *)
(** proj_elem_eq is ps_eq at every level; its relation to cauchy_equiv is not proved here *)

Theorem proj_elem_eq_reflexivity_copy :
  forall P (x : ProjElem P), proj_elem_eq x x.
Proof. exact proj_elem_eq_refl. Qed.

Definition projective_count := 2%nat.
