(** * ProcessLatticeFermion.v — Fermion Dynamics on the Process Lattice

    Theory of Systems — Step 4 Phase 21: Fermions from E/R/R (File 4)

    Elements: fermion_hopping, fermion_gap, fermion_has_mass
    Roles:    hopping matrix eigenvalues, fermion mass spectrum
    Rules:    gap = smallest eigenvalue spacing, mass from spectral gap
    Status:   complete

    The spectrum here is a model: level k of a lattice with n sites
    is the number k/n, set by the definition fermion_eigenvalue.
    fermion_hopping is the diagonal operator with these numbers; it depends
    on the number of sites only, err_rule does not enter its definition.
    fermion_gap is the difference of the levels 1 and 0.

    STATUS: 11 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessBounds.
From ToS Require Import process.ProcessERRSymmetry.
From ToS Require Import process.ProcessERRFermion.
From ToS Require Import process.ProcessOperatorFA.
From ToS Require Import process.ProcessSpectral.

(* ================================================================== *)
(*  Part I: Hopping Matrix  (~6 lemmas)                               *)
(* ================================================================== *)

(** Model spectrum: the antisymmetric part of Rules is not used in it *)
(** Eigenvalues of antisymmetric matrix are purely imaginary *)
(** Over Q: we track |eigenvalue| *)

(** Simplified: eigenvalues proportional to k/n *)
Definition fermion_eigenvalue (n : nat) (k : nat) : Q :=
  match n with
  | O => 0
  | S m => inject_Z (Z.of_nat k) * (1 # (Pos.of_nat (S m)))
  end.

(** Fermion hopping operator *)
Definition fermion_hopping (sys : ERRSystem) : OperatorProcess :=
  diag_operator (fun k => fermion_eigenvalue (err_nsites sys) k).

(** Eigenvalue at k=0 is 0 (ground state) *)
Lemma fermion_eigenvalue_0 : forall n,
  fermion_eigenvalue n 0 == 0.
Proof.
  intros n. destruct n; unfold fermion_eigenvalue; simpl; ring.
Qed.

(** Eigenvalue is non-negative *)
Lemma fermion_eigenvalue_nonneg : forall n k,
  0 <= fermion_eigenvalue n k.
Proof.
  intros n k. destruct n as [|m].
  - simpl. lra.
  - unfold fermion_eigenvalue.
    apply Qmult_le_0_compat.
    + unfold Qle, inject_Z. simpl. lia.
    + unfold Qle. simpl. lia.
Qed.

(** Eigenvalues increase with k *)
Lemma fermion_eigenvalue_increasing : forall n k,
  (0 < n)%nat ->
  fermion_eigenvalue n k <= fermion_eigenvalue n (S k).
Proof.
  intros n k Hn. destruct n as [|m].
  - lia.
  - unfold fermion_eigenvalue.
    apply Qmult_le_compat_r.
    + unfold Qle. simpl. lia.
    + unfold Qle, inject_Z. simpl. lia.
Qed.

(** Fermion spectral gap: |lambda_1| - |lambda_0| *)
Definition fermion_gap (sys : ERRSystem) : Q :=
  fermion_eigenvalue (err_nsites sys) 1 - fermion_eigenvalue (err_nsites sys) 0.

(** Fermion gap simplifies to 1/n *)
Lemma fermion_gap_eq : forall sys,
  (0 < err_nsites sys)%nat ->
  fermion_gap sys == fermion_eigenvalue (err_nsites sys) 1.
Proof.
  intros sys Hn.
  unfold fermion_gap. rewrite fermion_eigenvalue_0. ring.
Qed.

(** Fermion gap positive for finite lattice *)
Lemma fermion_gap_pos : forall sys,
  (0 < err_nsites sys)%nat ->
  0 < fermion_gap sys.
Proof.
  intros sys Hn. rewrite fermion_gap_eq by exact Hn.
  destruct (err_nsites sys) as [|m] eqn:Heq.
  - lia.
  - unfold fermion_eigenvalue. simpl.
    unfold Qlt. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part II: Fermion Mass from E/R/R  (~5 lemmas)                     *)
(* ================================================================== *)

(** Massless fermion: gap -> 0 as lattice refines *)
(** Massive fermion: gap stays positive (PMG-like) *)

Definition fermion_has_mass (sys_family : nat -> ERRSystem) : Prop :=
  exists eps, 0 < eps /\
    forall n, eps <= fermion_gap (sys_family n).

(** Connection to gauge sector *)
Theorem fermion_gap_pos_nonempty :
  (* From one E/R/R system: *)
  (* Symmetric Rules -> boson masses (gauge gap) *)
  (* Antisymmetric Rules -> fermion masses (fermion gap) *)
  (* Both in Q, both process-valued *)
  (* Concrete: fermion gap is positive for any nonempty system *)
  forall sys, (0 < err_nsites sys)%nat -> 0 < fermion_gap sys.
Proof. intros. apply fermion_gap_pos. exact H. Qed.

(** Fermion gap equals the level k = 1 *)
Theorem fermion_gap_scales :
  (* By definition the level k = 1 of a lattice with n sites is 1/n. *)
  (* Not proved here: in the continuum limit the gap tends to 0 *)
  (* (a role-limit) = massless fermion unless protected by symmetry. *)
  (* Proved: fermion gap equals the level k = 1 *)
  forall sys, (0 < err_nsites sys)%nat ->
  fermion_gap sys == fermion_eigenvalue (err_nsites sys) 1.
Proof. intros. apply fermion_gap_eq. exact H. Qed.

(** Levels do not decrease with the number k *)
Theorem fermion_levels_nondecreasing :
  (* fermion_has_mass is only defined above: a positive lower bound *)
  (* for the gaps of a family of lattices. The statement here does *)
  (* not use it and gives no criterion of mass. *)
  (* Proved: level k is at most level k+1 when n > 0 *)
  forall n k, (0 < n)%nat ->
  fermion_eigenvalue n k <= fermion_eigenvalue n (S k).
Proof. intros. apply fermion_eigenvalue_increasing. exact H. Qed.

(* ================================================================== *)
(*  Part III: Fermion-Gauge Coupling  (~5 lemmas)                     *)
(* ================================================================== *)

(** Every Rule is its symmetric part plus its antisymmetric part *)
Theorem rule_sym_antisym_split :
  (* No gauge transformation enters the statement. *)
  (* The minimal coupling D = d + A is not formalized here. *)
  (* Below, A is the antisymmetric part, not a gauge field. *)
  (* Proved: R = S + A decomposition holds for any ERR system *)
  forall sys i j,
  err_rule sys i j == rule_symmetric sys i j + rule_antisymmetric sys i j.
Proof. intros. apply rule_decomposition. Qed.

(** The level k = 0 is zero for every n *)
Theorem fermion_level_zero :
  (* No determinant is defined in this file, *)
  (* and fermion doubling is not treated in it. *)
  (* Proved: eigenvalue at k=0 is zero (same as fermion_eigenvalue_0) *)
  forall n, fermion_eigenvalue n 0 == 0.
Proof. exact fermion_eigenvalue_0. Qed.

(** The antisymmetric part of the Rules vanishes on the diagonal *)
Theorem rule_antisymmetric_diag_zero :
  (* No inverse matrix is defined in this file. *)
  (* fermion_hopping has the number 0 at k = 0 (fermion_eigenvalue_0). *)
  (* The propagator of physics is not formalized here. *)
  (* Proved: antisymmetric diagonal is zero *)
  forall sys i, rule_antisymmetric sys i i == 0.
Proof. intros. apply antisymmetric_diagonal. Qed.
