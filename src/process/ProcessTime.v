(** * ProcessTime.v — Time as the Inductive Constructor S

    Theory of Systems — Process Physics (Phase 15A, File 4)

    Elements: state at time, time irreversibility, geometry complexity
    Roles:    time = nat, arrow = S, Big Bang = O
    Rules:    no before O, complexity increases, evolution = iteration
    Status:   complete

    Under P4: time is not a coordinate on R. Time IS the process.
    The nat constructor S is the "tick" of time.
    Arrow of time = direction of S (O → S O → S(S O) → ...)
    "Before Big Bang" = "before O" = ill-formed.

    STATUS: 14 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import Classical.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessGeomCategory.
From ToS Require Import process.ProcessGGAdjProcess.

(* ================================================================== *)
(*  Part I: Time as nat  (~6 Qed)                                     *)
(* ================================================================== *)

(** Time step = the constructor S.
    State at time t = process evaluated at nat t. *)
Definition state_at_time (proc : RealProcess) (t : nat) : Q := proc t.

(** State at time = process evaluation *)
Lemma state_at_time_eq : forall proc t,
  state_at_time proc t == proc t.
Proof. intros. unfold state_at_time. reflexivity. Qed.

(** ★ "Before the Big Bang" is ill-formed under P4.
    O is the initial state of any process.
    There is no nat before O — this is structural, not a choice.
    Any left-inverse of S (like Nat.pred) must map O → O:
    it cannot "go before O". *)
Theorem no_before_O : forall n, (O <= n)%nat.
Proof. intros. lia. Qed.

(** Time irreversibility: no exact recurrence *)
Definition time_irreversible (proc : RealProcess) : Prop :=
  forall t1 t2, (t1 < t2)%nat -> ~ (proc t1 == proc t2).

(** Constant processes are NOT time-irreversible *)
Lemma const_not_irreversible : forall q,
  ~ time_irreversible (const_process q).
Proof.
  intros q H. unfold time_irreversible in H.
  apply (H 0 1)%nat.
  - lia.
  - unfold const_process. reflexivity.
Qed.

(** ★ Reading under P4: the stages of a process are numbered by nat, not by R.
    The process is defined at discrete stages 0, 1, 2, ...
    Proved here: 0 <= n for every n; continuous time is not in the statement. *)
Theorem stage_index_nonneg :
  forall n, (O <= n)%nat.
Proof. exact no_before_O. Qed.

(** ★ Reading: arrow of time = direction of S (O → S O → S(S O) → ...).
    Proved here: the constant process 0 is not time_irreversible,
    so the property is not shared by all processes. *)
Theorem zero_process_not_irreversible :
  ~ time_irreversible (const_process 0).
Proof. exact (const_not_irreversible 0). Qed.

(* ================================================================== *)
(*  Part II: Cosmological Arrow  (~6 Qed)                             *)
(* ================================================================== *)

(** Geometry complexity: vertices + edges *)
Definition geometry_complexity (G : QGeometry) : nat :=
  geom_nvertices G + length (geom_edges G).

(** Complexity as a process *)
Definition complexity_process (G_family : nat -> QGeometry) : RealProcess :=
  fun n => inject_Z (Z.of_nat (geometry_complexity (G_family n))).

(** ★ The "Big Bang" = O: simplest possible geometry *)
Theorem empty_geom_complexity_zero :
  geometry_complexity (empty_geom 0) = 0%nat.
Proof. unfold geometry_complexity. simpl. reflexivity. Qed.

(** Complexity is nonneg *)
Lemma complexity_nonneg : forall G,
  (0 <= geometry_complexity G)%nat.
Proof. intros. unfold geometry_complexity. lia. Qed.

(** Refining geometry increases complexity *)
Lemma refining_increases_complexity :
  forall G_family,
    (forall n, (geom_nvertices (G_family n) <=
               geom_nvertices (G_family (S n)))%nat) ->
    (forall n, (length (geom_edges (G_family n)) <=
               length (geom_edges (G_family (S n))))%nat) ->
    forall n, complexity_process G_family n <=
              complexity_process G_family (S n).
Proof.
  intros G_family Hv He n.
  unfold complexity_process, geometry_complexity.
  unfold inject_Z, Qle. simpl.
  specialize (Hv n). specialize (He n). lia.
Qed.

(** ★ Reading: geometry_complexity in the role of entropy (second law).
    Proved here: complexity is nonnegative. refining_increases_complexity: it does not
    decrease if the numbers of vertices and edges do not decrease. *)
Theorem geometry_complexity_ge_zero :
  forall G, (0 <= geometry_complexity G)%nat.
Proof. exact complexity_nonneg. Qed.

(* ================================================================== *)
(*  Part III: Discrete Dynamics  (~6 Qed)                             *)
(* ================================================================== *)

(** Evolution: state_{n+1} = T(state_n).
    This is iteration of a transition function T. *)
Definition time_evolution (T : Q -> Q) (initial : Q) : RealProcess :=
  fun n => Nat.iter n T initial.

(** Evolution step: S n applies T one more time *)
Lemma evolution_step : forall T init n,
  time_evolution T init (S n) = T (time_evolution T init n).
Proof. intros. unfold time_evolution. simpl. reflexivity. Qed.

(** Evolution at time 0: initial state *)
Lemma evolution_zero : forall T init,
  time_evolution T init 0%nat = init.
Proof. intros. unfold time_evolution. simpl. reflexivity. Qed.

(** Identity evolution = constant process *)
Lemma identity_evolution : forall q n,
  time_evolution (fun x => x) q n = q.
Proof.
  intros q n. unfold time_evolution. induction n.
  - simpl. reflexivity.
  - simpl. exact IHn.
Qed.

(** ★ Reading: time evolution has the form of an iteration, as in the Picard method.
    Proved here: at step 0 the evolution equals the initial value.
    Contraction, convergence and the equation y' = T(y) - y are not stated. *)
Theorem evolution_starts_at_init :
  forall T init, time_evolution T init 0%nat = init.
Proof. exact evolution_zero. Qed.

(** ★ Reading for gauge theory (horizon, not proved here):
    a transfer matrix in the role of T, its eigenvalue gap as the rate
    of approach to equilibrium.
    Proved here: iterating the identity map keeps the value. *)
Theorem identity_evolution_constant :
  forall q n, time_evolution (fun x => x) q n = q.
Proof. exact identity_evolution. Qed.
