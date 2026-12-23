(** * ProcessLightCone.v — Causal Structure from Signed Metric

    Theory of Systems — Step 4 Phase 22: Lorentzian from P4 (File 3)

    Elements: is_timelike, is_null, is_spacelike, causally_connected
    Roles:    causal classification, light cone, no FTL
    Rules:    ds^2 < 0 = timelike, ds^2 = 0 = null, ds^2 > 0 = spacelike
    Status:   complete

    ds^2 < 0: timelike (causally connected, within light cone)
    ds^2 = 0: null (light ray, on light cone)
    ds^2 > 0: spacelike (causally disconnected, outside light cone)

    The three classes are definitions by the sign; the sign itself is chosen.

    STATUS: 12 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessSpacetime.
From ToS Require Import process.ProcessLorentzian.

(* ================================================================== *)
(*  Part I: Causal Classification  (~6 lemmas)                        *)
(* ================================================================== *)

(** Timelike: ds^2 < 0 (more time than space) *)
Definition is_timelike (path : list STEdge) : Prop :=
  spacetime_interval path < 0.

(** Null: ds^2 = 0 (balanced time and space) *)
Definition is_null (path : list STEdge) : Prop :=
  spacetime_interval path == 0.

(** Spacelike: ds^2 > 0 (more space than time) *)
Definition is_spacelike (path : list STEdge) : Prop :=
  0 < spacetime_interval path.

(** Exhaustive: every path is one of the three *)
Lemma causal_trichotomy : forall path,
  is_timelike path \/ is_null path \/ is_spacelike path.
Proof.
  intros path. unfold is_timelike, is_null, is_spacelike.
  destruct (Qlt_le_dec (spacetime_interval path) 0) as [Hlt | Hge].
  - left. exact Hlt.
  - destruct (Qeq_dec (spacetime_interval path) 0) as [Heq | Hne].
    + right. left. exact Heq.
    + right. right. unfold Qlt.
      assert (H : spacetime_interval path >= 0) by lra.
      assert (H2 : ~ spacetime_interval path == 0) by exact Hne.
      unfold Qeq in H2. unfold Qle in Hge. unfold Qlt.
      lia.
Qed.

(** Pure time path: always timelike *)
Lemma pure_time_is_timelike : forall e,
  ste_type e = TimeEdge ->
  0 < ste_length e ->
  is_timelike [e].
Proof.
  intros e Ht Hpos.
  unfold is_timelike. rewrite interval_single.
  apply time_negative; auto.
Qed.

(** Pure space path: always spacelike *)
Lemma pure_space_is_spacelike : forall e,
  ste_type e = SpaceEdge ->
  0 < ste_length e ->
  is_spacelike [e].
Proof.
  intros e Hs Hpos.
  unfold is_spacelike. rewrite interval_single.
  apply space_positive; auto.
Qed.

(** Empty path is null *)
Lemma empty_is_null : is_null [].
Proof.
  unfold is_null. apply interval_empty.
Qed.

(* ================================================================== *)
(*  Part II: Causality  (~5 lemmas)                                   *)
(* ================================================================== *)

(** The given path is timelike or null (v1 and v2 do not enter the body) *)
Definition causally_connected (v1 v2 : nat) (path : list STEdge) : Prop :=
  is_timelike path \/ is_null path.

(** Causality requires time edges *)
Theorem causality_requires_time :
  (* A purely spacelike path cannot causally connect events at different times *)
  (* Causal connection requires at least enough time edges *)
  (* Concrete: pure space edge is always spacelike, never causal *)
  forall e, ste_type e = SpaceEdge -> 0 < ste_length e -> is_spacelike [e].
Proof. intros. apply pure_space_is_spacelike; auto. Qed.

(** A time edge of positive length is timelike *)
Theorem time_edge_is_timelike :
  (* Not proved here: to go distance d in space while advancing time t *)
  (* one needs ds^2 <= 0 -> t^2 * tau^2 >= d^2 * ell^2, *)
  (* that is t >= d * ell/tau = d/c. *)
  (* Neither a distance nor a speed enters the statement. *)
  (* Proved: pure time edge is always timelike *)
  forall e, ste_type e = TimeEdge -> 0 < ste_length e -> is_timelike [e].
Proof. intros. apply pure_time_is_timelike; auto. Qed.

(** Concrete: mixed path classification *)
Lemma mixed_timelike : forall et es,
  ste_type et = TimeEdge ->
  ste_type es = SpaceEdge ->
  0 < ste_length et ->
  0 < ste_length es ->
  ste_length es < ste_length et ->
  is_timelike [et; es].
Proof.
  intros et es Ht Hs Hpt Hps Hlt.
  unfold is_timelike. rewrite mixed_interval; auto.
  assert (Hst : ste_length es * ste_length es < ste_length et * ste_length et).
  { apply Qmult_lt_compat_nonneg; lra. }
  lra.
Qed.

(** Concrete: mixed path spacelike when space > time *)
Lemma mixed_spacelike : forall et es,
  ste_type et = TimeEdge ->
  ste_type es = SpaceEdge ->
  0 < ste_length et ->
  0 < ste_length es ->
  ste_length et < ste_length es ->
  is_spacelike [et; es].
Proof.
  intros et es Ht Hs Hpt Hps Hlt.
  unfold is_spacelike. rewrite mixed_interval; auto.
  assert (Hst : ste_length et * ste_length et < ste_length es * ste_length es).
  { apply Qmult_lt_compat_nonneg; lra. }
  lra.
Qed.

(* ================================================================== *)
(*  Part III: Light Cone Structure  (~5 lemmas)                       *)
(* ================================================================== *)

(** The list paths contains a timelike or null path *)
(** (v and w do not enter the body; reachability is not defined here) *)
Definition in_future_light_cone (v w : nat) (paths : list (list STEdge)) : Prop :=
  exists p, In p paths /\ (is_timelike p \/ is_null p).

(** The three classes exhaust all paths (same as causal_trichotomy) *)
Theorem path_classes_exhaustive :
  (* Steps, the number of reachable sites and the speed of growth *)
  (* are not formalized in this file. *)
  (* Proved: every path is timelike, null, or spacelike *)
  forall path, is_timelike path \/ is_null path \/ is_spacelike path.
Proof. intros. apply causal_trichotomy. Qed.

(** The empty path is null (same as empty_is_null) *)
Theorem empty_path_is_null :
  (* No process of cones is defined in this file: *)
  (* in_future_light_cone has no step number, *)
  (* and growth of a cone is not stated. *)
  (* Proved: empty path is null (zero interval) *)
  is_null [].
Proof. apply empty_is_null. Qed.

(** Equality of edge types is decidable *)
Theorem edge_types_decidable :
  (* Lorentz transforms are not defined in this file, *)
  (* and invariance of the three classes under them *)
  (* is not stated. *)
  (* Proved: edge type classification is decidable *)
  forall (t1 t2 : EdgeType), {t1 = t2} + {t1 <> t2}.
Proof. exact edge_type_eq_dec. Qed.

(** Every edge is a space edge or a time edge *)
Theorem edge_types_exhaustive :
  (* P4 is neither a premise nor a part of this statement. *)
  (* The sign of a time edge is set by the definition edge_sign *)
  (* in ProcessLorentzian.v. *)
  (* Proved: every edge is space or time (exhaustive) *)
  forall e, ste_type e = SpaceEdge \/ ste_type e = TimeEdge.
Proof. intros. apply edge_type_exhaustive. Qed.
