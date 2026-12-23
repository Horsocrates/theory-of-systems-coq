(** * ProcessRGFlow.v — Effective Coupling from Gap Matching

    Theory of Systems — Step 5 Phase 25: Lattice Blocking → RG Flow (File 2)

    Elements: rg_step, rg_iterate, rg_flow_process
    Roles:    RG map u' = 2u − u²/4, fixed points 0 and 4, one-step approach to 4
    Rules:    for 0 < u < 4 a step raises u and keeps it ≤ 4
    Status:   complete

    The map u' = 2u − u²/4 is a definition; gap matching is its motivation.
    Working with u = β² avoids square roots.
    Fixed points: u = 0 and u = 4 (reading: UV free theory, IR strong coupling).

    STATUS: 16 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessBounds.
From ToS Require Import process.ProcessBlocking.

(* ================================================================== *)
(*  Part I: The RG Map  (~8 lemmas)                                   *)
(* ================================================================== *)

(** Work with u = β² to avoid square roots *)
(** The map below is a definition; the gap at M=0 is not proportional to u: *)
(** it is 289/384 at u = 1 and 1/24 at u = 4 (gauge/ExactMassGap.v) *)
Definition rg_step (u : Q) : Q :=
  2 * u - u * u / 4.

(** RG step at u = 0: trivial fixed point *)
Lemma rg_step_zero : rg_step 0 == 0.
Proof. unfold rg_step. vm_compute. reflexivity. Qed.

(** RG step at u = 4: nontrivial fixed point *)
Lemma rg_fixed_point_4 : rg_step 4 == 4.
Proof. unfold rg_step. vm_compute. reflexivity. Qed.

(** RG step is positive for small positive u *)
Lemma rg_step_positive : forall u, 0 < u -> u < 8 -> 0 < rg_step u.
Proof.
  intros u Hu1 Hu2. unfold rg_step.
  (* 2u − u²/4 > 0 ↔ 8u − u² > 0 ↔ u(8−u) > 0 *)
  assert (H4pos : 0 < (4#1)) by lra.
  assert (Hscale : (4#1) * (2 * u - u * u / 4) == 8 * u - u * u).
  { field. }
  assert (Hprod : 0 < (4#1) * (2 * u - u * u / 4)).
  { rewrite Hscale.
    assert (Hfact : 8 * u - u * u == u * (8 - u)) by ring.
    rewrite Hfact.
    apply Qmult_lt_0_compat; lra. }
  lra.
Qed.

(** For 0 < u < 4: u' > u (coupling INCREASES under blocking = IR) *)
Lemma rg_increases_below_4 : forall u,
  0 < u -> u < 4 ->
  u < rg_step u.
Proof.
  intros u Hu1 Hu2. unfold rg_step.
  (* rg_step u − u = 2u − u²/4 − u = u − u²/4 = u(1 − u/4) > 0 *)
  (* Multiply by 4 to eliminate division *)
  assert (H4 : 0 < (4#1)) by lra.
  assert (Hscale : (4#1) * (2 * u - u * u / 4 - u) == 4 * u - u * u).
  { field. }
  assert (Hprod : 0 < (4#1) * (2 * u - u * u / 4 - u)).
  { rewrite Hscale.
    assert (Hfact : 4 * u - u * u == u * (4 - u)) by ring.
    rewrite Hfact. apply Qmult_lt_0_compat; lra. }
  lra.
Qed.

(** For u > 4: u' < u (coupling DECREASES back toward fixed point) *)
Lemma rg_decreases_above_4 : forall u,
  4 < u ->
  rg_step u < u.
Proof.
  intros u Hu. unfold rg_step.
  assert (H4 : 0 < (4#1)) by lra.
  assert (Hscale : (4#1) * (u - (2 * u - u * u / 4)) == u * u - 4 * u).
  { field. }
  assert (Hprod : 0 < (4#1) * (u - (2 * u - u * u / 4))).
  { rewrite Hscale.
    assert (Hfact : u * u - 4 * u == u * (u - 4)) by ring.
    rewrite Hfact. apply Qmult_lt_0_compat; lra. }
  lra.
Qed.

(** RG step preserves the interval (0, 4] *)
Lemma rg_step_bounded : forall u,
  0 < u -> u <= 4 ->
  0 < rg_step u /\ rg_step u <= 4.
Proof.
  intros u Hu1 Hu2. split.
  - apply rg_step_positive; lra.
  - unfold rg_step.
    assert (H4 : 0 < (4#1)) by lra.
    assert (Hscale : (4#1) * (4 - (2 * u - u * u / 4)) == (u - 4) * (u - 4)).
    { field. }
    assert (Hnn : 0 <= (u - 4) * (u - 4)).
    { destruct (Qlt_le_dec (u - 4) 0).
      - assert (Hpos : 0 < (-(u - 4)) * (-(u - 4))).
        { apply Qmult_lt_0_compat; lra. }
        assert (Heq : (-(u-4)) * (-(u-4)) == (u-4)*(u-4)) by ring.
        lra.
      - apply Qmult_le_0_compat; auto. }
    assert (Hprod : 0 <= (4#1) * (4 - (2 * u - u * u / 4))).
    { rewrite Hscale. exact Hnn. }
    lra.
Qed.

(* ================================================================== *)
(*  Part II: Iterated RG Flow  (~6 lemmas)                            *)
(* ================================================================== *)

(** The RG flow as iterated map *)
Fixpoint rg_iterate (u : Q) (n : nat) : Q :=
  match n with
  | 0%nat => u
  | S k => rg_step (rg_iterate u k)
  end.

(** RG flow as process *)
Definition rg_flow_process (u_initial : Q) : RealProcess :=
  fun n => rg_iterate u_initial n.

(** Starting at u = 0: stays at 0 *)
Lemma rg_step_compat : forall u v, u == v -> rg_step u == rg_step v.
Proof.
  intros u v Huv. unfold rg_step. rewrite Huv. reflexivity.
Qed.

Lemma rg_from_0 : forall (n : nat), rg_iterate 0 n == 0.
Proof.
  induction n.
  - simpl. reflexivity.
  - simpl. apply Qeq_trans with (rg_step 0).
    + apply rg_step_compat. exact IHn.
    + apply rg_step_zero.
Qed.

(** Starting at u = 4: stays at 4 *)
Lemma rg_from_4 : forall (n : nat), rg_iterate 4 n == 4.
Proof.
  induction n.
  - simpl. reflexivity.
  - simpl. apply Qeq_trans with (rg_step 4).
    + apply rg_step_compat. exact IHn.
    + apply rg_fixed_point_4.
Qed.

(** Starting at u = 1: first step *)
Lemma rg_from_1_step1 : rg_iterate 1 1 == 7 # 4.
Proof. simpl. unfold rg_step. vm_compute. reflexivity. Qed.

(** The distance to fixed point shrinks *)
(** |u' − 4| < |u − 4| for 0 < u < 4 *)
Lemma rg_contracts_toward_4 : forall u,
  0 < u -> u < 4 ->
  Qabs (rg_step u - 4) < Qabs (u - 4).
Proof.
  intros u Hu1 Hu2.
  (* |u - 4| = -(u-4) since u < 4 *)
  assert (Habs1 : Qabs (u - 4) == -(u - 4)) by (apply Qabs_neg; lra).
  (* rg_step u < 4 from rg_step_bounded, so rg_step u - 4 <= 0 *)
  assert (Hbnd := rg_step_bounded u Hu1 (Qlt_le_weak _ _ Hu2)).
  assert (Habs2 : Qabs (rg_step u - 4) == -(rg_step u - 4)).
  { apply Qabs_neg. lra. }
  (* Use setoid_rewrite to replace Qabs terms *)
  setoid_rewrite Habs1. setoid_rewrite Habs2.
  (* Goal: -(rg_step u - 4) < -(u - 4), i.e., u < rg_step u *)
  assert (Hinc := rg_increases_below_4 u Hu1 Hu2).
  lra.
Qed.

(* ================================================================== *)
(*  Part III: Physical Interpretation  (~6 lemmas)                    *)
(* ================================================================== *)

(** Asymptotic freedom: coupling decreases toward UV *)
Theorem asymptotic_freedom_su2 :
  (* Under UV flow (reverse blocking): *)
  (* u decreases → coupling weakens → quarks free *)
  (* Under IR flow (blocking): *)
  (* u increases → coupling strengthens → quarks confined *)
  forall u, 0 < u -> u < 4 -> u < rg_step u /\ rg_step u <= 4.
Proof.
  intros u Hu1 Hu2. split.
  - apply rg_increases_below_4; auto.
  - apply rg_step_bounded; auto. lra.
Qed.

(** One step brings u closer to 4 *)
Theorem gap_flows_to_maximum :
  (* For 0 < u < 4 the distance |u − 4| shrinks in one step *)
  (* The gap does not occur in the statement; at M=0 it is *)
  (* 289/384 at u=1 and 1/24 at u=4 (gauge/ExactMassGap.v) *)
  forall u, 0 < u -> u < 4 ->
  Qabs (rg_step u - 4) < Qabs (u - 4).
Proof. intros. apply rg_contracts_toward_4; auto. Qed.

(** The map rg_step has the fixed points 0 and 4 *)
Theorem running_coupling_derived :
  (* Motivation of the map: transfer matrix T(β), *)
  (* blocking (squared eigenvalues), gap matching. *)
  (* The map u' = 2u − u²/4 itself is a definition; *)
  (* a derivation from gap matching is not part of the file. *)
  (* Reading: free theory at u=0, *)
  (* strong coupling at u=4 *)
  rg_step 0 == 0 /\ rg_step 4 == 4.
Proof. split; [apply rg_step_zero | apply rg_fixed_point_4]. Qed.

(** The RG flow IS a process (P4) *)
Theorem rg_is_P4_process :
  (* rg_iterate: u₀ → u₁ → u₂ → ... *)
  (* Each step is a rational map: computable over Q *)
  (* Stated: started at 0 it stays 0, at 4 it stays 4; convergence is not stated *)
  (* No continuum limit needed — the process IS the physics *)
  forall n, rg_iterate 0 n == 0 /\ rg_iterate 4 n == 4.
Proof. intros n. split; [apply rg_from_0 | apply rg_from_4]. Qed.

(** Connection to mass gap *)
Theorem rg_confirms_mass_gap :
  (* Stated: for 0 < u ≤ 4 one step keeps u in the interval (0, 4] *)
  (* The gap does not occur in the statement; its uniform bound *)
  (* at β=1 is su2_has_process_mass_gap in gauge/ProcessMassGap.v *)
  (* Reading of the pair: stable confinement *)
  forall u, 0 < u -> u <= 4 ->
  0 < rg_step u /\ rg_step u <= 4.
Proof. intros. apply rg_step_bounded; auto. Qed.
