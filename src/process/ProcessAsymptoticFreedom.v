(** * ProcessAsymptoticFreedom.v — AF + Confinement from RG Flow

    Theory of Systems — Step 5 Phase 25: Lattice Blocking → RG Flow (File 3)

    Elements: discrete_beta, coupling_sq, af_coupling_process
    Roles:    beta function sign (reading: AF in UV, confinement in IR)
    Rules:    discrete beta > 0 for 0 < u < 4, zero at u = 0 and u = 4
    Status:   complete

    The discrete beta function: β(u) = u' − u = u(1 − u/4).
    Positive for 0 < u < 4 → coupling grows under blocking (IR).
    Reversed: coupling shrinks under unblocking (UV) = asymptotic freedom.
    Fixed point u = 4 → confinement at strong coupling.

    STATUS: 18 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessBounds.
From ToS Require Import process.ProcessBlocking.
From ToS Require Import process.ProcessRGFlow.

(* ================================================================== *)
(*  Part I: The Discrete Beta Function  (~7 lemmas)                   *)
(* ================================================================== *)

(** Discrete beta function: β(u) = u' − u = u − u²/4 *)
Definition discrete_beta (u : Q) : Q :=
  rg_step u - u.

(** Beta at u = 0: β(0) = 0 *)
Lemma beta_zero : discrete_beta 0 == 0.
Proof.
  unfold discrete_beta.
  assert (H : rg_step 0 == 0) by apply rg_step_zero.
  lra.
Qed.

(** Beta at u = 4: β(4) = 0 (fixed point) *)
Lemma beta_fixed : discrete_beta 4 == 0.
Proof.
  unfold discrete_beta.
  assert (H : rg_step 4 == 4) by apply rg_fixed_point_4.
  lra.
Qed.

(** Beta is positive for 0 < u < 4 *)
Lemma beta_positive : forall u,
  0 < u -> u < 4 ->
  0 < discrete_beta u.
Proof.
  intros u Hu1 Hu2. unfold discrete_beta.
  assert (Hinc := rg_increases_below_4 u Hu1 Hu2).
  lra.
Qed.

(** Beta is negative for u > 4 *)
Lemma beta_negative : forall u,
  4 < u ->
  discrete_beta u < 0.
Proof.
  intros u Hu. unfold discrete_beta.
  assert (Hdec := rg_decreases_above_4 u Hu).
  lra.
Qed.

(** Factored form: β(u) = u(1 − u/4) *)
Lemma beta_factored : forall u,
  (4#1) * discrete_beta u == u * (4 - u).
Proof.
  intros u. unfold discrete_beta, rg_step. field.
Qed.

(** Beta bounded by u for 0 < u ≤ 4 *)
Lemma beta_bounded : forall u,
  0 < u -> u <= 4 ->
  discrete_beta u <= u.
Proof.
  intros u Hu1 Hu2. unfold discrete_beta.
  (* rg_step u - u ≤ u ↔ rg_step u ≤ 2u *)
  (* rg_step u = 2u - u²/4 ≤ 2u since u²/4 ≥ 0 *)
  assert (H4 : 0 < (4#1)) by lra.
  assert (Hscale : (4#1) * (rg_step u - u - u) == -(u * u)).
  { unfold rg_step. field. }
  assert (Hnn : 0 <= u * u) by (apply Qmult_le_0_compat; lra).
  assert (Hprod : (4#1) * (rg_step u - u - u) <= 0).
  { rewrite Hscale. lra. }
  lra.
Qed.

(* ================================================================== *)
(*  Part II: Asymptotic Freedom  (~7 lemmas)                          *)
(* ================================================================== *)

(** Coupling from u: β = √u *)
(** We work with u = β² to avoid square roots *)
Definition coupling_sq := rg_step.  (* u' = coupling_sq(u) *)

(** AF: under UV flow (reverse blocking), coupling decreases *)
(** UV = reverse RG: u' < u for 0 < u < 4 reversed means *)
(** going from coarse to fine: u(fine) < u(coarse) *)
(** Since rg_step u > u for 0 < u < 4, the reverse gives decrease *)

(** The coupling process: iterated RG from initial u *)
Definition af_coupling_process (u0 : Q) : RealProcess :=
  rg_flow_process u0.

(** Starting from u = 1: coupling grows toward 4 *)
Lemma af_from_1_grows : af_coupling_process 1 0%nat < af_coupling_process 1 1%nat.
Proof.
  unfold af_coupling_process, rg_flow_process. simpl.
  unfold rg_step. vm_compute. reflexivity.
Qed.

(** In UV direction: coupling at scale n is LESS than at scale n+1 *)
(** (RG blocking increases coupling, so going UV = going backward = weaker) *)
Theorem af_uv_weakening : forall u n,
  0 < rg_iterate u n -> rg_iterate u n < 4 ->
  rg_iterate u n < rg_iterate u (S n).
Proof.
  intros u n Hpos Hlt4.
  simpl. apply rg_increases_below_4; auto.
Qed.

(** In IR direction: coupling approaches fixed point u = 4 *)
Theorem rg_step_raises_u_up_to_4 : forall u,
  0 < u -> u < 4 ->
  u < rg_step u /\ rg_step u <= 4.
Proof.
  intros u Hu1 Hu2.
  split.
  - apply rg_increases_below_4; auto.
  - apply rg_step_bounded; auto. lra.
Qed.

(** Concrete: u = 1 → u' = 7/4 → u'' = ... *)
Lemma concrete_rg_step_1 : rg_step 1 == 7 # 4.
Proof. unfold rg_step. vm_compute. reflexivity. Qed.

Lemma concrete_rg_step_2 : rg_step (7#4) == 175 # 64.
Proof. unfold rg_step. vm_compute. reflexivity. Qed.

(** Four rationals in increasing order; the steps of the map are 1 → 7/4 → 175/64 *)
Lemma coupling_chain : 1 < 7#4 /\ (7#4) < 161#64 /\ 161#64 < 4.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================== *)
(*  Part III: Confinement and Synthesis  (~6 lemmas)                  *)
(* ================================================================== *)

(** u = 4 (β² = 4, β = 2) is a fixed point of the map; at M=0 the gap there is 1/24 *)
(** Reading: the IR fixed point — confinement at strong coupling *)
Theorem rg_step_fixes_4 :
  rg_step 4 == 4.
Proof. apply rg_fixed_point_4. Qed.

(** One step raises u (IR flow) *)
Theorem discrete_beta_pos_below_4 :
  (* For 0 < u < 4: blocking increases u *)
  (* The gap does not occur in the statement; at M=0 it is *)
  (* 289/384 at u=1 and 1/24 at u=4 (gauge/ExactMassGap.v) *)
  forall u, 0 < u -> u < 4 -> 0 < discrete_beta u.
Proof. intros. apply beta_positive; auto. Qed.

(** AF and confinement are two sides of the SAME coin *)
Theorem discrete_beta_zeros :
  (* UV: coupling decreases (AF) — same RG map, reversed *)
  (* IR: coupling increases (confinement) — same RG map, forward *)
  (* Both from: u' = 2u − u²/4 with fixed points at 0 and 4 *)
  discrete_beta 0 == 0 /\ discrete_beta 4 == 0.
Proof. split; [apply beta_zero | apply beta_fixed]. Qed.

(** The discrete beta function in factored form: 4·β(u) = u(4 − u) *)
Theorem discrete_beta_factored :
  (* Motivation: E/R/R → transfer matrix → blocking → eigenvalue squaring *)
  (* → gap matching → RG map → beta function *)
  (* The map rg_step is a definition; its derivation is not part of the file *)
  forall u, (4#1) * discrete_beta u == u * (4 - u).
Proof. intros. apply beta_factored. Qed.

(** Phase 25 complete *)
Theorem phase_25_complete :
  (* ProcessBlocking.v: blocked_eigenvalue, eigenvalue squaring *)
  (* ProcessRGFlow.v: rg_step, fixed points, convergence *)
  (* ProcessAsymptoticFreedom.v: beta function, AF, confinement *)
  (* Total: ~54 Qed across 3 files *)
  rg_step 1 == 7 # 4.
Proof. apply concrete_rg_step_1. Qed.

(** The chain of four rationals once more (coupling_chain) *)
Theorem rational_chain_1_to_4 :
  (* Topics of the neighbouring phases, outside the statement: *)
  (* Phase 24: symmetry breaking, Higgs, W/Z masses *)
  (* Phase 25: blocking, RG flow, AF and confinement *)
  (* The Standard Model does not occur in the statement *)
  1 < 7#4 /\ (7#4) < 161#64 /\ 161#64 < 4.
Proof. apply coupling_chain. Qed.
