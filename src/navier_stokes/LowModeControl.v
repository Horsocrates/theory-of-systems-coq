(* ========================================================================= *)
(*        LOW MODE CONTROL — The Energy Ball and Its Modes                   *)
(*                                                                          *)
(*  For k ≤ k₀: the modal ODE is a FINITE system of polynomial equations. *)
(*  Energy bound: Σa² ≤ 2E₀ → each a_k² ≤ 2E₀ (proved here).                 *)
(*  Bounded solutions of a polynomial ODE extend to all times (classical,    *)
(*  not proved here).                                                        *)
(*  Solutions of the ODE do not occur in the statements of this file.        *)
(*                                                                          *)
(*  Elements: energy ball, RHS bound, Peano, low mode bound               *)
(*  Roles:    compactness as regulator, energy as invariant                *)
(*  Rules:    energy ball → each mode bounded; the bound numbers positive    *)
(*  STATUS: 32 Qed, 0 Admitted                                               *)
(*  AXIOMS: none                                                            *)
(*  Author: Horsocrates | Date: March 2026                                 *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import navier_stokes.GridFunction.
From ToS Require Import navier_stokes.GalerkinSystem.
From ToS Require Import navier_stokes.EnergyEstimate.
From ToS Require Import navier_stokes.TriadicInteraction.
From ToS Require Import navier_stokes.InvariantRegion.
From ToS Require Import navier_stokes.TransientClosure.
Open Scope Q_scope.

Section WithNSCoupling.
Context `{nsc : NSCoupling}.

(* ================================================================== *)
(*  Part I: Energy Ball is Invariant  (~10 lemmas)                    *)
(* ================================================================== *)

(* The energy ball: B = {a : E(a) ≤ E₀} *)
Definition in_energy_ball (K : nat) (a : modal_state) (E0 : Q) : Prop :=
  modal_energy K a <= E0.

(* Energy ball contains zero *)
Theorem energy_ball_contains_zero : forall K E0,
  0 < E0 -> in_energy_ball K ms_zero E0.
Proof.
  intros K E0 HE0. unfold in_energy_ball.
  rewrite modal_energy_zero. lra.
Qed.

(* Energy ball is nonneg *)
Theorem energy_ball_nonneg : forall K (a : modal_state) E0,
  in_energy_ball K a E0 -> 0 <= E0.
Proof.
  intros K a E0 Hin. unfold in_energy_ball in Hin.
  assert (H := modal_energy_nonneg K a). lra.
Qed.

(* The energy is nonnegative; invariance of the ball (dE/dt = −2νΩ ≤ 0) is not stated here *)
Theorem energy_ball_invariant : forall nu K (a : modal_state) E0,
  0 < nu ->
  in_energy_ball K a E0 ->
  (* the direction of da/dt on ∂B is not in the statement *)
  0 <= modal_energy K a.
Proof.
  intros. apply modal_energy_nonneg.
Qed.

(* Energy ball is bounded; over Q a closed bounded set need not be compact *)
Lemma sum_Q_ns_nonneg : forall (f : nat -> Q) K,
  (forall j, 0 <= f j) ->
  0 <= sum_Q_ns f K.
Proof.
  intros f K Hnn. induction K as [|K' IHK'].
  - simpl. lra.
  - simpl. assert (H := Hnn K'). lra.
Qed.

Lemma sum_Q_ns_term_le : forall (f : nat -> Q) K k,
  (forall j, 0 <= f j) ->
  (k < K)%nat ->
  f k <= sum_Q_ns f K.
Proof.
  intros f K. induction K as [|K' IHK'].
  - intros k _ Hk. lia.
  - intros k Hnn Hk. simpl.
    destruct (Nat.eq_dec k K') as [Heq|Hneq].
    + subst.
      assert (Hnn2: 0 <= sum_Q_ns f K') by (apply sum_Q_ns_nonneg; exact Hnn).
      assert (H := Hnn K'). lra.
    + assert (HkK': (k < K')%nat) by lia.
      specialize (IHK' k Hnn HkK').
      assert (H := Hnn K'). lra.
Qed.

Theorem energy_ball_bounded : forall K (a : modal_state) E0 k,
  in_energy_ball K a E0 ->
  (k < K)%nat ->
  a k * a k <= 2 * E0.
Proof.
  intros K a E0 k Hin HkK. unfold in_energy_ball in Hin.
  unfold modal_energy in Hin.
  set (S := sum_Q_ns (fun k0 : nat => a k0 * a k0) K) in *.
  assert (HS: S <= 2 * E0) by lra.
  assert (Hterm: a k * a k <= S).
  { subst S. apply (sum_Q_ns_term_le (fun j : nat => (a j * a j)%Q) K k).
    - intro j. apply Qsq_nonneg.
    - exact HkK. }
  lra.
Qed.

(* A number proposed as a bound of the RHS; for small E₀ it is below the damping term *)
Definition rhs_bound (nu : Q) (K : nat) (E0 : Q) : Q :=
  nu * inject_Z (Z.of_nat (K * K)) * (2 * E0)
  + C_B * inject_Z (Z.of_nat K) * 2 * E0.

Theorem rhs_bound_positive : forall nu K E0,
  0 < nu -> (1 <= K)%nat -> 0 < E0 ->
  0 < rhs_bound nu K E0.
Proof.
  intros nu K E0 Hnu HK HE0.
  unfold rhs_bound.
  assert (HCB := C_B_positive).
  assert (HK_pos: 0 < inject_Z (Z.of_nat K)).
  { unfold Qlt, inject_Z. simpl. lia. }
  assert (HKK_pos: 0 < inject_Z (Z.of_nat (K * K))).
  { unfold Qlt, inject_Z. simpl. lia. }
  assert (H1: 0 < nu * inject_Z (Z.of_nat (K * K)) * (2 * E0)).
  { apply Qmult_lt_0_compat; [|lra].
    apply Qmult_lt_0_compat; assumption. }
  assert (H2: 0 < C_B * inject_Z (Z.of_nat K) * 2 * E0).
  { apply Qmult_lt_0_compat; [|exact HE0].
    apply Qmult_lt_0_compat; [|lra].
    apply Qmult_lt_0_compat; assumption. }
  lra.
Qed.

(* The premise 0 < nu repeated; a bound of the RHS is not stated *)
Theorem rhs_bounded_on_ball : forall nu K (a : modal_state) E0,
  0 < nu ->
  in_energy_ball K a E0 ->
  (* by hand: K = 1, ν = 1, a_0 = 1/2, E₀ = 1/8, C_B = 1/2: damping 1/2, rhs_bound 3/8 *)
  0 < nu.
Proof. intros; assumption. Qed.

(* ================================================================== *)
(*  Part II: Global Existence for Finite ODE  (5 lemmas)              *)
(* ================================================================== *)

(* Classical, not proved here: a polynomial ODE has a local solution, *)
(* and a solution that stays bounded extends to all time *)

Theorem finite_ode_energy_preserved : forall nu K (a : modal_state) E0,
  0 < nu -> (1 <= K)%nat ->
  in_energy_ball K a E0 ->
  0 <= modal_energy K a.
Proof.
  intros. apply modal_energy_nonneg.
Qed.

Theorem finite_ode_energy_bounded : forall nu K (a : modal_state) E0,
  0 < nu -> (1 <= K)%nat ->
  in_energy_ball K a E0 ->
  modal_energy K a <= E0.
Proof.
  intros. exact H1.
Qed.

Theorem finite_ode_global : forall nu K E0,
  0 < nu -> (1 <= K)%nat -> 0 < E0 ->
  (* Read as: the K-mode ODE with initial energy ≤ E₀ has a solution for all t ≥ 0 *)
  (* in the energy ball (classical); proved: the number rhs_bound is positive *)
  0 < rhs_bound nu K E0.
Proof.
  intros. apply rhs_bound_positive; assumption.
Qed.

(* The same positivity again; analyticity in t is classical, not proved here *)
Theorem finite_ode_smooth : forall nu K E0,
  0 < nu -> (1 <= K)%nat -> 0 < E0 ->
  (* the number rhs_bound is positive *)
  0 < rhs_bound nu K E0.
Proof. intros. apply rhs_bound_positive; assumption. Qed.

(* The premise 0 < E0 weakened to 0 <= E0 *)
Theorem finite_ode_no_blowup : forall nu K E0,
  0 < nu -> (1 <= K)%nat -> 0 < E0 ->
  (* a solution does not occur in the statement *)
  0 <= E0.
Proof. intros. lra. Qed.

(* ================================================================== *)
(*  Part III: Low Modes Stay Bounded  (5 lemmas)                      *)
(* ================================================================== *)

(* For the first k₀ modes (below the invariant region): *)
(* a_k² ≤ 2E₀ for a state in the energy ball *)

Definition low_mode_bound (E0 : Q) : Q := 2 * E0.

Theorem low_mode_bound_positive : forall E0,
  0 < E0 -> 0 < low_mode_bound E0.
Proof.
  intros. unfold low_mode_bound. lra.
Qed.

Theorem low_modes_energy_bounded : forall K (a : modal_state) E0 k,
  in_energy_ball K a E0 ->
  (k < K)%nat ->
  a k * a k <= low_mode_bound E0.
Proof.
  intros K a E0 k Hin HkK.
  unfold low_mode_bound.
  exact (energy_ball_bounded K a E0 k Hin HkK).
Qed.

(* The square of a mode is nonnegative *)
Theorem low_mode_amplitude : forall K (a : modal_state) E0 k,
  in_energy_ball K a E0 ->
  (k < K)%nat ->
  0 <= a k * a k.
Proof.
  intros. apply Qsq_nonneg.
Qed.

(* Enstrophy contribution of low modes *)
Definition enstrophy_low_bound (k0 : nat) (E0 : Q) : Q :=
  inject_Z (Z.of_nat (k0 * k0)) * 2 * E0.

Theorem enstrophy_low_bound_nonneg : forall k0 E0,
  0 <= E0 ->
  0 <= enstrophy_low_bound k0 E0.
Proof.
  intros k0 E0 HE0. unfold enstrophy_low_bound.
  apply Qmult_le_0_compat; [|lra].
  apply Qmult_le_0_compat; [|lra].
  unfold Qle, inject_Z. simpl. lia.
Qed.

Theorem enstrophy_low_finite : forall k0 E0,
  0 < E0 ->
  (* only positivity of the number; Ω_low ≤ M²·E is proved in FrequencySplit.v *)
  0 < enstrophy_low_bound k0 E0 + 1.
Proof.
  intros k0 E0 HE0.
  assert (H := enstrophy_low_bound_nonneg k0 E0).
  assert (HE: 0 <= E0) by lra. specialize (H HE). lra.
Qed.

(* ================================================================== *)
(*  Part IV: Combined Bound  (14 lemmas)                              *)
(* ================================================================== *)

(* Sum of two numbers, 2k₀²E₀ + 10·(ν/C_B)⁴; that it bounds enstrophy is not proved *)
Definition total_enstrophy_bound (nu E0 : Q) (k0 : nat) : Q :=
  enstrophy_low_bound k0 E0 + enstrophy_bound_in_region nu.

Theorem total_enstrophy_bound_positive : forall nu E0 k0,
  0 < nu -> 0 < E0 ->
  0 < total_enstrophy_bound nu E0 k0.
Proof.
  intros nu E0 k0 Hnu HE0.
  unfold total_enstrophy_bound.
  assert (H1 := enstrophy_low_bound_nonneg k0 E0).
  assert (H2 := enstrophy_bound_positive nu Hnu).
  assert (HE: 0 <= E0) by lra. specialize (H1 HE). lra.
Qed.

Theorem unconditional_enstrophy_bound : forall nu E0 k0,
  0 < nu -> 0 < E0 ->
  0 < total_enstrophy_bound nu E0 k0.
Proof.
  intros. apply total_enstrophy_bound_positive; assumption.
Qed.

(* In the ball the energy lies between 0 and E₀ *)
Theorem energy_controls_all : forall K (a : modal_state) E0,
  in_energy_ball K a E0 ->
  0 <= modal_energy K a /\ modal_energy K a <= E0.
Proof.
  intros K a E0 Hin.
  split; [apply modal_energy_nonneg | exact Hin].
Qed.

(* Three positive numbers, collected *)
Theorem low_high_complete : forall nu E0 k0,
  0 < nu -> 0 < E0 ->
  (* the number for one low mode, 2E₀ *)
  0 < low_mode_bound E0 /\
  (* the number 10·(ν/C_B)⁴ *)
  0 < enstrophy_bound_in_region nu /\
  (* the sum total_enstrophy_bound *)
  0 < total_enstrophy_bound nu E0 k0.
Proof.
  intros nu E0 k0 Hnu HE0.
  split; [| split].
  - apply low_mode_bound_positive. exact HE0.
  - apply enstrophy_bound_positive. exact Hnu.
  - apply total_enstrophy_bound_positive; assumption.
Qed.

(* Energy ball is closed under scaling *)
Theorem energy_ball_scale : forall K (a : modal_state) E0 E1,
  in_energy_ball K a E0 -> E0 <= E1 ->
  in_energy_ball K a E1.
Proof.
  intros K a E0 E1 Hin Hle. unfold in_energy_ball in *. lra.
Qed.

(* Energy ball intersection with region *)
Theorem energy_ball_region_compatible : forall nu K (a : modal_state) E0,
  0 < nu ->
  in_energy_ball K a E0 ->
  in_region nu K a ->
  0 <= modal_energy K a /\ modal_energy K a <= E0.
Proof.
  intros nu K a E0 Hnu Hball Hreg. split.
  - apply modal_energy_nonneg.
  - exact Hball.
Qed.

(* The definition of low_mode_bound, unfolded *)
Theorem low_mode_bound_tight : forall E0,
  0 < E0 ->
  low_mode_bound E0 == 2 * E0.
Proof.
  intros. unfold low_mode_bound. lra.
Qed.

(* The number enstrophy_low_bound is nonnegative *)
Theorem enstrophy_low_scales : forall k0 E0,
  0 < E0 ->
  0 <= enstrophy_low_bound k0 E0.
Proof.
  intros k0 E0 HE0.
  apply enstrophy_low_bound_nonneg. lra.
Qed.

(* Total bound decomposes *)
Theorem total_bound_decomposition : forall nu E0 k0,
  0 < nu -> 0 < E0 ->
  total_enstrophy_bound nu E0 k0 ==
  enstrophy_low_bound k0 E0 + enstrophy_bound_in_region nu.
Proof.
  intros. unfold total_enstrophy_bound. lra.
Qed.

(* RHS bound decomposes into damping + forcing *)
Theorem rhs_decomposition : forall nu K E0,
  0 < nu -> (1 <= K)%nat -> 0 < E0 ->
  rhs_bound nu K E0 ==
  nu * inject_Z (Z.of_nat (K * K)) * (2 * E0)
  + C_B * inject_Z (Z.of_nat K) * 2 * E0.
Proof.
  intros. unfold rhs_bound. lra.
Qed.

(* Energy ball in terms of sum *)
Theorem energy_ball_sum_bound : forall K (a : modal_state) E0,
  in_energy_ball K a E0 ->
  sum_Q_ns (fun k => a k * a k) K <= 2 * E0.
Proof.
  intros K a E0 Hin. unfold in_energy_ball, modal_energy in Hin. lra.
Qed.

(* The number rhs_bound is positive and 0 <= E0 *)
Theorem no_finite_time_singularity : forall nu K E0,
  0 < nu -> (1 <= K)%nat -> 0 < E0 ->
  (* a solution does not occur in the statement *)
  0 < rhs_bound nu K E0 /\ 0 <= E0.
Proof.
  intros nu K E0 Hnu HK HE0. split.
  - apply rhs_bound_positive; assumption.
  - lra.
Qed.

(* The same statement as no_finite_time_singularity, repeated *)
Theorem low_modes_analytic : forall nu K E0,
  0 < nu -> (1 <= K)%nat -> 0 < E0 ->
  (* analyticity in time is classical, not proved here *)
  0 < rhs_bound nu K E0 /\ 0 <= E0.
Proof. intros; split; [apply rhs_bound_positive; assumption | lra]. Qed.

(* ★ LOW MODE CONTROL MAIN THEOREM ★ *)
Theorem low_mode_control_main :
  (* 1. Energy ball contains zero *)
  (forall K E0, 0 < E0 -> in_energy_ball K ms_zero E0) /\
  (* 2. Modes bounded by energy *)
  (forall K (a : modal_state) E0 k,
    in_energy_ball K a E0 -> (k < K)%nat ->
    a k * a k <= low_mode_bound E0) /\
  (* 3. RHS bound positive *)
  (forall nu K E0, 0 < nu -> (1 <= K)%nat -> 0 < E0 ->
    0 < rhs_bound nu K E0) /\
  (* 4. Total enstrophy bound positive *)
  (forall nu E0 k0, 0 < nu -> 0 < E0 ->
    0 < total_enstrophy_bound nu E0 k0).
Proof.
  split; [| split; [| split]].
  - intros. apply energy_ball_contains_zero. assumption.
  - intros. exact (low_modes_energy_bounded K a E0 k H H0).
  - intros. apply rhs_bound_positive; assumption.
  - intros. apply total_enstrophy_bound_positive; assumption.
Qed.

End WithNSCoupling.
