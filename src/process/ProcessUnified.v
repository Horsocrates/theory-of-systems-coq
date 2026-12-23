(** * ProcessUnified.v — Unified Process View of Classical Theorems
    Elements: all five theorem-as-process constructions
    Roles:    unified P4 interface for IVT, EVT, BW, HB, Uncountable
    Rules:    three constructions carry a rate: 1/2 (IVT, BW), 1/3 (diagonal)
    Status:   complete
    STATUS: 13 Qed, 0 Admitted; one statement uses classic and L4_witness (see AXIOMS)
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        PROCESS UNIFIED — All Classical Theorems Under One Roof            *)
(*                                                                            *)
(*  This file imports all five Process* wrappers and proves cross-cutting     *)
(*  properties:                                                                *)
(*    1. All convergence rates are valid (in (0,1))                          *)
(*    2. IVT and BW share bisection-type rate 1/2; EVT is a grid, no ratio  *)
(*    3. Diagonal uses trisection rate 1/3                                   *)
(*    4. Cauchy is proved in the IVT, BW and diagonal wrappers, not here      *)
(*    5. Reading through P4: a theorem is its construction                    *)
(*                                                                            *)
(*  STATUS: 13 Qed, 0 Admitted                                               *)
(*  AXIOMS: classic and L4_witness, in ivt_bw_same_stage_ratio only          *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs.
From Stdlib Require Import Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessIVT.
From ToS Require Import process.ProcessEVT.
From ToS Require Import process.ProcessBW.
From ToS Require Import process.ProcessHB.
From ToS Require Import process.ProcessUncountable.

(* ================================================================== *)
(*  Part I: Convergence Rate Catalogue                                  *)
(* ================================================================== *)

(** The three geometric rates collected: bisection (IVT, BW) and trisection.
    EVT is not here: its grid gets one more cell per stage, there is no fixed
    ratio; its actual rate is ProcessEVT.evt_lipschitz_rate (Nov 2026). *)
Definition rates : list Q := [ivt_convergence_rate;
                               bw_convergence_rate; diagonal_convergence_rate].

(** Every rate is in (0,1) *)
Lemma all_rates_valid :
  forall r, In r rates -> 0 < r /\ r < 1.
Proof.
  intros r Hr.
  unfold rates in Hr.
  simpl in Hr.
  destruct Hr as [Hr | [Hr | [Hr | Hr]]];
    subst; try contradiction.
  - exact ivt_rate_valid.
  - exact bw_rate_valid.
  - exact diagonal_rate_valid.
Qed.

(** IVT and BW share the same convergence rate *)
Lemma ivt_bw_same_rate :
  ivt_convergence_rate == bw_convergence_rate.
Proof.
  unfold ivt_convergence_rate, bw_convergence_rate. reflexivity.
Qed.

(** The two bisections shrink by the same ratio at EVERY stage -- about the
    processes themselves, not only about the two numbers. *)
Lemma ivt_bw_same_stage_ratio : forall f s a b n,
  (IVT_ERR.bis_right (IVT_ERR.bisection_iter f (IVT_ERR.mkBisection a b) (S n))
   - IVT_ERR.bis_left (IVT_ERR.bisection_iter f (IVT_ERR.mkBisection a b) (S n)) ==
   bw_convergence_rate *
   (IVT_ERR.bis_right (IVT_ERR.bisection_iter f (IVT_ERR.mkBisection a b) n)
    - IVT_ERR.bis_left (IVT_ERR.bisection_iter f (IVT_ERR.mkBisection a b) n))) /\
  (bw_right_process s a b (S n) - bw_left_process s a b (S n) ==
   bw_convergence_rate * (bw_right_process s a b n - bw_left_process s a b n)).
Proof.
  intros f s a b n. split.
  - rewrite <- ivt_bw_same_rate. apply ivt_rate_is_width_ratio.
  - apply bw_rate_is_width_ratio.
Qed.

(** Diagonal rate is strictly smaller (faster convergence) *)
Lemma diagonal_rate_smaller :
  diagonal_convergence_rate < bw_convergence_rate.
Proof.
  unfold diagonal_convergence_rate, bw_convergence_rate. lra.
Qed.

(* ================================================================== *)
(*  Part II: Process Construction Count                                 *)
(* ================================================================== *)

(** Inductive type enumerating the five theorem patterns *)
Inductive ProcessPattern :=
  | PP_IVT       (* bisection: root-finding *)
  | PP_EVT       (* grid refinement: supremum *)
  | PP_BW        (* interval halving: cluster point *)
  | PP_HB        (* finite: compact cover *)
  | PP_Diagonal. (* trisection: uncountability *)

(** A table: every pattern but PP_HB is marked infinite *)
Definition is_infinite_pattern (p : ProcessPattern) : bool :=
  match p with
  | PP_HB => false
  | _     => true
  end.

(** Geometric patterns: the interval shrinks by a fixed ratio at every stage.
    EVT is infinite but not geometric (a grid with one more cell per stage). *)
Definition is_geometric_pattern (p : ProcessPattern) : bool :=
  match p with
  | PP_IVT | PP_BW | PP_Diagonal => true
  | _ => false
  end.

Lemma geometric_patterns_are_infinite : forall p,
  is_geometric_pattern p = true -> is_infinite_pattern p = true.
Proof. intros p Hp. destruct p; simpl in *; try discriminate; reflexivity. Qed.

(** The number of process patterns *)
Lemma five_patterns : length [PP_IVT; PP_EVT; PP_BW; PP_HB; PP_Diagonal] = 5%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Unified Convergence Statement                             *)
(* ================================================================== *)

(** Convergence rate for each pattern *)
Definition pattern_rate (p : ProcessPattern) : Q :=
  match p with
  | PP_IVT       => ivt_convergence_rate
  | PP_EVT       => 0  (* grid, no fixed ratio: see evt_lipschitz_rate *)
  | PP_BW        => bw_convergence_rate
  | PP_HB        => 0  (* finite, no rate needed *)
  | PP_Diagonal  => diagonal_convergence_rate
  end.

(** Every geometric pattern has valid rate *)
Lemma geometric_patterns_have_valid_rate : forall p,
  is_geometric_pattern p = true ->
  0 < pattern_rate p /\ pattern_rate p < 1.
Proof.
  intros p Hgeo. destruct p; simpl in *; try discriminate.
  - exact ivt_rate_valid.
  - exact bw_rate_valid.
  - exact diagonal_rate_valid.
Qed.

(** HB is the unique finite pattern *)
Lemma hb_is_finite : is_infinite_pattern PP_HB = false.
Proof. reflexivity. Qed.

Lemma only_hb_is_finite : forall p,
  is_infinite_pattern p = false -> p = PP_HB.
Proof. intros p Hp. destruct p; simpl in Hp; try discriminate. reflexivity. Qed.

(* ================================================================== *)
(*  Part IV: P4 Interpretation Summary                                  *)
(* ================================================================== *)

(** P4 principle: theorems ARE their process constructions.
    Under P4:
    - A root of f IS the bisection process (IVT)
    - The supremum IS the grid refinement process (EVT)
    - A cluster point IS the interval halving process (BW)
    - A finite subcover IS the finite list (HB)
    - The diagonal IS the trisection avoidance process (Uncountable)

    No completed infinite objects are invoked. *)

(** The bisection rate is the number 1/2; for widths see ivt_bw_same_stage_ratio *)
Theorem ivt_convergence_interpretation :
  ivt_convergence_rate == 1 # 2.
Proof. unfold ivt_convergence_rate. reflexivity. Qed.

(** The trisection rate is the number 1/3; no width is stated for it *)
Theorem diagonal_convergence_interpretation :
  diagonal_convergence_rate == 1 # 3.
Proof. unfold diagonal_convergence_rate. reflexivity. Qed.

(** The two bisections share the 1/2 rate *)
Theorem bisection_family_rate :
  ivt_convergence_rate == bw_convergence_rate /\
  bw_convergence_rate == 1 # 2.
Proof.
  split.
  - unfold ivt_convergence_rate, bw_convergence_rate. reflexivity.
  - unfold bw_convergence_rate. reflexivity.
Qed.

(** Among the geometric patterns the diagonal rate is the only non-1/2 rate *)
Lemma diagonal_is_unique_rate : forall p,
  is_geometric_pattern p = true ->
  p <> PP_Diagonal ->
  pattern_rate p == 1 # 2.
Proof.
  intros p Hgeo Hneq.
  destruct p; simpl in *; try discriminate; try contradiction.
  - unfold ivt_convergence_rate. reflexivity.
  - unfold bw_convergence_rate. reflexivity.
Qed.
