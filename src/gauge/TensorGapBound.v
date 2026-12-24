(* ========================================================================= *)
(*        TENSOR GAP BOUND — 8/27 - 13/54 = 1/18                             *)
(*                                                                           *)
(*  THE ARGUMENT (the statements below give its arithmetic):                 *)
(*    1D continuum operator M has eigenvalues λ₀=2/3, λ₁, λ₂                 *)
(*    with λ₁ < 13/24 (from q(13/24) > 0, q(0) < 0).                         *)
(*    For M⊗M⊗M, three copies without coupling, they are λᵢ·λⱼ·λₖ.           *)
(*    Ground: λ₀³ = (2/3)³ = 8/27                                            *)
(*    Second: ≤ λ₀²·λ₁ < (4/9)(13/24) = 13/54                                *)
(*    Gap ≥ 8/27 - 13/54 = 3/54 = 1/18 > 0                                   *)
(*                                                                           *)
(*  The operator M⊗M⊗M is not built here; 3+1D gauge theory: horizon.        *)
(*                                                                           *)
(*  STATUS: 13 Qed, 0 Admitted                                               *)
(*  Author: Horsocrates | Date: March 2026                                   *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import gauge.ExactEigenvalues.
From ToS Require Import gauge.GapBound.
From ToS Require Import gauge.Gap3D.

(* ========================================================================= *)
(*  PART I: Tensor Product Eigenvalues                                       *)
(* ========================================================================= *)

(** Three typed-in fractions.  Their meaning: for M⊗M⊗M without coupling
    the eigenvalues are λᵢ·λⱼ·λₖ, where λ₀, λ₁, λ₂ are 1D eigenvalues.
    Ground: λ₀³, second-largest: ≤ λ₀²·λ₁ < λ₀²·(13/24). *)
Definition tensor_ground : Q := 8#27.
Definition tensor_second_bound : Q := 13#54.
Definition tensor_gap_3d : Q := 1#18.

(** Ground = λ₀³ = (2/3)³ = 8/27 *)
Theorem tensor_ground_from_1d :
  (2#3) * (2#3) * (2#3) == tensor_ground.
Proof. unfold tensor_ground. exact two_thirds_cubed. Qed.

(** Ground is positive *)
Theorem tensor_ground_positive : 0 < tensor_ground.
Proof. unfold tensor_ground. lra. Qed.

(* ========================================================================= *)
(*  PART II: Second Eigenvalue Bound                                         *)
(* ========================================================================= *)

(** q(13/24) > 0 and q(0) < 0: a root of q lies between 0 and 13/24 *)
Theorem lambda_1_bound :
  0 < quadratic_factor (13#24) /\
  quadratic_factor 0 < 0.
Proof.
  split; [exact q_at_gap_witness | exact quadratic_at_0_negative].
Qed.

(** (2/3)² = 4/9 *)
Theorem lambda_0_squared :
  (2#3) * (2#3) == 4#9.
Proof. exact two_thirds_squared. Qed.

(** (4/9)(13/24) = 13/54 *)
Theorem product_value :
  (4#9) * (13#24) == 13#54.
Proof. unfold Qeq. simpl. lia. Qed.

(** Second eigenvalue bound: λ₀²·(13/24) = 13/54 *)
Theorem tensor_second_from_1d :
  (2#3) * (2#3) * (13#24) == tensor_second_bound.
Proof. unfold tensor_second_bound, Qeq. simpl. lia. Qed.

(* ========================================================================= *)
(*  PART III: The Gap Bound                                                  *)
(* ========================================================================= *)

(** ★ Gap = 8/27 - 13/54 = 1/18 ★ *)
Theorem tensor_gap_value :
  tensor_ground - tensor_second_bound == tensor_gap_3d.
Proof. unfold tensor_ground, tensor_second_bound, tensor_gap_3d, Qeq. simpl. lia. Qed.

(** ★ Gap > 0 ★ *)
Theorem tensor_gap_3d_positive :
  0 < tensor_gap_3d.
Proof. unfold tensor_gap_3d. lra. Qed.

(** 13/54 < 8/27 *)
Theorem ground_exceeds_second :
  tensor_second_bound < tensor_ground.
Proof. unfold tensor_ground, tensor_second_bound. lra. Qed.

(* ========================================================================= *)
(*  PART IV: Comparisons                                                     *)
(* ========================================================================= *)

(** Comparison of two numbers: 1/18 < 1/8 (top eigenvalues 8/27 and 2/3) *)
Theorem gap_3d_vs_1d_continuum :
  tensor_gap_3d < 1#8.
Proof. unfold tensor_gap_3d. lra. Qed.

(** Comparison of two numbers: 1/18 < 15/16 *)
Theorem gap_3d_continuum_vs_lattice :
  tensor_gap_3d < mass_gap_3d_at_8.
Proof. unfold tensor_gap_3d, mass_gap_3d_at_8. lra. Qed.

(** The two constants 15/16 and 1/18 are positive *)
Theorem both_3d_gaps_positive :
  0 < mass_gap_3d_at_8 /\
  0 < tensor_gap_3d.
Proof.
  split; [exact gap_3d_positive | exact tensor_gap_3d_positive].
Qed.

(* ========================================================================= *)
(*  PART V: Summary                                                          *)
(* ========================================================================= *)

(** ★ TENSOR GAP BOUND MAIN ★ *)
Theorem tensor_gap_bound_main :
  (* 1. λ₀ = 2/3 verified *)
  char_poly (2#3) == 0 /\
  (* 2. λ₁ < 13/24 *)
  0 < quadratic_factor (13#24) /\
  (* 3. Ground = (2/3)³ = 8/27 *)
  (2#3) * (2#3) * (2#3) == tensor_ground /\
  (* 4. Second ≤ (2/3)²·(13/24) = 13/54 *)
  (2#3) * (2#3) * (13#24) == tensor_second_bound /\
  (* 5. Gap = 8/27 - 13/54 = 1/18 *)
  tensor_ground - tensor_second_bound == tensor_gap_3d /\
  (* 6. Gap > 0 *)
  0 < tensor_gap_3d.
Proof.
  split; [exact lambda_0_is_root |].
  split; [exact q_at_gap_witness |].
  split; [exact tensor_ground_from_1d |].
  split; [exact tensor_second_from_1d |].
  split; [exact tensor_gap_value |].
  exact tensor_gap_3d_positive.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  13 Qed, 0 Admitted                                                       *)
(*                                                                            *)
(*  Part I: tensor_ground_from_1d, tensor_ground_positive (2)               *)
(*  Part II: lambda_1_bound, lambda_0_squared,                              *)
(*            product_value, tensor_second_from_1d (4)                       *)
(*  Part III: tensor_gap_value, tensor_gap_3d_positive,                     *)
(*             ground_exceeds_second (3)                                     *)
(*  Part IV: gap_3d_vs_1d_continuum, gap_3d_continuum_vs_lattice,           *)
(*            both_3d_gaps_positive (3)                                      *)
(*  Part V: tensor_gap_bound_main                          *)
(* ========================================================================= *)
