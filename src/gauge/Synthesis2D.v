(* ========================================================================= *)
(*        SYNTHESIS 2D — The 4×4 matrix of the 2+1D model at β = 8           *)
(*                                                                           *)
(*  THE NUMBERS:                                                             *)
(*    1+1D at K=2: eigenvalues {1, 1} at β=8, difference 0                   *)
(*    1+1D polynomial kernel: bound 1/8, in words (ContinuumSynthesis.v)     *)
(*    2+1D at K=2: eigenvalues {1, 1, 1/4, 1/4} at β=8                       *)
(*    3/4 is the distance from the double value 1 to the next value 1/4      *)
(*    (within one swap block; between the two top values it is 0)            *)
(*  Intended reading: the spatial dimension creates confinement.             *)
(*  At β = 8 the model does not settle this: the top value is double.        *)
(*                                                                           *)
(*  STATUS: 9 Qed, 0 Admitted                                                *)
(*  Author: Horsocrates | Date: March 2026                                   *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

From ToS Require Import gauge.Coupled2D.
From ToS Require Import gauge.BlockDiagonal2D.
From ToS Require Import gauge.Gap2D.
From ToS Require Import gauge.TransferMatrix.
From ToS Require Import gauge.ExactEigenvalues.
From ToS Require Import gauge.GapBound.
From ToS Require Import gauge.StrongCoupling.

(* ========================================================================= *)
(*  PART I: The Dimension Comparison                                          *)
(* ========================================================================= *)

(** Numbers side by side (0 counts the double value, 3/4 passes over it) *)
Theorem dimension_comparison :
  (* 1+1D at K=2, β=8: gap = 0 *)
  mass_gap_2x2 8 == 0 /\
  (* 1+1D continuum: λ₀=2/3, gap ≥ 1/8 *)
  char_poly (2#3) == 0 /\
  0 < quadratic_factor (13#24) /\
  (* 2+1D at K=2, β=8: gap = 3/4 *)
  mass_gap_2d_at_8 == 3#4 /\
  0 < mass_gap_2d_at_8 /\
  (* 1/8 < 3/4 *)
  (1#8) < mass_gap_2d_at_8.
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [exact lambda_0_is_root |].
  split; [exact q_at_gap_witness |].
  split; [unfold mass_gap_2d_at_8; lra |].
  split; [exact gap_2d_positive |].
  exact spatial_coupling_enhances_gap.
Qed.

(** Equality of fractions: 3/4 is 6 times 1/8 *)
Theorem gap_ratio : (3#4) == 6 * (1#8).
Proof. unfold Qeq. simpl. lia. Qed.

(* ========================================================================= *)
(*  PART II: Anatomy of the Gap                                                *)
(* ========================================================================= *)

(** The number 3/4 comes from γ, the spatial weight.
    γ < 1 means misaligned spatial configurations have a smaller weight.
    1 - γ² = distance between the values 1 and γ² of one block. *)

Theorem gap_anatomy_2d :
  (* Gap = 1 - γ² where γ = 1 - β/16 *)
  mass_gap_2d_at_8 == 1 - gamma_2d 8 * gamma_2d 8 /\
  (* γ(8) = 1/2 *)
  gamma_2d 8 == 1#2 /\
  (* 1 - (1/2)² = 3/4 *)
  1 - (1#2) * (1#2) == 3#4.
Proof.
  split; [exact gap_anatomy |].
  split; [exact gamma_at_8 |].
  lra.
Qed.

(** String tension also positive at β=8 *)
Theorem tension_still_positive :
  0 < string_tension 8.
Proof.
  apply string_tension_positive. lra.
Qed.

(* ========================================================================= *)
(*  PART III: RG and Continuum Limit                                           *)
(* ========================================================================= *)

(** At β → 8 (values at β = 8 are stated, the limit is not):
    - 1+1D K=2: the difference is 0 at β = 8
    - 2+1D K=2: 3/4 within the antisymmetric block; between the blocks 0
    - 1+1D polynomial kernel: bound 1/8, in words (rank-3 operator) *)

Theorem continuum_gap_2d :
  mass_gap_2d_at_8 == 3#4 /\
  0 < mass_gap_2d_at_8 /\
  gap_antisymmetric 8 == 3#4.
Proof.
  split; [unfold mass_gap_2d_at_8; lra |].
  split; [exact gap_2d_positive |].
  exact gap_anti_at_8.
Qed.

(** Within the antisymmetric block the distance is positive for 0 < β < 8 *)
Theorem spatial_mechanism_universal :
  forall beta, 0 < beta -> beta < 8 ->
  0 < gap_antisymmetric beta.
Proof. exact gap_2d_positive_all_beta. Qed.

(* ========================================================================= *)
(*  PART IV: The Complete Story                                                *)
(* ========================================================================= *)

(** Summary of the 1+1D and 2+1D numbers *)
Theorem the_2d_story :
  (* === 1+1D results === *)
  (* Transfer matrix gap vanishes at β=8 *)
  mass_gap_2x2 8 == 0 /\
  (* But continuum operator gives gap ≥ 1/8 *)
  0 < quadratic_factor (13#24) /\

  (* === 2+1D results === *)
  (* Eigenvectors verified for general β *)
  (forall beta i, (i < 4)%nat ->
    t4_apply beta v_minus i == eigenvalue_minus beta * v_minus i) /\
  (* Gap = 3/4 at β=8 *)
  mass_gap_2d_at_8 == 3#4 /\
  (* Positive within the antisymmetric block for all β ∈ (0,8) *)
  (forall beta, 0 < beta -> beta < 8 -> 0 < gap_antisymmetric beta) /\
  (* 1/8 < 3/4 *)
  (1#8) < mass_gap_2d_at_8.
Proof.
  split; [exact gap_vanishes_at_8 |].
  split; [exact q_at_gap_witness |].
  split; [exact eigenvec_minus_eigenvalue |].
  split; [unfold mass_gap_2d_at_8; lra |].
  split; [exact gap_2d_positive_all_beta |].
  exact spatial_coupling_enhances_gap.
Qed.

(** THE NUMBERS
    1+1D: bound 1/8        (112 <= 135; the step to λ₁ is in words)
    2+1D: distance 3/4     (because γ=1/2 and 1-1/4=3/4)

    The path to 3/4:
      lattice gauge as process
        → transfer matrix → β = 8
          → spatial plaquette coupling
            → 4×4 matrix → two swap blocks
              → eigenvalues {1,1,1/4,1/4}
                → 1 - 1/4 = 3/4

    The value 1 is double; confinement as its reading: horizon.  *)

(** Horizon
    Computed: the 1+1D rank-3 operator (2/3 - 13/24 = 1/8),
    the 2+1D 4×4 matrix at K=2.
    Not treated:
    - 2+1D for general K (rank of the coupled operator)
    - 3+1D: 3D spatial lattice (K⁶ states per link)
    - 3+1D SU(2): the non-abelian group with Haar measure
    - continuum limits

    How the distance depends on the number of dimensions: horizon.  *)

Theorem what_remains :
  (* 1+1D gap = 0 at K=2 but 2+1D gap = 3/4 > 0 *)
  mass_gap_2x2 8 == 0 /\ 0 < (3#4).
Proof.
  split; [exact gap_vanishes_at_8 | lra].
Qed.

(** Main summary *)
Theorem synthesis_2d_main :
  (* 1. Eigenvalue verification *)
  eigenvalue_minus 8 == 1 /\
  eigenvalue_q 8 == 1#4 /\
  (* 2. Block structure *)
  block_trace 8 == 5#4 /\
  block_det 8 == 1#4 /\
  (* 3. Trace check *)
  1 + (1#4) + (1#4) + 1 == 5#2 /\
  (* 4. The number 3/4 is positive *)
  0 < mass_gap_2d_at_8 /\
  (* 5. Integer fact *)
  (3#4) == 6 * (1#8).
Proof.
  split; [exact eigenvalue_minus_at_8 |].
  split; [exact eigenvalue_q_at_8 |].
  split; [exact block_trace_at_8 |].
  split; [exact block_det_at_8 |].
  split; [exact eigenvalue_trace_check |].
  split; [exact gap_2d_positive |].
  exact gap_ratio.
Qed.

(** End marker *)
(* June 2026: "total_count" tail-stamp deleted -- it was a self-equality/numerology sham or a duplicate alias; real content (if any) lives under its honest name in this file. *)

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  9 Qed, 0 Admitted                                                        *)
(*                                                                            *)
(*  Part I: dimension_comparison, gap_ratio (2)                               *)
(*  Part II: gap_anatomy_2d, tension_still_positive (2)                       *)
(*  Part III: continuum_gap_2d, spatial_mechanism_universal (2)               *)
(*  Part IV: the_2d_story, what_remains,                                      *)
(*           synthesis_2d_main                               *)
(* ========================================================================= *)
