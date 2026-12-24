(** * SU3ContinuumLimit.v -- The line 1 - β/18 at β = 5.7, 6, 12, 18
    E/R/R (intended): Elements = sigma scaling, continuum comparison; Roles = scaling
    test, does σa² decrease with β; Rules = σ(6) > σ(12) > σ(18) = 0, comparison with
    MC data; in the file: four values of the line; the continuum limit is a horizon
    Status:   Gauge
    STATUS: 8 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import gauge.SU3StringTension.

Open Scope Q_scope.

(* ================================================================== *)
(*  SCALING TEST                                                       *)
(* ================================================================== *)

(** The line 1 - β/18 decreases on 6, 12, 18; asymptotic freedom is not stated here *)

Lemma sigma_scaling_6_12 :
  sigma_su3_strong 12 < sigma_su3_strong 6.
Proof. exact sigma_decreases_6_12. Qed.

Lemma sigma_scaling_12_18 :
  sigma_su3_strong 18 < sigma_su3_strong 12.
Proof. exact sigma_decreases_12_18. Qed.

Theorem sigma_scaling :
  sigma_su3_strong 6 > sigma_su3_strong 12 /\
  sigma_su3_strong 12 > sigma_su3_strong 18.
Proof.
  split; [exact sigma_decreases_6_12 | exact sigma_decreases_12_18].
Qed.

(* ================================================================== *)
(*  COMPARISON WITH MC DATA                                            *)
(* ================================================================== *)

(** MC data (numerical values, not theorems; source not named here):
    β=5.7: σa² ≈ 0.14
    β=6.0: σa² ≈ 0.044
    β=6.2: σa² ≈ 0.026
    Ratio: σ(5.7)/σ(6.0) ≈ 3.2

    Our strong coupling linear approximation:
    σ(5.7)/σ(6.0) = (1 - 57/180)/(1 - 6/18) = (123/180)/(2/3) = 41/40 *)

Definition our_sigma_57 : Q := sigma_su3_strong (57#10).
Definition our_sigma_60 : Q := sigma_su3_strong 6.

Lemma sigma_57_value : our_sigma_57 == 1 - (57#10) * (1#18).
Proof. unfold our_sigma_57, sigma_su3_strong. ring. Qed.

Lemma sigma_60_value : our_sigma_60 == 2#3.
Proof. unfold our_sigma_60. exact sigma_su3_at_6. Qed.

(** σ(5.7) > σ(6.0) — correct ordering *)
Lemma sigma_57_gt_60 : our_sigma_57 > our_sigma_60.
Proof.
  unfold our_sigma_57, our_sigma_60, sigma_su3_strong. lra.
Qed.

(** Both positive *)
Lemma sigma_57_positive : 0 < our_sigma_57.
Proof. unfold our_sigma_57, sigma_su3_strong. lra. Qed.

(* ================================================================== *)
(*  CONTINUUM LIMIT DISCUSSION                                         *)
(* ================================================================== *)

(** Not stated in this file (horizon): the lattice spacing a(β), which tends to 0
    as β grows, and the conversion of a lattice mass into a physical one.
    The line σ = 1 - β/18 is 0 at β = 18 and negative for β > 18.
    That σ stays positive in the full theory (confinement) is not proved here. *)

Theorem continuum_synthesis :
  sigma_su3_strong 6 == 2#3 /\
  our_sigma_57 > our_sigma_60 /\
  sigma_su3_strong 12 < sigma_su3_strong 6.
Proof.
  split; [|split].
  - exact sigma_su3_at_6.
  - exact sigma_57_gt_60.
  - exact sigma_decreases_6_12.
Qed.
