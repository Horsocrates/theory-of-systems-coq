(** * SU3GrandSynthesis.v -- Values of the SU(3) branch at separate points
    E/R/R (intended): Elements = su3_grand_synthesis; Roles = SU(3) lattice gauge theory
    in Rocq; Rules = chain A = exists → Distinction → [3,2,1] → SU(3) → gap > 0;
    in the file: dimensions, a Casimir number, and formula values; no chain is stated
    Status:   Gauge
    STATUS: 6 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import gauge.SU3Representations.
From ToS Require Import gauge.SU3Characters.
From ToS Require Import gauge.SU3Transfer.
From ToS Require Import gauge.Lattice3D.
From ToS Require Import gauge.SU3Lattice3D.
From ToS Require Import gauge.SU3StringTension.
From ToS Require Import gauge.SU3Glueball.
From ToS Require Import gauge.SU3AsymptoticFreedom.

Open Scope Q_scope.

(** THE SU(3) BRANCH: WHAT IS COLLECTED HERE

  Values of eight imported files:
    su3_dim 1 0 = 3, su3_dim 1 1 = 8, su3_casimir 1 0 = 4/3
    gap_su3 β = 1 - β/6 at β = 1: 5/6
    gap_su3_3d 1 at spatial coupling 1/100 and 0: the first is larger
    sigma_su3_strong 6 = 2/3
    glueball_mass_su3 is gap_su3 by definition; mass_ratio_su3 1 = 71/60
    su3_beta0: positive at N_f = 6, negative at N_f = 17
    num_sites_3d 4 = 64

  All values are exact over Q and machine-checked.
  0 Admitted.

  LIMITATIONS:
  - Strong coupling only (β ~ 1). Physical QCD: β ~ 6.
  - Leading-order character expansion. Corrections need higher (p,q).
  - 3+1D via penalty, not full 4D transfer matrix.
  - No fermions yet (pure gauge).

  NOT STATED HERE (horizon):
  - The derivation of SU(3) from the act of distinction.
  - The continuum limit and a gap in it.
  - gap > 0 for every β: gap_su3 is 0 at β = 6 and negative beyond.
  - gap(3D) > gap(1D) for every spatial coupling. *)

Lemma grand_reps :
  su3_dim 1 0 = 3%nat /\ su3_dim 1 1 = 8%nat /\ su3_casimir 1 0 == 4#3.
Proof.
  split; [|split].
  - exact dim_fund.
  - exact dim_adjoint.
  - exact casimir_fund.
Qed.

Lemma grand_gap : 0 < gap_su3 1 /\ gap_su3 1 == 5#6.
Proof.
  split; [exact gap_su3_positive_1 | exact gap_su3_at_1].
Qed.

Lemma grand_3d : 0 < gap_su3_3d 1 0 /\ gap_su3_3d 1 (1#100) > gap_su3_3d 1 0.
Proof.
  split; [exact gap_su3_3d_positive_1_0 | exact gap_3d_gt_1d].
Qed.

Lemma grand_af : 0 < su3_beta0 6 /\ su3_beta0 17 < 0.
Proof.
  split; [exact beta0_6f_positive | exact su3_af_fails_17].
Qed.

Theorem su3_grand_synthesis :
  su3_dim 1 0 = 3%nat /\
  su3_dim 1 1 = 8%nat /\
  su3_casimir 1 0 == 4#3 /\
  0 < gap_su3 1 /\
  0 < su3_beta0 6 /\
  num_sites_3d 4 = 64%nat.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact dim_fund.
  - exact dim_adjoint.
  - exact casimir_fund.
  - exact gap_su3_positive_1.
  - exact beta0_6f_positive.
  - exact lattice_4cube_sites.
Qed.

Theorem su3_full_stats :
  gap_su3 1 == 5#6 /\
  sigma_su3_strong 6 == 2#3 /\
  glueball_mass_su3 1 == 5#6 /\
  mass_ratio_su3 1 == 71#60 /\
  0 < gap_su3_3d 1 0.
Proof.
  split; [|split; [|split; [|split]]].
  - exact gap_su3_at_1.
  - exact sigma_su3_at_6.
  - exact glueball_at_1.
  - exact mass_ratio_at_1_value.
  - exact gap_su3_3d_positive_1_0.
Qed.
