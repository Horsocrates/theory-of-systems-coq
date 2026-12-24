(* HomologySynthesis.v — Connect homology to existing *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.ChainComplex.
From ToS Require Import stdlib.SimplicialHomology.
Open Scope Q_scope.

(** The Euler number of the sphere from typed-in Betti numbers and from V - E + F *)
(** (ProcessLatticeTopology.v is not imported; no comparison with it is proved) *)

Theorem euler_S2_verified :
  euler_from_betti betti_S2 = 2%Z /\
  (12 - 30 + 20 = 2)%Z.
Proof.
  split.
  - exact euler_S2.
  - exact icosahedron_euler.
Qed.

(** gauss_bonnet_predict χ is defined as 2·(22/7)·χ (22/7 stands for π; no deficits summed) *)
(** For S²: 88/7 = 2·(22/7)·2 *)
Theorem gauss_bonnet_S2 :
  gauss_bonnet_predict 2 == 88 # 7.
Proof. exact gb_S2. Qed.

(** The formula 2·(22/7)·χ at χ = 0 gives 0; deficits on a torus are not summed *)
Theorem gauss_bonnet_torus :
  gauss_bonnet_predict 0 == 0.
Proof. exact gb_torus. Qed.

(** ★ ∂² = 0 machine-checked for one triangle *)
Theorem boundary_squared_verified :
  mat_mul_entry triangle_d1 triangle_d2 0 0 == 0 /\
  mat_mul_entry triangle_d1 triangle_d2 1 0 == 0 /\
  mat_mul_entry triangle_d1 triangle_d2 2 0 == 0.
Proof.
  split; [|split].
  - exact triangle_d2_zero_00.
  - exact triangle_d2_zero_10.
  - exact triangle_d2_zero_20.
Qed.

(** Intended reading (nothing of this is defined or proved in this file):
    at resolution K: a chain complex C_K with boundary d_K;
    {H_n(C_K)}_K as a process: homology at each resolution;
    for a stable topology H_n would be constant from some K0 on *)

(** What is collected below:
    the alternating sums of typed-in Betti numbers of the sphere and the torus
    and one value of the formula 2·(22/7)·χ.
    Homology groups and curvature are not computed in this file. *)

Theorem homology_complete :
  euler_from_betti betti_S2 = 2%Z /\
  euler_from_betti betti_T2 = 0%Z /\
  gauss_bonnet_predict 2 == 88 # 7.
Proof.
  split; [|split].
  - exact euler_S2.
  - exact euler_T2.
  - exact gb_S2.
Qed.

Definition homology_synthesis_count := 6%nat.
