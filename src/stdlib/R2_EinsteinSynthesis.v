(* R2_EinsteinSynthesis.v — Six checks of formulas for a lattice model of gravity *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessRegge.
From ToS Require Import stdlib.R1_ReggeEinsteinConvergence.
From ToS Require Import stdlib.R2_ProcessEinsteinEq.
From ToS Require Import stdlib.R2_ProcessSingularity.
From ToS Require Import stdlib.R2_ProcessEinsteinSolutions.
Open Scope Q_scope.

(** ★★★ SIX CHECKS FOR A LATTICE MODEL OF GRAVITY ★★★

   E/R/R (intended): Elements = values at step K, Roles = curvature and source,
   Rules = Regge and Einstein equations; in the file: values of typed-in formulas

   Error formula C/(K+1)² at C = 1, K = 99:  1/10000
     (a definition; the error of the Regge action is not estimated)
   Curvature formula deficit/(8·22/7·κ) at deficit 0:  0
     (the same for every κ)

   Kretschmann formula 48M²/r⁶ at M = 5, r = 1:  1200
     (finite because the least radius is the step ℓ = 1; it grows as ℓ → 0)

   Schwarzschild factor 1−2M/r at M = 5, r = 15:  1/3
   Deficit angle of six equilateral triangles:  0

   NOT PROVED HERE (horizon):
     convergence of the Regge action to the Einstein-Hilbert action,
     solutions of the equation with a source, the behaviour as the lattice is refined *)

Theorem gr_as_process_complete :
  (* One value of the formula C/(K+1)^2 *)
  error_at_K 1 99%nat == 1 # 10000 /\
  (* Zero deficit gives zero curvature *)
  process_curvature (1#10) 0 == 0 /\
  (* The Kretschmann formula at M = 5, r = 1 *)
  0 < kretschner_lattice 5 1 0 /\ kretschner_lattice 5 1 0 < 10000 /\
  (* Schwarzschild *)
  schwarzschild_process 5 1 14%nat == 1 # 3 /\
  (* Flat space *)
  deficit_angle 6 == 0.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact error_K99.
  - exact einstein_vacuum.
  - exact kretschner_positive.
  - exact kretschner_finite.
  - exact schwarz_at_15.
  - exact deficit_flat.
Qed.

Definition einstein_synth_count := 1%nat.
