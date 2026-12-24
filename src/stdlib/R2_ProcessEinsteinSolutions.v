(* R2_ProcessEinsteinSolutions.v — 1-2M/r on shells; a density identity *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessSchwarzschildRegge.
From ToS Require Import process.ProcessFriedmann.
Open Scope Q_scope.

(** The factor 1-2M/r at shell K, r = ell·(K+1): K is a distance index *)
Definition schwarzschild_process (M ell : Q) : RealProcess :=
  fun K => schwarzschild_factor M ell K.

Lemma schwarz_at_horizon : schwarzschild_process 5 1 9%nat == 0.
Proof. unfold schwarzschild_process, schwarzschild_factor, shell_radius. simpl. field. Qed.

Lemma schwarz_at_15 : schwarzschild_process 5 1 14%nat == 1 # 3.
Proof. unfold schwarzschild_process, schwarzschild_factor, shell_radius. simpl. field. Qed.

Lemma schwarz_at_100 : schwarzschild_process 5 1 99%nat == 9 # 10.
Proof. unfold schwarzschild_process, schwarzschild_factor, shell_radius. simpl. field. Qed.

Lemma schwarz_approaches_1 : schwarzschild_process 5 1 999%nat == 99 # 100.
Proof. unfold schwarzschild_process, schwarzschild_factor, shell_radius. simpl. field. Qed.

(** Friedmann density: rho0 is defined so that 8π·rho0/3 = H², π as 22/7 *)
Lemma friedmann_H_consistent : forall H,
  8 * (22 # 7) * friedmann_rho0 H / 3 == H * H.
Proof. exact friedmann_consistent. Qed.

(** GW waveform A·(1 - cos(ωt)): not treated in this file, *)
(** see ProcessGravWaveform *)

Theorem einstein_solutions :
  schwarzschild_process 5 1 9%nat == 0 /\
  schwarzschild_process 5 1 14%nat == 1 # 3 /\
  schwarzschild_process 5 1 999%nat == 99 # 100 /\
  (forall H, 8 * (22 # 7) * friedmann_rho0 H / 3 == H * H).
Proof.
  split; [|split; [|split]].
  - exact schwarz_at_horizon.
  - exact schwarz_at_15.
  - exact schwarz_approaches_1.
  - exact friedmann_consistent.
Qed.

Definition r2_solutions_count := 6%nat.
