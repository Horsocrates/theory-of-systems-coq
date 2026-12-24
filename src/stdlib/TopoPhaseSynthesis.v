(* TopoPhaseSynthesis.v — Topological phases synthesis *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.BlochHamiltonian.
From ToS Require Import stdlib.ChernInsulator.
Open Scope Q_scope.

(** ★ E/R/R (intended): Elements = d in Q³, Roles = gap, conductance, Rules = band_energy_sq;
    in the file: five values
    dx²+dy²+dz² is the square of the energy; at k = π it is (t1-t2)²
    SSH: which side is topological is not decided by this square
    It is 0 at t1 = t2 = 1 and positive for (1, 1/2) and (1/2, 1)
    Hall: c₁/(2π), with 22/7 in place of the role-limit π, is 7c₁/44
    Edge states and the quantisation of c₁ are a horizon *)

Theorem topo_phase_complete :
  (* The squared energy at k = π is 0 for equal bonds *)
  ssh_gap_at_pi 1 1 == 0 /\
  (* Both phases gapped *)
  0 < ssh_gap_at_pi 1 (1#2) /\
  0 < ssh_gap_at_pi (1#2) 1 /\
  (* c₁/(2π) with 22/7 for π, at c₁ = 0 and 1 *)
  hall_conductance 0 == 0 /\
  hall_conductance 1 == 7 # 44.
Proof.
  split; [|split; [|split; [|split]]].
  - exact ssh_transition.
  - exact ssh_trivial_gapped.
  - exact ssh_topo_gapped.
  - exact hall_trivial.
  - exact hall_topological.
Qed.

Definition topo_synth_count := 1%nat.
