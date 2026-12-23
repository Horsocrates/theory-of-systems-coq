(* ChernInsulator.v — SSH + Hall conductance *)
From Stdlib Require Import QArith QArith_base Lia.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.BlochHamiltonian.
Open Scope Q_scope.

(** ★ Gap at pi: the same value 1/4 for the bonds (1, 1/2) and (1/2, 1) *)
Lemma trivial_gap_value : ssh_gap_at_pi 1 (1#2) == 1#4.
Proof. unfold ssh_gap_at_pi, band_energy_sq. ring. Qed.

Lemma topo_gap_value : ssh_gap_at_pi (1#2) 1 == 1#4.
Proof. unfold ssh_gap_at_pi, band_energy_sq. ring. Qed.

(** The two values are equal. A winding number c₁, meant to tell the phases apart, *)
(** is not defined in this file. That c₁ = 0 for t1 > t2 *)
(** and c₁ = 1 for t2 > t1 is not proved here. *)

(** ★ edge_state_count c₁ is c₁ by definition; the count at a boundary is not proved here *)
Definition edge_state_count (c1 : nat) : nat := c1.

Lemma trivial_no_edge : edge_state_count 0 = 0%nat.
Proof. reflexivity. Qed.

Lemma topo_one_edge : edge_state_count 1 = 1%nat.
Proof. reflexivity. Qed.

(** Hall conductance quantized *)
Lemma hall_0 : hall_conductance 0 == 0. Proof. exact hall_trivial. Qed.
Lemma hall_1 : hall_conductance 1 == 7 # 44. Proof. exact hall_topological. Qed.

Lemma hall_2 : hall_conductance 2 == 7 # 22.
Proof. unfold hall_conductance, inject_Z. simpl. field. Qed.

(** ★ Integer quantum Hall, σ_xy = n·e²/h, is a horizon: here n is an argument *)
(** Our: σ_xy = n/(2π) with 22/7 in place of π, that is 7n/44 *)

Theorem chern_insulator :
  ssh_gap_at_pi 1 1 == 0 /\
  0 < ssh_gap_at_pi 1 (1#2) /\
  hall_conductance 0 == 0 /\
  hall_conductance 1 == 7 # 44 /\
  hall_conductance 2 == 7 # 22.
Proof.
  split; [|split; [|split; [|split]]].
  - exact ssh_transition.
  - exact ssh_trivial_gapped.
  - exact hall_trivial.
  - exact hall_topological.
  - exact hall_2.
Qed.

Definition chern_count := 9%nat.
