(* ProcessThetaExplicit.v *)
(* Phase 2, File 2: charges and averages of two Z₂ links; θ is not defined here *)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.

Open Scope Q_scope.

(** ★ Two Z₂ links: the four configurations and their charges *)
(** Z₂ gauge: link variables U ∈ {+1, −1} *)
(** On K=2 lattice: 2 links → 4 configurations *)

(** Plaquette for Z₂: P = U₁ · U₂ *)
Definition z2_plaquette (u1 u2 : Q) : Q := u1 * u2.

Lemma z2_plaq_pp : z2_plaquette 1 1 == 1.
Proof. unfold z2_plaquette. ring. Qed.

Lemma z2_plaq_pm : z2_plaquette 1 (-(1)) == -(1).
Proof. unfold z2_plaquette. ring. Qed.

Lemma z2_plaq_mp : z2_plaquette (-(1)) 1 == -(1).
Proof. unfold z2_plaquette. ring. Qed.

Lemma z2_plaq_mm : z2_plaquette (-(1)) (-(1)) == 1.
Proof. unfold z2_plaquette. ring. Qed.

(** Topological charge: Q = (1 − P)/2 *)
Definition z2_top_charge (u1 u2 : Q) : Q :=
  (1 - z2_plaquette u1 u2) * (1 # 2).

Lemma Q_trivial : z2_top_charge 1 1 == 0.
Proof. unfold z2_top_charge, z2_plaquette. ring. Qed.

Lemma Q_instanton : z2_top_charge 1 (-(1)) == 1.
Proof. unfold z2_top_charge, z2_plaquette. ring. Qed.

Lemma Q_instanton2 : z2_top_charge (-(1)) 1 == 1.
Proof. unfold z2_top_charge, z2_plaquette. ring. Qed.

Lemma Q_trivial2 : z2_top_charge (-(1)) (-(1)) == 0.
Proof. unfold z2_top_charge, z2_plaquette. ring. Qed.

(** Partition function order 2: Z = 2(1+β+β²/2) + 2(1-β+β²/2) = 4+2β² *)
Definition z2_partition_order2 (beta : Q) : Q := 4 + 2 * beta * beta.

Lemma z2_Z_at_1 : z2_partition_order2 1 == 6.
Proof. unfold z2_partition_order2. ring. Qed.

Lemma z2_Z_at_2 : z2_partition_order2 2 == 12.
Proof. unfold z2_partition_order2. ring. Qed.

Lemma z2_Z_positive_1 : 0 < z2_partition_order2 1.
Proof. rewrite z2_Z_at_1. unfold Qlt; simpl; lia. Qed.

Lemma z2_Z_positive_2 : 0 < z2_partition_order2 2.
Proof. rewrite z2_Z_at_2. unfold Qlt; simpl; lia. Qed.

(** ⟨Q²⟩ = weighted average of Q² over configs *)
(** Q=0 for P=+1 (weight exp(β)), Q=1 for P=−1 (weight exp(−β)) *)
(** ⟨Q²⟩ ≈ 2(1−β+β²/2) / (4+2β²) at order 2 *)
Definition avg_Q2_order2 (beta : Q) : Q :=
  2 * (1 - beta + beta * beta * (1 # 2)) / z2_partition_order2 beta.

Lemma avg_Q2_at_1 : avg_Q2_order2 1 == 1 # 6.
Proof. unfold avg_Q2_order2, z2_partition_order2. field. Qed.

Lemma avg_Q2_at_2 : avg_Q2_order2 2 == 1 # 6.
Proof. unfold avg_Q2_order2, z2_partition_order2. field. Qed.

(** Interesting: ⟨Q²⟩ = 1/6 at both β=1 and β=2 (order-2 approximation) *)

Lemma avg_Q2_at_0 : avg_Q2_order2 0 == 1 # 2.
Proof. unfold avg_Q2_order2, z2_partition_order2. field. Qed.

(** ⟨Q²⟩ at β=0 is 1/2 (maximally disordered — half instantons) *)
(** ⟨Q²⟩ at β=1 is 1/6 (moderate order) *)

(** Topological susceptibility: χ_top = ⟨Q²⟩/V *)
(** V = 2 sites *)
Definition chi_top_z2 (beta : Q) : Q := avg_Q2_order2 beta * (1 # 2).

Lemma chi_top_at_1 : chi_top_z2 1 == 1 # 12.
Proof.
  unfold chi_top_z2. rewrite avg_Q2_at_1. ring.
Qed.

Lemma chi_top_positive : 0 < chi_top_z2 1.
Proof. rewrite chi_top_at_1. unfold Qlt; simpl; lia. Qed.

(** ★ chi_top_z2 1 is positive and equals 1/12 *)
(** The expansion E(θ) = E(0) + χ·θ²/2 + O(θ⁴) *)
(** and its minimum at θ = 0 are not proved here: *)
(** no function E(θ) is defined in this file *)

Theorem chi_top_z2_1_value_pos :
  0 < chi_top_z2 1 /\ chi_top_z2 1 == 1 # 12.
Proof.
  split.
  - exact chi_top_positive.
  - exact chi_top_at_1.
Qed.

(** ★ Reading (horizon) *)
(** Strong CP problem: why is θ_QCD near 0? *)
(** The statements of this file concern two Z₂ links: *)
(** chi_top_z2_1_value_pos gives the number 1/12 and its sign. *)
(** QCD, the angle θ and the axion do not occur in them. *)

Lemma chi_top_at_0 : chi_top_z2 0 == 1 # 4.
Proof. unfold chi_top_z2. rewrite avg_Q2_at_0. ring. Qed.

(** One comparison: β = 1 against β = 0; at β = 1 and 2 the averages are equal *)
Lemma chi_decreases :
  chi_top_z2 1 < chi_top_z2 0.
Proof.
  rewrite chi_top_at_1, chi_top_at_0. unfold Qlt; simpl; lia.
Qed.

Theorem chi_top_z2_1_pos_value :
  chi_top_z2 1 == 1 # 12 /\ 0 < chi_top_z2 1.
Proof.
  split; [exact chi_top_at_1 | exact chi_top_positive].
Qed.

(* 24.12.2026: the counter theta_count := 20 was removed: it did not equal the number of statements proved in this file (21). *)
