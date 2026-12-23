(* BlochHamiltonian.v — 2-band model: squared energy at two points *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessGaussianQ.
Open Scope Q_scope.

(** ★ 2-BAND MODEL: H(k) = d(k)·σ *)
(** d = (dx, dy, dz) ∈ Q³, σ = Pauli matrices *)
(** H = [[dz, dx−i·dy],[dx+i·dy, −dz]] *)

Definition bloch_H_00 (dx dy dz : Q) : Qi := mkQi dz 0.
Definition bloch_H_01 (dx dy dz : Q) : Qi := mkQi dx (- dy).
Definition bloch_H_10 (dx dy dz : Q) : Qi := mkQi dx dy.
Definition bloch_H_11 (dx dy dz : Q) : Qi := mkQi (- dz) 0.

(** E² = dx² + dy² + dz² *)
Definition band_energy_sq (dx dy dz : Q) : Q :=
  dx*dx + dy*dy + dz*dz.

(** Trace = 0 (traceless: tr(σ) = 0) *)
Lemma bloch_traceless : forall dx dy dz,
  qi_re (bloch_H_00 dx dy dz) + qi_re (bloch_H_11 dx dy dz) == 0.
Proof. intros. unfold bloch_H_00, bloch_H_11. cbn. ring. Qed.

(** Expected: det = −E² = −(dx²+dy²+dz²); the determinant itself is not computed here *)
(** Proved below: the product of the diagonal entries dz and −dz is −(dz·dz) *)
Lemma minus_dz_square_identity : forall dz,
  dz * (- dz) == - (dz * dz).
Proof. intros. ring. Qed.

(** ★ SSH MODEL: dx = t1+t2·cos(k), dy = t2·sin(k), dz = 0 *)
(** At k=0: dx = t1+t2, dy = 0 *)
(** At k=π: dx = t1−t2, dy = 0 *)

Definition ssh_gap_at_0 (t1 t2 : Q) : Q := band_energy_sq (t1+t2) 0 0.
Definition ssh_gap_at_pi (t1 t2 : Q) : Q := band_energy_sq (t1-t2) 0 0.

(** Squared energy at π is positive for t1 = 1, t2 = 1/2 (trivial in the usual reading) *)
Lemma ssh_trivial_gapped : 0 < ssh_gap_at_pi 1 (1#2).
Proof. unfold ssh_gap_at_pi, band_energy_sq. lra. Qed.

(** Squared energy at π is positive for t1 = 1/2, t2 = 1 (topological in the usual reading) *)
Lemma ssh_topo_gapped : 0 < ssh_gap_at_pi (1#2) 1.
Proof. unfold ssh_gap_at_pi, band_energy_sq. lra. Qed.

(** Gap at 0 always open (both phases) *)
Lemma ssh_gap0_always : forall t1 t2,
  0 < t1 -> 0 < t2 -> 0 < ssh_gap_at_0 t1 t2.
Proof.
  intros t1 t2 H1 H2. unfold ssh_gap_at_0, band_energy_sq.
  assert (Hs : 0 < t1 + t2) by lra.
  assert (Hsq : 0 < (t1+t2)*(t1+t2)).
  { apply Qmult_lt_0_compat; exact Hs. }
  lra.
Qed.

(** ★ Squared energy at π is zero for t1 = t2 = 1 *)
Lemma ssh_transition : ssh_gap_at_pi 1 1 == 0.
Proof. unfold ssh_gap_at_pi, band_energy_sq. ring. Qed.

(** ★ The number c₁/(2·22/7), named Hall conductance: c₁ is an input, 22/7 stands for π *)
Definition hall_conductance (c1 : nat) : Q :=
  inject_Z (Z.of_nat c1) / (2 * (22#7)).

Lemma hall_trivial : hall_conductance 0 == 0.
Proof. unfold hall_conductance, inject_Z. simpl. field. Qed.

Lemma hall_topological : hall_conductance 1 == 7 # 44.
Proof. unfold hall_conductance, inject_Z. simpl. field. Qed.

Lemma hall_positive : 0 < hall_conductance 1.
Proof. rewrite hall_topological. lra. Qed.

Theorem bloch_foundation :
  ssh_gap_at_pi 1 1 == 0 /\
  0 < ssh_gap_at_pi 1 (1#2) /\
  0 < ssh_gap_at_pi (1#2) 1 /\
  hall_conductance 1 == 7 # 44.
Proof.
  split; [|split; [|split]].
  - exact ssh_transition.
  - exact ssh_trivial_gapped.
  - exact ssh_topo_gapped.
  - exact hall_topological.
Qed.

Definition bloch_count := 13%nat.
