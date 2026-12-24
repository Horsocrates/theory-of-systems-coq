(* ProcessScaleMatching.v — κ = 1/10 is chosen; the ratio of 11/20 to κ *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessPhysicalSigma.
From ToS Require Import process.ProcessPlaquette.
From ToS Require Import process.ProcessRegge.
From ToS Require Import process.ProcessWeinbergAngle.
From ToS Require Import gauge.CharacterTransfer.
Open Scope Q_scope.

(** The ratio of a lattice tension to κ; κ itself is chosen, not derived *)

(** gauge/gravity coupling ratio *)
Definition gauge_gravity_ratio (sigma_lat kappa : Q) : Q :=
  sigma_lat / kappa.

Lemma hierarchy_chosen : gauge_gravity_ratio (11#20) (1#10) == 11 # 2.
Proof. unfold gauge_gravity_ratio. field. Qed.

(** With σ_lat(β=1,M=1) = 11/20: ratio = 11/2 = 5.5 *)
(** Physical: ratio ≈ 10³⁸ (numerical value, not a theorem) *)
(** κ = 1/10 is computational convenience *)

(** Three values whose formulas do not contain κ, and 0 < κ; independence is not a lemma here *)
Theorem weinberg_bessel_kappa_values :
  sin2_weinberg r_physical == 3 # 13 /\
  I1_partial 1 1 / I0_partial 1 1 == 9 # 20 /\
  plaquette 1 1 == 9 # 20 /\
  0 < kappa_approx.
Proof.
  split; [|split; [|split]].
  - exact weinberg_physical.
  - exact ratio_b1_M1.
  - exact plaquette_b1_M1.
  - exact kappa_positive.
Qed.

(** Formulas not proved in this file. Hawking: T·M = 7/176 (κ cancels in product) *)
(** Precession: δφ = 6πM/r (geometric, κ in M definition) *)
(** c_gw = c (structural, κ-independent) *)

(** Quantities that need a choice of κ (formulas, not proved here): *)
(** m_Planck / m_proton = 1/√κ *)
(** Λ_CC / M_P⁴ = vacuum_energy · κ² *)
(** Newton's G = κ · ℓ² *)

Theorem kappa_approx_is_one_tenth :
  (* κ = 1/10 is a CHOICE, not a prediction *)
  kappa_approx == 1 # 10.
Proof. unfold kappa_approx. reflexivity. Qed.

(* 24.12.2026: the counter scale_count := 4 was removed: it did not equal the number of statements proved in this file (3). *)
