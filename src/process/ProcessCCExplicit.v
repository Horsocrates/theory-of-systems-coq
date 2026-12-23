(* ProcessCCExplicit.v *)
(* Phase 2, File 1: Cosmological Constant from Finite Lattice *)

From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.
From ToS Require Import SeriesConvergence.
From ToS Require Import process.ProcessCore.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.
From ToS Require Import process.ProcessVacuumEnergy.

Open Scope Q_scope.

(** ★ COSMOLOGICAL CONSTANT: SM's worst prediction *)
(** SM: E_vac = Σ_{k=0}^{∞} ω_k/2 → DIVERGES → cutoff Λ⁴ *)
(** Observation: Λ_CC ≈ 10⁻¹²² M_Planck⁴ *)
(** SM prediction: ~ M_Planck⁴ → 10¹²⁰ × too large *)

(** P4 RESOLUTION: finite lattice → finite sum *)
(** E_vac(K) = Σ_{k=0}^{K} ω_k/2 where ω_k = eigenvalue at mode k *)

(** Ground state eigenvalue: t₀(β=1,M=0) *)
Lemma t0_value : t0_M0 1 == 7 # 8.
Proof. exact vacuum_eigenvalue_beta1. Qed.

(** E_vac(K=0) = t₀/2 *)
Definition E_vac_K0 : Q := t0_M0 1 * (1 # 2).

Lemma E_vac_K0_value : E_vac_K0 == 7 # 16.
Proof. unfold E_vac_K0. rewrite t0_value. ring. Qed.

Lemma E_vac_K0_positive : 0 < E_vac_K0.
Proof. rewrite E_vac_K0_value. unfold Qlt; simpl; lia. Qed.

(** Vacuum energy DENSITY: ρ_vac = E_vac / Volume *)
(** In 1D: ρ_vac(K) = E_vac(K) / (K+1) *)

Definition vacuum_density_K0 : Q := E_vac_K0 / 1.

Lemma density_K0 : vacuum_density_K0 == 7 # 16.
Proof. unfold vacuum_density_K0. rewrite E_vac_K0_value. field. Qed.

(** For K sites: density = total_fluctuation(K, energy) / (K+1) *)
(** total_fluctuation from ProcessVacuumEnergy *)

(** Key: at K=0, density = 7/16 (in lattice units) *)
(** At K=1: we add excited mode energy, but divide by 2 *)
(** By density_K_formula the density is K·e/(K+1); no decrease in K is stated *)

(** Using total_fluctuation from ProcessVacuumEnergy *)
(** Mode energy at order 1, β=1 *)
Lemma mode_energy_value : mode_energy 1 1 == 289 # 336.
Proof. exact mode_energy_order1. Qed.

Lemma total_K0_explicit : total_fluctuation 0 (289#336) == 0.
Proof. unfold total_fluctuation. simpl. ring. Qed.

Lemma total_K1_explicit : total_fluctuation 1 (289#336) == 289 # 336.
Proof. unfold total_fluctuation. simpl. ring. Qed.

(** ★ The CC "problem" is a problem of INFINITY *)
(** Standard: Σ_∞ → ∞ → mismatch *)
(** P4: Σ_K → finite at every K *)
(** No fine-tuning. No cancellation. Just FINITENESS. *)

(** The limit ρ_vac → 0 for large K: not proved here; the formula does not give it. *)
(** ρ_vac = total_fluctuation(K, e) / (K+1) = K·e/(K+1) *)
(** This is 0 at K = 0 and e/2 at K = 1, so it is not e/K. *)
(** The small observed value of the constant remains a horizon *)

Lemma density_K_formula : forall K e,
  0 < e -> 0 < inject_Z (Z.of_nat (S K)) ->
  total_fluctuation K e / inject_Z (Z.of_nat (S K)) ==
  inject_Z (Z.of_nat K) * e / inject_Z (Z.of_nat (S K)).
Proof.
  intros K e He Hn. unfold total_fluctuation. ring.
Qed.

(** ★ Compare: ρ_observed / M_Planck⁴ ≈ 10⁻¹²² *)
(** On lattice: ρ_vac / t₀ ≈ K/(K+1) · (e/t₀) for K modes *)
(** The factor K/(K+1) is at least 1/2 for K ≥ 1: it does not make the ratio small *)
(** The observed value 10⁻¹²² remains a horizon *)

Theorem E_vac_K0_pos_and_value :
  0 < E_vac_K0 /\ E_vac_K0 == 7 # 16.
Proof.
  split.
  - exact E_vac_K0_positive.
  - exact E_vac_K0_value.
Qed.

Theorem E_vac_K0_and_mode_energy_pos :
  (* Two positivity facts: E_vac at K=0 and one mode energy at β=1 *)
  (* A limit of the density is not stated *)
  (* Smallness of the constant is not stated: a horizon *)
  0 < E_vac_K0 /\ 0 < mode_energy 1 1.
Proof.
  split.
  - exact E_vac_K0_positive.
  - exact mode_energy_positive.
Qed.

Definition cc_count := 14%nat.
