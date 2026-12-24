(* ReggeTrajectory.v — ratios of transfer eigenvalues, normalized at j=0 *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import SeriesConvergence.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import process.ProcessPhysicalSigma.
Open Scope Q_scope.

(** ★ Ratios of lattice eigenvalues *)
(** t_j(β) = bessel_partial(2j,β,M) − bessel_partial(2j+2,β,M) *)
(** "Energy" of spin-j state = 1 − t_j/t₀ *)

Definition regge_energy (j : nat) (beta : Q) (M : nat) : Q :=
  1 - transfer_eigenvalue j beta M / transfer_eigenvalue 0 beta M.

(** j=0: ground state, E=0 by definition *)
Lemma regge_ground : forall beta M,
  transfer_eigenvalue 0 beta M > 0 ->
  regge_energy 0 beta M == 0.
Proof.
  intros beta M Hpos. unfold regge_energy.
  field. lra.
Qed.

(** j=1 energy at β=1, M=0: *)
(** t₀ = bessel_partial(0,1,0) − bessel_partial(2,1,0) *)
(** t₁ = bessel_partial(2,1,0) − bessel_partial(4,1,0) *)
(** The values at j=1 are not computed in this file *)

(** Regge slope: α' = Δj/ΔE = 1/E₁ *)
Definition regge_slope (beta : Q) (M : nat) : Q :=
  1 / regge_energy 1 beta M.

(** String relation α' = 1/(2πσ): a horizon, not proved here *)
(** σ = string tension; compare sigma_phys in ProcessPhysicalSigma *)
(** At β=1, M=1 the product α' × 2πσ is about 3.9, not 1 *)

(** σ(β=1,M=1) = 11/20 at order 1; numerical values, not theorems here *)
(** By definition regge_energy(1) = (t₀−t₁)/t₀ = gap/t₀ *)

(** ★ Partial wave amplitude *)
Definition partial_wave (j : nat) (beta : Q) (M : nat) : Q :=
  inject_Z (Z.of_nat (2*j+1)) *
  (transfer_eigenvalue j beta M / transfer_eigenvalue 0 beta M).

(** j=0 amplitude = 1 (normalized) *)
Lemma pw_j0 : forall beta M,
  transfer_eigenvalue 0 beta M > 0 ->
  partial_wave 0 beta M == 1.
Proof.
  intros beta M Hpos. unfold partial_wave. simpl.
  field. lra.
Qed.

(** That t_j/t₀ < 1 for j > 0 is not proved here; at β=4, M=8 the ratio *)
(** t₁/t₀ is about 1.03 (numerical value, not a theorem) *)

(** Cross section = |Σ partial waves|²: not defined in this file *)
(** A single wave would give (2j+1)² × (t_j/t₀)² *)

(** Linearity E(j) ≈ α₀ + j/α' is a horizon: *)
(** at β=1, M=1 the values for j=0,1,2,3 are about 0, 0.881, 0.998, 1.000 *)
(** (numerical values, not theorems), so they level off near 1 *)

Theorem regge_foundation :
  (forall beta M, transfer_eigenvalue 0 beta M > 0 ->
    regge_energy 0 beta M == 0) /\
  (forall beta M, transfer_eigenvalue 0 beta M > 0 ->
    partial_wave 0 beta M == 1).
Proof.
  split.
  - exact regge_ground.
  - exact pw_j0.
Qed.

(* 24.12.2026: the counter regge_count := 4 was removed: it did not equal the number of statements proved in this file (3). *)
