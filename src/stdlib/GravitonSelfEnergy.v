(** * GravitonSelfEnergy.v -- Partial sums named graviton self-energy, over Q
    Elements: graviton_propagator, self_energy_integrand, graviton_self_energy
    Roles:    partial sums of k⁴/(k²+m²)² up to a cutoff K
    Rules:    exact values for K = 1, 2, 3 at m = 1; the sums grow with K (not bounded)
    Status:   Stdlib
    STATUS: 12 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

(* ================================================================== *)
(*  GRAVITON PROPAGATOR AND SELF-ENERGY                                *)
(* ================================================================== *)

(** In standard quantum gravity the integral of k⁴/(k²+m²)² over d⁴k diverges at large k;
    this is one sign of non-renormalizability.

    Here: a one-dimensional sum with a cutoff K, not the four-dimensional integral.
    Σ(K) = Σ_{k=1}^{K} k⁴/(k²+m²)² over Q.
    Each Σ(K) is a rational number; the terms tend to 1, so Σ(K) grows without bound. *)

Definition graviton_propagator (k m : Q) : Q :=
  1 / (k * k + m * m).

Definition self_energy_integrand (k m : Q) : Q :=
  k * k * k * k * graviton_propagator k m * graviton_propagator k m.

(** Self-energy sum at cutoff K, with k running from 1 to K *)
Fixpoint graviton_self_energy (K : nat) (m : Q) : Q :=
  match K with
  | O => 0
  | S K' => graviton_self_energy K' m +
             self_energy_integrand (inject_Z (Z.of_nat (S K'))) m
  end.

(* ================================================================== *)
(*  CONCRETE VALUES                                                    *)
(* ================================================================== *)

(** K=1, m=1: only k=1 contributes *)
(** integrand(1,1) = 1⁴/(1+1)² = 1/4 *)
Lemma self_energy_K1 :
  graviton_self_energy 1 1 == 1 # 4.
Proof.
  unfold graviton_self_energy, self_energy_integrand, graviton_propagator.
  vm_compute. reflexivity.
Qed.

(** K=2, m=1: k=1 and k=2 *)
(** integrand(2,1) = 2⁴/(4+1)² = 16/25 *)
(** Σ = 1/4 + 16/25 = 25/100 + 64/100 = 89/100 *)
Lemma self_energy_K2 :
  graviton_self_energy 2 1 == 89 # 100.
Proof.
  unfold graviton_self_energy, self_energy_integrand, graviton_propagator.
  vm_compute. reflexivity.
Qed.

(** K=3, m=1: add k=3 *)
(** integrand(3,1) = 3⁴/(9+1)² = 81/100 *)
(** Σ = 89/100 + 81/100 = 170/100 = 17/10 *)
Lemma self_energy_K3 :
  graviton_self_energy 3 1 == 17 # 10.
Proof.
  unfold graviton_self_energy, self_energy_integrand, graviton_propagator.
  vm_compute. reflexivity.
Qed.

(** Σ > 0 for K ≥ 1 *)
Lemma self_energy_K1_positive : 0 < graviton_self_energy 1 1.
Proof. rewrite self_energy_K1. lra. Qed.

Lemma self_energy_K2_positive : 0 < graviton_self_energy 2 1.
Proof. rewrite self_energy_K2. lra. Qed.

(** Self-energy increases with K *)
Lemma self_energy_monotone_12 :
  graviton_self_energy 1 1 < graviton_self_energy 2 1.
Proof. rewrite self_energy_K1, self_energy_K2. lra. Qed.

Lemma self_energy_monotone_23 :
  graviton_self_energy 2 1 < graviton_self_energy 3 1.
Proof. rewrite self_energy_K2, self_energy_K3. lra. Qed.

(** The value has a numerator and a denominator (true of every rational number) *)
Theorem self_energy_finite : forall K m,
  exists (num : Z) (den : BinNums.positive), graviton_self_energy K m = num # den.
Proof.
  intros K m. destruct (graviton_self_energy K m) as [num den]. exists num, den. reflexivity.
Qed.

(* ================================================================== *)
(*  PHYSICAL SELF-ENERGY WITH G_N                                      *)
(* ================================================================== *)

(** With the typed-in factor G_N = kappa² = (1/10)² = 1/100:
    Σ_physical = G_N · Σ_lattice
    (one factor kappa = 1/10 for each of the two vertices) *)

Definition G_N_from_kappa : Q := (1 # 10) * (1 # 10).

Lemma G_N_value : G_N_from_kappa == 1 # 100.
Proof. unfold G_N_from_kappa. ring. Qed.

Definition physical_self_energy (K : nat) (m : Q) : Q :=
  G_N_from_kappa * graviton_self_energy K m.

Lemma physical_se_K1 :
  physical_self_energy 1 1 == 1 # 400.
Proof.
  unfold physical_self_energy, G_N_from_kappa, graviton_self_energy,
         self_energy_integrand, graviton_propagator.
  vm_compute. reflexivity.
Qed.

Lemma physical_se_K1_positive : 0 < physical_self_energy 1 1.
Proof. rewrite physical_se_K1. lra. Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                          *)
(* ================================================================== *)

(** VALUES WITH THE FACTOR 1/100:
    The one-dimensional integral ∫₀^∞ dk k⁴/(k²+m²)² diverges linearly.
    K=1: Σ_physical = 1/400 = 2.5 × 10⁻³
    K=2: Σ_physical = 89/10000 = 8.9 × 10⁻³
    K=3: Σ_physical = 17/1000 = 1.7 × 10⁻²

    Each value is finite and rational.  Their growth with K is the same
    divergence seen step by step; how physics should depend on K
    is not answered in this file. *)

Theorem graviton_se_synthesis :
  graviton_self_energy 1 1 == 1 # 4 /\
  graviton_self_energy 2 1 == 89 # 100 /\
  graviton_self_energy 3 1 == 17 # 10 /\
  0 < physical_self_energy 1 1 /\
  physical_self_energy 1 1 == 1 # 400.
Proof.
  split; [|split; [|split; [|split]]].
  - exact self_energy_K1.
  - exact self_energy_K2.
  - exact self_energy_K3.
  - exact physical_se_K1_positive.
  - exact physical_se_K1.
Qed.
