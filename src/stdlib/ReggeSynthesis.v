(* ReggeSynthesis.v — Normalisation of the Regge energy and wave at j = 0 *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.ReggeTrajectory.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import process.ProcessPhysicalSigma.
Open Scope Q_scope.

(** ★ REGGE FROM LATTICE (intended reading):
    E/R/R (intended): Elements = eigenvalues t_j(β), Roles = energy E_j = 1 − t_j/t₀,
    Rules = a linear trajectory j vs E_j means a string, α' = 1/(2πσ);
    in the file: E_0 = 0 and the j = 0 wave squared = 1
    (the slope and σ are not computed here) *)

(** Cross section from single j *)
Definition cross_section_j (j : nat) (beta : Q) (M : nat) : Q :=
  partial_wave j beta M * partial_wave j beta M.

Lemma cs_j0 : forall beta M,
  transfer_eigenvalue 0 beta M > 0 ->
  cross_section_j 0 beta M == 1.
Proof.
  intros beta M Hpos. unfold cross_section_j.
  rewrite pw_j0; [|exact Hpos]. ring.
Qed.

(** Total cross section (sum over j): not defined in this file *)
(** Its convergence (t_j → 0 as j → ∞) is not proved here *)
(** Up to a given j_max it would be a finite sum of fractions *)

(** ★ VENEZIANO AMPLITUDE (horizon, not in the file) *)
(** If trajectory linear: A(s,t) = Γ(−α(s))Γ(−α(t))/Γ(−α(s)−α(t)) *)
(** A discrete analogue with a Q-valued Gamma is not defined *)
(** Intended line: Regge → Veneziano → string theory *)
(** The eigenvalues at j > 0 are not used in this file *)

Theorem regge_synthesis :
  (forall beta M, transfer_eigenvalue 0 beta M > 0 ->
    regge_energy 0 beta M == 0) /\
  (forall beta M, transfer_eigenvalue 0 beta M > 0 ->
    cross_section_j 0 beta M == 1).
Proof.
  split.
  - exact regge_ground.
  - exact cs_j0.
Qed.

Definition regge_synth_count := 2%nat.
