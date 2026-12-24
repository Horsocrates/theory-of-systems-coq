(** * ThermodynamicSynthesis.v — Typed-in rational values of Z, E, gap; S by definition
    Elements: thermodynamics_complete
    Roles:    Z, E, gap as rational numbers; S = beta*E + a Pade fraction for ln(Z)
    Rules (intended): thermodynamics from the transfer matrix; in the file: signs and values
    Status:   Stdlib
    STATUS: 3 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.DiscreteEntropy.
From ToS Require Import stdlib.ExactPartitionFunction.
From ToS Require Import stdlib.ThermodynamicComparison.

Open Scope Q_scope.

(** LATTICE THERMODYNAMICS IN FRACTIONS

  Z, E and the gap are typed-in rational numbers; S is given by a formula.

  Rational arithmetic adds no rounding.
  The numbers themselves are truncations of series.

  The full sums and the logarithm are role-limits.
  Z_b1 = 159/128 = 1.242 is a two-term sum at M = 0;
  by hand, not a theorem: the full two-term sum is about 1.529.

  So the truncation error of Z_b1 is about 19 percent.
  It is not estimated in the file.
  The Pade fraction for ln(Z) adds an error of its own,
  also not estimated here. *)

Theorem thermodynamics_complete :
  (* The two typed-in values of Z are positive *)
  0 < Z_b1 /\
  0 < Z_b2 /\
  (* Two typed-in values repeated *)
  plaquette_b1_M3 == 10417 # 23336 /\
  gap_b1 == 289 # 384 /\
  (* The definition of S unfolded *)
  S_b1 == 1 * energy_b1 + ln_pade11 Z_b1.
Proof.
  split; [|split; [|split; [|split]]].
  - exact Z_b1_positive.
  - exact Z_b2_positive.
  - reflexivity.
  - reflexivity.
  - exact thermo_consistency.
Qed.

Theorem thermo_all_positive :
  0 < plaquette_b1_M3 /\
  0 < plaquette_b2_M2 /\
  0 < gap_b1 /\
  0 < Z_b1.
Proof.
  split; [|split; [|split]].
  - exact plaquette_b1_pos.
  - exact plaquette_b2_pos.
  - exact gap_b1_pos.
  - exact Z_b1_positive.
Qed.

Lemma thermo_count : (5 = 5)%nat.
Proof. reflexivity. Qed.
