(** * CasimirFromGraph.v — Sums of omega^2/4 over typed-in cycle spectra (finite lists)
    Elements: vacuum_energy_sq, casimir_energy, casimir_force_approx
    Roles:    P4 finite graph → finite modes → finite sum
    Rules:    the sum of omega_k^2/4; the force of a boundary: horizon
    STATUS:   11 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: April 2026

    The physical sum is Sum omega_k/2; for C_4 it is 1 + sqrt 2 (role-limit).
    The file uses Sum omega_k^2/4 instead: 1, 2, 4 for C_2, C_4, C_8.
    With this replacement the Casimir difference is 0 (see the note below).
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

(* ================================================================ *)
(*  VACUUM ENERGY FROM EIGENVALUES                                   *)
(* ================================================================ *)

(** Sum of omega_k^2 / 4 over a list (a replacement for Sum omega_k / 2) *)
Fixpoint vacuum_energy_sq (omegas_sq : list Q) : Q :=
  match omegas_sq with
  | nil => 0
  | w :: ws => w / 4 + vacuum_energy_sq ws
  end.

(** C_4 eigenvalues: Laplacian {0, 2, 4, 2} *)
Definition omega_sq_C4 : list Q := [0; 2; 4; 2].

(** C_2: {0, 4} *)
Definition omega_sq_C2 : list Q := [0; 4].

(** C_8 approximate: {0, 2-sqrt2, 2, 2+sqrt2, 4, 2+sqrt2, 2, 2-sqrt2} *)
(** Over Q: use {0, 1, 2, 3, 4, 3, 2, 1} as rational approximation *)
Definition omega_sq_C8_approx : list Q := [0; 1; 2; 3; 4; 3; 2; 1].

(* ================================================================ *)
(*  CONCRETE VALUES                                                  *)
(* ================================================================ *)

Lemma E_vac_C2 : vacuum_energy_sq omega_sq_C2 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma E_vac_C4 : vacuum_energy_sq omega_sq_C4 == 2.
Proof. vm_compute. reflexivity. Qed.

Lemma E_vac_C8 : vacuum_energy_sq omega_sq_C8_approx == 4.
Proof. vm_compute. reflexivity. Qed.

Lemma vacuum_positive_C4 : 0 < vacuum_energy_sq omega_sq_C4.
Proof. vm_compute. reflexivity. Qed.

Lemma vacuum_grows : vacuum_energy_sq omega_sq_C2 < vacuum_energy_sq omega_sq_C4.
Proof. vm_compute. reflexivity. Qed.

Lemma vacuum_grows_more : vacuum_energy_sq omega_sq_C4 < vacuum_energy_sq omega_sq_C8_approx.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================ *)
(*  CASIMIR ENERGY                                                   *)
(* ================================================================ *)

(** Casimir energy = E(inside) + E(outside) - E(free) *)
Definition casimir_energy (E_inside E_outside E_free : Q) : Q :=
  E_inside + E_outside - E_free.

(** Casimir force = -dE/da ≈ -(E(a+1) - E(a-1))/2 *)
Definition casimir_force_approx (E_plus E_minus : Q) : Q :=
  -(E_plus - E_minus) / 2.

(** Concrete: two C_2 regions inside C_4 *)
Lemma casimir_C4_C2 :
  casimir_energy (vacuum_energy_sq omega_sq_C2)
                 (vacuum_energy_sq omega_sq_C2)
                 (vacuum_energy_sq omega_sq_C4) == 0.
Proof. vm_compute. reflexivity. Qed.

(** Boundary effect: C_8 split into C_4 + C_4 vs C_8 free *)
Lemma casimir_C8_C4 :
  casimir_energy (vacuum_energy_sq omega_sq_C4)
                 (vacuum_energy_sq omega_sq_C4)
                 (vacuum_energy_sq omega_sq_C8_approx) == 0.
Proof. vm_compute. reflexivity. Qed.

(** NOTE: the sum of omega^2 over the cycle C_N (N >= 2) is 2N, so this is N/2
    and E_inside + E_outside = E_free for every split of N into parts >= 2.
    With Sum omega/2 the split of C_4 into C_2 + C_2 would give 1 - sqrt 2
    (a role-limit, numerical value about -0.414, not a theorem). *)

(* ================================================================ *)
(*  P4: FINITE SUMS                                                 *)
(* ================================================================ *)

(** The value is a fraction num # den (true of every number of type Q) *)
Lemma vacuum_always_finite :
  exists (num : Z) (den : BinNums.positive), vacuum_energy_sq omega_sq_C4 = num # den.
Proof.
  destruct (vacuum_energy_sq omega_sq_C4) as [num den].
  exists num, den. reflexivity.
Qed.

Lemma vacuum_always_finite_C8 :
  exists (num : Z) (den : BinNums.positive), vacuum_energy_sq omega_sq_C8_approx = num # den.
Proof.
  destruct (vacuum_energy_sq omega_sq_C8_approx) as [num den].
  exists num, den. reflexivity.
Qed.

(* ================================================================ *)
(*  SYNTHESIS                                                        *)
(* ================================================================ *)

Theorem casimir_from_graph_synthesis :
  vacuum_energy_sq omega_sq_C4 == 2 /\
  0 < vacuum_energy_sq omega_sq_C4 /\
  vacuum_energy_sq omega_sq_C2 < vacuum_energy_sq omega_sq_C4 /\
  vacuum_energy_sq omega_sq_C4 < vacuum_energy_sq omega_sq_C8_approx /\
  casimir_energy 1 1 2 == 0.
Proof.
  split; [exact E_vac_C4 |
  split; [exact vacuum_positive_C4 |
  split; [exact vacuum_grows |
  split; [exact vacuum_grows_more |
  vm_compute; reflexivity]]]].
Qed.
