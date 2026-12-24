(** * SlaterSynthesis.v — Values for H, He and Li on a lattice of three points
    Elements: H/He/Li energy hierarchy, convergence, exact Q computations
    Roles:    Unify STO lattice results: signs, order of levels, values of the Padé fraction
    Rules:    H: E in (-1/2, 0); one electron: E(Li) < E(He) < E(H);
              1 - pade22 grows over 1/5, 1/4, 1/3; all computations in exact Q
    Status:   Stdlib
    STATUS: 8 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs.
From Stdlib Require Import Lqa.

From ToS Require Import stdlib.SlaterBasis.
From ToS Require Import stdlib.SlaterOverlap.
From ToS Require Import stdlib.SlaterKinetic.
From ToS Require Import stdlib.SlaterNuclear.
From ToS Require Import stdlib.SlaterEigenvalue.
From ToS Require Import stdlib.SlaterConvergence.
From ToS Require Import stdlib.SlaterHelium.
From ToS Require Import stdlib.SlaterLithium.

(* ================================================================== *)
(*  SYNTHESIS 1: Energies of H, He and Li on 3 points are negative    *)
(*  (values of the lattice formulas)                                  *)
(* ================================================================== *)

Lemma all_atoms_bound :
  E_1basis_M3 < 0 /\ E_He_total < 0 /\ E_Li_total < 0.
Proof.
  split; [| split].
  - exact E_1basis_neg.
  - exact E_He_total_neg.
  - exact E_Li_total_neg.
Qed.

(* ================================================================== *)
(*  SYNTHESIS 2: One-electron energies: He below H, Li below He       *)
(*  (same function and lattice, different nuclear charge)             *)
(* ================================================================== *)

Lemma energy_ordering_H_He :
  E_1e_He < E_1e_H.
Proof. exact He_deeper_than_H. Qed.

Lemma energy_ordering_He_Li :
  E_1s_Li < E_1e_He.
Proof.
  unfold E_1s_Li, E_1e_He, F_1s_Li, F_11_He,
         SlaterKinetic.T_11_val,
         SlaterOverlap.S_11_raw,
         nuclear_element, kinetic_element,
         SlaterKinetic.sum_Q, SlaterNuclear.sum_Q,
         grad, sto_1s, pade22_local.
  vm_compute. reflexivity.
Qed.

(* ================================================================== *)
(*  SYNTHESIS 3: Hydrogen energy in correct range (-1/2, 0)            *)
(*  Not a variational bound: the lattice has three points             *)
(* ================================================================== *)

Lemma hydrogen_qualitative : -(1#2) < E_1basis_M3 /\ E_1basis_M3 < 0.
Proof. exact energy_in_range. Qed.

(* ================================================================== *)
(*  SYNTHESIS 4: Values of 1 - pade22(x)                              *)
(*  at 1/5 less than at 1/4, at 1/4 less than at 1/3                  *)
(* ================================================================== *)

Lemma pade_convergence_chain :
  pade_error (1#5) < pade_error (1#4) /\
  pade_error (1#4) < pade_error (1#3).
Proof. exact error_chain. Qed.

(* ================================================================== *)
(*  SYNTHESIS 5: Lithium on 3 points: 1s energy below 2s energy       *)
(*  (E_1s < E_2s)                                                     *)
(* ================================================================== *)

Lemma aufbau_verified : E_1s_Li < E_2s_Li.
Proof. exact aufbau_1s_before_2s. Qed.

(* ================================================================== *)
(*  SYNTHESIS 6: Lithium: minus the 2s energy is positive             *)
(* ================================================================== *)

Lemma koopmans_Li : 0 < IP_Li.
Proof. exact IP_Li_pos. Qed.

(* ================================================================== *)
(*  SYNTHESIS 7: Five facts together                                  *)
(*  Intended line: STO basis → Padé → lattice sums → Fock matrix →    *)
(*  eigenvalue; refinement of the lattice is a horizon                *)
(*  All in exact rational arithmetic, zero floating point             *)
(* ================================================================== *)

Lemma complete_pipeline :
  (* The Padé fraction is 1 at 0 *)
  pade22_local 0 == 1 /\
  (* H is bound *)
  E_1basis_M3 < 0 /\
  (* He is more bound than H *)
  E_1e_He < E_1e_H /\
  (* Li Aufbau holds *)
  E_1s_Li < E_2s_Li /\
  (* 1 - pade22 is less at 1/4 than at 1/3 *)
  pade_error (1#4) < pade_error (1#3).
Proof.
  split; [| split; [| split; [| split]]].
  - exact pade22_at_0.
  - exact E_1basis_neg.
  - exact He_deeper_than_H.
  - exact aufbau_1s_before_2s.
  - exact pade_error_improves.
Qed.
