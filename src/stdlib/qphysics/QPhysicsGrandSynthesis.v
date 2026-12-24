(** * QPhysicsGrandSynthesis.v -- Values for H, He, Li and the Bohr formulas, gathered
    Elements: combined theorems from matrix elements through number table
    Roles:    unified statement of values; alpha, the charges of Li, the He reference are typed in
    Rules:    the arithmetic is exact; the formulas for He and Li are approximations
    Status:   complete
    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Lia Lqa.
From ToS Require Import stdlib.qphysics.HydrogenNumbers.
From ToS Require Import stdlib.qphysics.HeliumNumbers.
From ToS Require Import stdlib.qphysics.LithiumNumbers.
From ToS Require Import stdlib.qphysics.BohrModel.
From ToS Require Import stdlib.qphysics.FineStructure.
From ToS Require Import stdlib.qphysics.ComparisonTable.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Hydrogen — three levels, two transitions, ionization      *)
(* ================================================================== *)

(** Three energy levels, two transitions and the ionization energy of hydrogen,
    from the nonrelativistic formula -1/(2n^2) with an infinitely heavy nucleus. *)
Theorem hydrogen_all_exact :
  H_E1 == -(1#2) /\
  H_E2 == -(1#8) /\
  H_E3 == -(1#18) /\
  lyman_alpha == 3#8 /\
  balmer_alpha == 5#72 /\
  ionization_energy_H == 1#2.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================== *)
(*  Part II: Helium — the energy of one Slater function               *)
(* ================================================================== *)

(** Helium: energy of one Slater function, -729/256, and its parts (the HF limit is lower). *)
Theorem helium_hf_exact :
  he_E_HF_local == -(729#256) /\
  he_IE_HF == 217#256 /\
  he_T == 729#512 /\
  he_J == 135#128.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================== *)
(*  Part III: Fine structure — alpha approximation only                *)
(* ================================================================== *)

(** alpha^2 and three values of the formula in FineStructure.v at n = 2 (twice the textbook ones). *)
Theorem fine_structure_exact :
  alpha_fs_sq == 1#18769 /\
  fine_splitting_n2 == -(1#300304) /\
  delta_E_fine 2 1 == -(5#1201216) /\
  delta_E_fine 2 3 == -(1#1201216).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================== *)
(*  Part IV: Grand Q-Physics Theorem                                   *)
(* ================================================================== *)

(** SUMMARY (eight values from the files of this folder):

    Each quantity below is given by a formula with rational inputs,
    so its value is an exact fraction:

    1. Hydrogen level E_1 = -1/2 from E_n = -1/(2n²)
    2. One spectral transition, 3/8
    3. Helium with one Slater function: -729/256
    4. Helium ionization energy in this approximation: 217/256
    5. Fine structure: α² and one splitting (formula of the file, α = 1/137)
    6. Bohr model: the energy at n = 1 and the radius at n = 2

    Approximate are α, the one-function energy of helium and the formulas
    themselves; exact is the arithmetic over Q. *)

Theorem q_physics_grand_theorem :
  (* Hydrogen exact *)
  H_E1 == -(1#2) /\
  lyman_alpha == 3#8 /\
  (* Helium HF exact *)
  he_E_HF_local == -(729#256) /\
  he_IE_HF == 217#256 /\
  (* Bohr model exact *)
  E_n_Bohr 1 == -(1#2) /\
  orbital_radius 2 == 4 /\
  (* Fine structure exact (given alpha) *)
  alpha_fs_sq == 1#18769 /\
  fine_splitting_n2 == -(1#300304).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Consistency: three ionization energies are positive *)
Theorem all_IE_positive :
  0 < ionization_energy_H /\
  0 < he_IE_HF /\
  0 < li_IE_Koopmans.
Proof.
  split; [| split].
  - assert (H: ionization_energy_H == 1#2) by (vm_compute; reflexivity).
    rewrite H. lra.
  - assert (H: he_IE_HF == 217#256) by (vm_compute; reflexivity).
    rewrite H. lra.
  - assert (H: li_IE_Koopmans == 169#800) by (vm_compute; reflexivity).
    rewrite H. lra.
Qed.

(** Order of three numbers: H IE < He IE (one function) < typed-in reference He IE *)
Theorem energy_ordering :
  ionization_energy_H < he_IE_HF /\
  he_IE_HF < nist_he_IE.
Proof.
  split.
  - assert (H1: ionization_energy_H == 1#2) by (vm_compute; reflexivity).
    assert (H2: he_IE_HF == 217#256) by (vm_compute; reflexivity).
    rewrite H1, H2. lra.
  - assert (H: he_IE_HF == 217#256) by (vm_compute; reflexivity).
    rewrite H. unfold nist_he_IE. lra.
Qed.

(** Li: three values at the typed-in charges 2.7 and 1.3 *)
Theorem lithium_numbers :
  li_E_1s == -(729#200) /\
  li_E_2s == -(169#800) /\
  li_IE_Koopmans == 169#800.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Bohr model: energy times radius is -1/2 at n = 1 and n = 2 *)
Theorem bohr_duality :
  E_n_Bohr 1 * orbital_radius 1 == -(1#2) /\
  E_n_Bohr 2 * orbital_radius 2 == -(1#2).
Proof.
  split; vm_compute; reflexivity.
Qed.
