(** * G2Synthesis.v — Comparisons of typed-in energies: 3 atoms and 2 molecules of the G2 set

    Elements: energies, atomization, errors, ionization from A1-A4
    Roles:    synthesis -> the comparisons of four files side by side
    Rules:    He and Li: our number lies above the reference one; IE order Li < H < He
    Status:   synthesis | verified

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa.
From ToS Require Import stdlib.qchem.G2Energies.
From ToS Require Import stdlib.qchem.G2Atomization.
From ToS Require Import stdlib.qchem.G2ErrorAnalysis.
From ToS Require Import stdlib.qchem.G2IonizationEnergy.
Open Scope Q_scope.

(** The typed-in total energies of H, He and Li are negative *)
Theorem all_atoms_bound :
  E_H < 0 /\ E_He < 0 /\ E_Li < 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The atomization energies of H2 and LiH are positive *)
Theorem all_molecules_bound :
  0 < D_e_H2 /\ 0 < D_e_LiH.
Proof. split; vm_compute; reflexivity. Qed.

(** For He and Li our number lies above the typed-in reference number *)
Theorem variational_bounds :
  E_He < our_E_He /\ E_Li < our_E_Li.
Proof. split; vm_compute; reflexivity. Qed.

(** H is exactly reproduced *)
Theorem H_reproduced : our_E_H == E_H.
Proof. vm_compute. reflexivity. Qed.

(** Typed-in ionization energies in order: Li < H < He *)
Theorem ie_periodic :
  IE_Li < IE_H /\ IE_H < IE_He.
Proof. split; vm_compute; reflexivity. Qed.

(** The atomization energy of LiH is less than that of H2 *)
Theorem bond_strength :
  D_e_LiH < D_e_H2.
Proof. vm_compute. reflexivity. Qed.

(** H is exact: zero error *)
Theorem H_exact : error_H == 0.
Proof. vm_compute. reflexivity. Qed.

(** Small relative errors for He and Li *)
Theorem small_errors :
  rel_error_He < 5 # 100 /\ rel_error_Li < 5 # 100.
Proof. split; vm_compute; reflexivity. Qed.

(** Consistency: IE_H = |E_H| (hydrogen exact) *)
Theorem IE_H_consistent : IE_H == -(E_H).
Proof. vm_compute. reflexivity. Qed.

(** Four of the comparisons above in one statement *)
Theorem g2_validation :
  E_H < 0 /\ 0 < D_e_H2 /\ E_He < our_E_He /\ IE_Li < IE_He.
Proof. repeat split; vm_compute; reflexivity. Qed.
