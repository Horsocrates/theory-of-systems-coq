(** * HFMolecule.v — Typed-in energy table for hydrogen fluoride (HF)

    Elements: bond distance R (in tenths of Bohr), energy E_HF_mol
    Roles:    E_HF_mol -> nine typed-in values (0 elsewhere), lowest one -> R_eq
    Rules:    value at 1.7 Bohr below those at 1.4 and 2.0 and below -1/2 (H atom)
    Status:   minimum | bound

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa PeanoNat.

(** Energy table for the HF molecule: nine typed-in values, 0 for other R.
    R_tenth = bond distance in tenths of Bohr radius.
    Energy in Hartree units. *)
Definition E_HF_mol (R_tenth : nat) : Q :=
  if Nat.eqb R_tenth 10 then -(390 # 1000)
  else if Nat.eqb R_tenth 12 then -(470 # 1000)
  else if Nat.eqb R_tenth 14 then -(520 # 1000)
  else if Nat.eqb R_tenth 15 then -(535 # 1000)
  else if Nat.eqb R_tenth 17 then -(545 # 1000)
  else if Nat.eqb R_tenth 18 then -(540 # 1000)
  else if Nat.eqb R_tenth 20 then -(525 # 1000)
  else if Nat.eqb R_tenth 25 then -(505 # 1000)
  else if Nat.eqb R_tenth 30 then -(500 # 1000)
  else 0.

Open Scope Q_scope.

(** Energy at specific bond distances *)
Theorem E_at_10 : E_HF_mol 10 == -(390 # 1000).
Proof. vm_compute. reflexivity. Qed.

Theorem E_at_14 : E_HF_mol 14 == -(520 # 1000).
Proof. vm_compute. reflexivity. Qed.

Theorem E_at_17 : E_HF_mol 17 == -(545 # 1000).
Proof. vm_compute. reflexivity. Qed.

Theorem E_at_20 : E_HF_mol 20 == -(525 # 1000).
Proof. vm_compute. reflexivity. Qed.

(** The value at 1.7 is below the values at 1.4 and 2.0 (not compared: 1.5, 1.8) *)
Theorem HF_minimum_left : E_HF_mol 17 < E_HF_mol 14.
Proof. vm_compute. reflexivity. Qed.

Theorem HF_minimum_right : E_HF_mol 17 < E_HF_mol 20.
Proof. vm_compute. reflexivity. Qed.

Theorem HF_minimum :
  E_HF_mol 17 < E_HF_mol 14 /\ E_HF_mol 17 < E_HF_mol 20.
Proof.
  split; vm_compute; reflexivity.
Qed.

(** The lowest value is below -1/2 *)
(** Threshold: -0.5 Hartree, the H atom; the energy of the F atom is counted as 0 *)
Theorem HF_is_bound : E_HF_mol 17 < -(1 # 2).
Proof. vm_compute. reflexivity. Qed.

(** E(1.7) minus threshold, negative; depth 0.045 Ha (known value about 0.225 Ha) *)
Definition HF_dissociation : Q := E_HF_mol 17 - (-(1 # 2)).

Theorem HF_dissociation_value : HF_dissociation == -(45 # 1000).
Proof. vm_compute. reflexivity. Qed.

Theorem HF_dissociation_negative : HF_dissociation < 0.
Proof. vm_compute. reflexivity. Qed.

(** The values at R = 10, 14, 17 decrease *)
Theorem curve_descending :
  E_HF_mol 10 > E_HF_mol 14 /\ E_HF_mol 14 > E_HF_mol 17.
Proof.
  split; vm_compute; reflexivity.
Qed.

(** The values at R = 17, 20, 30 increase *)
Theorem curve_ascending :
  E_HF_mol 17 < E_HF_mol 20 /\ E_HF_mol 20 < E_HF_mol 30.
Proof.
  split; vm_compute; reflexivity.
Qed.

(** Summary of four comparisons *)
Theorem hf_molecule_err :
  E_HF_mol 17 < E_HF_mol 14 /\
  E_HF_mol 17 < E_HF_mol 20 /\
  E_HF_mol 17 < -(1 # 2) /\
  HF_dissociation < 0.
Proof.
  split; [| split; [| split]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
