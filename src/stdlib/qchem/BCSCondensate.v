(** * BCSCondensate.v — Two BCS formulas, taken as given, at a few rational points

    Elements: condensation energy E_cond, critical temperature T_c
    Roles:    δ -> energy lowering -N·δ²/2; temperature is not an argument of it
    Rules:    E_cond < 0 at N = 1, δ = 1/2; T_c = δ·10/18 by definition
    Status:   verified | thermodynamics

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa.
Open Scope Q_scope.

(** Condensation energy: E_cond = -N_F * delta^2 / 2 *)
Definition condensation_energy (N_F delta : Q) : Q :=
  -(N_F) * delta * delta / 2.

(** The energy at N = 1, δ = 1/2 is negative *)
Theorem cond_neg : condensation_energy 1 (1 # 2) < 0.
Proof. vm_compute. reflexivity. Qed.

(** Concrete value *)
Theorem cond_value : condensation_energy 1 (1 # 2) == -(1 # 8).
Proof. vm_compute. reflexivity. Qed.

(** δ = 1 gives a lower energy than δ = 1/2 *)
Theorem cond_increases_with_gap :
  condensation_energy 1 1 < condensation_energy 1 (1 # 2).
Proof. vm_compute. reflexivity. Qed.

(** N = 2 gives a lower energy than N = 1 *)
Theorem cond_increases_with_dos :
  condensation_energy 2 (1 # 2) < condensation_energy 1 (1 # 2).
Proof. vm_compute. reflexivity. Qed.

(** Critical temperature: delta * 10/18 (BCS: T_c = delta/1.764; 10/18 is 2% lower) *)
Definition T_c (delta : Q) : Q := delta * 10 / 18.

(** Concrete values *)
Theorem Tc_at_tenth : T_c (1 # 10) == 1 # 18.
Proof. vm_compute. reflexivity. Qed.

Theorem Tc_at_one : T_c 1 == 10 # 18.
Proof. vm_compute. reflexivity. Qed.

(** Doubling the gap from 1 to 2 doubles T_c *)
Theorem Tc_proportional :
  T_c 2 == 2 * T_c 1.
Proof. vm_compute. reflexivity. Qed.

(** T_c is positive at gap 1/2 *)
Theorem Tc_positive : 0 < T_c (1 # 2).
Proof. vm_compute. reflexivity. Qed.

(** T_c < gap at gap 1 (10/18 < 1) *)
Theorem Tc_below_gap : T_c 1 < 1.
Proof. vm_compute. reflexivity. Qed.

(** Condensation energy at T_c gap *)
Theorem cond_at_Tc_gap :
  condensation_energy 1 (T_c 1) < 0.
Proof. vm_compute. reflexivity. Qed.
