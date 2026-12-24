(** * CooperPair.v — Sign of the product V·N as a model of the pair energy

    Elements: V_phonon (attraction), N_F (density of states), pair energy, Debye cutoff
    Roles:    V < 0 -> negative V·N; that a pair is bound is not derived here
    Rules:    V·N < 0 for V < 0 at N = 1; V·N > 0 at V = 1/10; cutoff K/(K+1)
    Status:   verified | BCS foundation

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa.
Open Scope Q_scope.

(** Phonon-mediated attraction *)
Definition V_phonon : Q := -(1 # 10).
Definition N_F : Q := 1.

(** Pair energy: V * N in simplified model *)
Definition pair_energy (V N_f : Q) : Q := V * N_f.

(** V = -1/10: the product is negative *)
Theorem pair_bound : pair_energy (-(1 # 10)) 1 < 0.
Proof. vm_compute. reflexivity. Qed.

(** V = 1/10: the product is positive *)
Theorem pair_unbound : 0 < pair_energy (1 # 10) 1.
Proof. vm_compute. reflexivity. Qed.

(** V = -1/5 gives a lower value than V = -1/10 *)
Theorem stronger_attraction :
  pair_energy (-(1 # 5)) 1 < pair_energy (-(1 # 10)) 1.
Proof. vm_compute. reflexivity. Qed.

(** N = 2 gives a lower value than N = 1 *)
Theorem higher_dos :
  pair_energy (-(1 # 10)) 2 < pair_energy (-(1 # 10)) 1.
Proof. vm_compute. reflexivity. Qed.

(** Debye cutoff as process: omega_D(K) = 1 - 1/(K+1) *)
Definition omega_D_process (K : nat) : Q :=
  1 - 1 / inject_Z (Z.of_nat (S K)).

(** Concrete values *)
Theorem omega_at_1 : omega_D_process 1 == 1 # 2.
Proof. vm_compute. reflexivity. Qed.

Theorem omega_at_5 : omega_D_process 5 == 5 # 6.
Proof. vm_compute. reflexivity. Qed.

Theorem omega_at_10 : omega_D_process 10 == 10 # 11.
Proof. vm_compute. reflexivity. Qed.

(** The cutoff values at K = 1, 5, 10 increase *)
Theorem omega_increases_5_10 : omega_D_process 5 < omega_D_process 10.
Proof. vm_compute. reflexivity. Qed.

Theorem omega_increases_1_5 : omega_D_process 1 < omega_D_process 5.
Proof. vm_compute. reflexivity. Qed.

(** The value at K = 10 is below 1; 1 is the role-limit (not proved) *)
Theorem omega_below_1_at_10 : omega_D_process 10 < 1.
Proof. vm_compute. reflexivity. Qed.

(** The value at K = 1 is positive *)
Theorem omega_positive_at_1 : 0 < omega_D_process 1.
Proof. vm_compute. reflexivity. Qed.

(** V < 0 gives V * 1 < 0; Cooper's theorem itself is not proved here *)
Theorem cooper_theorem :
  forall V : Q, V < 0 -> pair_energy V 1 < 0.
Proof.
  intros V HV. unfold pair_energy.
  rewrite Qmult_1_r. exact HV.
Qed.

(** Doubling V from -1/10 doubles the value *)
Theorem pair_linear :
  pair_energy (-(2 # 10)) 1 == 2 * pair_energy (-(1 # 10)) 1.
Proof. vm_compute. reflexivity. Qed.
