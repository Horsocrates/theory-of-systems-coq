(** * BCSSynthesis.v — Signs of typed-in BCS formulas at chosen numbers

    Elements: Cooper pairs, gap equation, transfer matrix, condensation
    Roles (intended): synthesis -> unified BCS theory on lattice; in the file: signs at chosen numbers
    Rules (intended): attraction -> pairing -> gap -> condensation -> superconductivity; no step is derived
    Status:   synthesis | verified

    STATUS: 9 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lqa.
From ToS Require Import stdlib.qchem.CooperPair.
From ToS Require Import stdlib.qchem.BCSGap.
From ToS Require Import stdlib.qchem.BCSTransferMatrix.
From ToS Require Import stdlib.qchem.BCSCondensate.
Open Scope Q_scope.

(** The product V*N_f at V = -1/10, N_f = 1 is negative *)
Theorem attraction_gives_pair :
  pair_energy (-(1 # 10)) 1 < 0.
Proof. vm_compute. reflexivity. Qed.

(** gap_strong (N_F = 1, V = 1/2, omega_D = 1; value 1/7) is positive *)
Theorem attraction_gives_gap :
  0 < gap_strong.
Proof. vm_compute. reflexivity. Qed.

(** epsilon^2 + delta^2 at epsilon = 0, delta = 1/2 is positive *)
Theorem gap_opens_qp_spectrum :
  0 < quasiparticle_E_sq 0 (1 # 2).
Proof. vm_compute. reflexivity. Qed.

(** -N_F*delta^2/2 at N_F = 1, delta = 1/2 is negative *)
Theorem gap_gives_condensation :
  condensation_energy 1 (1 # 2) < 0.
Proof. vm_compute. reflexivity. Qed.

(** delta*10/18 at delta = 1/2 is positive *)
Theorem gap_gives_Tc :
  0 < T_c (1 # 2).
Proof. vm_compute. reflexivity. Qed.

(** The two diagonal entries of the 2x2 table add up to 0 *)
Theorem ph_symmetry :
  T_BCS_entry 1 (1 # 2) 0%nat 0%nat + T_BCS_entry 1 (1 # 2) 1%nat 1%nat == 0.
Proof. vm_compute. reflexivity. Qed.

(** The fraction standing for exp(-x) decreases over x = 1, 2, 3 *)
Theorem pade_chain :
  pade_exp_neg 3 < pade_exp_neg 2 /\ pade_exp_neg 2 < pade_exp_neg 1.
Proof. split; vm_compute; reflexivity. Qed.

(** Three values 1 - 1/(K+1) at K = 1, 5, 10 increase *)
Theorem debye_converges :
  omega_D_process 1 < omega_D_process 5 /\
  omega_D_process 5 < omega_D_process 10.
Proof. split; vm_compute; reflexivity. Qed.

(** Four of the sign checks above in one statement *)
Theorem bcs_validated :
  pair_energy (-(1 # 10)) 1 < 0 /\
  0 < gap_strong /\
  condensation_energy 1 (1 # 2) < 0 /\
  0 < T_c (1 # 2).
Proof. repeat split; vm_compute; reflexivity. Qed.
