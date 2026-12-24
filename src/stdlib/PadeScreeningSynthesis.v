(** * PadeScreeningSynthesis.v — Synthesis of Padé Screening Results
    Elements: Padé approximant, Z_eff, Hamiltonian, screening model
    Roles:    Combine PadeApprox and HydrogenPadeScreening into unified verification
    Rules:    Gate checks at site 0: pade22 0 = 1, Z_eff = 2, signs of three entries of row 0
    Status:   Stdlib
    STATUS: 6 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs.
From Stdlib Require Import Lqa.
Require Import ToS.stdlib.PadeApprox.
Require Import ToS.stdlib.HydrogenPadeScreening.

Open Scope Q_scope.

(* ================================================================== *)
(*  SYNTHESIS: values of the Pade screening model at site 0           *)
(*  Gate 1: pade22 at origin gives identity (no screening at nucleus)  *)
(* ================================================================== *)

Theorem pade_screening_identity :
  pade22 0 == 1.
Proof. exact pade_at_0. Qed.

(* ================================================================== *)
(*  Gate 2: Z_eff recovers bare charge at nucleus                      *)
(* ================================================================== *)

Theorem Z_eff_bare_at_nucleus :
  Z_eff_pade 2 he_rs 10 0 == 2.
Proof. exact Z_eff_he_site0. Qed.

(* ================================================================== *)
(*  Gate 3: three entries of row 0 of the Hamiltonian                 *)
(*  (0,0) > 0, (0,1) < 0, (0,2) = 0                                   *)
(* ================================================================== *)

Theorem hamiltonian_diagonal_positive :
  0 < H_pade_entry 2 he_rs 10 0 0.
Proof.
  unfold H_pade_entry, Z_eff_pade, he_rs, pade22, pade_num, pade_den.
  vm_compute. reflexivity.
Qed.

Theorem hamiltonian_offdiag_negative :
  H_pade_entry 2 he_rs 10 0 1 < 0.
Proof.
  unfold H_pade_entry.
  vm_compute. reflexivity.
Qed.

Theorem hamiltonian_nonadjacent_zero :
  H_pade_entry 2 he_rs 10 0 2 == 0.
Proof. exact H_pade_zero_02. Qed.

(* ================================================================== *)
(*  GRAND SYNTHESIS: three checks at site 0                           *)
(*  The entries (0,1) and (0,2) are not in the joint theorem          *)
(* ================================================================== *)

Theorem pade_screening_wellformed :
  pade22 0 == 1 /\
  Z_eff_pade 2 he_rs 10 0 == 2 /\
  0 < H_pade_entry 2 he_rs 10 0 0.
Proof.
  split. { exact pade_at_0. }
  split. { exact Z_eff_he_site0. }
  exact hamiltonian_diagonal_positive.
Qed.
