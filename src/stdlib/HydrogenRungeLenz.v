(** * HydrogenRungeLenz.v -- Two typed-in diagonal 4×4 tables, named J3 and K3
    Elements: J3_entry, K3_entry, commutator
    Roles:    J3 (angular momentum z) and K3 (meant as Runge-Lenz z), both diagonal
    Rules:    [J3, K3] = 0 checked at five places; entries typed in
    Status:   Stdlib
    STATUS: 10 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.

(* ================================================================== *)
(*  J3: ANGULAR MOMENTUM Z-COMPONENT (4×4 diagonal)                  *)
(*  For n=2: m = -1, 0, 0, 1 (l=0: m=0; l=1: m=-1,0,1)              *)
(* ================================================================== *)

Definition J3_entry (i j : nat) : Q :=
  if Nat.eqb i j then
    match i with
    | O => 0                  (* l=0, m=0 *)
    | S O => inject_Z (-1)    (* l=1, m=-1 *)
    | S (S O) => 0            (* l=1, m=0 *)
    | S (S (S O)) => 1        (* l=1, m=1 *)
    | _ => 0
    end
  else 0.

(* ================================================================== *)
(*  K3: TYPED-IN DIAGONAL 1/2, -1/2, 1/2, -1/2                        *)
(*  For n=2 the Runge-Lenz z-component has 0 at m = -1, 1 and         *)
(*  +1, -1 at m = 0; the entries below differ from these values.      *)
(* ================================================================== *)

Definition K3_entry (i j : nat) : Q :=
  if Nat.eqb i j then
    match i with
    | O => 1#2               (* typed-in value *)
    | S O => inject_Z (-1) / 2  (* typed-in value, m=-1 *)
    | S (S O) => 1#2         (* typed-in value, m=0 *)
    | S (S (S O)) => inject_Z (-1) / 2  (* typed-in value, m=1 *)
    | _ => 0
    end
  else 0.

Open Scope Q_scope.

(* ================================================================== *)
(*  CONCRETE ENTRIES                                                   *)
(* ================================================================== *)

Lemma J3_00 : J3_entry 0 0 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma J3_11 : J3_entry 1 1 == -(1).
Proof. vm_compute. reflexivity. Qed.

Lemma J3_33 : J3_entry 3 3 == 1.
Proof. vm_compute. reflexivity. Qed.

Lemma K3_00 : K3_entry 0 0 == 1#2.
Proof. vm_compute. reflexivity. Qed.

Lemma K3_11 : K3_entry 1 1 == -(1#2).
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  COMMUTATOR [J3, K3] = 0                                           *)
(*  Both diagonal → product commutes                                   *)
(* ================================================================== *)

Definition commutator_entry (i j : nat) : Q :=
  let fix sum_k (k : nat) : Q :=
    match k with
    | O => J3_entry i 0 * K3_entry 0 j - K3_entry i 0 * J3_entry 0 j
    | S k' => sum_k k' +
              (J3_entry i (S k') * K3_entry (S k') j -
               K3_entry i (S k') * J3_entry (S k') j)
    end
  in sum_k 3%nat.

Lemma commutator_00 : commutator_entry 0 0 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma commutator_11 : commutator_entry 1 1 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma commutator_22 : commutator_entry 2 2 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma commutator_33 : commutator_entry 3 3 == 0.
Proof. vm_compute. reflexivity. Qed.

(** Off-diagonal commutator also zero *)
Lemma commutator_01 : commutator_entry 0 1 == 0.
Proof. vm_compute. reflexivity. Qed.
