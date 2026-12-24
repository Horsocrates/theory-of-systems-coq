(** * BornRuleFromUnitarity.v — Born rule: the exponents p=1,2,4 on the pair 3/5, 4/5
    Elements: |U_{ij}|^p row sums for p=1,2,4
    Roles:    p=2 gives a normalized sum on this pair; p=1 and p=4 do not
    Rules:    (3/5)²+(4/5)²=1; 3/5+4/5≠1; (3/5)⁴+(4/5)⁴≠1. Other p: not proved here.
    STATUS:   14 Qed, 0 Admitted, 0 new axioms
    Author:   Horsocrates | Date: March 2026

    A CHAIN OF READING (intended; its steps are not proved in this file)

    L2+L3 → θ=1 → Cayley → U unitary → U†U=I
    → Σ|U_{ij}|² = 1 (here: checked on one row, 3/5 and 4/5)
    → P(i→j) = |U_{ij}|²
    → the Born rule as a horizon of this chain

    Counterexamples (exact Q, no irrationals):
      Cayley on chain-2 at θ=1: U = [[3/5,-4/5],[4/5,3/5]]
      p=1: 3/5+4/5 = 7/5 ≠ 1 (over-counts)
      p=2: 9/25+16/25 = 25/25 = 1 ✓ (Born rule)
      p=4: 81/625+256/625 = 337/625 ≠ 1 (under-counts)
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.

Open Scope Q_scope.

(* ================================================================== *)
(*  CAYLEY MATRIX ENTRIES (from chain-2, θ=1)                          *)
(* ================================================================== *)

Definition U00 : Q := 3 # 5.
Definition U01 : Q := 4 # 5.

(* ================================================================== *)
(*  p=2: BORN RULE HOLDS                                               *)
(* ================================================================== *)

Lemma born_rule_p2 : U00 * U00 + U01 * U01 == 1.
Proof. unfold U00, U01. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  p=1: BORN RULE FAILS                                               *)
(* ================================================================== *)

Lemma not_born_p1 : U00 + U01 == 7 # 5.
Proof. unfold U00, U01. vm_compute. reflexivity. Qed.

Lemma p1_exceeds_one : U00 + U01 > 1.
Proof. unfold U00, U01. lra. Qed.

Lemma p1_not_one : ~ (U00 + U01 == 1).
Proof. unfold U00, U01, Qeq. simpl. lia. Qed.

(* ================================================================== *)
(*  p=4: BORN RULE FAILS                                               *)
(* ================================================================== *)

Lemma not_born_p4 :
  U00 * U00 * U00 * U00 + U01 * U01 * U01 * U01 == 337 # 625.
Proof. unfold U00, U01. vm_compute. reflexivity. Qed.

Lemma p4_below_one :
  U00 * U00 * U00 * U00 + U01 * U01 * U01 * U01 < 1.
Proof. unfold U00, U01. lra. Qed.

Lemma p4_not_one :
  ~ (U00 * U00 * U00 * U00 + U01 * U01 * U01 * U01 == 1).
Proof. unfold U00, U01, Qeq. simpl. lia. Qed.

(* ================================================================== *)
(*  Z³ LATTICE: BORN RULE VERIFIED                                     *)
(* ================================================================== *)

(** β + 6α = 1 for β = 1/25, α = 4/25; read as normalization on the lattice Z³ *)
Lemma born_rule_Z3 : (1#25) + 6 * (4#25) == 1.
Proof. vm_compute. reflexivity. Qed.

(** p=1 fails on Z³: √β + 6√α = 1/5 + 12/5 = 13/5 ≠ 1 *)
Lemma not_born_p1_Z3 : (1#5) + 6 * (2#5) == 13 # 5.
Proof. vm_compute. reflexivity. Qed.

Lemma p1_Z3_not_one : ~ ((1#5) + 6 * (2#5) == 1).
Proof. unfold Qeq. simpl. lia. Qed.

(* ================================================================== *)
(*  COMPARISON OF POWERS of 3/5: p=1 above p=2, p=4 below p=2         *)
(* ================================================================== *)

(** For 0 < a < 1: a^p > a² when p < 2, a^p < a² when p > 2 (classical, not proved here) *)
(** Concrete: 3/5 > (3/5)² = 9/25 (p=1 > p=2) *)
Lemma p1_gt_p2_component : U00 > U00 * U00.
Proof. unfold U00. lra. Qed.

(** (3/5)⁴ = 81/625 < 9/25 = 225/625 (p=4 < p=2) *)
Lemma p4_lt_p2_component :
  U00 * U00 * U00 * U00 < U00 * U00.
Proof. unfold U00. lra. Qed.

(* ================================================================== *)
(*  THREE EXPONENTS ON ONE PAIR                                       *)
(* ================================================================== *)

(** For 3-4-5 right triangle: a²+b²=c² → (a/c)²+(b/c)²=1.
    p=2 is the PYTHAGOREAN exponent.
    For p=1 and p=4: (3/5)^p + (4/5)^p ≠ 1 (p1_not_one, p4_not_one).

    This is not a general proof for all unitaries,
    but a CONCRETE COUNTEREXAMPLE for p=1 and p=4.
    For the remaining p the sum is not 1 either, since it strictly decreases
    in p; that is classical, not proved here. *)

Theorem born_rule_unique_exponent :
  (* p=2: normalized *)
  U00 * U00 + U01 * U01 == 1 /\
  (* p=1: over-normalized *)
  ~ (U00 + U01 == 1) /\
  (* p=4: under-normalized *)
  ~ (U00*U00*U00*U00 + U01*U01*U01*U01 == 1) /\
  (* Z³ lattice confirms *)
  (1#25) + 6 * (4#25) == 1.
Proof.
  split; [exact born_rule_p2 |
  split; [exact p1_not_one |
  split; [exact p4_not_one |
  exact born_rule_Z3]]].
Qed.

(* ===================================================================== *)
(*  The tie to foundation/DoublyStochasticForkBridge.v (24.12.2026)        *)
(* ===================================================================== *)

From ToS Require stdlib.MajorizationSchur.
From ToS Require foundation.DoublyStochasticForkBridge.

(** The capstone of DoublyStochasticForkBridge.v is stated there with the numbers 3/5 and 4/5.
    They are U00 and U01 of this file, so the same five facts hold with the entries of the
    3-4-5 unitary: the values of the mixing map at t = 16/25 on the two basis states are
    U00^2 and U01^2.  Until 24.12.2026 that file named U00 and U01 and imported this one;
    the tie is stated on this side. *)
Theorem doubly_stochastic_fork_at_the_unitary_entries :
  (forall t a, MajorizationSchur.apply_T t a + MajorizationSchur.apply_T t (1 - a) == 1)
  /\ (MajorizationSchur.apply_T (16 # 25) 1 == U00 * U00
      /\ MajorizationSchur.apply_T (16 # 25) 0 == U01 * U01)
  /\ (U00 * U00 + U01 * U01 == 1)
  /\ (forall t, MajorizationSchur.apply_T t (1 # 2) == 1 # 2)
  /\ (MajorizationSchur.S2 (3 # 4)
      < MajorizationSchur.S2 (MajorizationSchur.apply_T (1 # 3) (3 # 4))).
Proof. exact DoublyStochasticForkBridge.doubly_stochastic_fork. Qed.
