(** * ConnectionCircle.v — Z₄ = {I, i, -I, -i} as four rational 2x2 matrices
    Elements: i_pow_0..3, i⁴=I cycle
    Roles:    Powers of i: i⁴ = I; the matrices differ in a named entry
    Rules:    Period 4; four points are distinct; planes_from_sides 2 = 1
    Status:   Stdlib
    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith List.
From Stdlib Require Import Lqa.
Import ListNotations.
From ToS Require Import stdlib.GreenFunction.
From ToS Require Import stdlib.ComplexOverQ.
From ToS Require Import stdlib.DistinctionConnection.
Open Scope Q_scope.

(* ================================================================== *)
(*  PART I: i^n DEFINITIONS                                            *)
(* ================================================================== *)

Definition i_pow (n : nat) : Mat2 :=
  match n with
  | O => C_one
  | S O => C_i
  | S (S O) => fun r c => mat2_mul C_i C_i r c
  | S (S (S O)) => fun r c =>
      mat2_mul C_i (fun r' c' => mat2_mul C_i C_i r' c') r c
  | _ => C_one  (* every n >= 4 gives C_one; only 0..3 are meant *)
  end.

(* ================================================================== *)
(*  PART II: i⁴ = I (PERIOD 4)                                        *)
(* ================================================================== *)

Lemma i_pow_4_is_identity : forall r c,
  (r <= 1)%nat -> (c <= 1)%nat ->
  mat2_mul C_i (fun r' c' =>
    mat2_mul C_i (fun r'' c'' => mat2_mul C_i C_i r'' c'') r' c') r c
  == C_one r c.
Proof.
  intros r c Hr Hc.
  destruct r as [|[|r']]; [| |lia];
  destruct c as [|[|c']]; try lia;
  vm_compute; reflexivity.
Qed.

(* ================================================================== *)
(*  PART III: FOUR POINTS ARE DISTINCT                                 *)
(* ================================================================== *)

(* I ≠ i: compare (0,1) entries: I has 0, i has -1 *)
Lemma I_neq_i : ~(C_one 0%nat 1%nat == C_i 0%nat 1%nat).
Proof.
  unfold Qeq. simpl. lia.
Qed.

(* I ≠ -I: compare (0,0) entries: 1 ≠ -1 *)
Lemma I_neq_neg_I : ~(C_one 0%nat 0%nat == complex_mat (-(1)) 0 0%nat 0%nat).
Proof.
  unfold Qeq. simpl. lia.
Qed.

(* i ≠ -i: compare (0,1) entries: -1 ≠ 1 *)
Lemma i_neq_neg_i :
  ~(C_i 0%nat 1%nat == (fun r c =>
      mat2_mul C_i (fun r' c' => mat2_mul C_i C_i r' c') r c) 0%nat 1%nat).
Proof.
  unfold Qeq. simpl. lia.
Qed.

(* I ≠ -i: compare (1,0) entries: 0 ≠ -1 *)
Lemma I_neq_neg_i :
  ~(C_one 1%nat 0%nat == (fun r c =>
      mat2_mul C_i (fun r' c' => mat2_mul C_i C_i r' c') r c) 1%nat 0%nat).
Proof.
  unfold Qeq. simpl. lia.
Qed.

(* i ≠ -I: compare (0,0) entries: 0 ≠ -1 *)
Lemma i_neq_neg_I : ~(C_i 0%nat 0%nat == complex_mat (-(1)) 0 0%nat 0%nat).
Proof.
  unfold Qeq. simpl. lia.
Qed.

(* -I ≠ -i: compare (0,1) entries: 0 ≠ 1 *)
Lemma neg_I_neq_neg_i :
  ~(complex_mat (-(1)) 0 0%nat 1%nat ==
    (fun r c => mat2_mul C_i (fun r' c' => mat2_mul C_i C_i r' c') r c) 0%nat 1%nat).
Proof.
  unfold Qeq. simpl. lia.
Qed.

(* ================================================================== *)
(*  PART IV: SUMMARY                                                   *)
(* ================================================================== *)

Theorem connection_generates_circle :
  (* I and i differ in the entry (0,1) *)
  ~(C_one 0%nat 1%nat == C_i 0%nat 1%nat) /\
  (* i² has -1 in the entry (0,0) *)
  mat2_mul C_i C_i 0%nat 0%nat == -(1) /\
  (* n(n-1)/2 = 1 at n = 2 *)
  planes_from_sides 2 = 1%nat.
Proof.
  split; [exact I_neq_i |].
  split; [exact i_sq_00 |].
  exact one_plane_from_binary.
Qed.
