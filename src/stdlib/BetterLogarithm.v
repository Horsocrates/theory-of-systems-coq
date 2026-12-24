(** * BetterLogarithm.v -- Higher-order log approximation over Q
    Elements: ln_taylor4, ln_pade22, log approximation analysis
    Roles:    Better rational approximations to ln for entropy
    Rules:    at x = 4/3 Taylor4 is closer to 0.2877 than Pade[1,1]; no error bound on an interval
    Status:   Stdlib
    STATUS: 9 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  PROBLEM STATEMENT                                                   *)
(* ================================================================== *)

(** Pade[1,1] ln(x) = 2(x-1)/(x+1) has 9% error at x=1/3 (numerical value, not a theorem).

    FIX: Use 4-term Taylor series for ln(1+t) around t=0:
    ln(1+t) = t - t^2/2 + t^3/3 - t^4/4

    For x > 0: ln(x) = ln(1 + (x-1)) with t = x-1.

    Also below: the fraction ln_pade22; near 1 it is about 3(x-1), so it does not track ln. *)

(* ================================================================== *)
(*  TAYLOR4 APPROXIMATION                                               *)
(* ================================================================== *)

Definition ln_taylor4 (x : Q) : Q :=
  let t := x - 1 in
  t - t*t/2 + t*t*t/3 - t*t*t*t/4.

(** ln(1) = 0, exact *)
Lemma ln_taylor4_at_1 : ln_taylor4 1 == 0.
Proof. unfold ln_taylor4. vm_compute. reflexivity. Qed.

(** ln(2) via Taylor: t=1, 1 - 1/2 + 1/3 - 1/4 = 7/12 *)
(** ln(2) is about 0.6931, 7/12 about 0.5833, error 16% (numerical values, not theorems). *)
Lemma ln_taylor4_at_2 : ln_taylor4 2 == 7 # 12.
Proof. unfold ln_taylor4. vm_compute. reflexivity. Qed.

(** ln(4/3): t = 1/3 *)
(** ln(4/3) is about 0.2877 (numerical value, not a theorem); the sum is 31/108 *)
Lemma ln_taylor4_at_4_3 : ln_taylor4 (4#3) == 31 # 108.
Proof. unfold ln_taylor4. vm_compute. reflexivity. Qed.
(** 31/108 is about 0.2870; error 0.2% (numerical value, not a theorem) *)

(** Taylor4 at 3/2: t = 1/2 *)
Lemma ln_taylor4_at_3_2 : ln_taylor4 (3#2) == 77 # 192.
Proof. unfold ln_taylor4. vm_compute. reflexivity. Qed.
(** 77/192 is about 0.4010, ln(3/2) about 0.4055, error 1.1% (numerical, not a theorem) *)

(* ================================================================== *)
(*  PADE[2,2] APPROXIMATION                                             *)
(* ================================================================== *)

(** The fraction below is named Pade[2,2], but it is not the Pade form of ln:
    6 * (x-1) * (x+5) / ((x+1) * (5x+1)) is about 3(x-1) near 1, ln(x) about x-1.
    The Pade[2,2] form of ln is 3(x^2-1)/(x^2+4x+1); it is not used in this file. *)

Definition ln_pade22 (x : Q) : Q :=
  6 * (x - 1) * (x + 5) / ((x + 1) * (5 * x + 1)).

Lemma ln_pade22_at_1 : ln_pade22 1 == 0.
Proof. unfold ln_pade22. vm_compute. reflexivity. Qed.

(** Pade22 at 2: 6*1*7/(3*11) = 42/33 = 14/11 *)
(** ln(2) is about 0.6931, 14/11 about 1.2727 (numerical values, not theorems) *)
(** NOTE: near x = 1 this fraction is about three times ln(x) *)
Lemma ln_pade22_at_2 : ln_pade22 2 == 14 # 11.
Proof. unfold ln_pade22. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  ERROR ANALYSIS                                                      *)
(* ================================================================== *)

(** For |x-1| up to 0.4 the error of Taylor4 is below 1%, at x = 3/2 it is 1.1%,
    at x = 2 it is 16% (numerical values, not theorems).
    The logarithm is a role-limit; ln_taylor4 is a partial sum of its series.
    Proved here: four values of the sum and one comparison at x = 4/3.
    No statement about ratios or differences of logarithms is made. *)

(** Error comparison: Taylor4 vs old Pade[1,1] at x = 4/3 *)
Definition pade11 (x : Q) : Q := 2 * (x - 1) / (x + 1).

Lemma pade11_at_4_3 : pade11 (4#3) == 2 # 7.
Proof. unfold pade11. vm_compute. reflexivity. Qed.
(** 2/7 is about 0.2857, 31/108 about 0.2870, ln(4/3) about 0.2877 (numerical values) *)
(** At x = 4/3 Taylor4 is closer to 2877/10000 *)

Lemma taylor4_closer_than_pade11_at_4_3 :
  Qabs (ln_taylor4 (4#3) - (2877 # 10000)) <
  Qabs (pade11 (4#3) - (2877 # 10000)).
Proof.
  unfold ln_taylor4, pade11, Qabs, Qle, Qlt, Qminus, Qplus, Qopp, Qnum, Qden.
  simpl. lia.
Qed.

(* ================================================================== *)
(*  HONEST CONCLUSION                                                   *)
(* ================================================================== *)

(** Over Q the logarithm is a role-limit, not a value.
    What this file proves:
    - exact values of ln_taylor4 at 1, 2, 4/3, 3/2
    - at 4/3 it is closer to 2877/10000 than pade11
    - no error bound on an interval *)

Theorem better_log_summary :
  ln_taylor4 1 == 0 /\
  ln_taylor4 (4#3) == 31 # 108 /\
  ln_pade22 1 == 0 /\
  (* Taylor4 more accurate than Pade[1,1] at 4/3 *)
  Qabs (ln_taylor4 (4#3) - (2877 # 10000)) <
  Qabs (pade11 (4#3) - (2877 # 10000)).
Proof.
  split; [|split; [|split]].
  - exact ln_taylor4_at_1.
  - exact ln_taylor4_at_4_3.
  - exact ln_pade22_at_1.
  - exact taylor4_closer_than_pade11_at_4_3.
Qed.
