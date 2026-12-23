(** * ProcessZetaComputation.v — Zeta Function Partial Sums over Q

    Theory of Systems — Step 5: Deep Physics (File 2)

    Elements: zeta_1_2, zeta_2_2, zeta_3_2, zeta_5_2, zeta_10_2
    Roles:    exact rational partial sums of Riemann zeta
    Rules:    five entered fractions; zeta_2_2 and zeta_3_2 are tied to sums
    Status:   complete

    STATUS: 15 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.

(* ================================================================== *)
(*  Part I: Zeta partial sums for s=2  (~5 lemmas)                    *)
(* ================================================================== *)

(** Hardcoded partial sums of zeta(2) = sum 1/n^2 *)

(** zeta_1(2) = 1 *)
Definition zeta_1_2 : Q := 1.

(** zeta_2(2) = 1 + 1/4 = 5/4 *)
Definition zeta_2_2 : Q := (5#4).

(** zeta_3(2) = 5/4 + 1/9 = 49/36 *)
Definition zeta_3_2 : Q := (49#36).

(** 5269/3600 is entered; that it is 1 + 1/4 + 1/9 + 1/16 + 1/25 is proved in stdlib/PiBasel.v (zeta2_5), not here *)
Definition zeta_5_2 : Q := (5269#3600).

(** 1968329/1270080 is entered; that it is sum_{n=1}^{10} 1/n^2 is not proved here *)
Definition zeta_10_2 : Q := (1968329#1270080).

Lemma zeta_2_2_eq : zeta_2_2 == 1 + (1#4).
Proof. unfold zeta_2_2. lra. Qed.

Lemma zeta_3_2_eq : zeta_3_2 == zeta_2_2 + (1#9).
Proof. unfold zeta_3_2, zeta_2_2. unfold Qeq; simpl. lia. Qed.

Lemma zeta_1_pos : 0 < zeta_1_2.
Proof. unfold zeta_1_2. lra. Qed.

Lemma zeta_5_pos : 0 < zeta_5_2.
Proof. unfold zeta_5_2, Qlt; simpl; lia. Qed.

Lemma zeta_10_pos : 0 < zeta_10_2.
Proof. unfold zeta_10_2, Qlt; simpl; lia. Qed.

(* ================================================================== *)
(*  Part II: Monotonicity  (~5 lemmas)                                *)
(* ================================================================== *)

Lemma zeta_increases_1_2 : zeta_1_2 < zeta_2_2.
Proof. unfold zeta_1_2, zeta_2_2. lra. Qed.

Lemma zeta_increases_2_3 : zeta_2_2 < zeta_3_2.
Proof. unfold zeta_2_2, zeta_3_2, Qlt; simpl; lia. Qed.

Lemma zeta_increases_3_5 : zeta_3_2 < zeta_5_2.
Proof. unfold zeta_3_2, zeta_5_2, Qlt; simpl. vm_compute. reflexivity. Qed.

Lemma zeta_increases_5_10 : zeta_5_2 < zeta_10_2.
Proof. unfold zeta_5_2, zeta_10_2, Qlt; simpl. vm_compute. reflexivity. Qed.

Lemma zeta_monotone_chain : zeta_1_2 < zeta_2_2 /\ zeta_2_2 < zeta_3_2 /\
                            zeta_3_2 < zeta_5_2 /\ zeta_5_2 < zeta_10_2.
Proof.
  split; [| split; [| split]].
  - apply zeta_increases_1_2.
  - apply zeta_increases_2_3.
  - apply zeta_increases_3_5.
  - apply zeta_increases_5_10.
Qed.

(* ================================================================== *)
(*  Part III: Bounds for two partial sums  (~5 lemmas)                *)
(* ================================================================== *)

(** Two partial sums below 2; pi^2/6 ~ 1.6449 is a numerical value, not a theorem *)
Lemma zeta_5_below_2 : zeta_5_2 < 2.
Proof. unfold zeta_5_2, Qlt; simpl. vm_compute. reflexivity. Qed.

Lemma zeta_10_below_2 : zeta_10_2 < 2.
Proof. unfold zeta_10_2, Qlt; simpl. vm_compute. reflexivity. Qed.

(** Lower bound: partial sums are above 1 *)
Lemma zeta_5_above_1 : 1 < zeta_5_2.
Proof. unfold zeta_5_2, Qlt; simpl. vm_compute. reflexivity. Qed.

Lemma zeta_10_above_1 : 1 < zeta_10_2.
Proof. unfold zeta_10_2, Qlt; simpl. vm_compute. reflexivity. Qed.

Theorem zeta_computation_summary :
  0 < zeta_5_2 /\ zeta_5_2 < 2 /\
  0 < zeta_10_2 /\ zeta_10_2 < 2 /\
  zeta_5_2 < zeta_10_2.
Proof.
  split; [| split; [| split; [| split]]].
  - apply zeta_5_pos.
  - apply zeta_5_below_2.
  - apply zeta_10_pos.
  - apply zeta_10_below_2.
  - apply zeta_increases_5_10.
Qed.

Definition v1_theorem_count := 15%nat.
