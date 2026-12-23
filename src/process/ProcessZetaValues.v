(** * ProcessZetaValues.v — Two five-term sums of zeta: bounds, order, one inequality with 13/10

    Theory of Systems — Step 7: BSM + Number Theory (File 2)

    Elements: zeta_5_3, zeta_5_4; one inequality with the number 13/10
    Roles:    Hardcoded Q partial sums of zeta(s)
    Rules:    two entered fractions; the sum itself is not defined here
    Status:   complete

    STATUS: 10 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.

(* ================================================================== *)
(*  Part I: Zeta partial sums at s=3  (~3 lemmas)                    *)
(* ================================================================== *)

(** 256103/216000 is entered; that it is 1 + 1/8 + 1/27 + 1/64 + 1/125 is proved in foundation/AperyConstantERR.v (zeta3_s5), not here *)
Definition zeta_5_3 : Q := (256103#216000).

Lemma zeta_5_3_pos : 0 < zeta_5_3.
Proof. unfold zeta_5_3, Qlt; simpl; lia. Qed.

Lemma zeta_5_3_above_1 : 1 < zeta_5_3.
Proof. unfold zeta_5_3, Qlt; simpl; lia. Qed.

Lemma zeta_5_3_below_2 : zeta_5_3 < 2.
Proof. unfold zeta_5_3, Qlt; simpl; lia. Qed.

(* ================================================================== *)
(*  Part II: Zeta partial sums at s=4  (~3 lemmas)                   *)
(* ================================================================== *)

(** 14001361/12960000 is entered; that it is 1 + 1/16 + 1/81 + 1/256 + 1/625 is not proved here *)
Definition zeta_5_4 : Q := (14001361#12960000).

Lemma zeta_5_4_pos : 0 < zeta_5_4.
Proof. unfold zeta_5_4, Qlt; simpl. vm_compute. reflexivity. Qed.

Lemma zeta_5_4_above_1 : 1 < zeta_5_4.
Proof. unfold zeta_5_4, Qlt; simpl. vm_compute. reflexivity. Qed.

Lemma zeta_5_4_below_2 : zeta_5_4 < 2.
Proof. unfold zeta_5_4, Qlt; simpl. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Order of the five-term sums  (~4 lemmas)                *)
(* ================================================================== *)

(** At K = 5 the sums decrease along s = 2, 3, 4 *)
Lemma zeta_s3_lt_s2 :
  zeta_5_3 < (5269#3600).
Proof.
  unfold zeta_5_3, Qlt; simpl. vm_compute. reflexivity.
Qed.

Lemma zeta_s4_lt_s3 : zeta_5_4 < zeta_5_3.
Proof.
  unfold zeta_5_4, zeta_5_3, Qlt; simpl. vm_compute. reflexivity.
Qed.

(** 13/10 - zeta_5(3) < 1/5; that zeta(3) is below 13/10 is not proved here *)
Lemma thirteen_tenths_minus_zeta_5_3_lt_fifth : (13#10) - zeta_5_3 < (1#5).
Proof.
  unfold zeta_5_3, Qlt; simpl. vm_compute. reflexivity.
Qed.

Theorem zeta_values_summary :
  1 < zeta_5_3 /\ zeta_5_3 < 2 /\
  1 < zeta_5_4 /\ zeta_5_4 < 2 /\
  zeta_5_4 < zeta_5_3.
Proof.
  split; [| split; [| split; [| split]]].
  - apply zeta_5_3_above_1.
  - apply zeta_5_3_below_2.
  - apply zeta_5_4_above_1.
  - apply zeta_5_4_below_2.
  - apply zeta_s4_lt_s3.
Qed.

Definition v1_theorem_count := 10%nat.
