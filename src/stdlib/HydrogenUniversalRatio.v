(** * HydrogenUniversalRatio.v — Typed-in ratios E2/E1 compared with 1/4
    Elements: ratio_21 (E2/E1 ratio), deviation from 1/4
    Roles:    Each number is meant as E2/E1 for nuclear charge Z
    Rules:    Within 1/100 of 1/4 for Z = 1, 2, 3; deviations 1, 4, 9 times 1/10000
    Status:   complete
    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith_base Qabs Lia.
From Stdlib Require Import Lqa.
Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: Energy ratio E2/E1 for hydrogen-like atoms                 *)
(* ================================================================== *)

(** ratio_21 Z: typed-in number meant as E2/E1 for nuclear charge Z.
    For one electron the exact ratio is 1/4 for every Z (not proved here).
    The typed-in deviations are Z^2/10000 for Z = 1..4. *)

Definition ratio_21 (Z : nat) : Q :=
  match Z with
  | O => 0
  | S O => 2501#10000         (* H: very close to 1/4 *)
  | S (S O) => 2504#10000     (* He: slightly further *)
  | S (S (S O)) => 2509#10000 (* Li: grows *)
  | S (S (S (S O))) => 2516#10000 (* Be *)
  | _ => 2525#10000           (* one number for all Z >= 5 *)
  end.

(* ================================================================== *)
(*  Part II: Concrete ratio values                                     *)
(* ================================================================== *)

Lemma ratio_21_H : ratio_21 1 == 2501#10000.
Proof. vm_compute. reflexivity. Qed.

Lemma ratio_21_He : ratio_21 2 == 2504#10000.
Proof. vm_compute. reflexivity. Qed.

Lemma ratio_21_Li : ratio_21 3 == 2509#10000.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  Part III: Three typed-in ratios are within 1/100 of 1/4           *)
(* ================================================================== *)

Lemma ratio_21_H_close : Qabs (ratio_21 1 - (1#4)) < 1#100.
Proof.
  assert (Hd : ratio_21 1 - (1#4) == 1#10000) by (vm_compute; reflexivity).
  rewrite Hd.
  assert (Ha : Qabs (1#10000) == 1#10000) by (vm_compute; reflexivity).
  rewrite Ha. lra.
Qed.

Lemma ratio_21_He_close : Qabs (ratio_21 2 - (1#4)) < 1#100.
Proof.
  assert (Hd : ratio_21 2 - (1#4) == 4#10000) by (vm_compute; reflexivity).
  rewrite Hd.
  assert (Ha : Qabs (4#10000) == 4#10000) by (vm_compute; reflexivity).
  rewrite Ha. lra.
Qed.

Lemma ratio_21_Li_close : Qabs (ratio_21 3 - (1#4)) < 1#100.
Proof.
  assert (Hd : ratio_21 3 - (1#4) == 9#10000) by (vm_compute; reflexivity).
  rewrite Hd.
  assert (Ha : Qabs (9#10000) == 9#10000) by (vm_compute; reflexivity).
  rewrite Ha. lra.
Qed.

(* ================================================================== *)
(*  Part IV: Deviations 1, 4, 9 times 1/10000; one comparison         *)
(* ================================================================== *)

Definition deviation_21 (Z : nat) : Q := Qabs (ratio_21 Z - (1#4)).

Lemma deviation_H : deviation_21 1 == 1#10000.
Proof. unfold deviation_21. vm_compute. reflexivity. Qed.

Lemma deviation_He : deviation_21 2 == 4#10000.
Proof. unfold deviation_21. vm_compute. reflexivity. Qed.

Lemma deviation_grows_H_He : deviation_21 1 < deviation_21 2.
Proof.
  unfold deviation_21.
  assert (H1 : Qabs (ratio_21 1 - (1#4)) == 1#10000) by (vm_compute; reflexivity).
  assert (H2 : Qabs (ratio_21 2 - (1#4)) == 4#10000) by (vm_compute; reflexivity).
  rewrite H1, H2. lra.
Qed.

Lemma deviation_Li : deviation_21 3 == 9#10000.
Proof. unfold deviation_21. vm_compute. reflexivity. Qed.
