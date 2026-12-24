(* R2_ProcessEinsteinEq.v — angle deficit over 8πκ; two shell values *)
From Stdlib Require Import QArith QArith_base Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessRegge.
From ToS Require Import process.ProcessSchwarzschildRegge.
Open Scope Q_scope.

(** The Einstein equation G = 8πκ · T is the motive of the file *)
(** Defined below is one number: a deficit divided by 8·(22/7)·κ *)
(** No curvature tensor and no matter tensor is defined *)
(** The equation for each K is a horizon *)

Definition process_curvature (kappa deficit : Q) : Q :=
  deficit / (8 * (22#7) * kappa).

Lemma einstein_vacuum : process_curvature (1#10) 0 == 0.
Proof. unfold process_curvature. field. Qed.

Lemma einstein_curved :
  process_curvature (1#10) (22#21) ==
  (22#21) / (8 * (22#7) * (1#10)).
Proof. reflexivity. Qed.

(** Schwarzschild factor f(r) = 1 - 2M/r at M = 5 *)
(** Its value at shell 14, that is r = 15 *)
Lemma schwarzschild_einstein :
  schwarzschild_factor 5 1 14 == 1 # 3.
Proof. unfold schwarzschild_factor, shell_radius. simpl. field. Qed.

(** Value at shell 999, r = 1000; the role-limit 1 is not proved here *)
Lemma schwarzschild_infinity :
  schwarzschild_factor 5 1 999 == 99 # 100.
Proof. unfold schwarzschild_factor, shell_radius. simpl. field. Qed.

(** That G(K) approaches a smooth G as K → ∞ is not proved here, *)
(** nor is an error of order 1/K² *)

Theorem process_einstein :
  process_curvature (1#10) 0 == 0 /\
  schwarzschild_factor 5 1 14 == 1 # 3 /\
  schwarzschild_factor 5 1 999 == 99 # 100.
Proof.
  split; [|split].
  - exact einstein_vacuum.
  - exact schwarzschild_einstein.
  - exact schwarzschild_infinity.
Qed.

(* 24.12.2026: the counter r2_eq_count := 6 was removed: it did not equal the number of statements proved in this file (5). *)
