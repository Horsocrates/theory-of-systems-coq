(** * LiYorkeSynthesis.v -- A period-3 orbit of the tent map and distances of one pair
    Elements: tent_period3_exists, li_yorke_from_lyapunov
    Roles:    example for period 3 implies chaos (Li-Yorke 1975); the implication is not proved here
    Rules:    2/7 -> 4/7 -> 6/7 -> 2/7; tent_lyapunov = 2/3 is typed in; distances at steps 0, 1, 2
    Status:   Stdlib
    STATUS: 6 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.LiYorkeSensitivity.
From ToS Require Import stdlib.LyapunovProcess.

Open Scope Q_scope.

(* ================================================================== *)
(*  PERIOD 3                                                           *)
(* ================================================================== *)

(** T(2/7) = 4/7, T(4/7) = 6/7, T(6/7) = 2/7 — period 3 *)
Lemma tent_period3_a : tent_map (2#7) == 4#7.
Proof. unfold tent_map. vm_compute. reflexivity. Qed.

Lemma tent_period3_b : tent_map (4#7) == 6#7.
Proof. unfold tent_map. vm_compute. reflexivity. Qed.

Lemma tent_period3_c : tent_map (6#7) == 2#7.
Proof. unfold tent_map. vm_compute. reflexivity. Qed.

Theorem tent_period3_exists :
  tent_map (2#7) == 4#7 /\
  tent_map (4#7) == 6#7 /\
  tent_map (6#7) == 2#7.
Proof.
  split; [|split].
  - exact tent_period3_a.
  - exact tent_period3_b.
  - exact tent_period3_c.
Qed.

(* ================================================================== *)
(*  THREE FACTS SIDE BY SIDE                                          *)
(* ================================================================== *)

(** 0 < 2/3, the period-3 orbit, and a larger distance after two steps; no implication is stated *)
Theorem li_yorke_from_lyapunov :
  0 < tent_lyapunov /\
  tent_map (2#7) == 4#7 /\
  tent_map (4#7) == 6#7 /\
  tent_map (6#7) == 2#7 /\
  Qabs (iterate tent_map x0 2 - iterate tent_map y0 2) >
  Qabs (x0 - y0).
Proof.
  split; [|split; [|split; [|split]]].
  - exact tent_lyapunov_positive.
  - exact tent_period3_a.
  - exact tent_period3_b.
  - exact tent_period3_c.
  - exact tent_distance_step2_gt_start.
Qed.

(* ================================================================== *)
(*  PROCESS PERSPECTIVE                                                *)
(* ================================================================== *)

(** The pair (x0,y0) generates a PROCESS:
    d(n) = |f^n(x0) - f^n(y0)|, a rational number at each n.
    Computed below at n = 0, 1, 2: 1/100, 1/50, 1/25.
    A link between the sign of λ and the growth of d(n) is not proved here. *)

(** Distance process at steps 0,1,2 *)
Theorem distance_process_concrete :
  Qabs (x0 - y0) == 1 # 100 /\
  Qabs (tent_map x0 - tent_map y0) == 1 # 50 /\
  Qabs (iterate tent_map x0 2 - iterate tent_map y0 2) == 1 # 25.
Proof.
  split; [|split].
  - exact initial_close.
  - exact step1_diverge.
  - exact step2_diverge.
Qed.
