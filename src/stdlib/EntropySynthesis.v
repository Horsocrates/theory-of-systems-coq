(** * EntropySynthesis.v -- Entropy + Lyapunov + Li-Yorke unified
    Elements: chaos_trinity
    Roles:    two constants for the tent map and one orbit of period 3
    Rules:    h_top_tent = tent_lyapunov = 2/3 (in place of ln 2) by definition
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.TopologicalEntropy.
From ToS Require Import stdlib.LyapunovProcess.
From ToS Require Import stdlib.LiYorkeSensitivity.

Open Scope Q_scope.

(* ================================================================== *)
(*  TENT MAP: CONSTANTS AND A PERIOD-3 ORBIT                          *)
(* ================================================================== *)

(** What is proved here for the tent map:
    1. h_top_tent = 2/3 > 0: a constant in place of the entropy ln 2
    2. tent_lyapunov = 2/3 > 0: the same constant by definition
    3. an orbit of period 3
    No equivalence of these properties and no Li-Yorke pairs are proved. *)

Lemma entropy_equals_lyapunov : h_top_tent == tent_lyapunov.
Proof. unfold h_top_tent, tent_lyapunov. reflexivity. Qed.

Lemma entropy_positive : 0 < h_top_tent.
Proof. exact tent_positive_entropy. Qed.

Lemma lyapunov_positive : 0 < tent_lyapunov.
Proof. exact tent_lyapunov_positive. Qed.

(** Period 3 orbit: T(2/7) → 4/7 → 6/7 → 2/7 *)
Lemma period3_step1 : tent_map (2#7) == 4#7.
Proof. unfold tent_map. vm_compute. reflexivity. Qed.

Lemma period3_step2 : tent_map (4#7) == 6#7.
Proof. unfold tent_map. vm_compute. reflexivity. Qed.

Lemma period3_step3 : tent_map (6#7) == 2#7.
Proof. unfold tent_map. vm_compute. reflexivity. Qed.

Theorem chaos_trinity :
  h_top_tent == tent_lyapunov /\
  0 < h_top_tent /\
  0 < tent_lyapunov /\
  tent_map (2#7) == 4#7 /\
  tent_map (4#7) == 6#7 /\
  tent_map (6#7) == 2#7.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact entropy_equals_lyapunov.
  - exact entropy_positive.
  - exact lyapunov_positive.
  - exact period3_step1.
  - exact period3_step2.
  - exact period3_step3.
Qed.
