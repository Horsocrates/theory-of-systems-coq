(** * TransitionPhases.v -- Three phases of the classical-quantum transition
    Elements: is_dissipative_eps, is_critical_eps, is_expanding_eps, eigenvalue_ratio_eps
    Roles:    for ε >= 0: ε < 1/2 dissipative (|det|<1), 1/2 critical, ε > 1/2 expanding
    Rules:    |det| = 2ε; at K = 2 the entry G_{00} is 2 in all three; growth not proved
    Status:   Stdlib
    STATUS: 12 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.GreenFunction.
From ToS Require Import stdlib.TransitionFamily.

Open Scope Q_scope.

(* ================================================================== *)
(*  PHASE CLASSIFICATION                                                *)
(* ================================================================== *)

Definition is_dissipative_eps (eps : Q) : Prop := 2 * eps < 1.
Definition is_critical_eps (eps : Q) : Prop := 2 * eps == 1.
Definition is_expanding_eps (eps : Q) : Prop := 1 < 2 * eps.

(* ================================================================== *)
(*  PHASE MEMBERSHIP                                                    *)
(* ================================================================== *)

Lemma quarter_dissipative : is_dissipative_eps (1#4).
Proof. unfold is_dissipative_eps. lra. Qed.

Lemma half_critical : is_critical_eps (1#2).
Proof. unfold is_critical_eps. lra. Qed.

Lemma three_quarter_expanding : is_expanding_eps (3#4).
Proof. unfold is_expanding_eps. lra. Qed.

Lemma zero_dissipative : is_dissipative_eps 0.
Proof. unfold is_dissipative_eps. lra. Qed.

Lemma one_expanding : is_expanding_eps 1.
Proof. unfold is_expanding_eps. lra. Qed.

(* ================================================================== *)
(*  EIGENVALUE RATIO                                                    *)
(* ================================================================== *)

(** A typed-in fraction, not the eigenvalue ratio: that is 0.158 at 1/4, 0.382 at 1/2 (numerical) *)
Definition eigenvalue_ratio_eps (eps : Q) : Q := eps / (1 - eps).

Lemma ratio_at_0 : eigenvalue_ratio_eps 0 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma ratio_at_quarter : eigenvalue_ratio_eps (1#4) == 1#3.
Proof. vm_compute. reflexivity. Qed.

Lemma ratio_at_half : eigenvalue_ratio_eps (1#2) == 1.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  THE ENTRY G_{00} AT K = 2 (equal in all three phases)             *)
(* ================================================================== *)

(** At ε=0 (classical, full shift): G_{00}(2) = 2 *)
Lemma green_classical_2 : green (M_eps 0) 0%nat 0%nat 2 == 2.
Proof. vm_compute. reflexivity. Qed.

(** At ε=1/2 (critical/golden): G_{00}(2) = 2 (Fibonacci) *)
Lemma green_critical_2 : green (M_eps (1#2)) 0%nat 0%nat 2 == 2.
Proof. vm_compute. reflexivity. Qed.

(** At ε=1 (maximal): G_{00}(2) = 2 *)
Lemma green_maximal_2 : green (M_eps 1) 0%nat 0%nat 2 == 2.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(*  SYNTHESIS                                                           *)
(* ================================================================== *)

Theorem transition_phases_synthesis :
  (* Phase membership *)
  is_dissipative_eps (1#4) /\
  is_critical_eps (1#2) /\
  is_expanding_eps (3#4) /\
  (* The typed-in fraction eps / (1 - eps) *)
  eigenvalue_ratio_eps 0 == 0 /\
  eigenvalue_ratio_eps (1#4) == 1#3 /\
  eigenvalue_ratio_eps (1#2) == 1 /\
  (* The same value 2 at K = 2 in all three phases *)
  green (M_eps 0) 0%nat 0%nat 2 == 2 /\
  green (M_eps (1#2)) 0%nat 0%nat 2 == 2 /\
  green (M_eps 1) 0%nat 0%nat 2 == 2.
Proof.
  split; [exact quarter_dissipative|].
  split; [exact half_critical|].
  split; [exact three_quarter_expanding|].
  split; [exact ratio_at_0|].
  split; [exact ratio_at_quarter|].
  split; [exact ratio_at_half|].
  split; [exact green_classical_2|].
  split; [exact green_critical_2|exact green_maximal_2].
Qed.
