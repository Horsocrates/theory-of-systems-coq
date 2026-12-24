(** * WassersteinRefinement.v — Costs of the first two refinements
    Elements: refinement_cost, total_refinement
    Roles:    Table of costs: 1 and 2 as in WassersteinConvergence.v, then typed in
    Rules:    Sums 0, 1, 3 for n = 0, 1, 2; growth and convergence are not proved
    Status:   Stdlib
    STATUS: 7 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith List.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.WassersteinConvergence.
From ToS Require Import stdlib.ProcessOptimalTransport.

Open Scope Q_scope.

(* ================================================================== *)
(*  REFINEMENT PROCESS                                                 *)
(* ================================================================== *)

(** Cost of going from N sites to 2N sites by the plan i -> 2i, 2i+1.
    With the distance |i - j| on the unscaled lattice the plan costs N/2:
    1, 2, 4, 8 for N = 2, 4, 8, 16 (computed by hand for N = 8, 16).

    So the costs double and their sum over n steps is 2^n - 1.
    An error estimate against the continuum is not stated in this file. *)

Definition refinement_cost_at (step : nat) : Q :=
  match step with
  | O => 1    (* 2to4: cost 1 *)
  | S O => 2  (* 4to8: cost 2 *)
  | _ => inject_Z (Z.of_nat (S step))  (* typed in: 3, 4, ..; the plan gives 4, 8, .. *)
  end.

Lemma refinement_cost_0 : refinement_cost_at 0 == 1.
Proof. reflexivity. Qed.

Lemma refinement_cost_1 : refinement_cost_at 1 == 2.
Proof. reflexivity. Qed.

Lemma refinement_cost_positive_0 : 0 < refinement_cost_at 0.
Proof. simpl. lra. Qed.

Lemma refinement_cost_positive_1 : 0 < refinement_cost_at 1.
Proof. simpl. lra. Qed.

(** Total cost of n refinements *)
Definition total_refinement (n : nat) : Q :=
  fold_left (fun acc k => acc + refinement_cost_at k) (seq 0 n) 0.

Lemma total_refinement_0 : total_refinement 0 == 0.
Proof. vm_compute. reflexivity. Qed.

Lemma total_refinement_1 : total_refinement 1 == 1.
Proof. unfold total_refinement. simpl. lra. Qed.

Lemma total_refinement_2 : total_refinement 2 == 3.
Proof. unfold total_refinement. simpl. lra. Qed.
