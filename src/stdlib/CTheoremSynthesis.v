(** * CTheoremSynthesis.v — Lattice c-theorem synthesis
    Elements: c_theorem_synthesis
    Roles:    five values of C(K) do not decrease (Zamolodchikov's theorem is not proved)
    Rules:    C(K) monotone, Pade log approximation artifact at C(2)=1
    Status:   Stdlib
    STATUS: 3 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.CFunction.
From ToS Require Import stdlib.CTheoremRG.
From ToS Require Import stdlib.RGOptimalTransport.

Open Scope Q_scope.

(** ENTROPY CAPACITY OF A SMALL LATTICE

    RESULT: C(K) = entropy capacity at resolution K
    does not decrease for K = 0, 1, 2, 3, 4.
    One step from K = 4 to K = 1 lowers C from 4/3 to 2/3.
    The Zamolodchikov c-theorem is the intended direction, not proved here.

    VERIFICATION against 2D CFT:
    For free boson: c = 1.
    For Ising model: c = 1/2.
    C(2) = 1 under the fraction 2(x-1)/(x+1) in place of ln. The true entropy
    of uniform(3) is ln(3), approx 1.0986 (numerical value, not a theorem). The match
    C(2) = 1 = c(free boson) is a coincidence of the approximation,
    not a meaningful identification.
    See BetterLogarithm.v for improved logarithm approximation.

    PROVED EXACTLY over Q. Machine-checked. *)

Theorem c_theorem_synthesis :
  C_function 0 <= C_function 1 /\
  C_function 1 <= C_function 2 /\
  C_function 2 <= C_function 3 /\
  C_function 3 <= C_function 4 /\
  C_rg_step_1 <= C_rg_step_0 /\
  0 < rg_cost_4to2.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exact C_monotone_01.
  - exact C_monotone_12.
  - exact C_monotone_23.
  - exact C_monotone_34.
  - exact C_decreases_under_rg.
  - exact rg_cost_positive.
Qed.

Theorem c_theorem_complete :
  (* C monotone *)
  C_function 0 <= C_function 4 /\
  (* RG decreases C *)
  C_rg_step_1 < C_rg_step_0 /\
  (* 0 <= delta_C *)
  0 <= delta_C.
Proof.
  split; [|split].
  - rewrite C_at_0. rewrite C_at_4. lra.
  - exact C_step_1_lt_C_step_0.
  - exact delta_C_positive.
Qed.

Lemma c_free_boson_match : C_function 2 == 1.
Proof. exact C_at_2. Qed.
