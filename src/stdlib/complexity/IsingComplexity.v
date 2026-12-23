(** * IsingComplexity.v — Ising Model and SAT Decay Rates as ToS System

    Theory of Systems — P vs NP Complexity Insights

    Elements: four rational constants: two decay rates, two critical values
    Roles:    137/1000 and 4267/1000 for SAT, 278/1000 and 2269/1000 for Ising
    Rules:    the constants are set by definition; the two rates are compared with each other;
              decay and computational hardness are not formalized here
    Status:   sat_hard | ising_physical

    Connection: alpha_c ~ 4.267 refers to the random 3-SAT transition,
    T_c ~ 2.269 to the 2D Ising transition (numerical values, not theorems).
    That a slower decay of correlations means greater computational
    hardness is not proved here.

    STATUS: 9 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(** SAT decay rate: correlation drops as exp(-0.137 * distance) *)
Definition sat_decay_rate : Q := 137 # 1000.

(** Ising decay rate: correlation drops as exp(-0.278 * distance) *)
Definition ising_decay_rate : Q := 278 # 1000.

(** SAT critical ratio for 3-SAT *)
Definition sat_critical_ratio : Q := 4267 # 1000.

(** Ising critical temperature (2D, exact: 2/ln(1+sqrt(2))) ~ 2.269 *)
Definition ising_critical_temp : Q := 2269 # 1000.

(* ===== Comparisons ===== *)

(** Both rates are positive *)
Lemma sat_rate_positive : sat_decay_rate > 0.
Proof. unfold sat_decay_rate. lra. Qed.

Lemma ising_rate_positive : ising_decay_rate > 0.
Proof. unfold ising_decay_rate. lra. Qed.

(** The SAT constant is smaller than the Ising constant *)
Lemma sat_slower : sat_decay_rate < ising_decay_rate.
Proof. unfold sat_decay_rate, ising_decay_rate. lra. Qed.

(** Ising rate is approximately double SAT rate:
    278/1000 ~ 2 * 137/1000 = 274/1000 *)
Lemma ising_approx_double_sat :
  ising_decay_rate > 264 # 1000 /\
  ising_decay_rate < 284 # 1000.
Proof. unfold ising_decay_rate. lra. Qed.

(** Both rates are less than 1 (valid decay rates) *)
Lemma sat_rate_bounded : sat_decay_rate < 1.
Proof. unfold sat_decay_rate. lra. Qed.

Lemma ising_rate_bounded : ising_decay_rate < 1.
Proof. unfold ising_decay_rate. lra. Qed.

(** SAT critical ratio is above 4 *)
Lemma sat_critical_above_4 : sat_critical_ratio > 4.
Proof. unfold sat_critical_ratio. lra. Qed.

(** Ising critical temp is above 2 *)
Lemma ising_critical_above_2 : ising_critical_temp > 2.
Proof. unfold ising_critical_temp. lra. Qed.

(** Both rates are positive and the SAT one is smaller; hardness is not defined here *)
Theorem sat_ising_rates_ordered_pos :
  sat_decay_rate < ising_decay_rate /\
  sat_decay_rate > 0 /\ ising_decay_rate > 0.
Proof.
  unfold sat_decay_rate, ising_decay_rate. lra.
Qed.
