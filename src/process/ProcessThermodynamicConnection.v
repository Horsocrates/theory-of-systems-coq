(** * ProcessThermodynamicConnection.v -- Domain wall cost in a 2D model

    Theory of Systems -- Process Physics (Wave 1, Phase E3)

    Elements: domain_wall_cost at beta = 0, 2, 4, 8; alpha_2d, gamma_2d
    Roles:    cost of a boundary between two phases
    Rules:    values, signs and order of the cost; volume does not enter
    Status:   complete

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import gauge.Coupled2D.
From ToS Require Import gauge.DomainWalls.
From ToS Require Import gauge.ThermodynamicLimit.

(* ================================================================== *)
(*  Part I: Domain Wall Costs                                         *)
(* ================================================================== *)

(** Domain wall cost: energy to create boundary between phases *)
(** Reading: a positive cost keeps an ordered phase stable; not proved here *)

Theorem wall_cost_curve :
  domain_wall_cost 2 == 15 # 64 /\
  domain_wall_cost 4 == 7 # 16 /\
  domain_wall_cost 8 == 3 # 4.
Proof.
  split; [| split].
  - exact wall_cost_at_2.
  - exact wall_cost_at_4.
  - exact wall_cost_at_8.
Qed.

(** All positive *)
Theorem wall_costs_positive :
  0 < domain_wall_cost 2 /\
  0 < domain_wall_cost 4 /\
  0 < domain_wall_cost 8.
Proof.
  split; [| split].
  - assert (H := wall_cost_at_2). lra.
  - assert (H := wall_cost_at_4). lra.
  - assert (H := wall_cost_at_8). lra.
Qed.

(** At beta=0: no ordering *)
Theorem wall_cost_zero_at_zero :
  domain_wall_cost 0 == 0.
Proof. exact wall_cost_at_0. Qed.

(* ================================================================== *)
(*  Part II: Wall Cost Ordering                                       *)
(* ================================================================== *)

(** Wall cost increases over beta = 0, 2, 4, 8 *)
Theorem wall_cost_increases :
  domain_wall_cost 0 < domain_wall_cost 2 /\
  domain_wall_cost 2 < domain_wall_cost 4 /\
  domain_wall_cost 4 < domain_wall_cost 8.
Proof.
  assert (H0 := wall_cost_at_0). assert (H2 := wall_cost_at_2).
  assert (H4 := wall_cost_at_4). assert (H8 := wall_cost_at_8).
  repeat split; lra.
Qed.

(** The wall cost is non-negative for 0 < beta <= 8 *)
Theorem wall_cost_in_range :
  forall beta, 0 < beta -> beta <= 8 ->
  0 <= domain_wall_cost beta.
Proof.
  intros beta Hb Hle.
  apply Qlt_le_weak. apply wall_cost_positive; lra.
Qed.

(* ================================================================== *)
(*  Part III: Peierls Argument                                        *)
(* ================================================================== *)

(** Peierls argument (local cost bounds global gap): not proved here *)
(** The statement below repeats wall_costs_positive; volume does not enter *)

Theorem wall_costs_positive_repeat :
  0 < domain_wall_cost 2 /\
  0 < domain_wall_cost 4 /\
  0 < domain_wall_cost 8.
Proof. exact wall_costs_positive. Qed.

(** The number 1 - 1/4 = 3/4; n does not occur in the equality *)
Theorem one_minus_quarter_is_3_4 :
  forall n, (2 <= n)%nat ->
  1 - quarter_power 1 == 3 # 4.
Proof. exact peierls_gap_uniform. Qed.

(* ================================================================== *)
(*  Part IV: Physical Interpretation                                  *)
(* ================================================================== *)

(** Reading under P4: the thermodynamic limit is a process in the volume *)
(** A gap as a function of the volume V is not defined in this file *)
(** Peierls bound gap(V) >= wall_cost for all V: not proved here *)
(** Proved: values and signs of the cost at beta = 0, 2, 4, 8 *)

(** String tension does not enter the statements of this file *)
(** Its positivity in infinite volume is not proved here: horizon *)
(** Nor is the confinement of quarks stated *)

Theorem wall_costs_positive_zero_at_0 :
  (* Wall cost > 0 at beta=2,4,8 *)
  (* The gap, sigma and confinement are not part of the statement *)
  0 < domain_wall_cost 2 /\
  0 < domain_wall_cost 4 /\
  0 < domain_wall_cost 8 /\
  domain_wall_cost 0 == 0.
Proof.
  destruct wall_costs_positive as [H2 [H4 H8]].
  split; [| split; [| split]].
  - exact H2.
  - exact H4.
  - exact H8.
  - exact wall_cost_at_0.
Qed.

(** Diagonal at critical coupling: alpha=0, gamma=1/2, cost=3/4 *)
Theorem diagonal_critical :
  alpha_2d 8 == 0 /\
  gamma_2d 8 == 1 # 2 /\
  domain_wall_cost 8 == 3 # 4.
Proof. exact diagonal_at_critical. Qed.

Theorem phase_E3_complete :
  domain_wall_cost 2 == 15 # 64 /\
  domain_wall_cost 4 == 7 # 16 /\
  domain_wall_cost 8 == 3 # 4 /\
  domain_wall_cost 0 == 0 /\
  0 < domain_wall_cost 2 /\
  0 < domain_wall_cost 4 /\
  0 < domain_wall_cost 8.
Proof.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - exact wall_cost_at_2.
  - exact wall_cost_at_4.
  - exact wall_cost_at_8.
  - exact wall_cost_at_0.
  - destruct wall_costs_positive as [H _]. exact H.
  - destruct wall_costs_positive as [_ [H _]]. exact H.
  - destruct wall_costs_positive as [_ [_ H]]. exact H.
Qed.
