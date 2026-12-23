(** * ProcessPathOrdering.v - Wilson Loop as Ordered Matrix Product

    Theory of Systems - Phase 32: Non-Abelian Gauge from E/R/R (File 2)

    Elements: path_product_2, wilson_loop_na, plaquette_action_na
    Roles:    ordered products along paths, Wilson loop trace, plaquette
    Rules:    order matters (non-commutative), Tr(W) gauge-invariant
    Status:   complete

    Non-abelian Wilson loop: W = R(e1) R(e2) ... R(ek) (ordered product).
    ORDER MATTERS because matrices do not commute.
    Trace Tr(W) is gauge-invariant by trace cyclicity.
    Plaquette action: S_p = beta (1 - Tr(W_p)/n).

    STATUS: 11 Qed, 0 Admitted
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessNonAbelianERR.

(* ================================================================== *)
(*  Part I: Ordered Product of 2x2 Matrices  (~6 lemmas)              *)
(* ================================================================== *)

(** Product of 2x2 matrices along a path *)
Fixpoint path_product_2 (rules : list (QMatrix 2)) : QMatrix 2 :=
  match rules with
  | [] => mat_id_2
  | R :: rest => mat_mul_2 R (path_product_2 rest)
  end.

(** Empty path = identity *)
Lemma path_product_nil : path_product_2 [] = mat_id_2.
Proof. reflexivity. Qed.

(** Single-edge path *)
Lemma path_product_single_entry : forall (R : QMatrix 2) i j,
  (j < 2)%nat ->
  path_product_2 [R] i j == R i j.
Proof.
  intros R i j Hj. simpl.
  apply mat_mul_2_id_right. exact Hj.
Qed.

(** Two edges: ordered product *)
Lemma path_product_two : forall (R1 R2 : QMatrix 2) i j,
  path_product_2 [R1; R2] i j ==
  mat_mul_2 R1 (path_product_2 [R2]) i j.
Proof. intros. simpl. reflexivity. Qed.

(** Order matters: [A;B] != [B;A] in general *)
Lemma path_order_matters :
  ~ (path_product_2 [test_A; test_B] 0%nat 0%nat ==
     path_product_2 [test_B; test_A] 0%nat 0%nat).
Proof.
  simpl. unfold mat_mul_2, mat_id_2, test_A, test_B. simpl.
  intro H. lra.
Qed.

(** Commuting matrices give same trace for [A;B] and [B;A] *)
Lemma commuting_trace_reorder : forall (R1 R2 : QMatrix 2),
  rules_commute_2 R1 R2 ->
  mat_trace_2 (path_product_2 [R1; R2]) ==
  mat_trace_2 (path_product_2 [R2; R1]).
Proof.
  intros R1 R2 Hcomm. simpl.
  unfold mat_trace_2, mat_mul_2, mat_id_2. simpl.
  unfold rules_commute_2 in Hcomm.
  assert (H00 := Hcomm 0%nat 0%nat).
  assert (H01 := Hcomm 0%nat 1%nat).
  assert (H10 := Hcomm 1%nat 0%nat).
  assert (H11 := Hcomm 1%nat 1%nat).
  unfold mat_mul_2 in H00, H01, H10, H11.
  lra.
Qed.

(* ================================================================== *)
(*  Part II: Wilson Loop  (~4 lemmas)                                 *)
(* ================================================================== *)

(** Wilson loop: trace of ordered product around closed path *)
Definition wilson_loop_2 (rules : list (QMatrix 2)) : Q :=
  mat_trace_2 (path_product_2 rules).

(** Wilson loop of empty path = Tr(Id) = 2 *)
Lemma wilson_loop_empty : wilson_loop_2 [] == 2.
Proof. unfold wilson_loop_2. simpl. apply trace_id_2. Qed.

(** Wilson loop is gauge-invariant under conjugation *)
(** For closed loop: Tr(G W Ginv) = Tr(W) *)
Theorem wilson_loop_gauge_invariant_concrete :
  forall (rules : list (QMatrix 2)),
  wilson_loop_2 rules ==
  mat_trace_2 (gauge_conjugate_2 conc_G (path_product_2 rules) conc_Ginv).
Proof.
  intros rules.
  unfold wilson_loop_2.
  symmetry.
  apply trace_gauge_invariant_concrete.
Qed.

(** For commuting 2x2 matrices both orders give the same trace *)
Theorem wilson_abelian_reduces :
  (* Same statement as commuting_trace_reorder above. *)
  (* The case na_dim = 1 and a product of scalars are not treated. *)
  (* For any two matrices see trace_cyclic_2 in ProcessNonAbelianERR.v *)
  forall (R1 R2 : QMatrix 2),
  rules_commute_2 R1 R2 ->
  mat_trace_2 (path_product_2 [R1; R2]) ==
  mat_trace_2 (path_product_2 [R2; R1]).
Proof. intros. apply commuting_trace_reorder. exact H. Qed.

(* ================================================================== *)
(*  Part III: Plaquette Action  (~4 lemmas)                           *)
(* ================================================================== *)

(** Non-abelian plaquette action *)
(** S_p = beta (1 - Tr(W_p) / n) for gauge group dimension n *)
Definition plaquette_action_na (beta : Q) (n : nat)
  (plaq_rules : list (QMatrix 2)) : Q :=
  beta * (1 - wilson_loop_2 plaq_rules / inject_Z (Z.of_nat n)).

(** Action for empty plaquette *)
Lemma plaquette_empty : forall beta,
  plaquette_action_na beta 2 [] == 0.
Proof.
  intros beta. unfold plaquette_action_na, wilson_loop_2.
  simpl. unfold mat_trace_2, mat_id_2. simpl.
  field.
Qed.

(** The trace of the product does not change under conjugation *)
(** of the whole product by the one matrix conc_G *)
(** (same statement as wilson_loop_gauge_invariant_concrete) *)
Theorem plaquette_gauge_invariant_na :
  (* plaquette_action_na itself does not enter the statement; *)
  (* other gauge matrices are not treated *)
  forall rules,
  wilson_loop_2 rules ==
  mat_trace_2 (gauge_conjugate_2 conc_G (path_product_2 rules) conc_Ginv).
Proof. intros. apply wilson_loop_gauge_invariant_concrete. Qed.

(** The action of the empty list is 0 for every beta *)
Theorem non_abelian_gauge_from_err :
  (* Same statement as plaquette_empty above. *)
  (* E/R/R and non-commuting matrices do not enter it. *)
  (* That order matters is shown by path_order_matters *)
  (* for the two matrices test_A and test_B *)
  forall beta, plaquette_action_na beta 2 [] == 0.
Proof. intros. apply plaquette_empty. Qed.
