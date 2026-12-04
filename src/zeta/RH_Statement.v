(* ========================================================================= *)
(*            RIEMANN HYPOTHESIS: FORMAL STATEMENT                          *)
(*                                                                          *)
(*  Part of: Theory of Systems - Coq Formalization (E/R/R Framework)        *)
(*                                                                          *)
(*  PURPOSE: Three equivalent forms of the statement "every Cauchy         *)
(*    process of the critical strip lies on the critical line".            *)
(*    NOTE (2026-12-04): this is NOT the Riemann Hypothesis: the           *)
(*    predicate in_strip_cauchy carries no condition on zeta, and the      *)
(*    three statements are refuted without axioms in zeta/RH_Forms.v,      *)
(*    where the forms are stated for an arbitrary predicate of zero.       *)
(*    Renamed 2026-12-04: RH_zeros -> strip_processes_on_line,             *)
(*    RH_process -> strip_processes_re_to_half,                            *)
(*    RH_fixed -> strip_processes_re_self_reflect.                         *)
(*                                                                          *)
(*  KEY RESULTS:                                                            *)
(*    - strip_processes_on_line: every Cauchy process of the strip         *)
(*      lies on the critical line                                          *)
(*    - strip_processes_re_to_half: process form (re approaches 1/2)       *)
(*    - strip_processes_re_self_reflect: re converges to 1 - re            *)
(*    - Equivalences between all three forms                                *)
(*                                                                          *)
(*  AXIOMS: none                                                            *)
(*                                                                          *)
(*  Author: Horsocrates | Date: March 2026                                  *)
(* ========================================================================= *)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.

From ToS Require Import ToS_Axioms.
From ToS Require Import CauchyReal.
From ToS Require Import stdlib.TComplex.
From ToS Require Import zeta.ZetaZeros.

Open Scope Q_scope.

(* ========================================================================= *)
(* SECTION 1: THREE FORMS OF THE STRIP STATEMENT                             *)
(* ========================================================================= *)

(** Line form for the strip predicate: every Cauchy process of the critical
    strip lies on the critical line. Not a statement of RH (no condition on
    zeta in in_strip_cauchy); refuted in zeta/RH_Forms.v. *)
Definition strip_processes_on_line : Prop :=
  forall rho : CauchyComplex,
    in_strip_cauchy rho -> on_critical_line rho.

(** Process form for the strip predicate: re of every Cauchy process of the
    strip converges to 1/2. Refuted in zeta/RH_Forms.v. *)
Definition strip_processes_re_to_half : Prop :=
  forall rho : CauchyComplex,
    in_strip_cauchy rho ->
    forall eps : Q, 0 < eps ->
      exists N : nat, forall n : nat, (N <= n)%nat ->
        Qabs (tc_re (rho n) - (1#2)) < eps.

(** Self-reflection form for the strip predicate: re converges to its own
    reflection 1 - re. Refuted in zeta/RH_Forms.v. *)
Definition strip_processes_re_self_reflect : Prop :=
  forall rho : CauchyComplex,
    in_strip_cauchy rho ->
    forall eps : Q, 0 < eps ->
      exists N : nat, forall n : nat, (N <= n)%nat ->
        Qabs (tc_re (rho n) - (1 - tc_re (rho n))) < eps.

(* ========================================================================= *)
(* SECTION 2: EQUIVALENCES                                                   *)
(* ========================================================================= *)

(** strip_processes_on_line and strip_processes_re_to_half are definitionally equivalent.
    Renamed 2026-12-04 from RH_zeros_iff_process. *)
Lemma strip_on_line_iff_re_to_half : strip_processes_on_line <-> strip_processes_re_to_half.
Proof.
  split; intros H rho Hnt; exact (H rho Hnt).
Qed.

(** strip_processes_re_to_half implies strip_processes_re_self_reflect (rescaling).
    Renamed 2026-12-04 from RH_process_implies_fixed. *)
Lemma strip_re_to_half_implies_self_reflect : strip_processes_re_to_half -> strip_processes_re_self_reflect.
Proof.
  intros Hproc rho Hnt eps Heps.
  destruct (Hproc rho Hnt (eps * (1#2)) ltac:(lra)) as [N HN].
  exists N. intros n Hn.
  specialize (HN n Hn).
  (* re - (1 - re) = 2*re - 1 = 2*(re - 1/2) *)
  assert (Heq : tc_re (rho n) - (1 - tc_re (rho n)) ==
                2 * (tc_re (rho n) - (1#2))) by ring.
  setoid_replace (tc_re (rho n) - (1 - tc_re (rho n)))
    with (2 * (tc_re (rho n) - (1#2))) by ring.
  (* |2x| = 2|x| *)
  assert (H2pos : 0 <= 2) by lra.
  rewrite Qabs_Qmult.
  assert (Habs2 : Qabs 2 == 2).
  { rewrite Qabs_pos; lra. }
  setoid_replace (Qabs 2) with 2 by exact Habs2.
  lra.
Qed.

(** strip_processes_re_self_reflect implies strip_processes_re_to_half (descaling).
    Renamed 2026-12-04 from RH_fixed_implies_process. *)
Lemma strip_self_reflect_implies_re_to_half : strip_processes_re_self_reflect -> strip_processes_re_to_half.
Proof.
  intros Hfix rho Hnt eps Heps.
  destruct (Hfix rho Hnt eps Heps) as [N HN].
  exists N. intros n Hn.
  specialize (HN n Hn).
  (* |re - (1-re)| = |2*(re-1/2)| = 2*|re-1/2| *)
  assert (Heq : tc_re (rho n) - (1 - tc_re (rho n)) ==
                2 * (tc_re (rho n) - (1#2))) by ring.
  setoid_replace (tc_re (rho n) - (1 - tc_re (rho n)))
    with (2 * (tc_re (rho n) - (1#2))) in HN by ring.
  rewrite Qabs_Qmult in HN.
  assert (Habs2 : Qabs 2 == 2).
  { rewrite Qabs_pos; lra. }
  (* Replace Qabs 2 with 2 in HN, giving 2 * |re-1/2| < eps *)
  setoid_rewrite Habs2 in HN.
  assert (Hnn : 0 <= Qabs (tc_re (rho n) - (1#2))) by (apply Qabs_nonneg).
  lra.
Qed.

(** The three strip statements are equivalent (each of them is refutable;
    the equivalence for an arbitrary predicate of zero is RH_forms_equivalent
    in zeta/RH_Forms.v). Renamed 2026-12-04 from RH_all_equivalent. *)
Theorem strip_forms_equivalent : strip_processes_on_line <-> strip_processes_re_to_half /\ (strip_processes_re_to_half <-> strip_processes_re_self_reflect).
Proof.
  split.
  - intros Hz. split.
    + apply strip_on_line_iff_re_to_half. exact Hz.
    + split; [apply strip_re_to_half_implies_self_reflect | apply strip_self_reflect_implies_re_to_half].
  - intros [Hp _]. apply strip_on_line_iff_re_to_half. exact Hp.
Qed.

(* ========================================================================= *)
(* SECTION 3: CONSEQUENCES OF THE STRIP STATEMENT                            *)
(* ========================================================================= *)

(** Under the strip statement the conjugate process lies on the critical line.
    The premise is the (refutable) strip statement, not RH. Renamed 2026-12-04 from RH_conj_on_line. *)
Lemma strip_on_line_conj_on_line : strip_processes_on_line ->
  forall rho, in_strip_cauchy rho -> on_critical_line (conj_zero rho).
Proof.
  intros HRH rho Hnt.
  apply HRH. apply conj_zero_nontrivial. exact Hnt.
Qed.

(** Under the strip statement, re of any Cauchy process of the strip is Cauchy.
    The premise is the (refutable) strip statement, not RH. Renamed 2026-12-04 from RH_re_cauchy. *)
Lemma strip_on_line_re_cauchy : strip_processes_on_line ->
  forall rho, in_strip_cauchy rho -> is_cauchy (cc_re rho).
Proof.
  intros HRH rho Hnt.
  apply on_critical_line_re_cauchy.
  exact (HRH rho Hnt).
Qed.

(** Deviation bound: under the strip statement |re - 1/2| can be made
    arbitrarily small. The premise is the (refutable) strip statement, not RH.
    Renamed 2026-12-04 from RH_deviation_bound. *)
Lemma strip_on_line_deviation_bound : strip_processes_on_line ->
  forall rho, in_strip_cauchy rho ->
  forall delta : Q, 0 < delta ->
    exists N, forall n, (N <= n)%nat ->
      tc_re (rho n) > (1#2) - delta /\ tc_re (rho n) < (1#2) + delta.
Proof.
  intros HRH rho Hnt delta Hdelta.
  destruct (HRH rho Hnt delta Hdelta) as [N HN].
  exists N. intros n Hn.
  specialize (HN n Hn).
  apply Qabs_Qlt_condition in HN. lra.
Qed.

(** Critical strip width: without RH, zeros span (0,1); with RH, they cluster at 1/2 *)
Lemma critical_strip_width : forall rho,
  in_critical_strip rho ->
  forall n, Qabs (tc_re (rho n) - (1#2)) < (1#2).
Proof.
  intros rho Hstrip n.
  destruct (Hstrip n) as [Hpos Hlt1].
  apply Qabs_Qlt_condition. lra.
Qed.

(* ========================================================================= *)
(* SECTION 4: SUMMARY                                                        *)
(* ========================================================================= *)

Check strip_processes_on_line.
Check strip_processes_re_to_half.
Check strip_processes_re_self_reflect.
Check strip_on_line_iff_re_to_half.
Check strip_re_to_half_implies_self_reflect.
Check strip_self_reflect_implies_re_to_half.
Check strip_forms_equivalent.
Check strip_on_line_conj_on_line.
Check strip_on_line_re_cauchy.
Check strip_on_line_deviation_bound.
Check critical_strip_width.

Print Assumptions strip_forms_equivalent.
