(** * RH_Forms.v — Three forms of the Riemann Hypothesis for an arbitrary predicate of zero, as ToS System
    Elements: processes rho : nat -> TComplex; a predicate of zero is_zero on them;
              constant processes of the open strip (witnesses), among them 1/4 and 1/2
    Roles:    is_zero selects WHICH processes count as zeros — it carries all the content
              of the hypothesis; the three forms (line / convergence to 1/2 / self-reflection)
              state WHERE the selected processes lie; the strip predicate is_nontrivial_zero
              (Cauchy + inside the strip) is a container of candidates, not a predicate of zero
    Rules:    the three forms are equivalent for EVERY predicate; a wider predicate gives a
              stronger statement; one member off the line refutes the statement; the strip
              predicate holds for every constant of the open strip, hence the statement for it
              is false; the form alone decides nothing — its truth value is carried by is_zero
    Status:   complete. The Riemann Hypothesis itself is the line form at the predicate
              "zeta vanishes at the limit of rho"; this predicate needs zeta at complex
              argument inside the strip and is NOT available here (horizon, role-limit).
    STATUS: 26 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

(* ========================================================================= *)
(*  WHY THIS FILE (audit of Part XIII, step 1, 2026-12-04)                   *)
(*                                                                           *)
(*  RH_Statement.v wrote the three forms with the predicate                  *)
(*  is_nontrivial_zero := is_cauchy_complex rho /\ in_critical_strip rho,    *)
(*  which carries no condition on zeta. With that predicate each form says   *)
(*  "every Cauchy process of the strip lies on the line" and is FALSE.       *)
(*                                                                           *)
(*  Here:                                                                    *)
(*   1. the forms are written for any predicate of zero, and their           *)
(*      equivalence is proved once, without axioms (RH_forms_equivalent);    *)
(*   2. the boundary is proved: the strip predicate is wider than the line   *)
(*      (strip_predicate_wider_than_line) and each form for it is refuted    *)
(*      (formal_predicate_is_not_RH and the two companions);                 *)
(*   3. the former definitions RH_zeros / RH_process / RH_fixed, renamed     *)
(*      strip_processes_on_line / _re_to_half / _re_self_reflect, are shown  *)
(*      to be the instances at the strip predicate and are refuted;          *)
(*   4. the form alone decides nothing (form_alone_decides_nothing).         *)
(*                                                                           *)
(*  P4 diagnostic "could it be otherwise?": the equivalence of the forms is  *)
(*  forced (it does not look at the predicate); the truth of the statement   *)
(*  is not forced by the forms at all — it sits in the predicate of zero.    *)
(* ========================================================================= *)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.

From ToS Require Import CauchyReal.
From ToS Require Import stdlib.TComplex.
From ToS Require Import zeta.ZetaZeros.
From ToS Require Import zeta.RH_Statement.

Open Scope Q_scope.

(* ========================================================================= *)
(* SECTION 1: THE THREE FORMS FOR AN ARBITRARY PREDICATE OF ZERO             *)
(* ========================================================================= *)

Section RHForms.

  (** What counts as a zero. Nothing is assumed about it. *)
  Variable is_zero : CauchyComplex -> Prop.

  (** Line form: every zero lies on the critical line *)
  Definition RH_zeros_of : Prop :=
    forall rho : CauchyComplex, is_zero rho -> on_critical_line rho.

  (** Process form: the real part of every zero converges to 1/2 *)
  Definition RH_process_of : Prop :=
    forall rho : CauchyComplex, is_zero rho ->
      forall eps : Q, 0 < eps ->
        exists N : nat, forall n : nat, (N <= n)%nat ->
          Qabs (tc_re (rho n) - (1#2)) < eps.

  (** Self-reflection form: the real part of every zero converges to its own
      reflection 1 - re *)
  Definition RH_fixed_of : Prop :=
    forall rho : CauchyComplex, is_zero rho ->
      forall eps : Q, 0 < eps ->
        exists N : nat, forall n : nat, (N <= n)%nat ->
          Qabs (tc_re (rho n) - (1 - tc_re (rho n))) < eps.

  (** Line form and process form say the same thing *)
  Lemma RH_zeros_of_iff_process_of : RH_zeros_of <-> RH_process_of.
  Proof.
    unfold RH_zeros_of, RH_process_of, on_critical_line.
    split; intros H rho Hz; exact (H rho Hz).
  Qed.

  (** Process form gives self-reflection form: |x - (1 - x)| = 2 |x - 1/2| *)
  Lemma RH_process_of_implies_fixed_of : RH_process_of -> RH_fixed_of.
  Proof.
    intros H rho Hz eps Heps.
    assert (Hh : 0 < eps * (1#2)) by lra.
    destruct (H rho Hz (eps * (1#2)) Hh) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn).
    apply Qabs_Qlt_condition in HN. apply Qabs_Qlt_condition. lra.
  Qed.

  (** Self-reflection form gives process form *)
  Lemma RH_fixed_of_implies_process_of : RH_fixed_of -> RH_process_of.
  Proof.
    intros H rho Hz eps Heps.
    destruct (H rho Hz eps Heps) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn).
    apply Qabs_Qlt_condition in HN. apply Qabs_Qlt_condition. lra.
  Qed.

  (** The three forms are equivalent for every predicate of zero *)
  Theorem RH_forms_equivalent :
    (RH_zeros_of <-> RH_process_of) /\
    (RH_process_of <-> RH_fixed_of) /\
    (RH_zeros_of <-> RH_fixed_of).
  Proof.
    split; [exact RH_zeros_of_iff_process_of|].
    split.
    - split; [exact RH_process_of_implies_fixed_of | exact RH_fixed_of_implies_process_of].
    - split.
      + intro H. apply RH_process_of_implies_fixed_of.
        apply RH_zeros_of_iff_process_of. exact H.
      + intro H. apply RH_zeros_of_iff_process_of.
        apply RH_fixed_of_implies_process_of. exact H.
  Qed.

  (** One zero off the line refutes the line form *)
  Theorem off_line_zero_refutes : forall rho : CauchyComplex,
    is_zero rho -> ~ on_critical_line rho -> ~ RH_zeros_of.
  Proof.
    intros rho Hz Hoff H. exact (Hoff (H rho Hz)).
  Qed.

End RHForms.

(* ========================================================================= *)
(* SECTION 2: THE STATEMENT DEPENDS ON THE PREDICATE                         *)
(* ========================================================================= *)

(** A wider predicate of zero gives a stronger statement *)
Theorem RH_zeros_of_antitone : forall P Q : CauchyComplex -> Prop,
  (forall rho, P rho -> Q rho) -> RH_zeros_of Q -> RH_zeros_of P.
Proof.
  intros P Q HPQ HQ rho HP. exact (HQ rho (HPQ rho HP)).
Qed.

(** Predicates with the same members give the same statement *)
Theorem RH_zeros_of_ext : forall P Q : CauchyComplex -> Prop,
  (forall rho, P rho <-> Q rho) -> (RH_zeros_of P <-> RH_zeros_of Q).
Proof.
  intros P Q HPQ. split; apply RH_zeros_of_antitone; intros rho H; apply HPQ; exact H.
Qed.

(* ========================================================================= *)
(* SECTION 3: THE STRIP PREDICATE IS WIDER THAN THE LINE                     *)
(* ========================================================================= *)

(** Every constant of the open strip satisfies the strip predicate:
    no condition on zeta is asked *)
Lemma strip_constant_in_predicate : forall a b : Q,
  0 < a -> a < 1 -> is_nontrivial_zero (cc_const (mkComplex a b)).
Proof.
  intros a b H0 H1. split.
  - apply cc_const_cauchy.
  - intro n. unfold cc_const. cbn [tc_re]. split; assumption.
Qed.

(** A constant lies on the critical line exactly when its real part is 1/2 *)
Lemma constant_on_line_iff : forall a b : Q,
  on_critical_line (cc_const (mkComplex a b)) <-> a == (1#2).
Proof.
  intros a b. unfold on_critical_line, cc_const. cbn [tc_re]. split.
  - intro H.
    destruct (Qeq_dec a (1#2)) as [E | NE]; [exact E | exfalso].
    assert (Hpos : 0 < Qabs (a - (1#2))).
    { destruct (Qlt_le_dec 0 (Qabs (a - (1#2)))) as [Hlt | Hle]; [exact Hlt|].
      exfalso. apply NE.
      assert (Hz : Qabs (a - (1#2)) == 0).
      { apply Qle_antisym; [exact Hle | apply Qabs_nonneg]. }
      assert (Hle1 : a - (1#2) <= Qabs (a - (1#2))) by apply Qle_Qabs.
      assert (Hle2 : - (a - (1#2)) <= Qabs (a - (1#2))).
      { rewrite <- Qabs_opp. apply Qle_Qabs. }
      lra. }
    destruct (H (Qabs (a - (1#2))) Hpos) as [N HN].
    specialize (HN N (le_n N)). lra.
  - intros E eps Heps. exists 0%nat. intros n _.
    setoid_replace (a - (1#2)) with 0 by lra. exact Heps.
Qed.

(** The witness: the constant process 1/4 *)
Definition quarter : CauchyComplex := cc_const (mkComplex (1#4) 0).

Lemma quarter_in_strip_predicate : is_nontrivial_zero quarter.
Proof.
  apply strip_constant_in_predicate; reflexivity.
Qed.

Lemma quarter_off_line : ~ on_critical_line quarter.
Proof.
  intro H. apply constant_on_line_iff in H. discriminate H.
Qed.

(** The strip predicate is wider than the line: it has a member off the line *)
Theorem strip_predicate_wider_than_line :
  exists rho : CauchyComplex, is_nontrivial_zero rho /\ ~ on_critical_line rho.
Proof.
  exists quarter. split; [exact quarter_in_strip_predicate | exact quarter_off_line].
Qed.

(** Hence the line form at the strip predicate is false: the strip predicate
    does not express "zero of zeta", and the form at it is not RH *)
Theorem formal_predicate_is_not_RH : ~ RH_zeros_of is_nontrivial_zero.
Proof.
  apply (off_line_zero_refutes is_nontrivial_zero quarter).
  - exact quarter_in_strip_predicate.
  - exact quarter_off_line.
Qed.

Theorem formal_predicate_process_form_false : ~ RH_process_of is_nontrivial_zero.
Proof.
  intro H. apply formal_predicate_is_not_RH.
  apply (RH_zeros_of_iff_process_of is_nontrivial_zero). exact H.
Qed.

Theorem formal_predicate_fixed_form_false : ~ RH_fixed_of is_nontrivial_zero.
Proof.
  intro H. apply formal_predicate_process_form_false.
  apply RH_fixed_of_implies_process_of. exact H.
Qed.

(* ========================================================================= *)
(* SECTION 4: THE RENAMED DEFINITIONS OF RH_Statement.v                      *)
(* ========================================================================= *)

(** The definitions of RH_Statement.v (before 2026-12-04: RH_zeros, RH_process,
    RH_fixed) are the three forms at the strip predicate *)
Lemma strip_processes_on_line_is_instance :
  strip_processes_on_line = RH_zeros_of is_nontrivial_zero.
Proof. reflexivity. Qed.

Lemma strip_processes_re_to_half_is_instance :
  strip_processes_re_to_half = RH_process_of is_nontrivial_zero.
Proof. reflexivity. Qed.

Lemma strip_processes_re_self_reflect_is_instance :
  strip_processes_re_self_reflect = RH_fixed_of is_nontrivial_zero.
Proof. reflexivity. Qed.

(** Each of them is refuted *)
Theorem strip_processes_on_line_false : ~ strip_processes_on_line.
Proof. exact formal_predicate_is_not_RH. Qed.

Theorem strip_processes_re_to_half_false : ~ strip_processes_re_to_half.
Proof. exact formal_predicate_process_form_false. Qed.

Theorem strip_processes_re_self_reflect_false : ~ strip_processes_re_self_reflect.
Proof. exact formal_predicate_fixed_form_false. Qed.

(* ========================================================================= *)
(* SECTION 5: THE FORM ALONE DECIDES NOTHING                                 *)
(* ========================================================================= *)

(** The constant process 1/2 *)
Definition half_const : CauchyComplex := cc_const (mkComplex (1#2) 0).

Lemma half_const_in_strip_predicate : is_nontrivial_zero half_const.
Proof.
  apply strip_constant_in_predicate; reflexivity.
Qed.

Lemma half_const_on_line : on_critical_line half_const.
Proof.
  apply constant_on_line_iff. reflexivity.
Qed.

(** The strip predicate restricted to the line: the line form holds for it *)
Definition strip_and_on_line (rho : CauchyComplex) : Prop :=
  is_nontrivial_zero rho /\ on_critical_line rho.

Lemma line_restricted_form_holds : RH_zeros_of strip_and_on_line.
Proof.
  intros rho [_ Hline]. exact Hline.
Qed.

(** Among inhabited predicates contained in the strip predicate there is one
    for which the line form is true and one for which it is false.
    The truth value of the form is carried entirely by the predicate of zero. *)
Theorem form_alone_decides_nothing :
  (exists P : CauchyComplex -> Prop,
     (forall rho, P rho -> is_nontrivial_zero rho) /\
     (exists rho, P rho) /\ RH_zeros_of P) /\
  (exists P : CauchyComplex -> Prop,
     (forall rho, P rho -> is_nontrivial_zero rho) /\
     (exists rho, P rho) /\ ~ RH_zeros_of P).
Proof.
  split.
  - exists strip_and_on_line.
    split; [intros rho [H _]; exact H|].
    split; [|exact line_restricted_form_holds].
    exists half_const. split; [exact half_const_in_strip_predicate | exact half_const_on_line].
  - exists is_nontrivial_zero.
    split; [intros rho H; exact H|].
    split; [|exact formal_predicate_is_not_RH].
    exists quarter. exact quarter_in_strip_predicate.
Qed.

(** Any predicate of zero that keeps the witness 1/4 keeps the refutation:
    to state RH the predicate must exclude it, i.e. must speak about zeta *)
Theorem predicate_keeping_quarter_is_not_RH : forall is_zero : CauchyComplex -> Prop,
  is_zero quarter -> ~ RH_zeros_of is_zero.
Proof.
  intros is_zero Hq. apply (off_line_zero_refutes is_zero quarter Hq quarter_off_line).
Qed.

(* ========================================================================= *)
(* SECTION 6: SUMMARY                                                        *)
(* ========================================================================= *)

Check RH_zeros_of.
Check RH_process_of.
Check RH_fixed_of.
Check RH_forms_equivalent.
Check off_line_zero_refutes.
Check RH_zeros_of_antitone.
Check strip_constant_in_predicate.
Check constant_on_line_iff.
Check strip_predicate_wider_than_line.
Check formal_predicate_is_not_RH.
Check strip_processes_on_line_false.
Check strip_processes_re_to_half_false.
Check strip_processes_re_self_reflect_false.
Check form_alone_decides_nothing.
Check predicate_keeping_quarter_is_not_RH.
