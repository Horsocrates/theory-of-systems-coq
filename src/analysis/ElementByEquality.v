(** * ElementByEquality.v — Element and role-limit on the levels of number and of series,
      as ToS System
       Elements: rational numbers; polynomials (finite lists of coefficients)
       Roles:    Element (the object equals a finitely given one), role-limit (it equals none)
       Rules:    the equality of the level: for series, coefficient by coefficient; for
                 numbers, the difference of the processes tends to zero
       Status:   for a series "the coefficients end" depends on the series only; for a number
                 "the process stops" depends on the record: every rational has a record that
                 stops and a record that never stops
       STATUS: 12 Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith List.
From ToS Require Import CauchyReal.
From ToS Require Import RealField.
From ToS Require Import SeriesConvergence.
From ToS Require Import FormalPowerSeries.
From ToS Require Import stdlib.RefinementSqrt.
From ToS Require Import Sqrt2Processes.
From ToS Require Import analysis.Sqrt2Irrational.

Open Scope cauchy_scope.
Open Scope Q_scope.

(* ================================================================== *)
(** ** 1. Numbers                                                       *)
(* ================================================================== *)

(** The process gives a rational number. *)
Definition number_element (P : CauchySeq) : Prop := exists q, P ~~ cauchy_const q.

(** The record of the process stops: from some stage on it repeats one value. *)
Definition stops (P : CauchySeq) : Prop :=
  exists N, forall n, (N <= n)%nat -> cs_seq P n == cs_seq P N.

Lemma number_element_by_equality : forall P R, P ~~ R -> number_element P -> number_element R.
Proof.
  intros P R H [q Hq]. exists q.
  eapply cauchy_equiv_trans; [apply cauchy_equiv_sym; exact H | exact Hq].
Qed.

Lemma stops_is_element : forall P, stops P -> number_element P.
Proof.
  intros P [N HN]. exists (cs_seq P N). intros eps Heps. exists N. intros n Hn.
  change (cs_seq (cauchy_const (cs_seq P N)) n) with (cs_seq P N).
  assert (HE : cs_seq P n - cs_seq P N == 0) by (rewrite (HN n Hn); ring).
  rewrite (Qabs_wd _ _ HE). exact Heps.
Qed.

(** q + (1/2)^n: a record of q. *)
Lemma record_cauchy : forall q, is_cauchy (fun n => q + Qpow (1 # 2) n).
Proof.
  intros q eps Heps.
  destruct (Qpow_cauchy (1 # 2) ltac:(lra) ltac:(lra) eps Heps) as [N HN].
  exists N. intros m n Hm Hn. specialize (HN m n Hm Hn).
  assert (HE : q + Qpow (1 # 2) m - (q + Qpow (1 # 2) n) == Qpow (1 # 2) m - Qpow (1 # 2) n) by ring.
  rewrite (Qabs_wd _ _ HE). exact HN.
Qed.

Definition halving_record (q : Q) : CauchySeq := mkCauchy _ (record_cauchy q).

Lemma halving_record_gives : forall q, halving_record q ~~ cauchy_const q.
Proof.
  intros q eps Heps.
  destruct (Qpow_limit_zero (1 # 2) ltac:(lra) ltac:(lra) eps Heps) as [N HN].
  exists N. intros n Hn. specialize (HN n Hn).
  change (Qabs (q + Qpow (1 # 2) n - q) < eps).
  assert (HE : q + Qpow (1 # 2) n - q == Qpow (1 # 2) n) by ring.
  rewrite (Qabs_wd _ _ HE), Qabs_pos; [exact HN | apply Qpow_nonneg; lra].
Qed.

(** Each next value of this record is smaller than the one before it. *)
Lemma halving_record_decreases : forall q n,
  cs_seq (halving_record q) (S n) < cs_seq (halving_record q) n.
Proof.
  intros q n. change (q + Qpow (1 # 2) (S n) < q + Qpow (1 # 2) n). cbn [Qpow].
  assert (H := Qpow_pos (1 # 2) n ltac:(lra)). lra.
Qed.

Lemma halving_record_never_stops : forall q, ~ stops (halving_record q).
Proof.
  intros q [N HN]. assert (H := halving_record_decreases q N). rewrite (HN (S N)) in H by lia. lra.
Qed.

(** Every rational has a record that stops and a record that never stops. *)
Theorem both_records : forall q,
  (exists P, P ~~ cauchy_const q /\ stops P) /\ (exists P, P ~~ cauchy_const q /\ ~ stops P).
Proof.
  intro q. split.
  - exists (cauchy_const q). split; [apply cauchy_equiv_refl |]. exists 0%nat. intros n _. reflexivity.
  - exists (halving_record q). split; [apply halving_record_gives | apply halving_record_never_stops].
Qed.

(** A process whose square is 2 equals no rational number. *)
Theorem square_two_is_not_element : forall P,
  cauchy_mul P P ~~ cauchy_const 2 -> ~ number_element P.
Proof.
  intros P H2 [q Hq].
  assert (H : cauchy_const (q * q) ~~ cauchy_const 2).
  { eapply cauchy_equiv_trans; [| exact H2]. apply cauchy_equiv_sym.
    exact (cauchy_mul_compat _ _ _ _ Hq Hq). }
  apply (no_rational_sqrt2 q).
  destruct (Qeq_dec (q * q) 2) as [He | He]; [exact He | exfalso].
  assert (Hp : 0 < Qabs (q * q - 2)).
  { destruct (Qlt_le_dec 0 (Qabs (q * q - 2))) as [Hl | Hl]; [exact Hl |].
    exfalso. apply He. apply Qabs_Qle_condition in Hl. lra. }
  destruct (H _ Hp) as [N HN]. specialize (HN N (le_n N)).
  change (Qabs (q * q - 2) < Qabs (q * q - 2)) in HN. lra.
Qed.

Theorem square_root_of_two_exists : exists P, cauchy_mul P P ~~ cauchy_const 2.
Proof.
  assert (HC : is_cauchy sqrt2_newton) by exact (pos_sqrt2_Cauchy _ newton_gives_pos_sqrt2).
  exists (mkCauchy _ HC). destruct newton_gives_pos_sqrt2 as [_ H]. exact H.
Qed.

(* ================================================================== *)
(** ** 2. Series                                                        *)
(* ================================================================== *)

(** A finite list of coefficients as a series. *)
Definition series_of_list (l : list Q) : FPS := fun n => nth n l 0.

(** The coefficients of f end exactly when f equals a finitely given series. *)
Theorem polynomial_is_finitely_given : forall f,
  is_polynomial f <-> exists l, fps_eq f (series_of_list l).
Proof.
  intro f. split.
  - intros [N HN]. exists (map f (seq 0 N)). intro n. unfold series_of_list.
    destruct (Nat.lt_ge_cases n N) as [H | H].
    + rewrite (nth_indep _ 0 (f 0%nat)) by (rewrite length_map, length_seq; exact H).
      rewrite map_nth, seq_nth by exact H. reflexivity.
    + rewrite nth_overflow by (rewrite length_map, length_seq; exact H). apply HN. exact H.
  - intros [l Hl]. exists (length l). intros n Hn. rewrite (Hl n). unfold series_of_list.
    rewrite nth_overflow by exact Hn. reflexivity.
Qed.

(** For a series the end of the coefficients does not depend on the record. *)
Theorem polynomial_by_equality : forall f g, fps_eq f g -> is_polynomial f -> is_polynomial g.
Proof. intros f g H [N HN]. exists N. intros n Hn. rewrite <- (H n). apply HN. exact Hn. Qed.

(* ================================================================== *)
(** ** 3. Summary                                                       *)
(* ================================================================== *)

Theorem element_by_equality :
  (* numbers: the same number has a record that stops and a record that does not *)
  (forall q, (exists P, P ~~ cauchy_const q /\ stops P) /\
             (exists P, P ~~ cauchy_const q /\ ~ stops P)) /\
  (forall P R, P ~~ R -> number_element P -> number_element R) /\
  (exists P, cauchy_mul P P ~~ cauchy_const 2 /\ ~ number_element P) /\
  (* series: equal series end together *)
  (forall f, is_polynomial f <-> exists l, fps_eq f (series_of_list l)) /\
  (forall f g, fps_eq f g -> is_polynomial f -> is_polynomial g) /\
  ~ is_polynomial geom_fps.
Proof.
  split; [exact both_records |]. split; [exact number_element_by_equality |].
  split; [destruct square_root_of_two_exists as [P HP]; exists P;
          split; [exact HP | exact (square_two_is_not_element P HP)] |].
  split; [exact polynomial_is_finitely_given |].
  split; [exact polynomial_by_equality | exact geom_not_polynomial].
Qed.

Print Assumptions element_by_equality.
