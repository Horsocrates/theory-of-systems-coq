(** * OneSeedFourFaces.v — four prohibitions, each equivalent to "no fixed point"

    Elements: a map f of the two answers; a table of answers g x y; a decidable set; a rule that answers
              "large" or "not large"
    Roles:    f as the turn of the answer; the turned diagonal; the turned set
    Rules:    the turned diagonal is no row of the table; the turned set has the other indicator and the
              other measure; the sequence of turned answers does not settle — each of the four holds for f
              exactly when f leaves no answer in its place
    P4:       one condition on a map of two answers, read in four places.  It is a derivation in both
              directions, so "one seed" is here a theorem and not a list.  Among the maps of two answers
              this condition has one solution: the negation.

    STATUS: 8 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Lqa Lia Arith Bool.
From ToS Require Import nonstandard.GermInfinitesimal nonstandard.GermRing nonstandard.GermDichotomy.

(** The map leaves no answer in its place. *)
Definition turns_every_answer (f : bool -> bool) : Prop := forall x, f x <> x.

Theorem the_only_such_map_is_negation : forall f, turns_every_answer f <-> forall x, f x = negb x.
Proof.
  intro f. split.
  - intros H x. specialize (H x). destruct (f x), x; try reflexivity; exfalso; apply H; reflexivity.
  - intros H x. rewrite H. destruct x; discriminate.
Qed.

(* ================================================================== *)
(** ** 1. Membership and counting: the turned diagonal                  *)
(* ================================================================== *)

(** "g x y" is read "y is a member of x", or "the value of the x-th sequence at y". *)
Definition diagonal_is_no_row (f : bool -> bool) : Prop :=
  forall (X : Type) (g : X -> X -> bool) (x : X), ~ (forall y, g x y = f (g y y)).

Theorem face_of_membership : forall f, diagonal_is_no_row f <-> turns_every_answer f.
Proof.
  intro f. split.
  - intros H x E. apply (H unit (fun _ _ => x) tt). intro y. symmetry. exact E.
  - intros H X g x E. apply (H (g x x)). symmetry. exact (E x).
Qed.

(** The same for lists of sequences: no list of all of them. *)
Definition no_list_has_the_turned_diagonal (f : bool -> bool) : Prop :=
  forall (e : nat -> nat -> bool) (k : nat), ~ (forall n, e k n = f (e n n)).

Theorem face_of_counting : forall f, no_list_has_the_turned_diagonal f <-> turns_every_answer f.
Proof.
  intro f. split.
  - intros H x E. apply (H (fun _ _ => x) O). intro n. symmetry. exact E.
  - intros H e k E. apply (H (e k k)). symmetry. exact (E k).
Qed.

(* ================================================================== *)
(** ** 2. Algebra: the two indicators                                   *)
(* ================================================================== *)

Open Scope Q_scope.

(** The indicators of a set and of the turned set have the product 0 and the sum 1. *)
Definition indicators_split_the_unit (f : bool -> bool) : Prop := forall S : nat -> bool,
  geq (gmul (ind S) (ind (fun n => f (S n)))) (gconst 0) /\ geq (gadd (ind S) (ind (fun n => f (S n)))) (gconst 1).

Theorem face_of_algebra : forall f, indicators_split_the_unit f <-> turns_every_answer f.
Proof.
  intro f. split.
  - intros H x E. destruct (H (fun _ => x)) as [[N HN] [M HM]].
    specialize (HN N (le_n N)). specialize (HM M (le_n M)). unfold gmul, gadd, ind, gconst in HN, HM.
    rewrite E in HN, HM. destruct x; lra.
  - intros H S. assert (E : forall n, f (S n) = negb (S n)) by (intro n; apply the_only_such_map_is_negation; exact H).
    split; apply pointwise_geq; intro n; unfold gmul, gadd, ind, gconst; rewrite E; destruct (S n); cbn [negb]; ring.
Qed.

(** For an undecided set both factors differ from zero: the split is a pair of zero divisors. *)
Theorem undecided_split_gives_zero_divisors : forall S, undecided S ->
  UZ.cofinal_nz (ind S) /\ UZ.cofinal_nz (ind (fun n => negb (S n))) /\
  geq (gmul (ind S) (ind (fun n => negb (S n)))) (gconst 0).
Proof.
  intros S [A B]. split; [ | split ].
  - intro N. destruct (A N) as [n [Hn E]]. exists n. split; [ exact Hn | unfold ind; rewrite E; lra ].
  - intro N. destruct (B N) as [n [Hn E]]. exists n. split; [ exact Hn | unfold ind; rewrite E; lra ].
  - apply pointwise_geq. intro n. unfold gmul, ind, gconst. destruct (S n); cbn [negb]; ring.
Qed.

(* ================================================================== *)
(** ** 3. Measure: the answer about the turned set                      *)
(* ================================================================== *)

(** A rule that respects f answers about the turned set with the turned answer. *)
Definition respects (f : bool -> bool) (m : (nat -> bool) -> bool) : Prop :=
  forall S, m (fun n => f (S n)) = f (m S).

Definition measure_separates (f : bool -> bool) : Prop :=
  forall m, respects f m -> forall S, m (fun n => f (S n)) <> m S.

Theorem face_of_measure : forall f, measure_separates f <-> turns_every_answer f.
Proof.
  intro f. split.
  - intros H x E. refine (H (fun _ => x) _ (fun _ => x) eq_refl). intro S. symmetry. exact E.
  - intros H m R S E. apply (H (m S)). rewrite <- R. exact E.
Qed.

(* ================================================================== *)
(** ** 4. The sequence of turned answers                                *)
(* ================================================================== *)

Fixpoint answers (f : bool -> bool) (x : bool) (n : nat) : bool := match n with O => x | S n => f (answers f x n) end.

(** The sequence x, f x, f (f x), ... settles on no answer. *)
Definition never_settles (f : bool -> bool) : Prop :=
  forall x, ~ exists v N, forall n, (N <= n)%nat -> answers f x n = v.

Theorem face_of_the_sequence : forall f, never_settles f <-> turns_every_answer f.
Proof.
  intro f. split.
  - intros H x E. apply (H x). exists x, O. intros n _. induction n as [ | n IH ]; [ reflexivity | ].
    cbn [answers]. rewrite IH. exact E.
  - intros H x [v [N K]]. apply (H v). rewrite <- (K N (le_n N)) at 1. exact (K (S N) (le_S _ _ (le_n N))).
Qed.

(** ★ CAPSTONE: five readings of one condition. *)
Theorem one_seed : forall f : bool -> bool,
  (turns_every_answer f <-> forall x, f x = negb x) /\
  (diagonal_is_no_row f <-> turns_every_answer f) /\
  (no_list_has_the_turned_diagonal f <-> turns_every_answer f) /\
  (indicators_split_the_unit f <-> turns_every_answer f) /\
  (measure_separates f <-> turns_every_answer f) /\
  (never_settles f <-> turns_every_answer f).
Proof.
  intro f. split; [ exact (the_only_such_map_is_negation f) | split; [ exact (face_of_membership f)
    | split; [ exact (face_of_counting f) | split; [ exact (face_of_algebra f)
    | split; [ exact (face_of_measure f) | exact (face_of_the_sequence f) ] ] ] ] ].
Qed.
