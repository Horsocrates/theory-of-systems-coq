(** * ERRScorePolicy.v — A rule that assigns role statuses by the score as ToS System

    A small model of an orchestra with two places, strings and oboe.  A rule
    reads the score and gives every place its status: necessary, permitted or
    forbidden.  An empty place does not tell whether the part was permitted, and
    one score does not tell which rule is in force.

    Elements: places (natural numbers: 0 — strings, 1 — oboe); fillings (what
              stands on a place); constitutions of [KnowledgeIdentityRoles] (a
              status for every place); two scores (a mark: the oboe is
              obligatory or not).
    Roles:    a constitution — to fix the status of every place; a filling — to
              occupy the places; [sparse] and [dense] — to test a constitution
              by the two extreme admissible fillings; [policy] — to assign a
              constitution to every score.
    Rules:    a necessary place is filled, a forbidden place is empty, a
              permitted place is free either way ([well_manifested]); two
              constitutions are the same when every status coincides ([same_A]);
              two policies are the same when they agree on every score
              ([same_policy]).
    Status:   a small model.  Checked on it: with the same necessary places and
              a common admissible filling two constitutions still differ, the
              part being permitted in one and forbidden in the other
              ([same_required_and_visible]); the rule cannot be recovered from
              one score ([one_score_hides_choice]); all admissible fillings
              together do determine the statuses
              ([profiles_iff_admissible_fillings]).
    STATUS: 7 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: to separate the rule for all scores, the statuses for one score and
      the staff that is seen.
    Rules (they stand before the roles and the elements):
      - the score selects the statuses; the staff has to fit them;
      - the same constitution means the same status of every place, not the same
        visible staff and not the same necessary places alone.
    Roles (the functions the rules call for): fixing statuses, occupying,
      testing by fillings, assigning statuses by the score.
    Elements (selected for the roles): two places, two scores, fillings that
      put the number of a place on the place itself.
    P4 diagnostic (could it be otherwise? — answered by two rules):
      - [by_score] with the status permitted and with the status forbidden for
        an unmarked oboe agree on the marked score and differ on the other;
      - one unchanged rule gives different statuses on two scores
        ([one_rule_two_profiles]).
    Boundaries:
      1. The conditions on roles are the independent ones of [well_manifested]:
         each place is checked by itself.
      2. Whether one performer may hold several places at once is outside the
         model.
      3. In the unmarked score the status of the oboe is an input of the check.
      4. A lack of musicians and their skill are not modelled: the fillings in
         [profiles_iff_admissible_fillings] are arbitrary, so any place can be
         filled.
*)


From ToS.foundation Require Import KnowledgeIdentityRoles.
(** Module [ScorePolicy]: statuses tested by fillings, then a rule that depends
    on the score. *)
Module ScorePolicy.
(** Two extreme fillings: only the necessary places are taken; every place that
    is not forbidden is taken. *)
Definition sparse (c : Constitution) : Filling := fun r =>
  match c r with RNecessary => Some r | _ => None end.
Definition dense (c : Constitution) : Filling := fun r =>
  match c r with RForbidden => None | _ => Some r end.
(** Both fillings are admissible for their constitution. *)
Lemma sparse_ok c : well_manifested c (sparse c).
Proof.
  intro r. unfold sparse. destruct (c r); split; intro H; try discriminate;
    try reflexivity. exists r. reflexivity.
Qed.
Lemma dense_ok c : well_manifested c (dense c).
Proof.
  intro r. unfold dense. destruct (c r); split; intro H; try discriminate;
    try reflexivity. exists r. reflexivity.
Qed.
(** Two constitutions have the same statuses if and only if they admit the same
    fillings.  One filling is not enough, the whole range of them is. *)
Theorem profiles_iff_admissible_fillings (c d : Constitution) :
  same_A c d <-> (forall f, well_manifested c f <-> well_manifested d f).
Proof.
  split.
  - intros E f. split; intros H r; specialize (H r);
      [rewrite <- (E r)|rewrite (E r)]; exact H.
  - intros E r.
    destruct (proj1 (E _) (sparse_ok c) r) as [S1 _].
    destruct (proj2 (E _) (sparse_ok d) r) as [S2 _].
    destruct (proj1 (E _) (dense_ok c) r) as [_ D1].
    destruct (proj2 (E _) (dense_ok d) r) as [_ D2].
    unfold sparse, dense in *. destruct (c r), (d r); try reflexivity;
      first [solve [destruct (S1 eq_refl) as [e H]; discriminate]
            |solve [destruct (S2 eq_refl) as [e H]; discriminate]
            |solve [specialize (D1 eq_refl); discriminate]
            |solve [specialize (D2 eq_refl); discriminate]].
Qed.

(* Only two instrument slots are in scope. 0 = strings, 1 = oboe.
   In the test score without an obligatory oboe the status is an input. *)
Definition profile (oboe : RoleStatus) : Constitution :=
  fun r => match r with 0 => RNecessary | 1 => oboe | _ => RForbidden end.
(** A rule for all scores: a constitution for each.  The mark says that the oboe
    is obligatory; [fallback] is its status without the mark. *)
Definition policy := bool -> Constitution.
Definition by_score (fallback : RoleStatus) : policy :=
  fun marked => profile (if marked then RNecessary else fallback).
Definition same_policy (p q : policy) := forall score, same_A (p score) (q score).
(** Two rules are the same if and only if on every score they admit the same
    fillings. *)
Theorem policy_iff_admissible_fillings (p q : policy) :
  same_policy p q <->
  (forall score f, well_manifested (p score) f <-> well_manifested (q score) f).
Proof.
  split; intros H s; apply (profiles_iff_admissible_fillings (p s) (q s)); apply H.
Qed.
(** One unchanged rule gives different statuses on two scores. *)
Theorem one_rule_two_profiles :
  let p := by_score RPermitted in
  same_policy p p /\ ~ same_A (p true) (p false).
Proof. split; [intro s; apply same_A_refl|intro E; specialize (E 1); discriminate]. Qed.
(** The rule cannot be recovered from one score: two different rules agree on
    the marked one. *)
Theorem one_score_hides_choice :
  let p := by_score RPermitted in let q := by_score RForbidden in
  same_A (p true) (q true) /\ ~ same_policy p q.
Proof. split; [intro r; reflexivity|intro E; specialize (E false 1); discriminate]. Qed.
(** The same necessary places and a common admissible filling do not make the
    constitutions the same: the oboe is permitted in one and forbidden in the
    other, and a filling with the oboe tells them apart. *)
Theorem same_required_and_visible :
  let c := profile RPermitted in let d := profile RForbidden in
  (forall r, c r = RNecessary <-> d r = RNecessary) /\
  (exists f, well_manifested c f /\ well_manifested d f) /\
  ~ same_A c d /\ (exists g, well_manifested c g /\ ~ well_manifested d g).
Proof.
  cbv zeta. split.
  - intros [|[|r]]; simpl; split; intros; congruence.
  - split.
    + exists (sparse (profile RPermitted)). split; [apply sparse_ok|].
      intro r. destruct r as [|[|r]]; simpl; split; intro H;
        try discriminate; try reflexivity. exists 0. reflexivity.
    + split; [intro H; specialize (H 1); discriminate|].
      exists (dense (profile RPermitted)). split; [apply dense_ok|].
      intro H. pose proof (proj2 (H 1) eq_refl) as E. discriminate.
Qed.
End ScorePolicy.
