(** * KnowledgeTruthLadder.v — Ladder of Representation and the Two Paths of Untruth as ToS System

    Small finite models (tables over two- and three-valued types, one row of
    moments) for the deepening of Epistemology Ch. 1 (working journal PI-1..PI-9,
    2026-07-21): the two axes of a representation (link kind x correspondence),
    knowledge titles as success terms, Gettier and Meno in ladder terms, the two
    faces of truth about the potential layer, the two paths of untruth and the
    condition under which a construction stands.  What the formulas hold and what
    stays in the prose: the CLOSING NOTE at the end of the file.

    Elements: representations (mental constructions) of a witness: opinion /
              know-that / understanding; claims about the potential layer;
              untruth constructions; moments of time; encounters (meetings)
              of a witness with the field of what is.
    Roles:    status of correspondence of a representation = one boolean
              field (two values: corresponds or does not); knowledge
              titles = success roles, earned only with correspondence;
              tuning of an act = what occupies the center of attention
              (a type with two constructors); paths of untruth = roles of
              the creating act (distort / substitute).
    Rules:    a knowledge link without correspondence is an illusion of
              knowledge; knowledge = correspondence + a chain (Meno 98a);
              correspondence without a chain is not knowledge (Gettier);
              structure truth opens to reasoning, filling truth requires a
              meeting — without it only projection; distortion requires prior
              knowledge of truth, substitution does not; a construction stands
              while every moment is covered and falls at an uncovered meeting.
              These rules are written into the tables and read back.
    Status:   all proved; self-contained (no ToS imports).
    STATUS: 46 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: July 2026
*)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

(* ================================================================ *)
(** ** 1. Two axes of representation                                *)
(* ================================================================ *)

(** Link axis: what the witness can show for the content held. *)
Inductive LinkKind : Type :=
  | LNone       (** opinion: no chain, held by belief "it is so" *)
  | LInfo       (** know-that: chain to information about the phenomenon *)
  | LStructure. (** understanding: chain to the structure (logic) itself *)

(** Status axis: correspondence of the representation (one boolean field).
    The witness never manipulates the field of what is — he overlays his
    own and receives a representation; that representation either
    corresponds or does not. *)
Record Representation : Type := mkRep {
  r_link    : LinkKind;
  r_matches : bool
}.

(** The field is a boolean: one of the two values ("not both": section 6). *)
Lemma matches_binary : forall r : Representation,
  r_matches r = true \/ r_matches r = false.
Proof. intros r. destruct (r_matches r); auto. Qed.

(* ---------------- titles as success terms ---------------- *)

Inductive Title : Type := TOpinion | TKnowThat | TUnderstanding.

(** A title is EARNED: opinion is the honest name for "held without a
    chain" (any status); the knowledge titles require their link AND
    correspondence. *)
Definition earns (r : Representation) (t : Title) : bool :=
  match t, r_link r, r_matches r with
  | TOpinion,       LNone,      _    => true
  | TKnowThat,      LInfo,      true => true
  | TUnderstanding, LStructure, true => true
  | _, _, _ => false
  end.

(** Wrong "knowledge" is the illusion of knowledge, not knowledge. *)
Definition illusion_of_knowledge (r : Representation) : bool :=
  match r_link r, r_matches r with
  | LInfo,      false => true
  | LStructure, false => true
  | _, _ => false
  end.

(** Know-that never is wrong: the table [earns] requires correspondence (read back). *)
Theorem know_that_never_wrong : forall r,
  earns r TKnowThat = true -> r_matches r = true.
Proof.
  intros [l m] H. destruct l, m; simpl in *; try discriminate; reflexivity.
Qed.

Theorem understanding_never_wrong : forall r,
  earns r TUnderstanding = true -> r_matches r = true.
Proof.
  intros [l m] H. destruct l, m; simpl in *; try discriminate; reflexivity.
Qed.

(** Only opinion lives on both sides of the status axis. *)
Theorem opinion_right_exists :
  exists r, earns r TOpinion = true /\ r_matches r = true.
Proof. exists (mkRep LNone true). split; reflexivity. Qed.

Theorem opinion_wrong_exists :
  exists r, earns r TOpinion = true /\ r_matches r = false.
Proof. exists (mkRep LNone false). split; reflexivity. Qed.

(** A knowledge link without correspondence earns no knowledge title:
    it is exactly the illusion of knowledge. *)
Theorem wrong_link_is_illusion : forall r,
  (r_link r = LInfo \/ r_link r = LStructure) ->
  r_matches r = false ->
  illusion_of_knowledge r = true /\
  earns r TKnowThat = false /\ earns r TUnderstanding = false.
Proof.
  intros [l m] H Hm. simpl in *. subst m.
  destruct H as [H|H]; subst l; repeat split; reflexivity.
Qed.

(* ---------------- Meno and Gettier ---------------- *)

(** Knowledge = correspondence + a chain, the path (the Meno binding, 98a:
    right opinion becomes knowledge when tied by reasoning of the cause). *)
Definition is_knowledge (r : Representation) : bool :=
  match r_link r with
  | LNone => false
  | _     => r_matches r
  end.

(** Gettier in the table: a record without a chain (orthe doxa) is not knowledge;
    the second premise is not read.  That a Gettier case is such a record: the reading. *)
Theorem gettier_dissolved : forall r,
  r_link r = LNone -> r_matches r = true -> is_knowledge r = false.
Proof. intros r H _. unfold is_knowledge. rewrite H. reflexivity. Qed.

Theorem meno_binding : forall r,
  is_knowledge r = true -> r_link r <> LNone /\ r_matches r = true.
Proof.
  intros [l m] H. destruct l; simpl in H.
  - discriminate.
  - split; [simpl; discriminate | simpl; exact H].
  - split; [simpl; discriminate | simpl; exact H].
Qed.

(** True knowledge is understanding: the deepest link, corresponding (iff: section 6). *)
Definition link_depth (l : LinkKind) : nat :=
  match l with LNone => 0 | LInfo => 1 | LStructure => 2 end.

Theorem understanding_deepest : forall l,
  link_depth l <= link_depth LStructure.
Proof. intros [ | | ]; simpl; lia. Qed.

Theorem true_knowledge_is_understanding : forall r,
  earns r TUnderstanding = true ->
  is_knowledge r = true /\ link_depth (r_link r) = 2.
Proof.
  intros [l m] H. destruct l, m; simpl in *; try discriminate.
  split; reflexivity.
Qed.

(* ================================================================ *)
(** ** 2. Tuning of the act: binary by Excluded Middle              *)
(* ================================================================ *)

(** Every act HAS a tuning: the center of attention is always occupied.
    The lie's tuning exists too — its goal is personal interest, not
    truth. Law of Excluded Middle: no third tuning (the case split of the type). *)
Inductive Tuning : Type := TuTruth | TuOther.

Theorem tuning_no_third : forall t : Tuning, t = TuTruth \/ t = TuOther.
Proof. intros [ | ]; auto. Qed.

Theorem tuning_decidable : forall t : Tuning, t <> TuTruth -> t = TuOther.
Proof.
  intros t H. destruct t; [exfalso; apply H; reflexivity | reflexivity].
Qed.

(* ================================================================ *)
(** ** 3. Truth about the potential: two faces                      *)
(* ================================================================ *)

Inductive Face : Type := FStructure | FFilling.

(** A claim about the potential layer: its face, and whether a meeting
    of the witness with what is has taken place. *)
Record Claim : Type := mkClaim { c_face : Face; c_met : bool }.

(** Structure presents itself: the reasoning path is always open.
    Filling opens only through a meeting. *)
Definition truth_open (c : Claim) : bool :=
  match c_face c with
  | FStructure => true
  | FFilling   => c_met c
  end.

Theorem structure_always_open : forall b,
  truth_open (mkClaim FStructure b) = true.
Proof. intros b. reflexivity. Qed.

(** Without a meeting, work on filling is projection: modeling the
    unknown from the limited known. *)
Definition is_projection (c : Claim) : bool := negb (truth_open c).

Theorem no_meeting_only_projection : forall c,
  c_face c = FFilling -> c_met c = false -> is_projection c = true.
Proof. intros [f m] Hf Hm. simpl in *. subst. reflexivity. Qed.

Theorem meeting_ends_projection : forall c,
  c_met c = true -> is_projection c = false.
Proof. intros [f m] H. simpl in H. subst. destruct f; reflexivity. Qed.

(** Consistency admits, correspondence decides: inside a true system one
    can build constructions that obey the rules yet fail the real.  Formula: two free booleans. *)
Record Construction : Type := mkCon {
  obeys_rules : bool;
  corresponds : bool
}.

Theorem consistency_not_truth :
  exists c, obeys_rules c = true /\ corresponds c = false.
Proof. exists (mkCon true false). split; reflexivity. Qed.

(** Work inside a true system gives the possibility of a true result,
    not a guarantee.  With a system and the real in the formula: section 6. *)
Theorem possibility_not_guarantee :
  (exists c, obeys_rules c = true /\ corresponds c = true) /\
  (exists c, obeys_rules c = true /\ corresponds c = false).
Proof.
  split; [exists (mkCon true true) | exists (mkCon true false)];
    split; reflexivity.
Qed.

(* ================================================================ *)
(** ** 4. Two paths of one untruth                                  *)
(* ================================================================ *)

(** The witness: does he know how it is; does he intend to find out. *)
Record Witness : Type := mkWit {
  knows_truth     : bool;
  intends_to_know : bool
}.

Inductive UntruthPath : Type :=
  | PDistort     (** path a: learn how it is, then replace — stitchable
                     with parts of truth, hence firmer, but requires the
                     path of learning first *)
  | PSubstitute. (** path b: create a projection of one's own knowledge —
                     requires no truth, only one's own projection *)

(** Availability: distortion is open only to one who knows the truth;
    substitution is open to anyone. *)
Definition available (w : Witness) (p : UntruthPath) : bool :=
  match p with
  | PDistort    => knows_truth w
  | PSubstitute => true
  end.

Theorem substitution_always_available : forall w,
  available w PSubstitute = true.
Proof. intros w. reflexivity. Qed.

Theorem distortion_needs_knowledge : forall w,
  available w PDistort = true -> knows_truth w = true.
Proof. intros w H. exact H. Qed.

(** Why substitution is the mass case: the ignorant witness has one path
    only — he does not know, he substitutes.  ("The mass case" is a word of the prose.) *)
Theorem ignorant_only_substitutes : forall w p,
  knows_truth w = false -> available w p = true -> p = PSubstitute.
Proof.
  intros w p Hk H. destruct p; [simpl in H; congruence | reflexivity].
Qed.

(** Creation cost: distortion = the path of learning first, then the
    act; substitution = the act alone. *)
Definition creation_steps (p : UntruthPath) (learn_path : nat) : nat :=
  match p with
  | PDistort    => S learn_path
  | PSubstitute => 1
  end.

Theorem substitution_no_dearer : forall n,
  creation_steps PSubstitute n <= creation_steps PDistort n.
Proof. intros n. simpl. lia. Qed.

(** One meaning: either path yields the same result — an untruth
    construction laid over truth (distortion, substitution, illusion,
    projection are one in essence, two in process).  [Result] has one constructor. *)
Inductive Result : Type := ROverlay.

Definition result_of (p : UntruthPath) : Result := ROverlay.

Theorem one_meaning : forall p q : UntruthPath, result_of p = result_of q.
Proof. intros p q. reflexivity. Qed.

(* ================================================================ *)
(** ** 5. Maintenance effort: two kinds, two falls                  *)
(* ================================================================ *)

(** Distortion holds a DOUBLE record (what is / what is declared) and
    must quench every foreign encounter with the field: it stands
    through moment t iff every moment up to t is covered by a patch. *)
Definition distortion_stands (covered : nat -> bool) (t : nat) : bool :=
  forallb covered (seq 0 (S t)).

(** Substitution holds ONE record (the projection standing in the place
    of "how it is") and lives by turning away: it stands through moment
    t iff no own meeting has happened up to t. *)
Definition substitution_stands (met : nat -> bool) (t : nat) : bool :=
  forallb (fun i => negb (met i)) (seq 0 (S t)).

Theorem distortion_needs_every_moment : forall covered t,
  distortion_stands covered t = true ->
  forall k, k <= t -> covered k = true.
Proof.
  intros covered t H k Hk.
  unfold distortion_stands in H. rewrite forallb_forall in H.
  apply H. apply in_seq. lia.
Qed.

Theorem distortion_falls_at_first_gap : forall covered t k,
  k <= t -> covered k = false -> distortion_stands covered t = false.
Proof.
  intros covered t k Hk Hc.
  destruct (distortion_stands covered t) eqn:E; [ | reflexivity].
  exfalso.
  assert (Hc' : covered k = true)
    by (apply distortion_needs_every_moment with (t := t); assumption).
  congruence.
Qed.

Theorem substitution_falls_at_own_meeting : forall met t k,
  k <= t -> met k = true -> substitution_stands met t = false.
Proof.
  intros met t k Hk Hm.
  destruct (substitution_stands met t) eqn:E; [ | reflexivity].
  exfalso. unfold substitution_stands in E. rewrite forallb_forall in E.
  assert (Hin : In k (seq 0 (S t))) by (apply in_seq; lia).
  specialize (E k Hin). rewrite Hm in E. simpl in E. discriminate.
Qed.

(** While the question stays unasked, substitution stands —
    indefinitely long: the meeting can be postponed. *)
Theorem substitution_stands_unasked : forall met,
  (forall i, met i = false) ->
  forall t, substitution_stands met t = true.
Proof.
  intros met H t. unfold substitution_stands. rewrite forallb_forall.
  intros i _. rewrite H. reflexivity.
Qed.

(** The burden of distortion grows: the row of moments through t has S t places. *)
Lemma seq_len : forall len start, length (seq start len) = len.
Proof.
  induction len; intros start; simpl; [reflexivity | rewrite IHlen; reflexivity].
Qed.

Theorem distortion_burden_grows : forall t,
  length (seq 0 (S t)) < length (seq 0 (S (S t))).
Proof. intros t. do 2 rewrite seq_len. lia. Qed.

(** Truth needs none of this: correspondence is held by what is itself.
    Truth stands by itself; illusion is held by effort.  [truth_stands] is the constant true. *)
Definition truth_stands (t : nat) : bool := true.

Theorem truth_stands_free : forall t, truth_stands t = true.
Proof. intros t. reflexivity. Qed.

(* ================================================================ *)
(** ** 6. What the tables hold together (audit, 08.12.2026)          *)
(* ================================================================ *)

(* ---------------- the status field and the three tables ---------------- *)

(** [matches_binary] is the case split of the type bool ("one of the
    two"). The form "not both at once" is this statement; both are
    properties of the chosen type, no law serves as a premise. *)
Theorem matches_not_both : forall r : Representation,
  ~ (r_matches r = true /\ r_matches r = false).
Proof. intros r [H1 H2]. rewrite H1 in H2. discriminate. Qed.

(** [gettier_dissolved] does not read its second premise: a record with
    no chain is not knowledge, whatever its status. *)
Theorem no_chain_no_knowledge : forall r,
  r_link r = LNone -> is_knowledge r = false.
Proof. intros r H. unfold is_knowledge. rewrite H. reflexivity. Qed.

(** The tables [is_knowledge] and [earns] are written separately; they
    agree: knowledge is exactly an earned knowledge title. *)
Theorem knowledge_iff_knowledge_title : forall r,
  is_knowledge r = true <->
  (earns r TKnowThat = true \/ earns r TUnderstanding = true).
Proof.
  intros [l m]. destruct l, m; simpl; split; intro H;
    try discriminate; try (destruct H; discriminate); auto.
Qed.

(** Every record falls under exactly one of the three tables: opinion,
    knowledge, illusion of knowledge. *)
Theorem representation_trichotomy : forall r,
  (earns r TOpinion = true /\ is_knowledge r = false /\
   illusion_of_knowledge r = false) \/
  (earns r TOpinion = false /\ is_knowledge r = true /\
   illusion_of_knowledge r = false) \/
  (earns r TOpinion = false /\ is_knowledge r = false /\
   illusion_of_knowledge r = true).
Proof. intros [l m]. destruct l, m; simpl; auto 10. Qed.

(** "True knowledge is understanding" as an equivalence: knowledge at the
    deepest link is exactly the earned title of understanding. Know-that
    is knowledge at depth 1. *)
Theorem deepest_knowledge_is_understanding : forall r,
  (is_knowledge r = true /\ link_depth (r_link r) = 2) <->
  earns r TUnderstanding = true.
Proof.
  intros [l m]. destruct l, m; simpl; split; intro H;
    try discriminate;
    try (destruct H; discriminate);
    auto.
Qed.

(** Projection in the table: filling without a meeting, and nothing else. *)
Theorem projection_iff : forall c,
  is_projection c = true <-> (c_face c = FFilling /\ c_met c = false).
Proof.
  intros [f m]. destruct f, m; simpl; split; intro H;
    try discriminate;
    try (destruct H; discriminate);
    auto.
Qed.

(* ---------------- the rules of a system and the real ---------------- *)

(** [consistency_not_truth] has neither a system nor rules in its formula:
    a record with two free boolean fields takes the value (true, false).
    Here the system is a predicate [obeys] on constructions and the real
    is one construction that obeys it. (An assembly of the audit.) *)
Section RulesAndTheReal.
  Variable W : Type.
  Variable obeys : W -> Prop.
  Variable real : W.
  Hypothesis real_obeys : obeys real.

  (** Agreement with the rules guarantees correspondence exactly when the
      rules admit one construction. *)
  Theorem rules_guarantee_iff_one_model :
    (forall c, obeys c -> c = real) <->
    (forall c d, obeys c -> obeys d -> c = d).
  Proof.
    split.
    - intros G c d Hc Hd. rewrite (G c Hc), (G d Hd). reflexivity.
    - intros U c Hc. apply U; assumption.
  Qed.

  (** Two different constructions agree with the rules: no guarantee. *)
  Theorem two_models_no_guarantee :
    (exists c d, obeys c /\ obeys d /\ c <> d) ->
    ~ (forall c, obeys c -> c = real).
  Proof.
    intros [c [d [Hc [Hd Hne]]]] G. apply Hne.
    rewrite (G c Hc), (G d Hd). reflexivity.
  Qed.
End RulesAndTheReal.

(* ---------------- the two paths over a field ---------------- *)

(** The table [available] holds "distortion needs the truth" by
    definition. Here the field of what is is a record [nat -> bool];
    distortion is a function OF that record, a projection is a record
    made without it. (An assembly of the audit.) *)
Definition distort (truth : nat -> bool) (k : nat) : nat -> bool :=
  fun i => if Nat.eqb i k then negb (truth i) else truth i.

(** Distortion differs from its field, for every field. *)
Theorem distortion_is_untruth : forall truth k,
  distort truth k k <> truth k.
Proof.
  intros truth k. unfold distort. rewrite Nat.eqb_refl.
  destruct (truth k); discriminate.
Qed.

(** "Stitched with parts of truth": off the replaced place it repeats
    the field. *)
Theorem distortion_keeps_the_rest : forall truth k i,
  i <> k -> distort truth k i = truth i.
Proof.
  intros truth k i H. unfold distort.
  destruct (Nat.eqb i k) eqn:E;
    [ apply Nat.eqb_eq in E; contradiction | reflexivity ].
Qed.

(** Whether a projection corresponds is decided by the field, not by the
    projection: the same record repeats one field at every place and
    differs from another at every place. *)
Theorem projection_status_decided_by_the_field : forall proj : nat -> bool,
  (exists truth : nat -> bool, forall i, proj i = truth i) /\
  (exists truth : nat -> bool, forall i, proj i <> truth i).
Proof.
  intros proj. split.
  - exists proj. reflexivity.
  - exists (fun i => negb (proj i)). intros i.
    destruct (proj i); discriminate.
Qed.

(* ---------------- maintenance: every moment / one meeting ---------------- *)

(** The two definitions of section 5 are one definition: substitution
    stands iff distortion stands on the negated input. Whose meeting is
    meant (a foreign one, one's own) is the reading of the input. *)
Theorem substitution_is_distortion_of_negation : forall met t,
  substitution_stands met t = distortion_stands (fun i => negb (met i)) t.
Proof. intros met t. reflexivity. Qed.

(** The construction needs the whole row of moments. *)
Theorem distortion_stands_iff : forall covered t,
  distortion_stands covered t = true <->
  (forall k, k <= t -> covered k = true).
Proof.
  intros covered t. split.
  - apply distortion_needs_every_moment.
  - intros H. unfold distortion_stands. rewrite forallb_forall.
    intros k Hk. apply in_seq in Hk. apply H. lia.
Qed.

(** One uncovered meeting is enough for the fall, and a fall always has
    such a meeting. *)
Theorem distortion_falls_iff : forall covered t,
  distortion_stands covered t = false <->
  (exists k, k <= t /\ covered k = false).
Proof.
  intros covered t. split.
  - induction t as [ | t IH]; intro H.
    + exists 0. split; [lia | ].
      destruct (covered 0) eqn:C; [ | reflexivity].
      exfalso. assert (Hs : distortion_stands covered 0 = true).
      { apply distortion_stands_iff. intros k Hk.
        assert (k = 0) by lia. subst k. exact C. }
      congruence.
    + destruct (distortion_stands covered t) eqn:E.
      * exists (S t). split; [lia | ].
        destruct (covered (S t)) eqn:C; [ | reflexivity].
        exfalso. assert (Hs : distortion_stands covered (S t) = true).
        { apply distortion_stands_iff. intros k Hk.
          destruct (Nat.eq_dec k (S t)) as [Hq | Hn]; [subst k; exact C | ].
          apply (distortion_needs_every_moment covered t E). lia. }
        congruence.
      * destruct (IH eq_refl) as [k [Hk Hc]].
        exists k. split; [lia | exact Hc].
  - intros [k [Hk Hc]].
    apply distortion_falls_at_first_gap with (k := k); assumption.
Qed.

(** Once fallen, fallen for good. *)
Theorem distortion_fall_is_final : forall covered t t',
  t <= t' -> distortion_stands covered t = false ->
  distortion_stands covered t' = false.
Proof.
  intros covered t t' Ht H. apply distortion_falls_iff in H.
  destruct H as [k [Hk Hc]].
  apply distortion_falls_at_first_gap with (k := k); [lia | exact Hc].
Qed.

(** "Falls at the FIRST uncovered meeting": with k the first uncovered
    moment, the construction stands exactly before k. *)
Theorem stands_exactly_before_first_gap : forall covered k,
  (forall i, i < k -> covered i = true) -> covered k = false ->
  forall t, distortion_stands covered t = true <-> t < k.
Proof.
  intros covered k Hbefore Hk t. split.
  - intros H. destruct (le_lt_dec k t) as [Hle | Hlt]; [ | exact Hlt].
    exfalso. assert (Hc : covered k = true)
      by (apply (distortion_needs_every_moment covered t H); exact Hle).
    congruence.
  - intros Hlt. apply distortion_stands_iff. intros i Hi.
    apply Hbefore. lia.
Qed.

(** The same for substitution, through the negated input: with k the first
    own meeting, the projection stands exactly before k. *)
Theorem substitution_stands_exactly_before_first_meeting : forall met k,
  (forall i, i < k -> met i = false) -> met k = true ->
  forall t, substitution_stands met t = true <-> t < k.
Proof.
  intros met k Hbefore Hk t. rewrite substitution_is_distortion_of_negation.
  apply stands_exactly_before_first_gap.
  - intros i Hi. rewrite (Hbefore i Hi). reflexivity.
  - rewrite Hk. reflexivity.
Qed.

(* ================================================================ *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD               *)
(* ================================================================ *)
(* 1. THE TABLES.  Sections 1, 3 and 4 define tables over small finite types (earns,
      illusion_of_knowledge, is_knowledge, truth_open, available).  The theorems
      know_that_never_wrong, understanding_never_wrong, wrong_link_is_illusion,
      gettier_dissolved, meno_binding, structure_always_open, no_meeting_only_projection,
      distortion_needs_knowledge, ignorant_only_substitutes read them back: the rules
      are written into the definitions.
      What the separately written tables hold together is in section 6: is_knowledge
      agrees with earns (knowledge_iff_knowledge_title); every record falls under exactly
      one of opinion / knowledge / illusion of knowledge (representation_trichotomy);
      knowledge at the deepest link is exactly the title of understanding
      (deepest_knowledge_is_understanding).

   2. THE LAWS.  matches_binary and tuning_no_third are case splits of two-valued types:
      one shape under the names of two laws; tuning_decidable is equivalent to
      tuning_no_third.  No law is a premise (classic is not used).
      "Not both at once" for the status field is matches_not_both.
      The file has no type of acts: "every act has a tuning" is a statement of the prose.

   3. THE STATUS FIELD AND GETTIER.  A representation has one boolean field of
      correspondence.  A record with a chain and correspondence is always knowledge;
      "a chain that leads elsewhere" is not expressible, and a Gettier case enters the
      model as a record without a chain: this is the reading, argued on the page of the
      site.  gettier_dissolved does not read its second premise (no_chain_no_knowledge).
      The header of 2026-07-21 called the field "correctness (pravota)".  On the page of
      the site pravda is the status of subjective correspondence and istina of objective;
      the status axis of the ladder there is the objective one.  One boolean field does
      not tell the two apart.

   4. THE POTENTIAL.  consistency_not_truth and possibility_not_guarantee say that a
      record with two free boolean fields takes the values (true, false) and (true, true):
      neither a system nor rules are in the formula.
      With a system (a predicate on constructions) and the real among its constructions:
      agreement with the rules guarantees correspondence exactly when the rules admit one
      construction (rules_guarantee_iff_one_model); two different constructions that
      agree with the rules leave no guarantee (two_models_no_guarantee).

   5. THE PATHS AND THE EFFORT.  Result has one constructor: one_meaning holds for any
      two functions into it.  truth_stands is the constant true.  distortion_burden_grows
      is S t < S (S t).  substitution_stands is distortion_stands on the negated input:
      "a double record / one record" and "a foreign meeting / one's own" are the reading
      of the input.
      In section 6 the field of what is is a record nat -> bool: distortion is a function
      of that record, differs from it at the replaced place and repeats it at every other
      (distortion_is_untruth, distortion_keeps_the_rest); whether a projection corresponds
      is decided by the field (projection_status_decided_by_the_field).  A construction
      stands iff every moment is covered, falls iff one is not, falls for good, and with
      a first uncovered moment k stands exactly before k (distortion_stands_iff,
      distortion_falls_iff, distortion_fall_is_final, stands_exactly_before_first_gap);
      the same for substitution before its first own meeting
      (substitution_stands_exactly_before_first_meeting).

   6. IN THE PROSE.  "Substitution is the majority of cases"; each path two-faced by the
      tuning (the paths and the tuning are not connected by a formula); the honest error
      against the lie; "truth stands by itself", "one meeting is enough for truth": the
      formulas of the file do not hold these.

   PRICE (Print Assumptions): all 46 statements are closed (no axioms). *)
