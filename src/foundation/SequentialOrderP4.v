(** * SequentialOrderP4.v — Finiteness at every moment derived from sequential order (L5)

    Elements: acts of distinction a : SAct; the element an act constitutes, sact_id a : nat;
              the row of acts, history : nat -> option SAct (place k of the row holds
              at most one act)
    Roles:    L5 as SEQUENCE   = acts stand in a row, one act per place (the type of history);
              L5 as HIERARCHY  = a level is completed before the next level begins
                                 (SL5_level_before_next);
              L1               = distinct acts constitute distinct elements
                                 (SL1_determinate_identity);
              P4               = at every moment finitely many acts are performed; infinity
                                 lives only as the unbounded continuation of the row
    Rules:    (1) by moment t at most t + 1 acts are performed — a THEOREM (counting the row),
                  not a field of the record;
              (2) no infinite family of distinct acts is performed by a moment t;
              (3) P4_stage_bounded (P4CompletedInfinity.v) holds for every such system;
              (4) a COMPLETED level (a higher level has begun) is finite — a theorem;
                  so the premise of CausalHistoryP4.v (a finite list of acts for every level)
                  is DERIVED here for systems all of whose levels get completed;
              (5) an open level (never completed) may grow without bound: it has no finite
                  list at all, yet P4 holds at every moment (potential infinity);
              (6) identity alone does not give P4: without the row all acts may be
                  actual at once.

    E/R/R reading. Elements — the acts; Roles — the place of an act in the row and its level;
    Rules — one act per place, and levels in order. P4 diagnostic ("could it be otherwise?"):
    the count at moment t could not exceed t + 1 once acts stand in a row; what COULD be
    otherwise is the shape of the row itself.

    WHAT REMAINS A PREMISE (stated, not hidden):
      - in THIS file the places of the row are natural numbers: every moment is finitely
        many steps from the first one ("no infinite past" — the first horn of the
        argument of Part IV, ch. 1, section 1.3).  DERIVED since 2026-12-04 in
        PlacesFromDistinction.v: a row whose places are made by acts of distinction, one
        after another from the first, has the natural numbers as its places
        (places_are_numbers), and every system of acts over such a row is a system of
        this file (sequential_of_row).  What stands in place of the premise is the
        definition of a place as made by an act;
      - one place holds at most one act (the second horn: infinitely many acts at once
        would have no sequential order — against L5).
    The bound itself uses only the row (L5). L1 is used where acts and elements are counted
    alike (SL1_distinct_acts_distinct_elements) and in the bridge to CausalActSystem.

    STATUS: 15 Qed + 2 Defined, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat Lia List.
From ToS Require Import foundation.P4CompletedInfinity.
From ToS Require Import foundation.CausalHistoryP4.
Import ListNotations.

(* ===================================================================== *)
(*  Part I: acts in a row                                                 *)
(* ===================================================================== *)

Record SequentialActSystem : Type := mkSequentialActSystem {
  SAct : Type;
  sact_id : SAct -> nat;
  slevel : SAct -> nat;

  (** L5 (sequence): the acts stand in a row; place k holds at most one act. *)
  history : nat -> option SAct;

  (** L1: distinct acts constitute distinct elements. *)
  SL1_determinate_identity :
    forall a b : SAct, sact_id a = sact_id b -> a = b;

  (** L5 (hierarchy): every act of a lower level is performed before any act
      of a higher level — a level is completed before the next one begins. *)
  SL5_level_before_next :
    forall (j k : nat) (a b : SAct),
      history j = Some a -> history k = Some b ->
      (slevel a < slevel b)%nat -> (j < k)%nat
}.

(** The act [a] is performed by moment [t]. *)
Definition performed_by (C : SequentialActSystem) (t : nat) (a : SAct C) : Prop :=
  exists k : nat, (k <= t)%nat /\ history C k = Some a.

(** The element [n] is actual at moment [stage]: some performed act constitutes it. *)
Definition sid_actual_at (C : SequentialActSystem) (stage n : nat) : Prop :=
  exists a : SAct C, performed_by C stage a /\ sact_id C a = n.

Definition opt_list {A : Type} (o : option A) : list A :=
  match o with
  | Some a => [a]
  | None => []
  end.

(** The acts standing at places 0 .. t of the row. *)
Fixpoint performed_upto (C : SequentialActSystem) (t : nat) : list (SAct C) :=
  match t with
  | O => opt_list (history C O)
  | S s => performed_upto C s ++ opt_list (history C (S s))
  end.

Lemma performed_upto_complete : forall (C : SequentialActSystem) (t : nat) (a : SAct C),
  performed_by C t a -> In a (performed_upto C t).
Proof.
  intros C t. induction t as [| s IH]; intros a [k [Hk Hh]].
  - assert (Hk0 : k = 0%nat) by lia. subst k.
    cbn [performed_upto]. rewrite Hh. cbn. left; reflexivity.
  - cbn [performed_upto]. apply in_or_app.
    destruct (Nat.eq_dec k (S s)) as [Heq | Hne].
    + right. subst k. rewrite Hh. cbn. left; reflexivity.
    + left. apply IH. exists k. split; [ lia | exact Hh ].
Qed.

Lemma performed_upto_length : forall (C : SequentialActSystem) (t : nat),
  (length (performed_upto C t) <= S t)%nat.
Proof.
  intros C t. induction t as [| s IH]; cbn [performed_upto].
  - destruct (history C 0%nat); cbn; lia.
  - rewrite length_app. destruct (history C (S s)); cbn; lia.
Qed.

(* ===================================================================== *)
(*  Part II: finiteness at every moment — derived from the row            *)
(* ===================================================================== *)

(** ★ By moment t at most t + 1 distinct acts are performed. *)
Theorem sequential_order_finite_at_moment :
  forall (C : SequentialActSystem) (t : nat) (sample : list (SAct C)),
    NoDup sample ->
    (forall a, In a sample -> performed_by C t a) ->
    (length sample <= S t)%nat.
Proof.
  intros C t sample Hnd Hsub.
  apply Nat.le_trans with (length (performed_upto C t)).
  - apply NoDup_incl_length; [ exact Hnd | ].
    intros a Ha. apply performed_upto_complete, Hsub, Ha.
  - apply performed_upto_length.
Qed.

Lemma map_injective_NoDup : forall (A B : Type) (f : A -> B) (l : list A),
  (forall x y : A, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hinj Hnd.
  induction Hnd as [| x xs Hnin Hnd' IH]; cbn [map].
  - constructor.
  - constructor; [ | exact IH ].
    intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Hy Hyin]].
    apply Hinj in Hy. subst y. contradiction.
Qed.

(** ★ No infinite family of distinct acts is performed by a moment:
    a completed infinity of acts at a moment is impossible. *)
Theorem no_infinite_family_at_moment :
  forall (C : SequentialActSystem) (t : nat) (f : nat -> SAct C),
    (forall m n : nat, f m = f n -> m = n) ->
    ~ (forall n : nat, performed_by C t (f n)).
Proof.
  intros C t f Hinj Hall.
  assert (Hnd : NoDup (map f (seq 0 (S (S t))))).
  { apply map_injective_NoDup; [ exact Hinj | apply seq_NoDup ]. }
  assert (Hlen : (length (map f (seq 0 (S (S t)))) <= S t)%nat).
  { apply (sequential_order_finite_at_moment C t); [ exact Hnd | ].
    intros a Ha. apply in_map_iff in Ha. destruct Ha as [n [Hn _]].
    subst a. apply Hall. }
  rewrite length_map, length_seq in Hlen. lia.
Qed.

(** ★★ P4 from sequential order: the stage-bounded actuality predicate of
    P4CompletedInfinity.v holds for every system of acts standing in a row. *)
Theorem sequential_order_implies_P4 : forall C : SequentialActSystem,
  P4_stage_bounded (sid_actual_at C).
Proof.
  intros C stage.
  exists (nat_list_max (map (sact_id C) (performed_upto C stage))).
  intros n [a [Hp Hid]]. subst n.
  apply in_le_nat_list_max.
  apply in_map, performed_upto_complete, Hp.
Qed.

(** A completed infinite set of elements cannot be actual at any moment. *)
Theorem sequential_order_prohibits_completed_infinity :
  forall (C : SequentialActSystem) (S : nat -> Prop) (stage0 : nat),
    CompletedInfSet S ->
    bridge_at_stage S (sid_actual_at C) stage0 ->
    False.
Proof.
  intros C S stage0 Hcomp Hbr.
  destruct (sequential_order_implies_P4 C stage0) as [B HB].
  destruct (completed_inf_unbounded S Hcomp B) as [n [Hgt HSn]].
  pose proof (HB n (Hbr n HSn)).
  lia.
Qed.

(** The elements actual at moment t are no more than t + 1. *)
Theorem finitely_many_elements_at_moment :
  forall (C : SequentialActSystem) (t : nat) (ids : list nat),
    NoDup ids ->
    (forall n, In n ids -> sid_actual_at C t n) ->
    (length ids <= S t)%nat.
Proof.
  intros C t ids Hnd Hsub.
  apply Nat.le_trans with (length (map (sact_id C) (performed_upto C t))).
  - apply NoDup_incl_length; [ exact Hnd | ].
    intros n Hn. destruct (Hsub n Hn) as [a [Hp Hid]]. subst n.
    apply in_map, performed_upto_complete, Hp.
  - rewrite length_map. apply performed_upto_length.
Qed.

(** L1: distinct acts constitute distinct elements — acts and elements are counted alike. *)
Lemma SL1_distinct_acts_distinct_elements :
  forall (C : SequentialActSystem) (sample : list (SAct C)),
    NoDup sample ->
    NoDup (map (sact_id C) sample) /\
    length (map (sact_id C) sample) = length sample.
Proof.
  intros C sample Hnd. split.
  - apply map_injective_NoDup; [ apply SL1_determinate_identity | exact Hnd ].
  - apply length_map.
Qed.

(* ===================================================================== *)
(*  Part III: a completed level is finite — derived                       *)
(* ===================================================================== *)

(** At place [k] of the row stands an act of a level above [lvl]:
    the levels up to [lvl] are completed by moment [k]. *)
Definition level_completed_by (C : SequentialActSystem) (lvl k : nat) : Prop :=
  exists b : SAct C, history C k = Some b /\ (lvl < slevel C b)%nat.

(** ★ A completed level is finite: all performed acts of the levels up to [lvl]
    stand before place [k], so there are at most [k] of them. *)
Theorem completed_level_is_finite :
  forall (C : SequentialActSystem) (lvl k : nat) (sample : list (SAct C)),
    level_completed_by C lvl k ->
    NoDup sample ->
    (forall a, In a sample ->
       (slevel C a <= lvl)%nat /\ exists j : nat, history C j = Some a) ->
    (length sample <= k)%nat.
Proof.
  intros C lvl k sample [b [Hb Hlt]] Hnd Hs.
  destruct k as [| k'].
  - destruct sample as [| a rest]; [ cbn; lia | ]. exfalso.
    destruct (Hs a (or_introl eq_refl)) as [Hle [j Hj]].
    assert (Hjk : (j < 0)%nat).
    { apply (SL5_level_before_next C j 0%nat a b Hj Hb). lia. }
    lia.
  - apply (sequential_order_finite_at_moment C k'); [ exact Hnd | ].
    intros a Ha. destruct (Hs a Ha) as [Hle [j Hj]].
    exists j. split; [ | exact Hj ].
    assert (Hjk : (j < S k')%nat).
    { apply (SL5_level_before_next C j (S k') a b Hj Hb). lia. }
    lia.
Qed.

(** When every act is performed and every level gets completed, the finite list of
    acts of each level — the premise of CausalHistoryP4.v — is constructed, not assumed. *)
Definition causal_of_sequential (C : SequentialActSystem)
  (Hall : forall a : SAct C, exists j : nat, history C j = Some a)
  (next : nat -> nat)
  (Hnext : forall lvl : nat, level_completed_by C lvl (next lvl)) : CausalActSystem.
Proof.
  refine (mkCausalActSystem
            (SAct C)
            (sact_id C)
            (slevel C)
            (fun a b => (slevel C a < slevel C b)%nat)
            (SL1_determinate_identity C)
            _
            (fun lvl => performed_upto C (next lvl))
            _).
  - intros a b H; exact H.
  - intros lvl a Hl.
    destruct (Hall a) as [j Hj]. destruct (Hnext lvl) as [b [Hb Hlt]].
    apply performed_upto_complete. exists j. split; [ | exact Hj ].
    assert (Hjk : (j < next lvl)%nat).
    { apply (SL5_level_before_next C j (next lvl) a b Hj Hb). lia. }
    lia.
Defined.

(** ★ The level-by-level reading of CausalHistoryP4.v follows from sequential order. *)
Theorem finite_levels_follow_from_sequential_order :
  forall (C : SequentialActSystem)
         (Hall : forall a : SAct C, exists j : nat, history C j = Some a)
         (next : nat -> nat)
         (Hnext : forall lvl : nat, level_completed_by C lvl (next lvl)),
    P4_stage_bounded (id_actual_at (causal_of_sequential C Hall next Hnext)).
Proof.
  intros C Hall next Hnext. apply finite_levels_imply_P4.
Qed.

(* ===================================================================== *)
(*  Part IV: the open level — infinity as a process                       *)
(* ===================================================================== *)

(** One act per moment, all on one level that is never completed. *)
Definition open_level_clock : SequentialActSystem.
Proof.
  refine (mkSequentialActSystem
            nat
            (fun n => n)
            (fun _ => 0%nat)
            (fun k => Some k)
            _ _).
  - intros a b H; exact H.
  - intros j k a b _ _ H. lia.
Defined.

(** ★ On the open level P4 holds at every moment, every element becomes actual at
    some moment, and at no moment are all of them actual. *)
Theorem open_level_is_potential_infinity :
  P4_stage_bounded (sid_actual_at open_level_clock) /\
  (forall n : nat, exists stage : nat, sid_actual_at open_level_clock stage n) /\
  (forall stage : nat, exists n : nat, ~ sid_actual_at open_level_clock stage n).
Proof.
  split; [ apply sequential_order_implies_P4 | ].
  split.
  - intro n. exists n, n. split; [ | reflexivity ].
    exists n. split; [ lia | reflexivity ].
  - intro stage. exists (S stage). intros [a [[k [Hk Hh]] Hid]].
    cbn in Hh, Hid. injection Hh as Hka. lia.
Qed.

(** ★ The open level has no finite list of its acts: the premise "a finite list for
    every level" is not what sequential order gives in general — it holds exactly
    for the completed levels (Part III). *)
Theorem open_level_has_no_finite_listing :
  ~ exists listing : nat -> list (SAct open_level_clock),
      forall (lvl : nat) (a : SAct open_level_clock),
        slevel open_level_clock a = lvl -> In a (listing lvl).
Proof.
  intros [listing H].
  pose (a := S (nat_list_max (listing 0%nat))).
  assert (Hin : In a (listing 0%nat)) by (apply H; reflexivity).
  apply in_le_nat_list_max in Hin. unfold a in Hin. lia.
Qed.

(* ===================================================================== *)
(*  Part V: what the row excludes                                         *)
(* ===================================================================== *)

(** ★ Identity alone does not give P4: where all acts count as actual at once
    (no row), distinct acts have distinct identities and yet actuality is unbounded. *)
Theorem identity_alone_does_not_give_P4 :
  exists (A : Type) (ident : A -> nat),
    (forall a b : A, ident a = ident b -> a = b) /\
    ~ P4_stage_bounded (fun (_ : nat) (n : nat) => exists a : A, ident a = n).
Proof.
  exists nat, (fun n => n). split; [ intros a b H; exact H | ].
  intro Hb. destruct (Hb 0%nat) as [B HB].
  pose proof (HB (S B) (ex_intro _ (S B) eq_refl)) as Hle. lia.
Qed.

(** ★★ Synthesis. *)
Theorem sequential_order_P4_synthesis :
  (* 1. finitely many acts by every moment *)
  (forall (C : SequentialActSystem) (t : nat) (sample : list (SAct C)),
      NoDup sample -> (forall a, In a sample -> performed_by C t a) ->
      (length sample <= S t)%nat) /\
  (* 2. P4 for every system of acts in a row *)
  (forall C : SequentialActSystem, P4_stage_bounded (sid_actual_at C)) /\
  (* 3. a completed level is finite *)
  (forall (C : SequentialActSystem) (lvl k : nat) (sample : list (SAct C)),
      level_completed_by C lvl k -> NoDup sample ->
      (forall a, In a sample ->
         (slevel C a <= lvl)%nat /\ exists j : nat, history C j = Some a) ->
      (length sample <= k)%nat) /\
  (* 4. an open level is unbounded as a process and has no finite list *)
  (~ exists listing : nat -> list (SAct open_level_clock),
       forall (lvl : nat) (a : SAct open_level_clock),
         slevel open_level_clock a = lvl -> In a (listing lvl)).
Proof.
  split; [ exact sequential_order_finite_at_moment | ].
  split; [ exact sequential_order_implies_P4 | ].
  split; [ exact completed_level_is_finite | ].
  exact open_level_has_no_finite_listing.
Qed.
