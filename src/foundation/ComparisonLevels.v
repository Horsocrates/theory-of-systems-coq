(** * ComparisonLevels.v — Data-Level Hierarchy in Comparison (ToS System)

    Formalizes the adjudicated Domain-4 derivation (working journal
    AR4-V1..V9, 2026-07-27): the D1 ladder data -> information -> qualities
    -> characteristics acting inside comparison.  Comparison is defined
    only on a common floor (category mistake = applying the measure to a
    floor one side lacks); the ladder is irreversible (a characteristic
    requires its quality, a quality its information, information its
    data); the measure must not change mid-course — a switched measure
    invalidates the collected list of relations.

    Elements: data levels (four floors); side profiles (which floors a
              side actually has); collected relations tagged by the
              measure that produced them.
    Roles:    the measure (taken frame) applied at a floor; sides of the
              relation; the comparison list (composed per the frame's
              assignment, AR4-V8).
    Rules:    comparable_at l = both sides have floor l; well-formed
              profiles descend the ladder; uniformity of the measure tag
              across the whole list = validity; a mid-course switch of
              measure makes the list invalid (moving the goalposts).
    Status:   all proved; self-contained (no ToS imports).
    STATUS: 15 Qed, 0 Admitted, 0 axioms (what the formulas hold: the closing note)
    Author: Horsocrates | Date: July 2026
*)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

(* ================================================================ *)
(** ** 1. The ladder of data levels                                 *)
(* ================================================================ *)

(** Four floors of the D1 hierarchy. *)
Inductive DataLevel : Type :=
  | LData            (** something IS                       *)
  | LInfo            (** WHAT it is                         *)
  | LQuality         (** which categories apply (color...)  *)
  | LCharacteristic. (** concrete values in them (red...)   *)

Definition rank (l : DataLevel) : nat :=
  match l with
  | LData => 0 | LInfo => 1 | LQuality => 2 | LCharacteristic => 3
  end.

(** A side's profile: which floors it actually has. *)
Definition Profile : Type := DataLevel -> bool.

(** The ladder as a premise on a profile: having a floor requires all lower ones. *)
Definition wellformed (a : Profile) : Prop :=
  forall l l' : DataLevel,
    rank l' <= rank l -> a l = true -> a l' = true.

Theorem char_needs_quality :
  forall a : Profile, wellformed a ->
    a LCharacteristic = true -> a LQuality = true.
Proof.
  intros a W H. apply (W LCharacteristic LQuality); [simpl; lia | exact H].
Qed.

Theorem quality_needs_info :
  forall a : Profile, wellformed a ->
    a LQuality = true -> a LInfo = true.
Proof.
  intros a W H. apply (W LQuality LInfo); [simpl; lia | exact H].
Qed.

Theorem info_needs_data :
  forall a : Profile, wellformed a ->
    a LInfo = true -> a LData = true.
Proof.
  intros a W H. apply (W LInfo LData); [simpl; lia | exact H].
Qed.

(* ================================================================ *)
(** ** 2. Comparability on a common floor                           *)
(* ================================================================ *)

(** The measure is applied at floor l: both sides must have the floor. *)
Definition comparable_at (l : DataLevel) (a b : Profile) : bool :=
  andb (a l) (b l).

(** The category mistake, exactly: the measure meets a floor one of the
    sides does not have. *)
Theorem category_mistake_iff :
  forall (l : DataLevel) (a b : Profile),
    comparable_at l a b = false <-> a l = false \/ b l = false.
Proof.
  intros l a b. unfold comparable_at.
  destruct (a l), (b l); simpl; split; intro H;
    try discriminate; intuition discriminate.
Qed.

(** Comparability does not depend on the order of sides. *)
Theorem comparable_symmetric :
  forall (l : DataLevel) (a b : Profile),
    comparable_at l a b = comparable_at l b a.
Proof.
  intros l a b. unfold comparable_at. apply andb_comm.
Qed.

(** Sides comparable at a floor are comparable at every more general
    floor, up to data (for well-formed sides): the order of the
    operation from data down to characteristics is sound. *)
Theorem comparable_downward :
  forall (a b : Profile),
    wellformed a -> wellformed b ->
    forall l l' : DataLevel,
      rank l' <= rank l ->
      comparable_at l a b = true -> comparable_at l' a b = true.
Proof.
  intros a b Wa Wb l l' Hr H.
  unfold comparable_at in *. apply andb_prop in H as [Ha Hb].
  apply andb_true_intro. split.
  - exact (Wa l l' Hr Ha).
  - exact (Wb l l' Hr Hb).
Qed.

(* ================================================================ *)
(** ** 3. One measure over the whole course                         *)
(* ================================================================ *)

(** A collected relation is tagged by the measure that produced it. *)
Definition Rel : Type := (nat * nat)%type.

(** Uniformity: every record in the list carries the same measure tag. *)
Definition uniform (m : nat) (l : list Rel) : bool :=
  forallb (fun r => Nat.eqb (fst r) m) l.

(** Validity of a collected list: all records share the tag of the first. *)
Definition valid (l : list Rel) : bool :=
  match l with
  | [] => true
  | r :: _ => uniform (fst r) l
  end.

Lemma uniform_map :
  forall (m : nat) (rs : list nat),
    uniform m (map (fun r => (m, r)) rs) = true.
Proof.
  intros m rs. induction rs as [| r rs IH]; simpl; [reflexivity |].
  rewrite Nat.eqb_refl. simpl. exact IH.
Qed.

(** One measure over the whole course — the list is valid. *)
Theorem uniform_valid :
  forall (m : nat) (rs : list nat),
    valid (map (fun r => (m, r)) rs) = true.
Proof.
  intros m rs. destruct rs as [| r rs]; simpl; [reflexivity |].
  rewrite Nat.eqb_refl. simpl. apply uniform_map.
Qed.

(** A measure switched at the second record invalidates the collected list:
    moving the goalposts nullifies the course, whatever else it holds. *)
Theorem switch_invalidates :
  forall (m1 m2 r1 r2 : nat) (l : list Rel),
    m1 <> m2 ->
    valid ((m1, r1) :: (m2, r2) :: l) = false.
Proof.
  intros m1 m2 r1 r2 l Hne. simpl.
  rewrite Nat.eqb_refl. simpl.
  destruct (Nat.eqb m2 m1) eqn:E.
  - apply Nat.eqb_eq in E. exfalso. apply Hne. auto.
  - reflexivity.
Qed.

(* ================================================================ *)
(** ** 4. Capstone                                                  *)
(* ================================================================ *)

(** The canon of AR4: comparison lives on a common floor of an
    irreversible ladder, under one unchanged measure. *)
Theorem comparison_canon :
  (forall a : Profile, wellformed a ->
     a LCharacteristic = true -> a LData = true)
  /\ (forall (l : DataLevel) (a b : Profile),
        comparable_at l a b = false <-> a l = false \/ b l = false)
  /\ (forall (m1 m2 r1 r2 : nat) (l : list Rel),
        m1 <> m2 -> valid ((m1, r1) :: (m2, r2) :: l) = false).
Proof.
  split; [| split].
  - intros a W H. apply info_needs_data; auto.
    apply quality_needs_info; auto.
    apply char_needs_quality; auto.
  - exact category_mistake_iff.
  - exact switch_invalidates.
Qed.

Print Assumptions comparison_canon.

(* ================================================================ *)
(** ** 5. December 2026: what the two premises amount to            *)
(* ================================================================ *)

(** A profile with the top floor only. *)
Definition top_only : Profile :=
  fun l => match l with LCharacteristic => true | _ => false end.

(** The ladder is the premise wellformed: a profile that is not a ladder exists. *)
Theorem the_ladder_is_the_premise_not_a_fact_about_every_profile : ~ wellformed top_only.
Proof.
  intro W. assert (H : top_only LData = true).
  { apply (W LCharacteristic LData); [ simpl; lia | reflexivity ]. }
  discriminate H.
Qed.

(** With content: a well-formed profile is a threshold — the floors below some height. *)
Theorem a_wellformed_profile_is_a_threshold : forall a : Profile,
  wellformed a <-> exists n : nat, forall l : DataLevel, a l = (rank l <? n).
Proof.
  intro a. split.
  - intro W.
    assert (H32 : a LCharacteristic = true -> a LQuality = true)
      by (apply char_needs_quality; exact W).
    assert (H21 : a LQuality = true -> a LInfo = true) by (apply quality_needs_info; exact W).
    assert (H10 : a LInfo = true -> a LData = true) by (apply info_needs_data; exact W).
    exists (if a LCharacteristic then 4 else if a LQuality then 3
            else if a LInfo then 2 else if a LData then 1 else 0).
    intro l.
    destruct (a LCharacteristic) eqn:E3.
    { pose proof (H32 eq_refl) as E2. pose proof (H21 E2) as E1. pose proof (H10 E1) as E0.
      destruct l; simpl; assumption. }
    destruct (a LQuality) eqn:E2.
    { pose proof (H21 eq_refl) as E1. pose proof (H10 E1) as E0. destruct l; simpl; assumption. }
    destruct (a LInfo) eqn:E1.
    { pose proof (H10 eq_refl) as E0. destruct l; simpl; assumption. }
    destruct (a LData) eqn:E0; destruct l; simpl; assumption.
  - intros [n Hn] l l' Hr Hl. rewrite Hn in Hl. rewrite Hn.
    apply Nat.ltb_lt in Hl. apply Nat.ltb_lt. lia.
Qed.

(** Uniformity, read out. *)
Lemma uniform_iff : forall (m : nat) (l : list Rel),
  uniform m l = true <-> (forall r : Rel, In r l -> fst r = m).
Proof.
  intros m l. unfold uniform. rewrite forallb_forall. split.
  - intros H r Hin. apply Nat.eqb_eq. exact (H r Hin).
  - intros H r Hin. apply Nat.eqb_eq. exact (H r Hin).
Qed.

(** With content: a list is valid exactly when one measure stands on all its records. *)
Theorem valid_iff_one_measure : forall l : list Rel,
  valid l = true <-> exists m : nat, forall r : Rel, In r l -> fst r = m.
Proof.
  intro l. destruct l as [| r0 l'].
  - split; [ intros _; exists 0; intros r [] | reflexivity ].
  - unfold valid. rewrite uniform_iff. split.
    + intro H. exists (fst r0). exact H.
    + intros [m H] r Hin. rewrite (H r Hin). symmetry. apply H. left. reflexivity.
Qed.

(** So a switch of the measure at any place invalidates the list; switch_invalidates is the
    case of the first two records. *)
Theorem a_switch_of_measure_anywhere_invalidates : forall (l : list Rel) (r1 r2 : Rel),
  In r1 l -> In r2 l -> fst r1 <> fst r2 -> valid l = false.
Proof.
  intros l r1 r2 H1 H2 Hne. destruct (valid l) eqn:E; [ | reflexivity ].
  exfalso. apply valid_iff_one_measure in E. destruct E as [m H]. apply Hne.
  rewrite (H r1 H1), (H r2 H2). reflexivity.
Qed.

(* ================================================================ *)
(** ** Closing note: WHAT THE FORMULAS OF THIS FILE HOLD            *)
(* ================================================================ *)

(** (Audit of foundation, second reading, step 50, December 2026.)
    1. The ladder.  wellformed a says: a floor of the profile brings all lower floors.
       char_needs_quality, quality_needs_info and info_needs_data are cases of this premise.
       The ladder is a premise on a profile, not a fact about every profile: a profile with the
       top floor only is not well-formed
       (the_ladder_is_the_premise_not_a_fact_about_every_profile).  What the premise amounts to
       (a_wellformed_profile_is_a_threshold): a well-formed profile is the set of the floors
       below some height.
    2. Comparability.  comparable_at is the conjunction of the two floors; category_mistake_iff
       unfolds it; comparable_downward carries comparability to the lower floors for well-formed
       sides.
    3. One measure.  valid says: every record carries the measure of the first.  It holds exactly
       when one measure stands on all records (valid_iff_one_measure).  switch_invalidates is a
       switch at the second record; a switch at any place invalidates the list
       (a_switch_of_measure_anywhere_invalidates).
    4. The canon of AR4 stands in the header.  The formulas hold items 1-3: the ladder as the
       premise wellformed, comparability on a common floor, validity as one measure.  That the
       floors of a side form a ladder is the premise, taken from the canon.
    PRICE: all 15 statements are closed under the global context. *)
