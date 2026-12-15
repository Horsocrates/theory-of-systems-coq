(* AUDIT, step 3. One system and one level at a time. The model
   compares prescriptions across all situations, not individual acts. *)
From Stdlib Require Import Bool.
From ToS Require Import TheoryOfSystems_Core_ERR.
Require Import FunctionRule.

Section Criterion.
  Context {Function Role Situation Action : Type}.
  Variable required : Function -> Situation -> Action.
  Variable rule : Role -> Situation -> Action.

  Definition corresponds f r := forall s, required f s = rule r s.

  (* Within each description, can we recover the identity of the entry
     from the complete prescription? No functional extensionality needed. *)
  Definition distinct_entries {A : Type} (p : A -> Situation -> Action) :=
    forall a b, (forall s, p a s = p b s) -> a = b.

  (* Coverage in both directions is a separate condition. Under that
     condition, identify precisely what makes both assignments unique. *)
  Theorem unique_pairing_iff :
    (forall f, exists r, corresponds f r) ->
    (forall r, exists f, corresponds f r) ->
    ((forall f, exists! r, corresponds f r) /\
     (forall r, exists! f, corresponds f r) <->
     distinct_entries required /\ distinct_entries rule).
  Proof.
    intros cover grounded. split.
    - intros [roles functions]. split.
      + intros f g E. destruct (cover f) as [r F].
        destruct (functions r) as [u [_ U]].
        transitivity u; [symmetry; exact (U f F)|].
        apply U. intro s. rewrite <- (E s). apply F.
      + intros r t E. destruct (grounded r) as [f R].
        destruct (roles f) as [u [_ U]].
        transitivity u; [symmetry; exact (U r R)|].
        apply U. intro s. rewrite <- (E s). apply R.
    - intros [D F]. split.
      + intro f. destruct (cover f) as [r R]. exists r. split; [exact R|].
        intros t T. apply F. intro s. rewrite <- (R s). apply T.
      + intro r. destruct (grounded r) as [f A]. exists f. split; [exact A|].
        intros g B. apply D. intro s. rewrite (A s). symmetry. apply B.
  Qed.
End Criterion.

Module Quartet.
  (* Only the four performers are counted. Each test asks who should
     enter at a cue. An instrument, a player and a part are distinct. *)
  Inductive Voice := UpperI | UpperII | Middle | Bass.
  Inductive Chair := ViolinI | ViolinII | Violist | Cellist.
  Record Cue := cue { first : bool; second : bool; alto : bool; low : bool }.
  Definition need (v : Voice) : Cue -> bool :=
    match v with UpperI => first | UpperII => second
               | Middle => alto | Bass => low end.
  Definition follow (r : Chair) : Cue -> bool :=
    match r with ViolinI => first | ViolinII => second
               | Violist => alto | Cellist => low end.
  Definition solo (v : Voice) :=
    match v with
    | UpperI => cue true false false false
    | UpperII => cue false true false false
    | Middle => cue false false true false
    | Bass => cue false false false true
    end.

  Theorem four_pairs :
    (forall v, exists! r, corresponds need follow v r) /\
    (forall r, exists! v, corresponds need follow v r).
  Proof.
    assert (C : forall v, exists r, corresponds need follow v r).
    { intros []; [exists ViolinI|exists ViolinII|exists Violist|exists Cellist];
        intro s; reflexivity. }
    assert (G : forall r, exists v, corresponds need follow v r).
    { intros []; [exists UpperI|exists UpperII|exists Middle|exists Bass];
        intro s; reflexivity. }
    apply (proj2 (unique_pairing_iff need follow C G)). split.
    - intros v w E. specialize (E (solo v)).
      destruct v, w; try reflexivity; discriminate.
    - intros r t E.
      pose proof (E (solo UpperI)) as A.
      pose proof (E (solo UpperII)) as B.
      pose proof (E (solo Middle)) as M.
      destruct r, t; try reflexivity; discriminate.
  Qed.

  Example common_entry_does_not_merge_roles :
    let together := cue true true true true in
    follow ViolinI together = follow ViolinII together /\
    ~ corresponds need follow UpperI ViolinII.
  Proof. split; [reflexivity|]. intro H. specialize (H (solo UpperI)). discriminate. Qed.

  (* Use the core candidate filter, granting both violin chairs the
     very same pool of qualified players. *)
  Section Selection.
  Context {Player : Type}.
  Variable violin viola cello : Player -> Prop.
  Definition spec (r : Chair) :=
    match r with
    | ViolinI => mkRoleSpec Player 1 violin (Essential 1)
    | ViolinII => mkRoleSpec Player 2 violin (Essential 1)
    | Violist => mkRoleSpec Player 3 viola (Essential 1)
    | Cellist => mkRoleSpec Player 4 cello (Essential 1)
    end.

  Theorem same_eligibility_different_duties :
      (forall p, rspec_filter _ (spec ViolinI) p <->
                 rspec_filter _ (spec ViolinII) p) /\
      exists s, follow ViolinI s <> follow ViolinII s.
  Proof.
    split; [intro p; reflexivity|].
    exists (solo UpperII). discriminate.
  Qed.
  End Selection.
End Quartet.

(* Revisit the conductor. The previous test kept the identifier and
   minimum count. Its two filters really do admit different candidates.
   This distinguishes the specifications, without settling role identity. *)
Theorem conductor_specs_differ : TwoScenes.base <> TwoScenes.casting.
Proof.
  intro E. apply (proj2 TwoScenes.successful_and_fixed).
  unfold TwoScenes.accepts. rewrite <- E. exact I.
Qed.

Print Assumptions unique_pairing_iff.
Print Assumptions Quartet.four_pairs.
Print Assumptions Quartet.common_entry_does_not_merge_roles.
Print Assumptions Quartet.same_eligibility_different_duties.
Print Assumptions conductor_specs_differ.
