(* Step 4. A list of candidates and the actual roster have different
   meanings, even if both are stored as StructuredSystem. Registry numbers
   express priority only when the system has specified that order. *)
From Stdlib Require Import List Arith.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
From ToS.foundation Require StructuralPath.
Import ConcreteRoles ListNotations.
Open Scope nat_scope.

Module Assignment.
Section Roster.
  Context {L : Level}.
  Definition serves {base : System L} (p : Plan base) (s : State p)
      (x : ElemOf L base) := exists k, occupant p s k = Some x.

  (* Exact correspondence for a roster of appointed bearers only.
     This condition is intentionally not imposed on a candidate list. *)
  Definition aligned (reg : StructuredSystem L) (p : Plan (ss_base L reg))
      (s : State p) := forall x, element_at reg x <-> serves p s x.

  Lemma serves_fill : forall (base : System L) (p : Plan base) s k x free ok y,
    serves p (fill p s k x free ok) y <-> y = x \/ serves p s y.
  Proof.
    intros base p s k x free ok y. split.
    - intros [t T]. destruct (key_eq p t k) as [->|N].
      + rewrite fill_at in T. left. congruence.
      + rewrite fill_other in T by exact N. right. now exists t.
    - intros [->|[t T]].
      + exists k. apply fill_at.
      + exists t. rewrite fill_other; congruence.
  Qed.

  Theorem aligned_well_formed : forall reg p s,
    aligned reg p s -> ERR_WellFormed L reg.
  Proof.
    intros reg p s A. constructor; [apply ss_L5_valid|].
    intros i x X. destruct (proj1 (A x) (ex_intro _ i X)) as [k K].
    exact (proj1 (qualified p s k x K)).
  Qed.

  (* A second role does not require a second entry for the same person. *)
  Theorem reuse_entry_iff : forall reg p s k x free ok,
    aligned reg p s ->
    (aligned reg p (fill p s k x free ok) <-> element_at reg x).
  Proof.
    intros reg p s k x free ok A. split.
    - intro B. apply (proj2 (B x)). exists k. apply fill_at.
    - intros X y. rewrite serves_fill. split.
      + intro Y. right. now apply (proj1 (A y)).
      + intros [->|Y]; [exact X|now apply (proj2 (A y))].
  Qed.

  (* For a newcomer, insertion and appointment move together. *)
  Theorem insert_and_fill : forall reg p s k x free ok i
      (valid : InsertionValid L reg i x),
    aligned reg p s ->
    aligned (system_update L reg i x valid) p (fill p s k x free ok).
  Proof.
    intros reg p s k x free ok i valid A y. rewrite serves_fill. split.
    - intros [j J]. destruct (Nat.eq_dec j i) as [->|N].
      + rewrite update_element_present in J. left. congruence.
      + rewrite update_preserves_old in J by exact N.
        right. apply (proj1 (A y)). now exists j.
    - intros [->|Y].
      + exists i. apply update_element_present.
      + destruct (proj2 (A y) Y) as [j J]. exists j.
        rewrite update_preserves_old; [exact J|].
        intro E. subst j. pose proof (iv_position_free L reg i x valid) as F.
        unfold position_free in F. congruence.
  Qed.
End Roster.

Section Selection.
  Context {L : Level} (pool : StructuredSystem L) (p : Plan (ss_base L pool)).
  Variable s : State p.
  Variable k : Key _ p.
  Variable allow : ElemOf L (ss_base L pool) -> Prop.
  Variable decide : ElemOf L (ss_base L pool) -> bool.
  Hypothesis exact_test : forall x, decide x = true <-> eligible p k x /\ allow x.

  (* Additional conditions may depend on the other duties. No assumption of
     computability is made for arbitrary plans: the test is supplied. *)
  Theorem chosen_for_free_slot : forall positions i,
    occupant p s k = None ->
    StructuralPath.resolve_role_opt L pool decide positions = Some i ->
    In i positions /\
    (exists x, ss_assignment L pool i = Some x /\ allow x /\
      exists free ok, occupant p (fill p s k x free ok) k = Some x) /\
    (forall j y, In j positions -> ss_assignment L pool j = Some y ->
      eligible p k y -> allow y -> i <= j).
  Proof.
    intros positions i F H.
    destruct (StructuralPath.resolve_role_opt_first L pool decide positions i H)
      as [I [[x [X D]] M]].
    unfold role_candidates in I. apply filter_In in I.
    split; [exact (proj1 I)|]. split.
    - destruct (proj1 (exact_test x) D) as [E A].
      exists x. split; [exact X|]. split; [exact A|].
      exists F, E. apply fill_at.
    - intros j y J Y E A. apply M. unfold role_candidates. apply filter_In.
      split; [exact J|]. rewrite Y. now apply (proj2 (exact_test y)).
  Qed.

  Theorem none_among_listed : forall positions,
    StructuralPath.resolve_role_opt L pool decide positions = None <->
    forall i x, In i positions -> ss_assignment L pool i = Some x ->
      eligible p k x -> ~ allow x.
  Proof.
    intro positions. rewrite StructuralPath.resolve_role_opt_none_iff. split.
    - intros N i x I X E A.
      assert (D : In i (role_candidates L pool decide positions)).
      { unfold role_candidates. apply filter_In. split; [exact I|].
        rewrite X. now apply (proj2 (exact_test x)). }
      rewrite N in D. contradiction.
    - intro N. destruct (role_candidates L pool decide positions) as [|i rest] eqn:C;
        [reflexivity|].
      assert (D : In i (role_candidates L pool decide positions)) by (rewrite C; now left).
      unfold role_candidates in D. apply filter_In in D. destruct D as [I D].
      destruct (ss_assignment L pool i) as [x|] eqn:X; [|discriminate].
      destruct (proj1 (exact_test x) D) as [E A]. exfalso. exact (N i x I X E A).
  Qed.
End Selection.
End Assignment.

Module PlayerCoach.
  (* Fixed pool for two required jobs during one match. Both people can
     coach. Only A can play in goal. We distinguish a constraint on
     holding both jobs from a check on performing them together. *)
  Inductive Person := A | B.
  Inductive Job := Coach | Keeper.
  Definition team := mkSystem L2
    (mkCriterion L2 Person (fun _ => True) L1 L1_lt_L2) (Finite 2) UniquePerRole.
  Definition duties (j : Job) : RoleSpec Person :=
    match j with
    | Coach => mkRoleSpec Person 1 (fun _ => True) (Essential 1)
    | Keeper => mkRoleSpec Person 2 (fun x => x = A) (Essential 1)
    end.
  Definition plan : Plan team.
  Proof.
    refine (make_plan team Job duties _ _).
    - intros [] [] H; try reflexivity; discriminate.
    - intros []; left; reflexivity.
  Defined.
  Definition pool : StructuredSystem L2.
  Proof.
    refine (mkStructuredSystem L2 team
      (fun i => match i with 1 => Some A | 2 => Some B | _ => None end) _).
    intros [|[|[|i]]] [|[|[|j]]] x I J; try discriminate; congruence.
  Defined.

  (* A supplied feasibility condition. No physical location or timing
     is inferred from the names of the two roles. *)
  Definition compatible (from_pitch : bool) (_ : Person) (jobs : Job -> Prop) :=
    jobs Coach -> jobs Keeper -> from_pitch = true.
  Definition possible (from_pitch : bool) (x : Person) :=
    exists s, operational plan s (compatible from_pitch) /\
              occupant plan s Coach = Some x.

  Definition appointed (x : Person) :=
    fill plan (empty plan) Coach x eq_refl (conj I I).
  Definition lineup (x : Person) :=
    fill plan (appointed x) Keeper A eq_refl (conj I eq_refl).

  Example individually_qualified : forall x : Person,
    eligible plan Coach x /\ (eligible plan Keeper x <-> x = A) /\
    occupant plan (appointed x) Coach = Some x /\
    occupant plan (appointed x) Keeper = None.
  Proof. intros x. change ((True /\ True) /\ ((True /\ x = A) <-> x = A) /\
    Some x = Some x /\ @None Person = None). tauto. Qed.

  (* The example's alternative rule: the same person may not hold both
     jobs in this match. This predicate applies even to partial rosters. *)
  Definition separate (s : State plan) :=
    forall x, occupant plan s Coach = Some x -> occupant plan s Keeper <> Some x.
  Definition other (j : Job) := match j with Coach => Keeper | Keeper => Coach end.

  Theorem separated_fill_iff : forall s j x free ok,
    separate (fill plan s j x free ok) <->
    occupant plan s (other j) <> Some x.
  Proof.
    intros s [] x free ok; unfold separate, other.
    - rewrite fill_at, fill_other by discriminate. split.
      + intro H. exact (H x eq_refl).
      + intros N y Y. congruence.
    - rewrite fill_at, fill_other by discriminate. split.
      + intros H E. exact (H x E eq_refl).
      + intros N y Y. congruence.
  Qed.

  (* Use this constructor only when the rules require distinct people. *)
  Definition assign_separate (s : State plan) (j : Job) (x : Person)
      (free : occupant plan s j = None) (ok : eligible plan j x)
      (apart : occupant plan s (other j) <> Some x) :
      { t : State plan | separate t } :=
    exist _ (fill plan s j x free ok)
      (proj2 (separated_fill_iff s j x free ok) apart).

  (* A retains both qualifications. The guard blocks the pair either way. *)
  Definition keeper_first := fill plan (empty plan) Keeper A eq_refl (conj I eq_refl).
  Example exclusion_in_either_order :
    eligible plan Coach A /\ eligible plan Keeper A /\
    separate (appointed A) /\ separate keeper_first /\
    ~ (occupant plan (appointed A) (other Keeper) <> Some A) /\
    ~ (occupant plan keeper_first (other Coach) <> Some A).
  Proof.
    repeat split; try (intro N; exact (N eq_refl)).
    - intros x _ E. discriminate.
    - intros x E. discriminate.
  Qed.

  Definition permitted_lineup :=
    assign_separate (appointed B) Keeper A eq_refl (conj I eq_refl)
      (ltac:(discriminate)).

  (* The old check coincides with this explicit rule on complete rosters
     only in this two-job model with the supplied incompatibility. *)
  Theorem operational_separate_iff : forall s,
    operational plan s (compatible false) <-> staffed plan s /\ separate s.
  Proof.
    intro s. split.
    - intros [ready combine]. split; [exact ready|].
      intros x C K. pose proof (combine x (ex_intro _ Coach C) C K). discriminate.
    - intros [ready D]. split; [exact ready|].
      intros x _ C K. exfalso. exact (D x C K).
  Qed.

  Example filled_is_not_permission :
    staffed plan (lineup A) /\ ~ separate (lineup A) /\
    operational plan (lineup A) (compatible true) /\
    ~ operational plan (lineup A) (compatible false).
  Proof.
    assert (R : staffed plan (lineup A)) by (intros [] _; reflexivity).
    assert (N : ~ separate (lineup A)) by (intro D; exact (D A eq_refl eq_refl)).
    rewrite operational_separate_iff. split; [exact R|]. split; [exact N|].
    split; [split; [exact R|intros x _ C K; reflexivity]|tauto].
  Qed.

  (* This concerns retaining the appointment with this fixed pool. *)
  Theorem completion_iff : forall from_pitch x,
    possible from_pitch x <-> from_pitch = true \/ x = B.
  Proof.
    intros f x. split.
    - intros [s [[ready combine] C]].
      destruct (essential_has_one plan s Keeper ready eq_refl) as [y [K _]].
      assert (Y : y = A) by exact (proj2 (qualified plan s Keeper y K)).
      subst y. destruct x; [left|now right].
      exact (combine A (ex_intro _ Keeper K) C K).
    - intro rule. exists (lineup x). split; [split|reflexivity].
      + intros [] _; reflexivity.
      + intros y _ C K. change (Some x = Some y) in C.
        change (Some A = Some y) in K. destruct rule; congruence.
  Qed.

  Theorem only_separate_lineup : forall s,
    staffed plan s /\ separate s <->
    occupant plan s Coach = Some B /\ occupant plan s Keeper = Some A.
  Proof.
    intro s. split.
    - intros [ready D].
      destruct (essential_has_one plan s Coach ready eq_refl) as [x [C _]].
      destruct (essential_has_one plan s Keeper ready eq_refl) as [y [K _]].
      assert (Y : y = A) by exact (proj2 (qualified plan s Keeper y K)).
      subst y. destruct x; [exfalso; exact (D A C K)|exact (conj C K)].
    - intros [C K]. split.
      + intros [] _; unfold count; [rewrite C|rewrite K]; reflexivity.
      + intros x E F. congruence.
  Qed.

  Definition viable (from_pitch : bool) (x : Person) : bool :=
    match x with A => from_pitch | B => true end.
  Theorem exact_viability : forall f x,
    viable f x = true <-> eligible plan Coach x /\ possible f x.
  Proof.
    intros f x. rewrite completion_iff. pose proof (proj1 (individually_qualified x)).
    destruct x; simpl; intuition congruence.
  Qed.

  (* In the specified selection order A precedes B. The restricted list
     [1] misses the solution even though the pool still contains B. *)
  Example choice_depends_on_rule :
    StructuralPath.resolve_role_opt L2 pool (fun _ => true) [1;2] = Some 1 /\
    ~ possible false A /\ possible false B /\
    StructuralPath.resolve_role_opt L2 pool (viable false) [1;2] = Some 2 /\
    StructuralPath.resolve_role_opt L2 pool (viable false) [1] = None /\
    possible true A /\ possible true B /\
    StructuralPath.resolve_role_opt L2 pool (viable true) [1;2] = Some 1.
  Proof. rewrite !completion_iff. repeat split; try reflexivity; intuition congruence. Qed.
End PlayerCoach.

Print Assumptions Assignment.serves_fill.
Print Assumptions Assignment.aligned_well_formed.
Print Assumptions Assignment.reuse_entry_iff.
Print Assumptions Assignment.insert_and_fill.
Print Assumptions Assignment.chosen_for_free_slot.
Print Assumptions Assignment.none_among_listed.
Print Assumptions PlayerCoach.individually_qualified.
Print Assumptions PlayerCoach.separated_fill_iff.
Print Assumptions PlayerCoach.exclusion_in_either_order.
Print Assumptions PlayerCoach.operational_separate_iff.
Print Assumptions PlayerCoach.filled_is_not_permission.
Print Assumptions PlayerCoach.only_separate_lineup.
Print Assumptions PlayerCoach.completion_iff.
Print Assumptions PlayerCoach.exact_viability.
Print Assumptions PlayerCoach.choice_depends_on_rule.
