(* AUDIT, step 2. The conductor already directs this ensemble.
   The staging determines what the music should express. The orchestra's
   own convention determines what each direction asks the players to do. *)
From Stdlib Require Import List.
Require Import Response.
Import ListNotations.

Section Direction.
  Context {Event Sign Music : Type}.
  Variable legal : list Event -> Event -> Prop.
  Variable playable : list Event -> Music -> Prop.
  Variable sync : list Event -> Event -> Music -> Prop.
  Variable meaning : Sign -> Music.

  (* Only the conductor interprets the game in this arrangement. *)
  Definition conductor_task (direct : list Event -> Event -> Sign) :=
    forall h x, legal h x ->
      let requested := meaning (direct h x) in
      playable h requested /\ sync h x requested.

  Definition ensemble_agrees (direct : list Event -> Event -> Sign)
      (heard : list Event -> Event -> Music) :=
    forall h x, legal h x -> heard h x = meaning (direct h x).

  (* Perfectly following the conductor leaves a separate obligation. *)
  Theorem under_faithful_execution : forall direct heard,
    ensemble_agrees direct heard ->
    (follows legal playable sync heard <-> conductor_task direct).
  Proof.
    intros direct heard A. split.
    - intros F h x L. simpl. rewrite <- (A h x L). exact (proj2 (F h x L)).
    - intros D h x L. unfold joint. rewrite (A h x L). exact (conj L (D h x L)).
  Qed.

  (* Even the same event can require distinct directions in two histories
     if the ensemble uses a stable convention and no response fits both. *)
  Theorem context_requires_distinct_directions :
    forall direct, conductor_task direct ->
    forall h k x, legal h x -> legal k x ->
    (forall m, playable h m -> sync h x m -> playable k m -> sync k x m -> False) ->
    direct h x <> direct k x.
  Proof.
    intros direct D h k x H K separate E.
    destruct (D h x H) as [P S]. destruct (D k x K) as [Q T].
    rewrite E in P, S. exact (separate _ P S Q T).
  Qed.
End Direction.

Module Interpretation.
  (* Stage directions for a test only. A check may intensify the attack
     or give the defending side relief. These are dramatic readings. *)
  Inductive Event := Attack | Escape | Check.
  Inductive Sign := Lift | Lower.
  Inductive Music := Swell | Ease.
  Definition scene (h : list Event) (x : Event) :=
    (h = [Attack] \/ h = [Escape]) /\ x = Check.
  Definition available (_ : list Event) (_ : Music) := True.
  Definition fit (h : list Event) (_ : Event) (m : Music) :=
    match h with [Attack] => m = Swell | _ => m = Ease end.
  Definition meaning (s : Sign) :=
    match s with Lift => Swell | Lower => Ease end.
  Definition perform (direct : list Event -> Event -> Sign) h x :=
    meaning (direct h x).
  Definition interpret (h : list Event) (_ : Event) :=
    match h with [Attack] => Lift | _ => Lower end.
  Definition fixed (_ : list Event) (_ : Event) := Lift.

  Example fixed_direction_misses_the_game :
    ensemble_agrees scene meaning fixed (perform fixed) /\
    ~ follows scene available fit (perform fixed).
  Proof.
    split; [intros h x L; reflexivity|]. intro F.
    destruct (F [Escape] Check (conj (or_intror eq_refl) eq_refl)) as [_ [_ E]].
    discriminate E.
  Qed.

  Example same_ensemble_can_follow_the_game :
    conductor_task scene available fit meaning interpret /\
    follows scene available fit (perform interpret).
  Proof.
    assert (D : conductor_task scene available fit meaning interpret).
    { intros h x [[H|H] _]; subst h; split; [exact I|reflexivity|exact I|reflexivity]. }
    split; [exact D|].
    apply (proj2 (under_faithful_execution scene available fit meaning
                   interpret (perform interpret) (fun _ _ _ => eq_refl))). exact D.
  Qed.

  Example the_check_alone_is_insufficient :
    forall f : Event -> Sign,
      ~ conductor_task scene available fit meaning (fun _ x => f x).
  Proof.
    intros f D.
    apply (context_requires_distinct_directions scene available fit meaning
           (fun _ x => f x) D [Attack] [Escape] Check
           (conj (or_introl eq_refl) eq_refl) (conj (or_intror eq_refl) eq_refl)).
    - intros m _ A _ B. simpl in A, B. congruence.
    - reflexivity.
  Qed.
End Interpretation.

Print Assumptions under_faithful_execution.
Print Assumptions context_requires_distinct_directions.
Print Assumptions Interpretation.fixed_direction_misses_the_game.
Print Assumptions Interpretation.same_ensemble_can_follow_the_game.
Print Assumptions Interpretation.the_check_alone_is_insufficient.
