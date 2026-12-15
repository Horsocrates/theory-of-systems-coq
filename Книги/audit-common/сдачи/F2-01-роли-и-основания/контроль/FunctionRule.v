(* AUDIT, step 2. Given the result required of an ensemble and a chosen
   way of coordinating it, derive admissible directions and the extra
   condition on candidates. The original requirements remain in force. *)
From Stdlib Require Import List.
From ToS Require Import TheoryOfSystems_Core_ERR.
Require Import Response Conducting.
Import ListNotations.

Section FunctionRule.
  Context {Event Music Sign Candidate : Type}.
  Variable legal : list Event -> Event -> Prop.
  Variable playable : list Event -> Music -> Prop.
  Variable required : list Event -> Event -> Music -> Prop.
  Variable meaning : Sign -> Music.
  Variable direct : Candidate -> list Event -> Event -> Sign.
  Variable base : RoleSpec Candidate.

  Definition allowed h x s :=
    playable h (meaning s) /\ required h x (meaning s).

  Definition for_performance : RoleSpec Candidate :=
    mkRoleSpec Candidate (rspec_id _ base)
      (fun c => rspec_filter _ base c /\
        forall h x, legal h x -> allowed h x (direct c h x))
      (rspec_necessity _ base).

  Theorem same_slot_and_necessity :
    rspec_id _ for_performance = rspec_id _ base /\
    rspec_necessity _ for_performance = rspec_necessity _ base.
  Proof. split; reflexivity. Qed.

  Theorem extra_requirement_exact :
    forall c heard, ensemble_agrees legal meaning (direct c) heard ->
    (rspec_filter _ for_performance c <->
     rspec_filter _ base c /\ follows legal playable required heard).
  Proof.
    intros c heard A.
    rewrite (under_faithful_execution legal playable required meaning
               (direct c) heard A). reflexivity.
  Qed.
End FunctionRule.

Module TwoScenes.
  Import Interpretation.
  (* Each candidate is represented solely by the directions given in
     this exercise. All have passed the prior screening by assumption. *)
  Definition Style := list Event -> Event -> Sign.
  Definition base := mkRoleSpec Style 0 (fun _ => True) (Essential 1).
  Definition casting := for_performance scene available fit meaning
                          (fun s : Style => s) base.
  Definition accepts := rspec_filter _ casting.
  Definition inverted (h : list Event) (x : Event) :=
    match interpret h x with Lift => Lower | Lower => Lift end.

  Theorem exact_two_scene_test : forall s,
    accepts s <-> s [Attack] Check = Lift /\ s [Escape] Check = Lower.
  Proof.
    intro s. split.
    - intros [_ D].
      destruct (D [Attack] Check (conj (or_introl eq_refl) eq_refl)) as [_ A].
      destruct (D [Escape] Check (conj (or_intror eq_refl) eq_refl)) as [_ B].
      simpl in A, B. split.
      + destruct (s [Attack] Check); [reflexivity|discriminate A].
      + destruct (s [Escape] Check); [discriminate B|reflexivity].
    - intros [A B]. split; [exact I|].
      intros h x [[H|H] X]; subst h; subst x; unfold allowed.
      + rewrite A. exact (conj I eq_refl).
      + rewrite B. exact (conj I eq_refl).
  Qed.

  Example successful_and_fixed : accepts interpret /\ ~ accepts fixed.
  Proof. rewrite !exact_two_scene_test. unfold interpret, fixed. intuition discriminate. Qed.

  Example distinguishing_alone_is_insufficient :
    inverted [Attack] Check <> inverted [Escape] Check /\ ~ accepts inverted.
  Proof. rewrite exact_two_scene_test. unfold inverted, interpret. intuition discriminate. Qed.
End TwoScenes.

Print Assumptions same_slot_and_necessity.
Print Assumptions extra_requirement_exact.
Print Assumptions TwoScenes.exact_two_scene_test.
Print Assumptions TwoScenes.successful_and_fixed.
Print Assumptions TwoScenes.distinguishing_alone_is_insufficient.
