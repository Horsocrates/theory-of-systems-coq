(* Regression checks for the role-first construction. The numeric examples
   reuse the domain >5. An identifier or a free row is not a role key. *)
From Stdlib Require Import Arith Lia.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
Import ConcreteRoles.
Open Scope nat_scope.

Module ExamplePlaces.
  Definition system := mkSystem L2 nat_gt_5_criterion Unbounded UniquePerRole.
  Inductive Role := Principal | Additional.
  Definition rule (r : Role) : RoleSpec nat :=
    match r with
    | Principal => mkRoleSpec nat 0 (fun n => n > 6) (Essential 1)
    | Additional => mkRoleSpec nat 1 (fun _ => True) Optional
    end.
  Definition plan : Plan system.
  Proof.
    refine (make_plan system Role rule _ _).
    - intros [] [] E; try reflexivity; discriminate.
    - intros []; [left|right]; reflexivity.
  Defined.

  (* A numerically valid registry position is not an address in this plan. *)
  Fail Definition invented_slot := occupant plan (empty plan) (2 : nat).

  Example before_selection :
    count plan (empty plan) Principal = 0 /\
    count plan (empty plan) Additional = 0 /\ ~ staffed plan (empty plan).
  Proof. split; [reflexivity|]. split; [reflexivity|]. intro R.
    specialize (R Principal eq_refl). discriminate. Qed.

  Example two_kinds_of_ineligibility :
    ~ eligible plan Additional 0 /\ ~ eligible plan Principal 6.
  Proof. unfold eligible. cbn. lia. Qed.

  Definition first := fill plan (empty plan) Principal 7 eq_refl
    (ltac:(unfold eligible; cbn; lia)).

  (* 8 is eligible but the proof of vacancy cannot be supplied. *)
  Fail Definition overbook := fill plan first Principal 8 eq_refl
    (ltac:(unfold eligible; cbn; lia)).

  Example optional_may_be_vacant :
    staffed plan first /\ count plan first Additional = 0 /\
    count plan first Principal = 1 /\ occupant plan first Principal = Some 7.
  Proof.
    split; [intros [] E; [reflexivity|discriminate]|repeat split].
  Qed.

  Example second_appointment_blocked :
    eligible plan Principal 8 /\ occupant plan first Principal <> None.
  Proof. split; [unfold eligible; cbn; lia|discriminate]. Qed.

  Definition both := fill plan first Additional 9 eq_refl
    (ltac:(unfold eligible; cbn; split; [lia|exact I])).
  Definition released := release plan both Principal.
  Definition replaced := fill plan released Principal 8 (release_at plan both Principal)
    (ltac:(unfold eligible; cbn; lia)).

  Example replacement_preserves_other_slot :
    count plan released Principal = 0 /\ ~ staffed plan released /\
    occupant plan replaced Principal = Some 8 /\
    occupant plan replaced Additional = Some 9 /\ staffed plan replaced.
  Proof.
    split; [reflexivity|]. split.
    - intro R. specialize (R Principal eq_refl). discriminate.
    - split; [reflexivity|]. split; [reflexivity|]. intros [] E; [reflexivity|discriminate].
  Qed.
End ExamplePlaces.

Theorem required_count_is_one : forall L (base : System L) (p : Plan base)
    (r : Key base p) n, rspec_necessity _ (spec base p r) = Essential n -> n = 1.
Proof. intros L S p r n H. destruct (unit_slot S p r) as [E|E]; congruence. Qed.

Print Assumptions ExamplePlaces.before_selection.
Print Assumptions ExamplePlaces.two_kinds_of_ineligibility.
Print Assumptions ExamplePlaces.optional_may_be_vacant.
Print Assumptions ExamplePlaces.second_appointment_blocked.
Print Assumptions ExamplePlaces.replacement_preserves_other_slot.
Print Assumptions required_count_is_one.
Print Assumptions ConcreteRoles.slot_zero_or_one.
Print Assumptions ConcreteRoles.fill_at.
Print Assumptions ConcreteRoles.fill_other.
Print Assumptions ConcreteRoles.release_at.
Print Assumptions ConcreteRoles.release_other.
Print Assumptions ConcreteRoles.essential_has_one.
Print Assumptions check_role_positions_spec.
Print Assumptions unique_role_bearers_iff.
Print Assumptions grounded_unique_bearer.
Print Assumptions concrete_assignments_grounded.
