(* Audit, step 3. One candidate, two duties. Each duty occupies one
   indivisible tick. An execution window starts at 0. The capacity resets
   each tick; neither duty has a dependency or a separate release time.
   Compatibility is an independent premise about this pair of actions. *)
From Stdlib Require Import Arith Lia List.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
Import ListNotations.
Open Scope nat_scope.

Module JointCapacityTest.
Record Duty := work { role_id : nat; demand : nat }.
Record Carrier := carrier {
  capacity : nat;
  capable : Duty -> Prop;
  compatible : Duty -> Duty -> Prop
}.

Definition role (a : Duty) : RoleSpec Carrier :=
  mkRoleSpec Carrier (role_id a)
    (fun e => capable e a /\ demand a <= capacity e) (Essential 1).
Definition fits e a := rspec_filter Carrier (role a) e.

Definition load (a : Duty) (start t : nat) :=
  if Nat.eqb t start then demand a else 0.
Definition feasible e a b i j :=
  capable e a /\ capable e b /\
  (forall t, load a i t + load b j t <= capacity e) /\
  (i = j -> compatible e a b).
Definition simultaneous e a b := exists t, feasible e a b t t.
Definition in_window e a b n :=
  exists i j, i < n /\ j < n /\ feasible e a b i j.

Theorem schedule_iff : forall e a b i j,
  feasible e a b i j <->
    fits e a /\ fits e b /\
    (i = j -> demand a + demand b <= capacity e /\ compatible e a b).
Proof.
  intros e a b i j. unfold fits, role. simpl. split.
  - intros [A [B [L C]]].
    pose proof (L i) as X. pose proof (L j) as Y.
    unfold load in X,Y. rewrite Nat.eqb_refl in X,Y.
    split; [split; [exact A|lia]|]. split; [split; [exact B|lia]|].
    intro E. subst j. rewrite Nat.eqb_refl in X. exact (conj X (C eq_refl)).
  - intros [[A X] [[B Y] C]]. split; [exact A|]. split; [exact B|]. split.
    + intro t. unfold load.
      destruct (Nat.eqb_spec t i), (Nat.eqb_spec t j); lia.
    + intro E. exact (proj2 (C E)).
Qed.

Theorem simultaneous_iff : forall e a b,
  simultaneous e a b <->
    fits e a /\ fits e b /\ demand a + demand b <= capacity e /\ compatible e a b.
Proof.
  intros e a b. split.
  - intros [t H]. apply schedule_iff in H. destruct H as [A [B C]].
    exact (conj A (conj B (C eq_refl))).
  - intros [A [B C]]. exists 0. apply schedule_iff. exact (conj A (conj B (fun _ => C))).
Qed.

Theorem window_iff : forall e a b n,
  in_window e a b n <->
    0 < n /\ fits e a /\ fits e b /\ (2 <= n \/ simultaneous e a b).
Proof.
  intros e a b n. split.
  - intros [i [j [I [J H]]]].
    destruct (proj1 (schedule_iff _ _ _ _ _) H) as [A [B _]].
    split; [lia|]. split; [exact A|]. split; [exact B|].
    destruct (Nat.eq_dec i j) as [E|N]; [right; subst j; exists i; exact H|left; lia].
  - intros [N [A [B [W|T]]]].
    + exists 0,1. split; [lia|]. split; [lia|]. apply schedule_iff.
      split; [exact A|]. split; [exact B|]. discriminate.
    + exists 0,0. split; [lia|]. split; [lia|]. apply schedule_iff.
      apply simultaneous_iff in T. exact (conj A (conj B (fun _ => proj2 (proj2 T)))).
Qed.

(* Abstract computer with k execution units. 'independent' records
   whether both actions are permitted to proceed together, e.g. whether
   they avoid competing for exclusive use of a peripheral. *)
Definition computer (k : nat) (independent : Prop) :=
  carrier k (fun _ => True) (fun _ _ => independent).
Definition audio := work 0 1.
Definition display := work 1 1.

Example separate_fits_do_not_suffice :
  let e := computer 1 True in
  rspec_id _ (role audio) <> rspec_id _ (role display) /\
  fits e audio /\ fits e display /\
  in_window e audio display 2 /\ ~ in_window e audio display 1 /\
  ~ simultaneous e audio display.
Proof.
  cbv zeta. rewrite !window_iff, simultaneous_iff.
  unfold fits, role, audio, display, computer. simpl. intuition lia.
Qed.

Example one_machine_can_do_both :
  simultaneous (computer 2 True) audio display.
Proof. apply simultaneous_iff. unfold fits, role. simpl. intuition lia. Qed.

Example exclusive_access_still_matters : forall k, 2 <= k ->
  in_window (computer k False) audio display 2 /\
  ~ simultaneous (computer k False) audio display.
Proof.
  intros k K. rewrite window_iff, simultaneous_iff.
  unfold fits, role. simpl. intuition lia.
Qed.

(* Legacy position-based comparison. Both rows refer to one carrier
   position. The construction from role keys is tested separately below. *)
Definition station (e : Carrier) : StructuredSystem L2.
Proof.
  refine (mkStructuredSystem L2
    (mkSystem L2 (mkCriterion L2 Carrier (fun c => 0 < capacity c) L1 L1_lt_L2)
      (Finite 1) UniquePerRole)
    (fun p => match p with 0 => Some e | _ => None end) _).
  intros [|p] [|q] x A B; try discriminate; reflexivity.
Defined.

Definition both_assigned (e : Carrier) :=
  let s := station e in
  sys_uniqueness L2 (ss_base L2 s) = UniquePerRole /\
  exists x y : RoleAssignment L2 s,
    concrete_assignments L2 s [x; y] /\
    ra_position L2 s x = 0 /\ ra_position L2 s y = 0 /\
    ra_element L2 s x = e /\ ra_element L2 s y = e /\
    ra_role L2 s x = role audio /\ ra_role L2 s y = role display /\
    assignment_role_id L2 s x <> assignment_role_id L2 s y.

Theorem two_appointments_iff : forall e,
  both_assigned e <-> fits e audio /\ fits e display.
Proof.
  intro e. split.
  - intros [_ [x [y [_ [_ [_ [X [Y [A [B _]]]]]]]]]].
    split; unfold fits.
    + rewrite <- X, <- A. exact (ra_satisfies L2 (station e) x).
    + rewrite <- Y, <- B. exact (ra_satisfies L2 (station e) y).
  - intros [A B]. split; [reflexivity|].
    exists (mkRoleAssignment L2 (station e) 0 (role audio) e eq_refl A),
           (mkRoleAssignment L2 (station e) 0 (role display) e eq_refl B).
    split; [|repeat split; discriminate]. split.
    + constructor; [apply ss_L5_valid|].
      intros [|p] c E; try discriminate. change (Some e = Some c) in E.
      injection E as E. subst c. exact (proj2 A).
    + split.
      * intros [|p] c E; try discriminate.
        exists (mkRoleAssignment L2 (station e) 0 (role audio) e eq_refl A).
        split; [left|]; reflexivity.
      * apply (proj1 (check_role_positions_spec L2 _ _)). reflexivity.
Qed.

Example assignments_with_and_without_concurrency :
  (both_assigned (computer 1 True) /\ ~ simultaneous (computer 1 True) audio display) /\
  (both_assigned (computer 2 True) /\ simultaneous (computer 2 True) audio display).
Proof.
  rewrite !two_appointments_iff. split.
  - destruct separate_fits_do_not_suffice as [_ [A [B [_ [_ N]]]]]. exact (conj (conj A B) N).
  - pose proof one_machine_can_do_both as S.
    destruct (proj1 (simultaneous_iff _ _ _) S) as [A [B _]]. exact (conj (conj A B) S).
Qed.

Module DeclaredSlots.
Import ConcreteRoles.

(* Each declared role creates one slot, even when the same machine is
   later chosen for both. No positions or assignment rows are supplied. *)
Inductive Channel := Audio | Display.
Definition installation :=
  mkSystem L2 (mkCriterion L2 Carrier (fun e => 0 < capacity e) L1 L1_lt_L2)
    (Finite 2) UniquePerRole.
Definition channels : Plan installation.
Proof.
  refine (make_plan installation Channel
    (fun r => match r with Audio => role audio | Display => role display end) _ _).
  - intros [] [] E; try reflexivity; discriminate.
  - intros []; left; reflexivity.
Defined.

Definition assign_both (e : Carrier) (A : eligible channels Audio e)
    (D : eligible channels Display e) : State channels :=
  let first := fill channels (empty channels) Audio e eq_refl A in
  fill channels first Display e
    (fill_other channels (empty channels) Audio e eq_refl A Display
      (ltac:(discriminate))) D.

Theorem two_filled_slots_one_carrier : forall e A D,
  let s := assign_both e A D in
  staffed channels s /\
  forall r : Channel, count channels s r = 1 /\ occupant channels s r = Some e.
Proof.
  intros e A D s. split.
  - intros [] _; reflexivity.
  - intros []; split; reflexivity.
Qed.

(* Qualification for each slot was proved at fill time. The additional
   condition applies to a carrier precisely when it holds both roles. *)
Definition can_combine (e : Carrier) (held : Channel -> Prop) :=
  held Audio -> held Display -> simultaneous e audio display.

Theorem shared_operational_iff : forall e A D,
  operational channels (assign_both e A D) can_combine <->
  simultaneous e audio display.
Proof.
  intros e A D. destruct (two_filled_slots_one_carrier e A D) as [F H].
  split.
  - intros [_ run]. apply (run e).
    + exists Audio. exact (proj2 (H Audio)).
    + exact (proj2 (H Audio)).
    + exact (proj2 (H Display)).
  - intro T. split; [exact F|]. intros c [r R].
    rewrite (proj2 (H r)) in R. injection R as E. subst c. intros _ _. exact T.
Qed.

Definition equipped (k : nat) (positive : 1 <= k) :=
  assign_both (computer k True)
    (conj positive (conj I positive)) (conj positive (conj I positive)).

Example staffed_but_only_stronger_is_operational :
  let weak := equipped 1 (le_n 1) in
  let strong := equipped 2 (le_S 1 1 (le_n 1)) in
  staffed channels weak /\ ~ operational channels weak can_combine /\
  staffed channels strong /\ operational channels strong can_combine.
Proof.
  cbv zeta. unfold equipped. rewrite !shared_operational_iff.
  split; [apply (proj1 (two_filled_slots_one_carrier _ _ _))|]. split.
  - destruct separate_fits_do_not_suffice as [_ [_ [_ [_ [_ N]]]]]. exact N.
  - split; [apply (proj1 (two_filled_slots_one_carrier _ _ _))|exact one_machine_can_do_both].
Qed.
End DeclaredSlots.
End JointCapacityTest.

Print Assumptions JointCapacityTest.schedule_iff.
Print Assumptions JointCapacityTest.simultaneous_iff.
Print Assumptions JointCapacityTest.window_iff.
Print Assumptions JointCapacityTest.separate_fits_do_not_suffice.
Print Assumptions JointCapacityTest.one_machine_can_do_both.
Print Assumptions JointCapacityTest.exclusive_access_still_matters.
Print Assumptions JointCapacityTest.two_appointments_iff.
Print Assumptions JointCapacityTest.assignments_with_and_without_concurrency.
Print Assumptions JointCapacityTest.DeclaredSlots.two_filled_slots_one_carrier.
Print Assumptions JointCapacityTest.DeclaredSlots.shared_operational_iff.
Print Assumptions JointCapacityTest.DeclaredSlots.staffed_but_only_stronger_is_operational.
