(* Independent regression witnesses for the E/R/R audit, 2026-12-13.
   Existing definitions are used unmodified. No imports from the audit directory.
   An accepted record is not a proof of the philosophical interpretation. *)
From Stdlib Require Import List Lia Arith Relations Bool.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
From ToS.foundation Require StructuralPath ERRWellFormedness ERRStratification
  ERRLawsCorrespondence ERRCategory ERRBijections ERRRepresentation
  ERRSystemBridge ERRRankAsymmetry ERRComposition ERRIso.
From ToS.process Require ProcessERRSymmetry.
From ToS Require DomainTypes DomainValidation.
From ToS_Arch Require Architecture_of_Reasoning.
Import ListNotations.
Open Scope nat_scope.

(* 1. A single transaction. Row 4 sets roles 2 and 3. The respective
   bearers are rows 0 and 1. The two readings are inverse predicates.
   Projecting to participants includes DERIVING the relation first.
   Merely deleting the other rows would leave no arrows. *)
Module Transaction.
Import ERRWellFormedness ERRStratification.
Definition sale_table := mkERRSys 5
 (fun i => match i with 0 | 1 => Cat_Element | 2 | 3 => Cat_Role | _ => Cat_Rule end)
 (fun i j => match i,j with 4,2 | 4,3 | 2,0 | 3,1 => true | _,_ => false end).
Definition buys (x y : nat) :=
  errs_references sale_table 4 2 && errs_references sale_table 4 3 &&
  errs_references sale_table 2 x && errs_references sale_table 3 y.
Definition sells (x y : nat) := buys y x.
Definition unlabelled (x y : nat) := buys x y || sells x y.

Lemma sale_descends : stratified sale_table.
Proof.
  intros [|[|[|[|[|i]]]]] [|[|[|[|[|j]]]]] H K R;
    try discriminate R; simpl; repeat constructor.
Qed.

Theorem one_event_two_readings :
  buys 0 1 = true /\ sells 1 0 = true /\ buys 1 0 = false /\
  (forall k, ~ clos_trans nat (ref_rel sale_table) k k) /\
  (forall i j, i < 2 -> j < 2 -> errs_references sale_table i j = false) /\
  (forall i j, i < 2 -> j < 2 -> unlabelled i j = errs_references two_cycle_system i j) /\
  is_well_formed two_cycle_system = true /\ ~ stratified two_cycle_system.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact (stratified_no_reference_cycle _ sale_descends)|].
  split; [intros [|[|i]] [|[|j]] H K; try reflexivity; lia|].
  split; [intros [|[|i]] [|[|j]] H K; try reflexivity; lia|].
  exact (conj two_cycle_well_formed two_cycle_not_stratified).
Qed.

Theorem even_all_checks_need_not_link_rows :
  is_well_formed nat_system = true /\ stratified nat_system /\
  ERRLawsCorrespondence.is_fully_determinate nat_system = true /\
  (forall i j, errs_references nat_system i j = false).
Proof.
  split; [exact nat_well_formed|]. split; [apply no_references_stratified|].
  exact ERRLawsCorrespondence.nat_system_is_fully_determinate_with_no_reference_at_all.
Qed.
End Transaction.

(* 2. A horizontal dependency cycle is not a self-loop. *)
Module DependencyAudit.
Definition pair_loop := [mkDep 0 1 Dep_Horizontal; mkDep 1 0 Dep_Horizontal].
Theorem weak_filter_cases :
  deps_acyclic [] /\ ~ deps_acyclic [mkDep 0 0 Dep_Horizontal] /\
  deps_acyclic [mkDep 0 1 Dep_Horizontal] /\ deps_acyclic pair_loop.
Proof.
  split; [intros [i H]; inversion H|]. split.
  - intro H. apply H. exists 0. left. reflexivity.
  - split.
    + intros [i [H|H]]; inversion H; lia.
    + intros [i [H|[H|H]]]; inversion H; lia.
Qed.

Definition full_pair_loop : ERR_WellFormed_Full.
Proof.
  refine (mkWF4 [mkCategorized 0 Cat_Element; mkCategorized 1 Cat_Element]
             pair_loop _ _ I (proj2 (proj2 (proj2 weak_filter_cases)))).
  - intros x y [<-|[<-|[]]] [<-|[<-|[]]]; auto.
  - intros x [<-|[<-|[]]] _ [y [[<-|[<-|[]]] [_ H]]]; discriminate.
Defined.

Theorem full_accepts_return :
  In (mkDep 0 1 Dep_Horizontal) (wf4_deps full_pair_loop) /\
  In (mkDep 1 0 Dep_Horizontal) (wf4_deps full_pair_loop) /\
  deps_acyclic (wf4_deps full_pair_loop).
Proof. split; [left; reflexivity|]. split; [right; left; reflexivity|apply wf4_cond4]. Qed.

Theorem strong_rejects_every_list : forall d, ~ strongly_acyclic d.
Proof. intros d H. apply (H 0 0). left. reflexivity. Qed.

(* A reference condition for dependencies only: a nonempty horizontal path. *)
Definition edge (d : list Dependency) (i j : nat) :=
  In (mkDep i j Dep_Horizontal) d.
Definition no_positive_return (d : list Dependency) :=
  forall i, ~ clos_trans nat (edge d) i i.
Theorem positive_return_cases :
  no_positive_return [] /\ ~ no_positive_return [mkDep 0 0 Dep_Horizontal] /\
  ~ no_positive_return pair_loop /\ no_positive_return [mkDep 0 1 Dep_Horizontal].
Proof.
  split.
  - assert (forall x y, clos_trans nat (edge []) x y -> False) as P.
    { intros x y C. induction C as [x y H|x y z A IH B J]; [inversion H|assumption]. }
    intros i H. exact (P i i H).
  - split.
    + intro H. apply (H 0). apply t_step. left. reflexivity.
    + split.
      * intro H. apply (H 0). apply t_trans with 1; apply t_step.
        -- left. reflexivity.
        -- right. left. reflexivity.
      * assert (forall x y, clos_trans nat (edge [mkDep 0 1 Dep_Horizontal]) x y ->
                 x < y) as P.
        { intros x y C. induction C as [x y H|x y z A IH B J].
          - destruct H as [H|[]]. inversion H. lia.
          - lia. }
        intros i H. exact (Nat.lt_irrefl i (P i i H)).
Qed.
End DependencyAudit.

(* 3. Exact separation between satisfying a criterion and holding a role. *)
Module BearerAudit.
Definition at_one (n : nat) : StructuredSystem L2.
Proof.
  refine (mkStructuredSystem L2 example_nat_system
      (fun p => match p with 1 => Some n | _ => None end) _).
  intros [|[|p]] [|[|q]] e H G; first [discriminate | reflexivity].
Defined.
Lemma one_L4 : forall n, L4_principle L2 (at_one n).
Proof.
  intros n e1 e2 [[|[|p]] H] [[|[|q]] G] _; try discriminate; simpl in H,G; congruence.
Qed.
Definition complete_zero := mkCompleteSystem L2 (at_one 0) None 0 (one_L4 0).
Definition assigned := mkRoleAssignment L2 (at_one 0) 1 zero_role 0 eq_refl eq_refl.

Theorem complete_with_role_can_fail_criterion :
  L4_grounded L2 (cs_structured L2 complete_zero) [assigned] /\
  ~ ERR_WellFormed L2 (cs_structured L2 complete_zero).
Proof.
  split.
  - split.
    + intros [|[|p]] e H; try discriminate. exists assigned. split; [left|]; reflexivity.
    + intros _. apply (proj1 (check_role_positions_spec _ _ _)). reflexivity.
  - intro H. pose proof (wf_L4 L2 _ H 1 0 eq_refl) as P. change (0 > 5) in P. lia.
Qed.

Theorem criterion_does_not_check_supplied_assignments :
  ERR_WellFormed L2 (at_one 6) /\ ~ L4_grounded L2 (at_one 6) [].
Proof.
  split.
  - constructor; [apply ss_L5_valid|].
    intros [|[|p]] e H; try discriminate. inversion H; subst. change (6 > 5). lia.
  - intros [H _]. destruct (H 1 6 eq_refl) as [ra [[] _]].
Qed.

Theorem default_and_optional_answer :
  role_candidates L2 (at_one 6) (fun _ => true) [1] = [1] /\
  resolve_role L2 (at_one 6) (fun _ => true) [1] 0 = 0 /\
  ss_assignment L2 (at_one 6) 0 = None /\
  StructuralPath.resolve_role_opt L2 (at_one 6) (fun _ => true) [1] = Some 1.
Proof. repeat split. Qed.

Theorem parent_check_orientation :
  role_level_valid L2 (mkRoleInstance L2 example_nat_system L2 0) /\
  role_level_valid L2 (mkRoleInstance L2 example_nat_system L1 0) /\
  ~ role_level_valid L2 (mkRoleInstance L2 example_nat_system L3 0).
Proof. unfold role_level_valid. simpl. intuition discriminate. Qed.

(* The existing update operation, not just a hand-built record, can add 0. *)
Definition vacant_insert : InsertionValid L2 StructuralPath.empty_ss 1 0.
Proof. constructor; [reflexivity|intros q e H; discriminate H]. Defined.

(* Exact preservation condition for the actual membership check in Roles.v.
   No decidability of the criterion or extra axiom is needed. *)
Theorem update_membership_iff :
  forall (L : Level) (S : StructuredSystem L) p (e : ElemType L S)
         (H : InsertionValid L S p e),
    ERR_WellFormed L (system_update L S p e H) <->
    ERR_WellFormed L S /\ crit_predicate L (sys_criterion L (ss_base L S)) e.
Proof.
  intros L S p e H. split.
  - intro W. split.
    + constructor; [apply ss_L5_valid|].
      intros q x A. destruct (Nat.eq_dec q p) as [->|N].
      * pose proof (iv_position_free L S p e H) as F.
        unfold position_free in F. rewrite F in A. discriminate.
      * apply (wf_L4 L _ W q x). rewrite update_preserves_old by exact N. exact A.
    + exact (wf_L4 L _ W p e (update_element_present L S p e H)).
  - intros [W P]. constructor; [apply ss_L5_valid|].
    intros q x A. destruct (Nat.eq_dec q p) as [->|N].
    + rewrite update_element_present in A. injection A as E. subst x. exact P.
    + rewrite update_preserves_old in A by exact N. exact (wf_L4 L S W q x A).
Qed.

Theorem insertion_can_break_membership :
  ERR_WellFormed L2 StructuralPath.empty_ss /\
  ~ ERR_WellFormed L2 (system_update L2 StructuralPath.empty_ss 1 0 vacant_insert).
Proof.
  split.
  - constructor; [apply ss_L5_valid|]. intros p e H. discriminate H.
  - rewrite update_membership_iff. intros [_ P]. change (0 > 5) in P. lia.
Qed.
End BearerAudit.

(* 4. Models with the same informal vocabulary have different obligations. *)
Module OtherModels.
Import ERRCategory ERRRankAsymmetry ERRComposition ERRIso.

Definition unbounded_role := mkERRObj 2 0 (fun _ => 99) (fun _ _ => true).
Theorem interaction_without_a_declared_role :
  eo_size unbounded_role = 2 /\ eo_nroles unbounded_role = 0 /\
  eo_rule unbounded_role 0 1 = true /\ eo_rule unbounded_role 1 0 = true /\
  (forall i, i < eo_size unbounded_role ->
     ~ (eo_role unbounded_role i < eo_nroles unbounded_role)).
Proof. repeat split. simpl. lia. Qed.

Theorem process_model_excludes_it : forall S : ProcessERRSymmetry.ERRSystem,
  ProcessERRSymmetry.err_nroles S = 0 -> ProcessERRSymmetry.err_nsites S = 0.
Proof.
  intros S H.
  destruct (Nat.eq_dec (ProcessERRSymmetry.err_nsites S) 0) as [E|E]; [exact E|].
  pose proof (ProcessERRSymmetry.err_role_valid S 0 ltac:(lia)). lia.
Qed.

Theorem iso_distinct_rules :
  SystemIso BoolEqTrivial BoolEqEquiv /\
  @fs_constitution L2 BoolEqTrivial <> @fs_constitution L2 BoolEqEquiv.
Proof.
  split; [|exact different_rules].
  exists (@ERRComposition.mkERRMorphism L2 BoolEqTrivial BoolEqEquiv
            (fun x => x) (fun x y H => H)),
         (@ERRComposition.mkERRMorphism L2 BoolEqEquiv BoolEqTrivial
            (fun x => x) (fun x y H => H)).
  split; intro x; reflexivity.
Qed.

Theorem bridge_forgets_constraints :
  forall L (C : Criterion L) (b b' : PositionBound) (u u' : UniquenessConstraint),
    ERRSystemBridge.system_to_FS (mkSystem L C b u) =
    ERRSystemBridge.system_to_FS (mkSystem L C b' u').
Proof. reflexivity. Qed.

Theorem grading_is_not_in_the_triple :
  let A := ERRRepresentation.SysA in let B := ERRRepresentation.SysB in
  get_Elements A = get_Elements B /\ get_Roles A = get_Roles B /\
  fs_constitution A = fs_constitution B /\ fs_element_level A <> fs_element_level B.
Proof.
  destruct ERRRepresentation.triple_same as [E [R C]].
  exact (conj E (conj R (conj C ERRRepresentation.grading_differs))).
Qed.

Theorem physics_projection_constant : forall x y,
  ERRBijections.physics_to_err x = ERRBijections.physics_to_err y.
Proof. reflexivity. Qed.

Module AR := Architecture_of_Reasoning.
Theorem purpose_id_independent : forall (c : AR.Constitution) (p q : nat),
  AR.fs_constitution (AR.mkFunctionalSystem c p) =
  AR.fs_constitution (AR.mkFunctionalSystem c q) /\
  AR.fs_purpose (AR.mkFunctionalSystem c p) = p /\
  AR.fs_purpose (AR.mkFunctionalSystem c q) = q.
Proof. repeat split. Qed.
End OtherModels.

(* 5. Historical pipeline only. The one declared rule has identifier 3. *)
Module LegacyD1.
Import DomainTypes DomainValidation.
Definition read_d1 (rid : nat) := mkD1_Output
  [mkERR_Element 1 1 EL_Data; mkERR_Element 2 2 EL_Data]
  [mkERR_Role 1 RT_Given 1; mkERR_Role 2 RT_Unknown 2]
  [mkERR_Rule 3 [1;2] RS_Stated]
  [mkERR_Status 1 ST_Known; mkERR_Status 2 ST_Unknown]
  [mkERR_Dependency 1 2 rid] 1 1.
Theorem rule_number_unread : forall rid, validate_d1_bool (read_d1 rid) = true.
Proof. intros. reflexivity. Qed.
Theorem dependency_cycle_rejected : forall rid,
  is_acyclic_bool [mkERR_Dependency 1 2 rid; mkERR_Dependency 2 1 rid] = false.
Proof. intros. reflexivity. Qed.
End LegacyD1.

Print Assumptions Transaction.sale_descends.
Print Assumptions Transaction.one_event_two_readings.
Print Assumptions Transaction.even_all_checks_need_not_link_rows.
Print Assumptions DependencyAudit.weak_filter_cases.
Print Assumptions DependencyAudit.full_accepts_return.
Print Assumptions DependencyAudit.strong_rejects_every_list.
Print Assumptions DependencyAudit.positive_return_cases.
Print Assumptions BearerAudit.one_L4.
Print Assumptions BearerAudit.complete_with_role_can_fail_criterion.
Print Assumptions BearerAudit.criterion_does_not_check_supplied_assignments.
Print Assumptions BearerAudit.default_and_optional_answer.
Print Assumptions BearerAudit.parent_check_orientation.
Print Assumptions BearerAudit.update_membership_iff.
Print Assumptions BearerAudit.insertion_can_break_membership.
Print Assumptions OtherModels.interaction_without_a_declared_role.
Print Assumptions OtherModels.process_model_excludes_it.
Print Assumptions OtherModels.iso_distinct_rules.
Print Assumptions OtherModels.bridge_forgets_constraints.
Print Assumptions OtherModels.grading_is_not_in_the_triple.
Print Assumptions OtherModels.physics_projection_constant.
Print Assumptions OtherModels.purpose_id_independent.
Print Assumptions LegacyD1.rule_number_unread.
Print Assumptions LegacyD1.dependency_cycle_rejected.
