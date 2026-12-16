(* F2-02. Контроль на версии Roles.v после замены из было-стало.txt.
   coqc -q -Q src ToS ParentLevel.v
   coqchk -silent -Q src ToS -norec ParentLevel
   В RoleInstance указаны носитель, уровень объемлющей системы
   и номер роли. Назначение в конкретной системе проверяем отдельно. *)
From Stdlib Require Import Lia PeanoNat.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.

Module ParentLevel.
  Lemma below_of_depth a b :
    (level_depth a < level_depth b)%nat -> a << b.
  Proof.
    assert (inj : forall x y, level_depth x = level_depth y -> x = y).
    { induction x as [|x IH]; intros [|y] E; simpl in E.
      - reflexivity.
      - destruct y; simpl in E; discriminate.
      - destruct x; simpl in E; discriminate.
      - f_equal. apply IH. lia. }
    induction b as [|b IH].
    - intro D. destruct a as [|[|a]]; simpl in D; lia.
    - intro D. simpl in D. destruct (Nat.eq_dec (level_depth a) (level_depth b)).
      + left. now apply inj.
      + right. apply IH. lia.
  Qed.

  Theorem one_or_more L (ri : RoleInstance L) :
    role_level_valid L ri <->
    (level_depth L + 1 <= level_depth (ri_parent_level L ri))%nat.
  Proof.
    unfold role_level_valid. split.
    - intro H. apply level_lt_depth in H. lia.
    - intro H. apply below_of_depth. lia.
  Qed.

  Theorem next_level L (s : System L) k :
    role_level_valid L (mkRoleInstance L s (LS L) k).
  Proof. left; reflexivity. Qed.

  Theorem two_levels L (s : System L) k :
    role_level_valid L (mkRoleInstance L s (LS (LS L)) k).
  Proof. right; left; reflexivity. Qed.

  Theorem equal_or_lower_excluded L (r : RoleInstance L) :
    ri_parent_level L r = L \/ ri_parent_level L r << L ->
    ~ role_level_valid L r.
  Proof.
    intros [E|D] H; apply one_or_more in H.
    - rewrite E in H. lia.
    - apply level_lt_depth in D. lia.
  Qed.

  Example four_cases :
    role_level_valid L2 (mkRoleInstance L2 example_nat_system L3 1) /\
    role_level_valid L2 (mkRoleInstance L2 example_nat_system L4_level 1) /\
    ~ role_level_valid L2 (mkRoleInstance L2 example_nat_system L2 1) /\
    ~ role_level_valid L2 (mkRoleInstance L2 example_nat_system L1 1).
  Proof.
    split; [apply next_level|]. split; [apply two_levels|]. split.
    - apply equal_or_lower_excluded. left; reflexivity.
    - apply equal_or_lower_excluded. right; exact L1_lt_L2.
  Qed.

  (* Два состояния одного плана. Различаются назначения на место,
     а поля записи, которую проверяем, сохраняются. *)
  Import ConcreteRoles.
  Inductive Office := A | B.
  Definition system_of o := match o with
    | A => example_nat_system
    | B => mkSystem L2 nat_gt_5_criterion Unbounded UniquePerRole
    end.
  Definition parent := mkSystem L3
    (mkCriterion L3 Office (fun _ => True) L2 L2_lt_L3) Unbounded UniquePerRole.
  Inductive Job := KeepTable.
  Definition plan : Plan parent.
  Proof.
    refine (@make_plan L3 parent Job
      (fun _ => mkRoleSpec Office 1 (fun _ => True) (Essential 1)) _ _).
    - intros [] []; reflexivity.
    - intros []; left; reflexivity.
  Defined.
  Definition appoint (o : Office) : State plan.
  Proof.
    refine (@make_state _ _ plan (fun _ => Some o) _).
    intros k x E. split; exact I.
  Defined.
  Definition ri := mkRoleInstance L2 (system_of A) L3
    (rspec_id _ (@spec L3 parent plan KeepTable)).
  Definition placed (st : State plan) :=
    exists o, occupant plan st KeepTable = Some o /\ system_of o = ri_system L2 ri.

  Theorem valid_level_different_assignments :
    role_level_valid L2 ri /\
    staffed plan (appoint A) /\ staffed plan (appoint B) /\
    placed (appoint A) /\ ~ placed (appoint B).
  Proof.
    split; [apply next_level|]. split; [intros k _; reflexivity|].
    split; [intros k _; reflexivity|]. split.
    - exists A. split; reflexivity.
    - intros [[] [E F]]; discriminate.
  Qed.

  Theorem level_check_cannot_identify_occupant :
    ~ (forall st, staffed plan st -> role_level_valid L2 ri -> placed st).
  Proof.
    destruct valid_level_different_assignments as [V [_ [S [_ N]]]].
    intro H. exact (N (H _ S V)).
  Qed.
End ParentLevel.

Print Assumptions ParentLevel.below_of_depth.
Print Assumptions ParentLevel.one_or_more.
Print Assumptions ParentLevel.next_level.
Print Assumptions ParentLevel.two_levels.
Print Assumptions ParentLevel.equal_or_lower_excluded.
Print Assumptions ParentLevel.four_cases.
Print Assumptions ParentLevel.valid_level_different_assignments.
Print Assumptions ParentLevel.level_check_cannot_identify_occupant.
