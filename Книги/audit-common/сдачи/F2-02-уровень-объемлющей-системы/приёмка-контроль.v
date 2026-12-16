(* Контроль приёмки F2-02, написан независимо от сдачи *)
From Stdlib Require Import Lia PeanoNat.
From ToS Require Import TheoryOfSystems_Core_ERR Roles.
Definition old_check (L : Level) (ri : RoleInstance L) : Prop :=
  ri_parent_level L ri << L \/ ri_parent_level L ri = L.
Lemma means_higher L ri : role_level_valid L ri = (L << ri_parent_level L ri).
Proof. reflexivity. Qed.
Lemma tri : forall a b : Level, a << b \/ a = b \/ b << a.
Proof.
  induction a as [|a IH]; destruct b as [|b].
  - right; left; reflexivity.
  - left. clear. induction b as [|b IHb]; [left; reflexivity | right; exact IHb].
  - right; right. clear. induction a as [|a IHa]; [left; reflexivity | right; exact IHa].
  - assert (S1 : forall x y, x << y -> LS x << LS y).
    { intros x y. induction y as [|y IHy]; intro H; [destruct H|].
      destruct H as [->|H]; [left; reflexivity | right; exact (IHy H)]. }
    destruct (IH b) as [H|[H|H]]; [left; auto | right; left; congruence | right; right; auto].
Qed.
(* новое условие выполнено ровно там, где прежнее нарушено *)
Theorem new_is_complement L ri : role_level_valid L ri <-> ~ old_check L ri.
Proof.
  unfold role_level_valid, old_check. split.
  - intros H [K|K].
    + exact (level_lt_irrefl _ (level_lt_trans _ _ _ H K)).
    + rewrite K in H. exact (level_lt_irrefl _ H).
  - intro N. destruct (tri L (ri_parent_level L ri)) as [H|[H|H]]; [exact H| |].
    + exfalso; apply N; right; symmetry; exact H.
    + exfalso; apply N; left; exact H.
Qed.
(* направление согласовано с ядром: критерий системы стоит ниже её самой *)
Theorem agrees_with_P2 M (P : System M) s k :
  role_level_valid (crit_level_witness M (sys_criterion M P))
    (mkRoleInstance (crit_level_witness M (sys_criterion M P)) s M k).
Proof. exact (crit_level_valid M (sys_criterion M P)). Qed.
Theorem agrees_with_FS M (F : FunctionalSystem M) (e : @fs_domain M F) s k :
  role_level_valid (@fs_element_level M F e) (mkRoleInstance (@fs_element_level M F e) s M k).
Proof. exact (@fs_level_valid M F e). Qed.
(* объемлющая объемлющей — тоже объемлющая по уровню *)
Theorem nested L M (a : RoleInstance L) (b : RoleInstance M) :
  ri_parent_level L a = M -> role_level_valid L a -> role_level_valid M b ->
  role_level_valid L (mkRoleInstance L (ri_system L a) (ri_parent_level M b) 0).
Proof. intros <- H K. exact (level_lt_trans _ _ _ H K). Qed.
Theorem not_own_parent L s k : ~ role_level_valid L (mkRoleInstance L s L k).
Proof. exact (level_lt_irrefl L). Qed.
Print Assumptions new_is_complement. Print Assumptions agrees_with_P2.
Print Assumptions agrees_with_FS. Print Assumptions nested. Print Assumptions not_own_parent.
