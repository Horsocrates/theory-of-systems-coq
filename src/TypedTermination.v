(** * TypedTermination.v — Every well-typed program of ToS-Lang ends

    Elements: expressions, values, closed expressions
    Roles:    the type as the part an expression plays; RV -- what a value of a type has to do
    Rules:    step; multi_step; the fuel of eval_fuel

    well_typed_terminates  for a closed well-typed e there is an amount of fuel after which the result of
                           eval_fuel no longer changes, and the result is a value or an expected stop;
    omega_runs_forever     without types the run may go on for ever; omega_has_no_type.

    STATUS: 22 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat List Lia.
From ToS Require Import Expressions Reduction Typing_Expr SubjectReduction Progress TypeSafety.
Import ListNotations.

(* ---------------------------------------------------------------- closed terms *)
Lemma typed_shift_id : forall G e T, expr_has_type G e T ->
  forall c, length G <= c -> shift c e = e.
Proof.
  induction 1; intros c Hc; simpl; try reflexivity;
    try (rewrite IHexpr_has_type by assumption; reflexivity);
    try (rewrite IHexpr_has_type1, IHexpr_has_type2 by assumption; reflexivity).
  - assert (x < length Gamma) by (apply nth_error_Some; congruence).
    destruct (Nat.ltb_spec x c); [reflexivity | lia].
  - rewrite IHexpr_has_type; [reflexivity | simpl; lia].
Qed.

Lemma typed_subst_id : forall G e T, expr_has_type G e T ->
  forall k s, length G <= k -> subst k s e = e.
Proof.
  induction 1; intros k s Hk; simpl; try reflexivity;
    try (rewrite IHexpr_has_type by assumption; reflexivity);
    try (rewrite IHexpr_has_type1, IHexpr_has_type2 by assumption; reflexivity).
  - assert (x < length Gamma) by (apply nth_error_Some; congruence).
    destruct (Nat.eqb_spec x k); [lia |]. destruct (Nat.ltb_spec k x); [lia | reflexivity].
  - rewrite IHexpr_has_type; [reflexivity | simpl; lia].
Qed.

Lemma typed_extend : forall G e T, expr_has_type G e T ->
  forall D, expr_has_type (G ++ D) e T.
Proof.
  induction 1; intro D; try (econstructor; eauto; fail).
  apply T_Var. rewrite nth_error_app1; [assumption |]. apply nth_error_Some. congruence.
Qed.

(* ---------------------------------------------------------------- closing substitution *)
(* the variables k, k+1, ... are replaced by the closed values vs *)
Fixpoint close (k : nat) (vs : list Expr) (e : Expr) : Expr :=
  match e with
  | EVar n => if n <? k then EVar n else nth (n - k) vs (EVar n)
  | EConst n => EConst n
  | ESystem l => ESystem l
  | EElem a => EElem (close k vs a)
  | EApp a b => EApp (close k vs a) (close k vs b)
  | ELam a => ELam (close (S k) vs a)
  | EPair a b => EPair (close k vs a) (close k vs b)
  | EFst a => EFst (close k vs a)
  | ESnd a => ESnd (close k vs a)
  | EObserve a n => EObserve (close k vs a) n
  | EResolve a => EResolve (close k vs a)
  | ELayerProject a b => ELayerProject (close k vs a) (close k vs b)
  end.

Definition closed_typed (T : Ty) (v : Expr) : Prop := expr_has_type [] v T.

Lemma close_typed : forall G e T, expr_has_type G e T ->
  forall D vs Ts, G = D ++ Ts -> Forall2 closed_typed Ts vs ->
  expr_has_type D (close (length D) vs e) T.
Proof.
  induction 1; intros D vs Ts E Hvs; subst; simpl; try (econstructor; eauto; fail).
  - destruct (Nat.ltb_spec x (length D)) as [Hlt | Hge].
    + apply T_Var. rewrite nth_error_app1 in H by exact Hlt. exact H.
    + rewrite nth_error_app2 in H by exact Hge.
      assert (G : forall n T, nth_error Ts n = Some T -> expr_has_type D (nth n vs (EVar x)) T).
      { clear -Hvs. induction Hvs as [| T0 v Ts vs Hv Hvs IH]; intros [| n] T H; simpl in *;
          try discriminate.
        - injection H as <-. exact (typed_extend [] v T0 Hv D).
        - apply IH. exact H. }
      apply G. exact H.
  - apply T_Lam. apply (IHexpr_has_type (T1 :: D) vs Ts); [reflexivity | exact Hvs].
Qed.

Lemma subst_close : forall G e T, expr_has_type G e T ->
  forall k a vs Ts A, closed_typed A a -> Forall2 closed_typed Ts vs ->
  length G = k + S (length vs) ->
  subst k a (close (S k) vs e) = close k (a :: vs) e.
Proof.
  induction 1; intros k a0 vs Ts A Ha Hvs HG; simpl; try reflexivity;
    try (erewrite IHexpr_has_type by eassumption; reflexivity);
    try (erewrite IHexpr_has_type1, IHexpr_has_type2 by eassumption; reflexivity).
  - assert (Hx : x < length Gamma) by (apply nth_error_Some; congruence).
    destruct (Nat.ltb_spec x (S k)) as [H1 | H1].
    + simpl. destruct (Nat.eqb_spec x k) as [-> | Hne].
      * destruct (Nat.ltb_spec k k); [lia |]. rewrite Nat.sub_diag. reflexivity.
      * destruct (Nat.ltb_spec k x); [lia |]. destruct (Nat.ltb_spec x k); [reflexivity | lia].
    + destruct (Nat.ltb_spec x k); [lia |].
      replace (x - k) with (S (x - S k)) by lia. simpl.
      assert (Hn : x - S k < length vs) by lia.
      assert (Hc : exists B, closed_typed B (nth (x - S k) vs (EVar x))).
      { clear -Hvs Hn. revert Hn. generalize (x - S k).
        induction Hvs as [| B v Ts vs Hv Hvs IH]; intros [| n] Hn; simpl in *; try lia.
        - exists B. exact Hv.
        - apply IH. lia. }
      destruct Hc as [B HB]. apply (typed_subst_id [] _ B HB). simpl. lia.
  - f_equal. rewrite (typed_shift_id [] a0 A Ha 0) by (simpl; lia).
    replace (k + 1) with (S k) by lia.
    eapply IHexpr_has_type; [exact Ha | exact Hvs | simpl; lia].
Qed.

(* ---------------------------------------------------------------- the meaning of a type *)
(* RV T v : the value v behaves as the type T says *)
Fixpoint RV (T : Ty) (v : Expr) : Prop :=
  match T with
  | TyArrow A B => forall a, closed_typed A a -> is_value a -> RV A a ->
      exists r, multi_step (EApp v a) r /\ ((is_value r /\ RV B r) \/ is_benign_stuck r)
  | TyPair A B => forall v1 v2, v = EPair v1 v2 -> RV A v1 /\ RV B v2
  | _ => True
  end.

(* Ends T e : the run of e reaches its end *)
Definition Ends (T : Ty) (e : Expr) : Prop :=
  exists r, multi_step e r /\ ((is_value r /\ RV T r) \/ is_benign_stuck r).

Lemma ms_trans : forall a b c, multi_step a b -> multi_step b c -> multi_step a c.
Proof. induction 1; intro H2; [exact H2 | eapply ms_step; [eassumption | auto]]. Qed.

Lemma ms_one : forall a b, step a b -> multi_step a b.
Proof. intros a b H. eapply ms_step; [exact H | apply ms_refl]. Qed.

Lemma ms_resolve : forall e e', multi_step e e' -> multi_step (EResolve e) (EResolve e').
Proof. induction 1; [apply ms_refl | eapply ms_step; [apply step_resolve_inner; eassumption | assumption]]. Qed.

Lemma ms_observe : forall e e' n, multi_step e e' -> multi_step (EObserve e n) (EObserve e' n).
Proof. intros e e' n H. induction H; [apply ms_refl | eapply ms_step; [apply step_observe_inner; eassumption | assumption]]. Qed.

Definition good (T : Ty) (v : Expr) : Prop := closed_typed T v /\ is_value v /\ RV T v.

Lemma good_typed : forall Ts vs, Forall2 good Ts vs -> Forall2 closed_typed Ts vs.
Proof. induction 1; constructor; [exact (proj1 H) | assumption]. Qed.

Lemma ends_value : forall T v, is_value v -> RV T v -> Ends T v.
Proof. intros T v Hv Hr. exists v. split; [apply ms_refl | left; split; assumption]. Qed.

Lemma is_const : forall p, (exists n, p = EConst n) \/ (forall n, p <> EConst n).
Proof. destruct p; try (right; intros; discriminate). left. eexists. reflexivity. Qed.

Theorem typed_ends : forall G e T, expr_has_type G e T ->
  forall vs, Forall2 good G vs -> Ends T (close 0 vs e).
Proof.
  induction 1; intros vs Hvs; pose proof (good_typed _ _ Hvs) as Hct; simpl.
  - (* variable *)
    rewrite Nat.sub_0_r. generalize (EVar x). revert x H.
    induction Hvs as [| T0 v Ts vs Hv Hvs IH]; intros [| n] H d; simpl in *; try discriminate.
    + injection H as <-. destruct Hv as [_ [Hv Hr]]. apply ends_value; assumption.
    + apply IH; [exact (good_typed _ _ Hvs) | exact H].
  - apply ends_value; [apply VConst | exact I].
  - (* function *)
    apply ends_value; [apply VLam |]. intros a Ha Hav Har.
    destruct (IHexpr_has_type (a :: vs)) as [r [Hr Hend]].
    { constructor; [split; [exact Ha | split; assumption] | exact Hvs]. }
    exists r. split; [| exact Hend]. eapply ms_step; [apply step_beta; exact Hav |].
    erewrite subst_close; [exact Hr | exact H | exact Ha | exact Hct |].
    simpl. f_equal. exact (Forall2_length Hvs).
  - (* application *)
    destruct (IHexpr_has_type1 vs Hvs) as [f' [Hf [[Hfv Hfr] | Hfs]]].
    + destruct (IHexpr_has_type2 vs Hvs) as [a' [Ha [[Hav Har] | Has]]].
      * assert (Hta : closed_typed T1 a').
        { eapply multi_step_preservation; [| exact Ha].
          exact (close_typed _ _ _ H0 [] vs Gamma eq_refl Hct). }
        destruct (Hfr a' Hta Hav Har) as [r [Hr Hend]].
        exists r. split; [| exact Hend].
        eapply ms_trans; [apply multi_step_app_fun; exact Hf |].
        eapply ms_trans; [apply multi_step_app_arg; [exact Hfv | exact Ha] | exact Hr].
      * exists (EApp f' a'). split; [| right; apply BS_AppArg; assumption].
        eapply ms_trans; [apply multi_step_app_fun; exact Hf |].
        apply multi_step_app_arg; assumption.
    + exists (EApp f' (close 0 vs a)).
      split; [apply multi_step_app_fun; exact Hf | right; apply BS_AppFun; exact Hfs].
  - (* pair *)
    destruct (IHexpr_has_type1 vs Hvs) as [a [Ha [[Hav Har] | Has]]].
    + destruct (IHexpr_has_type2 vs Hvs) as [b [Hb [[Hbv Hbr] | Hbs]]].
      * exists (EPair a b). split.
        -- eapply ms_trans; [apply multi_step_pair_left; exact Ha |].
           apply multi_step_pair_right; assumption.
        -- left. split; [apply VPair; assumption |].
           intros v1 v2 E. injection E as <- <-. split; assumption.
      * exists (EPair a b). split.
        -- eapply ms_trans; [apply multi_step_pair_left; exact Ha |].
           apply multi_step_pair_right; assumption.
        -- right. apply BS_PairRight; assumption.
    + exists (EPair a (close 0 vs e2)).
      split; [apply multi_step_pair_left; exact Ha | right; apply BS_PairLeft; exact Has].
  - (* first projection *)
    destruct (IHexpr_has_type vs Hvs) as [p [Hp [[Hpv Hpr] | Hps]]].
    + assert (Htp : closed_typed (TyPair T1 T2) p).
      { eapply multi_step_preservation; [| exact Hp].
        exact (close_typed _ _ _ H [] vs Gamma eq_refl Hct). }
      destruct (canonical_pair [] p T1 T2 Hpv Htp) as [v1 [v2 [-> [H1 H2]]]].
      exists v1. split; [| left; split; [exact H1 | exact (proj1 (Hpr v1 v2 eq_refl))]].
      eapply ms_trans; [apply multi_step_fst; exact Hp | apply ms_one; apply step_fst; assumption].
    + exists (EFst p). split; [apply multi_step_fst; exact Hp | right; apply BS_Fst; exact Hps].
  - (* second projection *)
    destruct (IHexpr_has_type vs Hvs) as [p [Hp [[Hpv Hpr] | Hps]]].
    + assert (Htp : closed_typed (TyPair T1 T2) p).
      { eapply multi_step_preservation; [| exact Hp].
        exact (close_typed _ _ _ H [] vs Gamma eq_refl Hct). }
      destruct (canonical_pair [] p T1 T2 Hpv Htp) as [v1 [v2 [-> [H1 H2]]]].
      exists v2. split; [| left; split; [exact H2 | exact (proj2 (Hpr v1 v2 eq_refl))]].
      eapply ms_trans; [apply multi_step_snd; exact Hp | apply ms_one; apply step_snd; assumption].
    + exists (ESnd p). split; [apply multi_step_snd; exact Hp | right; apply BS_Snd; exact Hps].
  - (* observation: a value of a process type does not exist *)
    destruct (IHexpr_has_type vs Hvs) as [p [Hp [[Hpv _] | Hps]]].
    + exfalso. eapply no_value_has_process_type; [exact Hpv |].
      eapply multi_step_preservation; [| exact Hp].
      exact (close_typed _ _ _ H [] vs Gamma eq_refl Hct).
    + exists (EObserve p n). split; [apply ms_observe; exact Hp | right; apply BS_ObserveInner; exact Hps].
  - (* resolution *)
    destruct (IHexpr_has_type vs Hvs) as [p [Hp [[Hpv Hpr] | Hps]]].
    + destruct (is_const p) as [[n ->] | Hnc].
      * exists (EConst n). split; [| left; split; assumption].
        eapply ms_trans; [apply ms_resolve; exact Hp | apply ms_one; apply step_resolve_const].
      * exists (EResolve p). split; [apply ms_resolve; exact Hp |].
        right. apply BS_Resolve; assumption.
    + exists (EResolve p). split; [apply ms_resolve; exact Hp | right; apply BS_ResolveInner; exact Hps].
  - apply ends_value; [apply VSystem | exact I].
Qed.

(* ---------------------------------------------------------------- the evaluator with fuel *)
Lemma not_value_step : forall e e', step e e' -> ~ is_value e.
Proof. intros e e' H Hv. exact (value_no_step_rel e e' Hv H). Qed.

(* the one-step function finds every step *)
Lemma try_step_complete : forall e e', step e e' -> try_step e = Some e'.
Proof.
  induction 1; try reflexivity.
  - apply try_step_app_lam_val. assumption.
  - simpl. destruct (is_value_dec v1); [| contradiction].
    destruct (is_value_dec v2); [reflexivity | contradiction].
  - simpl. destruct (is_value_dec v1); [| contradiction].
    destruct (is_value_dec v2); [reflexivity | contradiction].
  - simpl. destruct (is_value_dec v); [reflexivity | contradiction].
  - simpl. destruct (is_value_dec v); [| contradiction].
    destruct (is_value_dec l); [reflexivity | contradiction].
  - pose proof (not_value_step _ _ H). cbn [try_step].
    destruct (is_value_dec e1); [contradiction |]. rewrite IHstep. reflexivity.
  - pose proof (not_value_step _ _ H0). cbn [try_step].
    destruct (is_value_dec v); [| contradiction].
    destruct v; rewrite ?IHstep; try reflexivity.
    destruct (is_value_dec e2); [contradiction |]. reflexivity.
  - pose proof (not_value_step _ _ H) as Hn.
    change (match e with
            | EPair v1 v2 => match is_value_dec v1, is_value_dec v2 with
                | left _, left _ => Some v1
                | _, _ => match try_step e with Some p => Some (EFst p) | None => None end end
            | _ => match try_step e with Some p => Some (EFst p) | None => None end end
            = Some (EFst ep)).
    rewrite IHstep. destruct e; try reflexivity.
    destruct (is_value_dec e1) as [V1 |]; [| reflexivity].
    destruct (is_value_dec e2) as [V2 |]; [| reflexivity].
    exfalso. apply Hn. apply VPair; assumption.
  - pose proof (not_value_step _ _ H) as Hn.
    change (match e with
            | EPair v1 v2 => match is_value_dec v1, is_value_dec v2 with
                | left _, left _ => Some v2
                | _, _ => match try_step e with Some p => Some (ESnd p) | None => None end end
            | _ => match try_step e with Some p => Some (ESnd p) | None => None end end
            = Some (ESnd ep)).
    rewrite IHstep. destruct e; try reflexivity.
    destruct (is_value_dec e1) as [V1 |]; [| reflexivity].
    destruct (is_value_dec e2) as [V2 |]; [| reflexivity].
    exfalso. apply Hn. apply VPair; assumption.
  - pose proof (not_value_step _ _ H). cbn [try_step].
    destruct (is_value_dec e1); [contradiction |]. rewrite IHstep. reflexivity.
  - pose proof (not_value_step _ _ H0). cbn [try_step].
    destruct (is_value_dec v1); [| contradiction].
    destruct (is_value_dec e2); [contradiction |]. rewrite IHstep. reflexivity.
  - pose proof (not_value_step _ _ H) as Hn.
    change (match e with EConst n => Some (EConst n)
            | _ => match try_step e with Some p => Some (EResolve p) | None => None end end
            = Some (EResolve ep)).
    rewrite IHstep. destruct e; try reflexivity. exfalso. apply Hn. apply VConst.
  - pose proof (not_value_step _ _ H). cbn [try_step].
    destruct (is_value_dec e); [contradiction |]. rewrite IHstep. reflexivity.
  - pose proof (not_value_step _ _ H). cbn [try_step].
    destruct (is_value_dec e); [contradiction |]. rewrite IHstep. reflexivity.
Qed.

Definition finished (r : Expr) : Prop := is_value r \/ is_benign_stuck r.

Lemma finished_no_step : forall r, finished r -> try_step r = None.
Proof.
  intros r H. destruct (try_step r) as [e |] eqn:E; [exfalso | reflexivity].
  apply try_step_some_step in E. destruct H as [H | H].
  - exact (value_no_step_rel r e H E).
  - exact (benign_stuck_no_step r e H E).
Qed.

Lemma fuel_reaches : forall e r, multi_step e r -> finished r ->
  exists n, forall m, n <= m -> eval_fuel m e = r.
Proof.
  induction 1 as [r | a b c Hs Hm IH]; intro Hr.
  - exists 0. intros [| m] _; simpl; [reflexivity |]. rewrite (finished_no_step r Hr). reflexivity.
  - destruct (IH Hr) as [n Hn]. exists (S n). intros [| m] Hle; [lia |].
    simpl. rewrite (try_step_complete a b Hs). apply Hn. lia.
Qed.

Lemma close_nothing : forall e k, close k [] e = e.
Proof.
  induction e; intro k; simpl; rewrite ?IHe, ?IHe1, ?IHe2; try reflexivity.
  destruct (v <? k); [reflexivity |]. destruct (v - k); reflexivity.
Qed.

(* EVERY well-typed closed program ends: there is an amount of fuel after which the
   result no longer changes, and the result is a value or a resolve of a non-number. *)
Theorem well_typed_terminates : forall e T, expr_has_type [] e T ->
  exists r, finished r /\ expr_has_type [] r T /\
            exists n, forall m, n <= m -> eval_fuel m e = r.
Proof.
  intros e T H.
  destruct (typed_ends [] e T H [] (Forall2_nil _)) as [r [Hr Hend]].
  rewrite close_nothing in Hr.
  assert (Hf : finished r) by (destruct Hend as [[Hv _] | Hs]; [left | right]; assumption).
  exists r. split; [exact Hf |]. split; [exact (multi_step_preservation [] e r T H Hr) |].
  exact (fuel_reaches e r Hr Hf).
Qed.

(* ---------------------------------------------------------------- without types the run may go on *)
Definition self_apply : Expr := ELam (EApp (EVar 0) (EVar 0)).
Fixpoint ty_size (T : Ty) : nat :=
  match T with
  | TyArrow A B | TyPair A B => S (ty_size A + ty_size B)
  | TyProcess A | TyLayer A => S (ty_size A)
  | _ => 1
  end.

(* self-application has no type in any context: the type would contain itself *)
Lemma self_apply_has_no_type : forall G T, ~ expr_has_type G self_apply T.
Proof.
  intros G T H. inversion H; subst.
  match goal with K : expr_has_type _ (EApp _ _) _ |- _ => inversion K; subst end.
  repeat match goal with K : expr_has_type _ (EVar _) _ |- _ => inversion K; subst; clear K end.
  simpl in *.
  match goal with K1 : Some ?A = Some (TyArrow ?B _), K2 : Some ?A = Some ?B |- _ =>
    rewrite K2 in K1; injection K1 as E; apply (f_equal ty_size) in E; simpl in E; lia end.
Qed.

Definition omega : Expr := EApp self_apply self_apply.

Theorem omega_runs_forever : forall m, eval_fuel m omega = omega /\ ~ finished (eval_fuel m omega).
Proof.
  assert (Hs : step omega omega) by (apply step_beta; apply VLam).
  assert (E : forall m, eval_fuel m omega = omega).
  { induction m as [| m IH]; [reflexivity |]. simpl eval_fuel.
    change (match try_step omega with Some ep => eval_fuel m ep | None => omega end = omega).
    rewrite (try_step_complete _ _ Hs). exact IH. }
  intro m. split; [apply E |]. rewrite E. intro H.
  pose proof (finished_no_step _ H) as K. rewrite (try_step_complete _ _ Hs) in K. discriminate.
Qed.

Corollary omega_has_no_type : forall T, ~ expr_has_type [] omega T.
Proof.
  intros T H. destruct (well_typed_terminates omega T H) as [r [Hf [_ [n Hn]]]].
  apply (proj2 (omega_runs_forever n)). rewrite (Hn n (le_n n)). exact Hf.
Qed.
