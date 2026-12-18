(** * TypeInferenceDecidable.v — Church completeness and Curry typability decidability for ToS-Lang

    Elements: expressions Expr, annotated expressions ExprAnn, type schemes STy, constraint lists
    Roles:    ground types Ty; type variables SVar; most general unifier Sub; inferred type
    Rules:    Church checking typecheck_ann; Robinson unification with occurs-check; constraint generation

    Proves for ToS-Lang (Expressions.v, Typing_Expr.v, TypeChecker.v, Evaluator.v, TypedTermination.v):
    - expr_has_type_iff_ann: bidirectional completeness of Church-style typecheck_ann;
    - safe_eval_ann_terminates_to_finished: every closed expression accepted by typecheck_ann
      (including lambda-abstractions, unlike bare safe_eval) stabilizes under safe_eval_ann;
    - unify_mgu / unify_complete: soundness, completeness and MGU property of first-order unification;
    - check_type_iff / infer_type_iff / typability_decidable / curry_typability_element_drawn:
      unannotated Curry-style typing and typability of Expr are decidable (ElementDrawn).

    STATUS: 48 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat List Bool Lia.
From ToS Require Import TheoryOfSystems_Core_ERR UniversePolymorphism.
From ToS Require Import Expressions Reduction Typing_Expr SubjectReduction Progress TypeSafety.
From ToS Require Import TypeChecker Evaluator TypedTermination.
From ToS Require Import cs.BoundaryDecidability.
Import ListNotations.

(* ========================================================================= *)
(* 1. Church-style completeness and lambda-capable safe_eval_ann termination *)
(* ========================================================================= *)

(** Bare typecheck / safe_eval reject all unannotated lambdas by design: *)
Lemma safe_eval_rejects_all_lambdas : forall fuel body,
  safe_eval fuel (ELam body) = None.
Proof. intros fuel body. reflexivity. Qed.

(** Completeness of typecheck_ann: every typing derivation elaborates to an ExprAnn. *)
Theorem typecheck_ann_complete : forall Gamma e T,
  expr_has_type Gamma e T ->
  exists ea : ExprAnn, erase_ann ea = e /\ typecheck_ann Gamma ea = Some T.
Proof.
  induction 1.
  - exists (EAVar x). split; [reflexivity | exact H].
  - exists (EAConst n). split; reflexivity.
  - destruct IHexpr_has_type as [ba [Hera Htc]].
    exists (EALamAnn T1 ba). split; [simpl; f_equal; exact Hera |].
    simpl. rewrite Htc. reflexivity.
  - destruct IHexpr_has_type1 as [fa [Hef Htf]].
    destruct IHexpr_has_type2 as [aa [Hea Hta]].
    exists (EAApp fa aa). split; [simpl; f_equal; assumption |].
    simpl. rewrite Htf, Hta.
    destruct (ty_eq_dec T1 T1) as [_ | Hne]; [reflexivity | exfalso; exact (Hne eq_refl)].
  - destruct IHexpr_has_type1 as [ea1 [He1 Ht1]].
    destruct IHexpr_has_type2 as [ea2 [He2 Ht2]].
    exists (EAPair ea1 ea2). split; [simpl; f_equal; assumption |].
    simpl. rewrite Ht1, Ht2. reflexivity.
  - destruct IHexpr_has_type as [ea [He Ht]].
    exists (EAFst ea). split; [simpl; f_equal; exact He |].
    simpl. rewrite Ht. reflexivity.
  - destruct IHexpr_has_type as [ea [He Ht]].
    exists (EASnd ea). split; [simpl; f_equal; exact He |].
    simpl. rewrite Ht. reflexivity.
  - destruct IHexpr_has_type as [ea [He Ht]].
    exists (EAObserve ea n). split; [simpl; f_equal; exact He |].
    simpl. rewrite Ht. reflexivity.
  - destruct IHexpr_has_type as [ea [He Ht]].
    exists (EAResolve ea). split; [simpl; f_equal; exact He |].
    simpl. exact Ht.
  - exists (EASystem L). split; reflexivity.
Qed.

(** ★ BIDIRECTIONAL CHURCH CHARACTERIZATION: *)
Theorem expr_has_type_iff_ann : forall Gamma e T,
  expr_has_type Gamma e T <->
  exists ea : ExprAnn, erase_ann ea = e /\ typecheck_ann Gamma ea = Some T.
Proof.
  intros Gamma e T. split.
  - apply typecheck_ann_complete.
  - intros [ea [<- Htc]]. apply typecheck_ann_sound. exact Htc.
Qed.

Theorem church_typability_element_drawn :
  ElementDrawn (fun p : TyCtx * ExprAnn => exists T, typecheck_ann (fst p) (snd p) = Some T).
Proof.
  exists (fun p => match typecheck_ann (fst p) (snd p) with Some _ => true | None => false end).
  intros [Gamma ea]. simpl. destruct (typecheck_ann Gamma ea) as [T |].
  - split; [intros _; exists T; reflexivity | intros _; reflexivity].
  - split; [discriminate | intros [T HT]; discriminate HT].
Qed.

(** ★ END-TO-END TERMINATION OF THE ANNOTATED PIPELINE (including lambdas): *)
Theorem safe_eval_ann_terminates_to_finished : forall ea T,
  typecheck_ann [] ea = Some T ->
  exists r, finished r /\ expr_has_type [] r T /\
            exists n, forall m, n <= m -> safe_eval_ann m ea = Some r.
Proof.
  intros ea T Htc.
  pose proof (typecheck_ann_sound [] ea T Htc) as Hty.
  destruct (well_typed_terminates (erase_ann ea) T Hty) as [r [Hfin [Hrty [n Hn]]]].
  exists r. split; [exact Hfin | split; [exact Hrty |]].
  exists n. intros m Hm. unfold safe_eval_ann. rewrite Htc. f_equal. apply Hn. exact Hm.
Qed.

(* ========================================================================= *)
(* 2. Type Schemes and First-Order Robinson Unification                      *)
(* ========================================================================= *)

Inductive STy : Type :=
  | SVar     : nat -> STy
  | SNat     : STy
  | SSystem  : Level -> STy
  | SArrow   : STy -> STy -> STy
  | SPair    : STy -> STy -> STy
  | SProcess : STy -> STy
  | SLayer   : STy -> STy.

Fixpoint sty_of_ty (T : Ty) : STy :=
  match T with
  | TyNat => SNat
  | TySystem L => SSystem L
  | TyArrow A B => SArrow (sty_of_ty A) (sty_of_ty B)
  | TyPair A B => SPair (sty_of_ty A) (sty_of_ty B)
  | TyProcess A => SProcess (sty_of_ty A)
  | TyLayer A => SLayer (sty_of_ty A)
  end.

Fixpoint eval_sty (g : nat -> Ty) (s : STy) : Ty :=
  match s with
  | SVar x => g x
  | SNat => TyNat
  | SSystem L => TySystem L
  | SArrow a b => TyArrow (eval_sty g a) (eval_sty g b)
  | SPair a b => TyPair (eval_sty g a) (eval_sty g b)
  | SProcess a => TyProcess (eval_sty g a)
  | SLayer a => TyLayer (eval_sty g a)
  end.

Lemma eval_sty_of_ty : forall g T, eval_sty g (sty_of_ty T) = T.
Proof.
  intros g T. induction T; simpl; try reflexivity; f_equal; assumption.
Qed.

Fixpoint occurs (x : nat) (s : STy) : bool :=
  match s with
  | SVar y => Nat.eqb x y
  | SNat | SSystem _ => false
  | SArrow a b | SPair a b => occurs x a || occurs x b
  | SProcess a | SLayer a => occurs x a
  end.

Lemma occurs_sty_of_ty : forall x T, occurs x (sty_of_ty T) = false.
Proof.
  intros x T. induction T; simpl; rewrite ?IHT, ?IHT1, ?IHT2; reflexivity.
Qed.

(** When x occurs strictly inside s (s <> SVar x), ty_size (g x) < ty_size (eval_sty g s),
    so g x = eval_sty g s is impossible! *)
Lemma occurs_size_bound : forall g x s,
  occurs x s = true -> ty_size (g x) <= ty_size (eval_sty g s).
Proof.
  intros g x s. induction s; simpl; intro H; try discriminate.
  - apply Nat.eqb_eq in H. subst n. lia.
  - apply orb_true_iff in H. destruct H as [H | H]; [specialize (IHs1 H) | specialize (IHs2 H)]; lia.
  - apply orb_true_iff in H. destruct H as [H | H]; [specialize (IHs1 H) | specialize (IHs2 H)]; lia.
  - specialize (IHs H). lia.
  - specialize (IHs H). lia.
Qed.

Lemma occurs_strict_impossible : forall g x s,
  occurs x s = true -> (forall y, s <> SVar y) -> eval_sty g s <> g x.
Proof.
  intros g x s Hocc Hnvar Heq.
  assert (Hlt : ty_size (g x) < ty_size (eval_sty g s)).
  { destruct s; simpl in *; try discriminate.
    - exfalso. exact (Hnvar n eq_refl).
    - apply orb_true_iff in Hocc.
      destruct Hocc as [H | H]; pose proof (occurs_size_bound g x _ H); lia.
    - apply orb_true_iff in Hocc.
      destruct Hocc as [H | H]; pose proof (occurs_size_bound g x _ H); lia.
    - pose proof (occurs_size_bound g x _ Hocc). lia.
    - pose proof (occurs_size_bound g x _ Hocc). lia. }
  rewrite Heq in Hlt. lia.
Qed.

Fixpoint apply_one (x : nat) (t : STy) (s : STy) : STy :=
  match s with
  | SVar y => if Nat.eqb x y then t else SVar y
  | SNat => SNat
  | SSystem L => SSystem L
  | SArrow a b => SArrow (apply_one x t a) (apply_one x t b)
  | SPair a b => SPair (apply_one x t a) (apply_one x t b)
  | SProcess a => SProcess (apply_one x t a)
  | SLayer a => SLayer (apply_one x t a)
  end.

Definition Sub := list (nat * STy).

Fixpoint apply_sub (sub : Sub) (s : STy) : STy :=
  match sub with
  | [] => s
  | (x, t) :: rest => apply_sub rest (apply_one x t s)
  end.

Lemma eval_apply_one_comp : forall h x t s,
  eval_sty (fun z => eval_sty h (apply_one x t (SVar z))) s =
  eval_sty h (apply_one x t s).
Proof.
  intros h x t s.
  induction s; simpl; try reflexivity; try (f_equal; assumption).
Qed.

Lemma eval_sub_eq : forall g0 sub s,
  eval_sty (fun z => eval_sty g0 (apply_sub sub (SVar z))) s =
  eval_sty g0 (apply_sub sub s).
Proof.
  intros g0 sub.
  induction sub as [| [x t] rest IH]; intro s; cbn [apply_sub].
  - induction s; simpl; try reflexivity; try (f_equal; assumption).
  - set (h := fun w => eval_sty g0 (apply_sub rest (SVar w))).
    assert (Eh : forall z, eval_sty g0 (apply_sub rest (apply_one x t (SVar z))) =
                           eval_sty h (apply_one x t (SVar z))).
    { intro z. symmetry. apply IH. }
    assert (Eext : eval_sty (fun z => eval_sty g0 (apply_sub rest (apply_one x t (SVar z)))) s =
                   eval_sty (fun z => eval_sty h (apply_one x t (SVar z))) s).
    { clear -Eh. induction s; simpl; try reflexivity; try (f_equal; assumption). apply Eh. }
    rewrite Eext, eval_apply_one_comp.
    apply IH.
Qed.

Definition apply_one_cs (x : nat) (t : STy) (cs : list (STy * STy)) : list (STy * STy) :=
  map (fun p => (apply_one x t (fst p), apply_one x t (snd p))) cs.

Definition satisfies (g : nat -> Ty) (cs : list (STy * STy)) : Prop :=
  Forall (fun p => eval_sty g (fst p) = eval_sty g (snd p)) cs.

Lemma eval_apply_one_eq : forall g x t s,
  g x = eval_sty g t -> eval_sty g (apply_one x t s) = eval_sty g s.
Proof.
  intros g x t s Hx. induction s; simpl; try reflexivity; try (f_equal; assumption).
  destruct (Nat.eqb_spec x n) as [-> | _]; [symmetry; exact Hx | reflexivity].
Qed.

Lemma eval_upd_not_occurs : forall g x v s,
  occurs x s = false ->
  eval_sty (fun y => if Nat.eqb x y then v else g y) s = eval_sty g s.
Proof.
  intros g x v s. induction s; simpl; intro H; try reflexivity.
  - rewrite H. reflexivity.
  - apply orb_false_elim in H. destruct H as [H1 H2]. f_equal; auto.
  - apply orb_false_elim in H. destruct H as [H1 H2]. f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma eval_upd_apply_one : forall g x t s,
  occurs x t = false ->
  eval_sty (fun y => if Nat.eqb x y then eval_sty g t else g y) s =
  eval_sty g (apply_one x t s).
Proof.
  intros g x t s Hocc. induction s; simpl; try reflexivity; try (f_equal; assumption).
  destruct (Nat.eqb_spec x n) as [-> | _]; [reflexivity | reflexivity].
Qed.

Lemma satisfies_apply_one_fwd : forall g x t cs,
  g x = eval_sty g t -> satisfies g cs -> satisfies g (apply_one_cs x t cs).
Proof.
  intros g x t cs Hx Hsat. unfold satisfies, apply_one_cs in *.
  induction Hsat as [| [a b] rest Hab Hrest IH]; simpl; constructor.
  - simpl in *. rewrite !eval_apply_one_eq by exact Hx. exact Hab.
  - exact IH.
Qed.

Lemma satisfies_apply_one_bwd : forall g x t cs,
  occurs x t = false ->
  satisfies g (apply_one_cs x t cs) ->
  let g' := fun y => if Nat.eqb x y then eval_sty g t else g y in
  g' x = eval_sty g' t /\ satisfies g' cs.
Proof.
  intros g x t cs Hocc Hsat g'. split.
  - unfold g'. rewrite Nat.eqb_refl.
    symmetry. apply eval_upd_not_occurs. exact Hocc.
  - unfold satisfies, apply_one_cs in *.
    induction cs as [| [a b] rest IH]; simpl in *; [constructor |].
    inversion Hsat as [| ? ? Hab Hrest]; subst.
    constructor.
    + simpl in *. unfold g'. rewrite !eval_upd_apply_one by exact Hocc. exact Hab.
    + apply IH. exact Hrest.
Qed.

(* ---- Variable tracking for exact termination fuel ---- *)

Fixpoint vars_sty (s : STy) : list nat :=
  match s with
  | SVar x => [x]
  | SNat | SSystem _ => []
  | SArrow a b | SPair a b => vars_sty a ++ vars_sty b
  | SProcess a | SLayer a => vars_sty a
  end.

Fixpoint vars_cs (cs : list (STy * STy)) : list nat :=
  match cs with
  | [] => []
  | (a, b) :: rest => vars_sty a ++ vars_sty b ++ vars_cs rest
  end.

Lemma in_vars_iff_occurs : forall x s, In x (vars_sty s) <-> occurs x s = true.
Proof.
  intros x s. induction s; simpl.
  - split; [intros [-> | []]; apply Nat.eqb_refl | intro H; apply Nat.eqb_eq in H; left; symmetry; exact H].
  - split; [intros [] | discriminate].
  - split; [intros [] | discriminate].
  - rewrite in_app_iff, orb_true_iff, IHs1, IHs2. tauto.
  - rewrite in_app_iff, orb_true_iff, IHs1, IHs2. tauto.
  - exact IHs.
  - exact IHs.
Qed.

Lemma vars_apply_one_subset : forall x t s v,
  occurs x t = false ->
  In v (vars_sty (apply_one x t s)) ->
  v <> x /\ (In v (vars_sty s) \/ In v (vars_sty t)).
Proof.
  intros x t s v Hocc. induction s; simpl; intro Hin.
  - destruct (Nat.eqb_spec x n) as [-> | Hne].
    + split.
      * intros ->. apply in_vars_iff_occurs in Hin. congruence.
      * right. exact Hin.
    + simpl in Hin. destruct Hin as [<- | []].
      split; [ intro Heq; subst n; exact (Hne eq_refl) | left; left; reflexivity ].
  - destruct Hin.
  - destruct Hin.
  - apply in_app_iff in Hin. destruct Hin as [H | H].
    + destruct (IHs1 H) as [Hne [H1 | H1]]; split; [exact Hne | | exact Hne |];
        [left; apply in_or_app; left; exact H1 | right; exact H1].
    + destruct (IHs2 H) as [Hne [H1 | H1]]; split; [exact Hne | | exact Hne |];
        [left; apply in_or_app; right; exact H1 | right; exact H1].
  - apply in_app_iff in Hin. destruct Hin as [H | H].
    + destruct (IHs1 H) as [Hne [H1 | H1]]; split; [exact Hne | | exact Hne |];
        [left; apply in_or_app; left; exact H1 | right; exact H1].
    + destruct (IHs2 H) as [Hne [H1 | H1]]; split; [exact Hne | | exact Hne |];
        [left; apply in_or_app; right; exact H1 | right; exact H1].
  - exact (IHs Hin).
  - exact (IHs Hin).
Qed.

Lemma vars_cs_apply_one_subset : forall x t cs v,
  occurs x t = false ->
  In v (vars_cs (apply_one_cs x t cs)) ->
  v <> x /\ (In v (vars_cs cs) \/ In v (vars_sty t)).
Proof.
  intros x t cs v Hocc. induction cs as [| [a b] rest IH]; simpl; intro Hin; [destruct Hin |].
  apply in_app_iff in Hin. destruct Hin as [Ha | Hbr].
  - destruct (vars_apply_one_subset x t a v Hocc Ha) as [Hne [H1 | H1]];
      split; [exact Hne | left; apply in_or_app; left; exact H1 | exact Hne | right; exact H1].
  - apply in_app_iff in Hbr. destruct Hbr as [Hb | Hr].
    + destruct (vars_apply_one_subset x t b v Hocc Hb) as [Hne [H1 | H1]];
        split; [exact Hne | left; apply in_or_app; right; apply in_or_app; left; exact H1
               | exact Hne | right; exact H1].
    + destruct (IH Hr) as [Hne [H1 | H1]];
        split; [exact Hne | left; apply in_or_app; right; apply in_or_app; right; exact H1
               | exact Hne | right; exact H1].
Qed.

(* ---- Decomposition (variable-preserving) + outer variable-elimination loop ---- *)

Fixpoint sty_nodes (s : STy) : nat :=
  match s with
  | SVar _ => 0
  | SNat | SSystem _ => 1
  | SArrow a b | SPair a b => 2 + sty_nodes a + sty_nodes b
  | SProcess a | SLayer a => 2 + sty_nodes a
  end.

Fixpoint decomp_measure (cs : list (STy * STy)) : nat :=
  match cs with
  | [] => 0
  | (a, b) :: rest => 1 + sty_nodes a + sty_nodes b + decomp_measure rest
  end.

Inductive DecompRes : Type :=
  | DR_Solved : DecompRes
  | DR_Fail   : DecompRes
  | DR_Elim   : nat -> STy -> list (STy * STy) -> DecompRes.

Fixpoint decomp (fuel : nat) (cs : list (STy * STy)) : DecompRes :=
  match cs with
  | [] => DR_Solved
  | (l, r) :: rest =>
      match fuel with
      | O => DR_Fail
      | S f =>
          match l, r with
          | SVar x, SVar y =>
              if Nat.eqb x y then decomp f rest else DR_Elim x (SVar y) rest
          | SVar x, t =>
              if occurs x t then DR_Fail else DR_Elim x t rest
          | t, SVar x =>
              if occurs x t then DR_Fail else DR_Elim x t rest
          | SNat, SNat => decomp f rest
          | SSystem lv1, SSystem lv2 =>
              if level_eq_dec lv1 lv2 then decomp f rest else DR_Fail
          | SArrow a1 b1, SArrow a2 b2 =>
              decomp f ((a1, a2) :: (b1, b2) :: rest)
          | SPair a1 b1, SPair a2 b2 =>
              decomp f ((a1, a2) :: (b1, b2) :: rest)
          | SProcess a1, SProcess a2 =>
              decomp f ((a1, a2) :: rest)
          | SLayer a1, SLayer a2 =>
              decomp f ((a1, a2) :: rest)
          | _, _ => DR_Fail
          end
      end
  end.

Definition decomp_full (cs : list (STy * STy)) : DecompRes :=
  decomp (decomp_measure cs) cs.

Lemma is_nonvar_false : forall s,
  match s with SVar _ => false | _ => true end = true -> forall y, s <> SVar y.
Proof. intros [] H y Heq; discriminate. Qed.

Ltac split5 := split; [| split; [| split; [| split]]].

Lemma decomp_spec : forall fuel cs,
  decomp_measure cs <= fuel ->
  match decomp fuel cs with
  | DR_Solved => forall g, satisfies g cs
  | DR_Fail => forall g, ~ satisfies g cs
  | DR_Elim x t rest =>
      occurs x t = false /\
      In x (vars_cs cs) /\
      (forall v, In v (vars_sty t) -> In v (vars_cs cs)) /\
      (forall v, In v (vars_cs rest) -> In v (vars_cs cs)) /\
      (forall g, satisfies g cs <-> (g x = eval_sty g t /\ satisfies g rest))
  end.
Proof.
  induction fuel as [| f IH]; intros cs Hle.
  - destruct cs as [| [a b] rest]; simpl in *.
    + intro g. constructor.
    + lia.
  - destruct cs as [| [l r] rest]; simpl in *.
    + intro g. constructor.
    + destruct l as [x | | lv1 | a1 b1 | a1 b1 | a1 | a1];
      destruct r as [y | | lv2 | a2 b2 | a2 b2 | a2 | a2]; cbn [decomp].
      (* SVar x, SVar y *)
      * destruct (Nat.eqb_spec x y) as [-> | Hne].
        -- pose proof (IH rest ltac:(lia)) as Hih.
           destruct (decomp f rest).
           ++ intro g. constructor; [reflexivity | apply Hih].
           ++ intros g Hsat. inversion Hsat; subst. exact (Hih g H2).
           ++ destruct Hih as [Ho [Hin [Hvt [Hvr Heq]]]].
              split5; [exact Ho | | | |].
              ** right. right. exact Hin.
              ** intros v Hv. right. right. apply Hvt. exact Hv.
              ** intros v Hv. right. right. apply Hvr. exact Hv.
              ** intro g. split; intro Hs.
                 --- inversion Hs; subst. apply Heq. assumption.
                 --- constructor; [reflexivity | apply Heq; exact Hs].
        -- split5.
           ++ simpl. apply Nat.eqb_neq. exact Hne.
           ++ left. reflexivity.
           ++ intros v [<- | []]. right. left. reflexivity.
           ++ intros v Hv. right. right. exact Hv.
           ++ intro g. split; intro Hs.
              ** inversion Hs; subst. split; assumption.
              ** destruct Hs as [Hx Hr]. constructor; assumption.
      (* SVar x, non-var r *)
      * destruct (occurs x SNat) eqn:Eo; [discriminate |].
        split5; [reflexivity | left; reflexivity | intros v [] | intros v Hv; right; exact Hv |].
        intro g; split; intro Hs; [inversion Hs; subst; split; assumption | destruct Hs; constructor; assumption].
      * destruct (occurs x (SSystem lv2)) eqn:Eo; [discriminate |].
        split5; [reflexivity | left; reflexivity | intros v [] | intros v Hv; right; exact Hv |].
        intro g; split; intro Hs; [inversion Hs; subst; split; assumption | destruct Hs; constructor; assumption].
      * destruct (occurs x (SArrow a2 b2)) eqn:Eo.
        -- intros g Hsat. inversion Hsat as [| ? ? Heq _]; subst. simpl in Heq.
           exact (occurs_strict_impossible g x (SArrow a2 b2) Eo ltac:(intros ? ?; discriminate) (eq_sym Heq)).
        -- split5; [exact Eo | left; reflexivity
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; tauto |].
           intro g; split; intro Hs; [inversion Hs; subst; split; assumption | destruct Hs; constructor; assumption].
      * destruct (occurs x (SPair a2 b2)) eqn:Eo.
        -- intros g Hsat. inversion Hsat as [| ? ? Heq _]; subst. simpl in Heq.
           exact (occurs_strict_impossible g x (SPair a2 b2) Eo ltac:(intros ? ?; discriminate) (eq_sym Heq)).
        -- split5; [exact Eo | left; reflexivity
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; tauto |].
           intro g; split; intro Hs; [inversion Hs; subst; split; assumption | destruct Hs; constructor; assumption].
      * destruct (occurs x (SProcess a2)) eqn:Eo.
        -- intros g Hsat. inversion Hsat as [| ? ? Heq _]; subst. simpl in Heq.
           exact (occurs_strict_impossible g x (SProcess a2) Eo ltac:(intros ? ?; discriminate) (eq_sym Heq)).
        -- split5; [exact Eo | left; reflexivity
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; tauto |].
           intro g; split; intro Hs; [inversion Hs; subst; split; assumption | destruct Hs; constructor; assumption].
      * destruct (occurs x (SLayer a2)) eqn:Eo.
        -- intros g Hsat. inversion Hsat as [| ? ? Heq _]; subst. simpl in Heq.
           exact (occurs_strict_impossible g x (SLayer a2) Eo ltac:(intros ? ?; discriminate) (eq_sym Heq)).
        -- split5; [exact Eo | left; reflexivity
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; tauto |].
           intro g; split; intro Hs; [inversion Hs; subst; split; assumption | destruct Hs; constructor; assumption].
      (* SNat, r *)
      * split5; [reflexivity | left; reflexivity | intros v [] | intros v Hv; right; exact Hv |].
        intro g; split; intro Hs; [inversion Hs; subst; simpl in *; split; [symmetry; assumption | assumption]
                                  | destruct Hs as [Hx Hr]; constructor; [simpl; symmetry; exact Hx | exact Hr]].
      * pose proof (IH rest ltac:(lia)) as Hih.
        destruct (decomp f rest).
        -- intro g. constructor; [reflexivity | apply Hih].
        -- intros g Hsat. inversion Hsat; subst. exact (Hih g H2).
        -- destruct Hih as [Ho [Hin [Hvt [Hvr Heq]]]].
           split5; [exact Ho | exact Hin | exact Hvt | exact Hvr |].
           intro g; split; intro Hs; [inversion Hs; subst; apply Heq; assumption | constructor; [reflexivity | apply Heq; exact Hs]].
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      (* SSystem L1, r *)
      * simpl. split5; [reflexivity | left; reflexivity | intros v [] | intros v Hv; right; exact Hv |].
        intro g; split; intro Hs; [inversion Hs; subst; simpl in *; split; [symmetry; assumption | assumption]
                                  | destruct Hs as [Hx Hr]; constructor; [simpl; symmetry; exact Hx | exact Hr]].
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * destruct (level_eq_dec lv1 lv2) as [-> | Hne].
        -- pose proof (IH rest ltac:(lia)) as Hih.
           destruct (decomp f rest).
           ++ intro g. constructor; [reflexivity | apply Hih].
           ++ intros g Hsat. inversion Hsat; subst. exact (Hih g H2).
           ++ destruct Hih as [Ho [Hin [Hvt [Hvr Heq]]]].
              split5; [exact Ho | exact Hin | exact Hvt | exact Hvr |].
              intro g; split; intro Hs; [inversion Hs; subst; apply Heq; assumption | constructor; [reflexivity | apply Heq; exact Hs]].
        -- intros g Hsat. inversion Hsat as [| ? ? Heq _]. simpl in Heq. injection Heq as E. exact (Hne E).
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      (* SArrow a1 b1, r *)
      * destruct (occurs y (SArrow a1 b1)) eqn:Eo.
        -- intros g Hsat. inversion Hsat as [| ? ? Heq _]; subst. simpl in Heq.
           exact (occurs_strict_impossible g y (SArrow a1 b1) Eo ltac:(intros ? ?; discriminate) Heq).
        -- split5; [exact Eo | simpl; rewrite !in_app_iff; simpl; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; simpl in *; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; simpl in *; tauto |].
           intro g; split; intro Hs; [inversion Hs; subst; simpl in *; split; [symmetry; assumption | assumption]
                                     | destruct Hs as [Hy Hr]; constructor; [simpl; symmetry; exact Hy | exact Hr]].
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * assert (Hmeas : decomp_measure ((a1, a2) :: (b1, b2) :: rest) <= f) by (simpl in *; lia).
        pose proof (IH _ Hmeas) as Hih.
        assert (Hvars : forall v, In v (vars_cs ((a1, a2) :: (b1, b2) :: rest)) ->
                                  In v (vars_cs ((SArrow a1 b1, SArrow a2 b2) :: rest))).
        { intros v Hv. simpl in Hv |- *. rewrite !in_app_iff in Hv |- *. tauto. }
        assert (Hsat_eq : forall g, satisfies g ((SArrow a1 b1, SArrow a2 b2) :: rest) <->
                                    satisfies g ((a1, a2) :: (b1, b2) :: rest)).
        { intro g. split; intro Hs.
          - inversion Hs as [| ? ? Heq Hrest]; subst. simpl in Heq. injection Heq as Ea Eb.
            constructor; [exact Ea | constructor; [exact Eb | exact Hrest]].
          - inversion Hs as [| ? ? Ea Hs1]; subst. inversion Hs1 as [| ? ? Eb Hrest]; subst.
            constructor; [simpl; f_equal; assumption | exact Hrest]. }
        destruct (decomp f ((a1, a2) :: (b1, b2) :: rest)).
        -- intro g. apply Hsat_eq. apply Hih.
        -- intros g Hs. apply (Hih g). apply Hsat_eq. exact Hs.
        -- destruct Hih as [Ho [Hin [Hvt [Hvr Heq]]]].
           split5; [exact Ho | apply Hvars; exact Hin
                         | intros v Hv; apply Hvars, Hvt, Hv
                         | intros v Hv; apply Hvars, Hvr, Hv
                         | intro g; rewrite Hsat_eq; apply Heq].
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      (* SPair a1 b1, r *)
      * destruct (occurs y (SPair a1 b1)) eqn:Eo.
        -- intros g Hsat. inversion Hsat as [| ? ? Heq _]; subst. simpl in Heq.
           exact (occurs_strict_impossible g y (SPair a1 b1) Eo ltac:(intros ? ?; discriminate) Heq).
        -- split5; [exact Eo | simpl; rewrite !in_app_iff; simpl; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; simpl in *; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; simpl in *; tauto |].
           intro g; split; intro Hs; [inversion Hs; subst; simpl in *; split; [symmetry; assumption | assumption]
                                     | destruct Hs as [Hy Hr]; constructor; [simpl; symmetry; exact Hy | exact Hr]].
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * assert (Hmeas : decomp_measure ((a1, a2) :: (b1, b2) :: rest) <= f) by (simpl in *; lia).
        pose proof (IH _ Hmeas) as Hih.
        assert (Hvars : forall v, In v (vars_cs ((a1, a2) :: (b1, b2) :: rest)) ->
                                  In v (vars_cs ((SPair a1 b1, SPair a2 b2) :: rest))).
        { intros v Hv. simpl in Hv |- *. rewrite !in_app_iff in Hv |- *. tauto. }
        assert (Hsat_eq : forall g, satisfies g ((SPair a1 b1, SPair a2 b2) :: rest) <->
                                    satisfies g ((a1, a2) :: (b1, b2) :: rest)).
        { intro g. split; intro Hs.
          - inversion Hs as [| ? ? Heq Hrest]; subst. simpl in Heq. injection Heq as Ea Eb.
            constructor; [exact Ea | constructor; [exact Eb | exact Hrest]].
          - inversion Hs as [| ? ? Ea Hs1]; subst. inversion Hs1 as [| ? ? Eb Hrest]; subst.
            constructor; [simpl; f_equal; assumption | exact Hrest]. }
        destruct (decomp f ((a1, a2) :: (b1, b2) :: rest)).
        -- intro g. apply Hsat_eq. apply Hih.
        -- intros g Hs. apply (Hih g). apply Hsat_eq. exact Hs.
        -- destruct Hih as [Ho [Hin [Hvt [Hvr Heq]]]].
           split5; [exact Ho | apply Hvars; exact Hin
                         | intros v Hv; apply Hvars, Hvt, Hv
                         | intros v Hv; apply Hvars, Hvr, Hv
                         | intro g; rewrite Hsat_eq; apply Heq].
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      (* SProcess a1, r *)
      * destruct (occurs y (SProcess a1)) eqn:Eo.
        -- intros g Hsat. inversion Hsat as [| ? ? Heq _]; subst. simpl in Heq.
           exact (occurs_strict_impossible g y (SProcess a1) Eo ltac:(intros ? ?; discriminate) Heq).
        -- split5; [exact Eo | simpl; rewrite !in_app_iff; simpl; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; simpl in *; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; simpl in *; tauto |].
           intro g; split; intro Hs; [inversion Hs; subst; simpl in *; split; [symmetry; assumption | assumption]
                                     | destruct Hs as [Hy Hr]; constructor; [simpl; symmetry; exact Hy | exact Hr]].
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * assert (Hmeas : decomp_measure ((a1, a2) :: rest) <= f) by (simpl in *; lia).
        pose proof (IH _ Hmeas) as Hih.
        assert (Hsat_eq : forall g, satisfies g ((SProcess a1, SProcess a2) :: rest) <->
                                    satisfies g ((a1, a2) :: rest)).
        { intro g. split; intro Hs.
          - inversion Hs as [| ? ? Heq Hrest]; subst. simpl in Heq. injection Heq as Ea.
            constructor; [exact Ea | exact Hrest].
          - inversion Hs as [| ? ? Ea Hrest]; subst.
            constructor; [simpl; f_equal; exact Ea | exact Hrest]. }
        destruct (decomp f ((a1, a2) :: rest)).
        -- intro g. apply Hsat_eq. apply Hih.
        -- intros g Hs. apply (Hih g). apply Hsat_eq. exact Hs.
        -- destruct Hih as [Ho [Hin [Hvt [Hvr Heq]]]].
           split5; [exact Ho | exact Hin | exact Hvt | exact Hvr | intro g; rewrite Hsat_eq; apply Heq].
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      (* SLayer a1, r *)
      * destruct (occurs y (SLayer a1)) eqn:Eo.
        -- intros g Hsat. inversion Hsat as [| ? ? Heq _]; subst. simpl in Heq.
           exact (occurs_strict_impossible g y (SLayer a1) Eo ltac:(intros ? ?; discriminate) Heq).
        -- split5; [exact Eo | simpl; rewrite !in_app_iff; simpl; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; simpl in *; tauto
                         | intros v Hv; simpl in *; rewrite !in_app_iff in *; simpl in *; tauto |].
           intro g; split; intro Hs; [inversion Hs; subst; simpl in *; split; [symmetry; assumption | assumption]
                                     | destruct Hs as [Hy Hr]; constructor; [simpl; symmetry; exact Hy | exact Hr]].
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * intros g Hsat; inversion Hsat as [| ? ? Heq _]; discriminate Heq.
      * assert (Hmeas : decomp_measure ((a1, a2) :: rest) <= f) by (simpl in *; lia).
        pose proof (IH _ Hmeas) as Hih.
        assert (Hsat_eq : forall g, satisfies g ((SLayer a1, SLayer a2) :: rest) <->
                                    satisfies g ((a1, a2) :: rest)).
        { intro g. split; intro Hs.
          - inversion Hs as [| ? ? Heq Hrest]; subst. simpl in Heq. injection Heq as Ea.
            constructor; [exact Ea | exact Hrest].
          - inversion Hs as [| ? ? Ea Hrest]; subst.
            constructor; [simpl; f_equal; exact Ea | exact Hrest]. }
        destruct (decomp f ((a1, a2) :: rest)).
        -- intro g. apply Hsat_eq. apply Hih.
        -- intros g Hs. apply (Hih g). apply Hsat_eq. exact Hs.
        -- destruct Hih as [Ho [Hin [Hvt [Hvr Heq]]]].
           split5; [exact Ho | exact Hin | exact Hvt | exact Hvr | intro g; rewrite Hsat_eq; apply Heq].
Qed.

Fixpoint unify_loop (vfuel : nat) (cs : list (STy * STy)) : option Sub :=
  match decomp_full cs with
  | DR_Solved => Some []
  | DR_Fail => None
  | DR_Elim x t rest =>
      match vfuel with
      | O => None
      | S vf =>
          match unify_loop vf (apply_one_cs x t rest) with
          | Some sub => Some ((x, t) :: sub)
          | None => None
          end
      end
  end.

Definition unify (cs : list (STy * STy)) : option Sub :=
  unify_loop (length (nodup Nat.eq_dec (vars_cs cs))) cs.

Lemma remove_nodup_length_lt : forall (x : nat) (l : list nat),
  NoDup l -> In x l -> length (remove Nat.eq_dec x l) < length l.
Proof.
  intros x l Hnd. induction Hnd as [| a l Ha Hnd IH]; simpl; intro Hin; [destruct Hin |].
  destruct (Nat.eq_dec x a) as [<- | Hne].
  - rewrite notin_remove by exact Ha. lia.
  - destruct Hin as [Heq | Hin]; [exfalso; apply Hne; symmetry; exact Heq |].
    simpl. specialize (IH Hin). lia.
Qed.

Lemma remove_NoDup : forall x (l : list nat),
  NoDup l -> NoDup (remove Nat.eq_dec x l).
Proof.
  intros x l Hnd. induction Hnd as [| a l Ha Hnd IH]; simpl; [constructor |].
  destruct (Nat.eq_dec x a) as [<- | _]; [exact IH |].
  constructor; [intro Hin; apply in_remove in Hin; exact (Ha (proj1 Hin)) | exact IH].
Qed.

(** Full specification of unify_loop whenever active is a NoDup superset of vars_cs cs
    with length active <= vfuel: *)
Lemma unify_loop_spec : forall vfuel cs active,
  NoDup active ->
  incl (vars_cs cs) active ->
  length active <= vfuel ->
  match unify_loop vfuel cs with
  | Some sub =>
      (forall g0, satisfies (fun z => eval_sty g0 (apply_sub sub (SVar z))) cs) /\
      (forall g, satisfies g cs -> forall s, eval_sty g (apply_sub sub s) = eval_sty g s)
  | None => forall g, ~ satisfies g cs
  end.
Proof.
  induction vfuel as [| vf IH]; intros cs active Hnd Hincl Hlen; simpl.
  - pose proof (decomp_spec (decomp_measure cs) cs (Nat.le_refl _)) as Hdec.
    fold (decomp_full cs) in Hdec.
    destruct (decomp_full cs) as [| | x t rest].
    + split; [intro g0; apply Hdec | intros; reflexivity].
    + exact Hdec.
    + destruct Hdec as [_ [Hxin _]].
      pose proof (Hincl x Hxin) as Hxa.
      destruct active; simpl in *; [destruct Hxa | lia].
  - pose proof (decomp_spec (decomp_measure cs) cs (Nat.le_refl _)) as Hdec.
    fold (decomp_full cs) in Hdec.
    destruct (decomp_full cs) as [| | x t rest].
    + split; [intro g0; apply Hdec | intros; reflexivity].
    + exact Hdec.
    + destruct Hdec as [Hocc [Hxin [Hvt [Hvr Hsat_eq]]]].
      set (act' := remove Nat.eq_dec x active).
      assert (Hnd' : NoDup act') by (apply remove_NoDup; exact Hnd).
      assert (Hincl' : incl (vars_cs (apply_one_cs x t rest)) act').
      { intros v Hv.
        destruct (vars_cs_apply_one_subset x t rest v Hocc Hv) as [Hne [H1 | H1]].
        - apply in_in_remove; [exact Hne | apply Hincl, Hvr, H1].
        - apply in_in_remove; [exact Hne | apply Hincl, Hvt, H1]. }
      assert (Hlen' : length act' <= vf).
      { pose proof (remove_nodup_length_lt x active Hnd (Hincl x Hxin)). unfold act'. lia. }
      pose proof (IH (apply_one_cs x t rest) act' Hnd' Hincl' Hlen') as Hrec.
      destruct (unify_loop vf (apply_one_cs x t rest)) as [sub |].
      * destruct Hrec as [Hsound Hmgu]. split.
        -- intro g0.
           set (g1 := fun z => eval_sty g0 (apply_sub sub (SVar z))).
           pose proof (Hsound g0) as Hsat1. fold g1 in Hsat1.
           pose proof (satisfies_apply_one_bwd g1 x t rest Hocc Hsat1) as [Hg1' Hsat1'].
           set (g' := fun y => if Nat.eqb x y then eval_sty g1 t else g1 y) in *.
           assert (Eg : forall z, eval_sty g0 (apply_sub ((x, t) :: sub) (SVar z)) = g' z).
           { intro z. simpl. unfold g', g1.
             destruct (Nat.eqb_spec x z) as [-> | _].
             - symmetry. apply eval_sub_eq.
             - reflexivity. }
           assert (Eg_sty : forall s, eval_sty (fun z => eval_sty g0 (apply_sub ((x, t) :: sub) (SVar z))) s = eval_sty g' s).
           { intro s. induction s; simpl; try reflexivity; try (f_equal; assumption). apply Eg. }
           apply Hsat_eq. split.
           ++ rewrite Eg, Eg_sty. exact Hg1'.
           ++ clear -Eg_sty Hsat1'. unfold satisfies in *.
              induction Hsat1' as [| [a b] r Hab Hr IHr]; constructor; [| exact IHr].
              simpl in *. rewrite !Eg_sty. exact Hab.
        -- intros g Hsat s. simpl.
           apply Hsat_eq in Hsat. destruct Hsat as [Hgx Hrest].
           pose proof (satisfies_apply_one_fwd g x t rest Hgx Hrest) as Hsat_app.
           rewrite (Hmgu g Hsat_app (apply_one x t s)).
           apply eval_apply_one_eq. exact Hgx.
      * intros g Hsat.
        apply Hsat_eq in Hsat. destruct Hsat as [Hgx Hrest].
        apply (Hrec g).
        exact (satisfies_apply_one_fwd g x t rest Hgx Hrest).
Qed.

(** ★ ROBINSON UNIFICATION SOUNDNESS, COMPLETENESS AND MGU THEOREM: *)
Theorem unify_sound : forall cs sub (g0 : nat -> Ty),
  unify cs = Some sub ->
  satisfies (fun z => eval_sty g0 (apply_sub sub (SVar z))) cs.
Proof.
  intros cs sub g0 Hun. unfold unify in Hun.
  pose proof (unify_loop_spec (length (nodup Nat.eq_dec (vars_cs cs))) cs
                (nodup Nat.eq_dec (vars_cs cs))
                (NoDup_nodup Nat.eq_dec (vars_cs cs))
                (fun v Hv => proj2 (nodup_In Nat.eq_dec (vars_cs cs) v) Hv)
                (Nat.le_refl _)) as Hsp.
  rewrite Hun in Hsp. exact (proj1 Hsp g0).
Qed.

Theorem unify_mgu : forall cs sub g s,
  unify cs = Some sub ->
  satisfies g cs ->
  eval_sty g (apply_sub sub s) = eval_sty g s.
Proof.
  intros cs sub g s Hun Hsat. unfold unify in Hun.
  pose proof (unify_loop_spec (length (nodup Nat.eq_dec (vars_cs cs))) cs
                (nodup Nat.eq_dec (vars_cs cs))
                (NoDup_nodup Nat.eq_dec (vars_cs cs))
                (fun v Hv => proj2 (nodup_In Nat.eq_dec (vars_cs cs) v) Hv)
                (Nat.le_refl _)) as Hsp.
  rewrite Hun in Hsp. exact (proj2 Hsp g Hsat s).
Qed.

Theorem unify_complete : forall cs,
  unify cs = None -> forall g, ~ satisfies g cs.
Proof.
  intros cs Hun. unfold unify in Hun.
  pose proof (unify_loop_spec (length (nodup Nat.eq_dec (vars_cs cs))) cs
                (nodup Nat.eq_dec (vars_cs cs))
                (NoDup_nodup Nat.eq_dec (vars_cs cs))
                (fun v Hv => proj2 (nodup_In Nat.eq_dec (vars_cs cs) v) Hv)
                (Nat.le_refl _)) as Hsp.
  rewrite Hun in Hsp. exact Hsp.
Qed.

Corollary unify_iff_satisfiable : forall cs,
  (exists sub, unify cs = Some sub) <-> (exists g, satisfies g cs).
Proof.
  intro cs. destruct (unify cs) as [sub |] eqn:E.
  - split; [intros _; exists (fun z => eval_sty (fun _ => TyNat) (apply_sub sub (SVar z)));
            exact (unify_sound cs sub (fun _ => TyNat) E)
           | intros _; exists sub; reflexivity].
  - split; [intros [sub H]; discriminate H | intros [g Hg]; exfalso; exact (unify_complete cs E g Hg)].
Qed.

(* ========================================================================= *)
(* 3. Hindley-Style Type Inference for Curry-Style Unannotated Expr         *)
(* ========================================================================= *)

Fixpoint infer_cs (sctx : list STy) (e : Expr) (nv : nat)
  : option (STy * list (STy * STy) * nat) :=
  match e with
  | EVar x =>
      match nth_error sctx x with
      | Some sT => Some (sT, [], nv)
      | None => None
      end
  | EConst _ => Some (SNat, [], nv)
  | ESystem L => Some (SSystem L, [], nv)
  | ELam body =>
      match infer_cs (SVar nv :: sctx) body (S nv) with
      | Some (sB, cs, nv') => Some (SArrow (SVar nv) sB, cs, nv')
      | None => None
      end
  | EApp e1 e2 =>
      match infer_cs sctx e1 nv with
      | Some (s1, cs1, nv1) =>
          match infer_cs sctx e2 nv1 with
          | Some (s2, cs2, nv2) =>
              Some (SVar nv2, (s1, SArrow s2 (SVar nv2)) :: cs1 ++ cs2, S nv2)
          | None => None
          end
      | None => None
      end
  | EPair e1 e2 =>
      match infer_cs sctx e1 nv with
      | Some (s1, cs1, nv1) =>
          match infer_cs sctx e2 nv1 with
          | Some (s2, cs2, nv2) => Some (SPair s1 s2, cs1 ++ cs2, nv2)
          | None => None
          end
      | None => None
      end
  | EFst e0 =>
      match infer_cs sctx e0 nv with
      | Some (s0, cs0, nv0) =>
          Some (SVar nv0, (s0, SPair (SVar nv0) (SVar (S nv0))) :: cs0, S (S nv0))
      | None => None
      end
  | ESnd e0 =>
      match infer_cs sctx e0 nv with
      | Some (s0, cs0, nv0) =>
          Some (SVar (S nv0), (s0, SPair (SVar nv0) (SVar (S nv0))) :: cs0, S (S nv0))
      | None => None
      end
  | EObserve e0 _ =>
      match infer_cs sctx e0 nv with
      | Some (s0, cs0, nv0) =>
          Some (SVar nv0, (s0, SProcess (SVar nv0)) :: cs0, S nv0)
      | None => None
      end
  | EResolve e0 => infer_cs sctx e0 nv
  | EElem _ => None
  | ELayerProject _ _ => None
  end.

Lemma satisfies_app : forall g cs1 cs2,
  satisfies g (cs1 ++ cs2) <-> (satisfies g cs1 /\ satisfies g cs2).
Proof.
  intros g cs1 cs2. unfold satisfies. split.
  - intro H. split; [apply (Forall_app _ cs1 cs2) in H; exact (proj1 H)
                    |apply (Forall_app _ cs1 cs2) in H; exact (proj2 H)].
  - intros [H1 H2]. apply Forall_app. split; assumption.
Qed.

(** Soundness of constraint generation: any valuation satisfying cs types e in map (eval_sty g) sctx. *)
Lemma infer_cs_sound : forall e sctx nv sT cs nv',
  infer_cs sctx e nv = Some (sT, cs, nv') ->
  forall g, satisfies g cs ->
    expr_has_type (map (eval_sty g) sctx) e (eval_sty g sT).
Proof.
  induction e; intros sctx nv sT cs nv' Hinf g Hsat; simpl in Hinf; try discriminate.
  - (* EVar *)
    destruct (nth_error sctx v) as [s0 |] eqn:En; [| discriminate].
    injection Hinf as <- <- <-.
    apply T_Var. rewrite nth_error_map, En. reflexivity.
  - (* ESystem *)
    injection Hinf as <- <- <-. apply T_System.
  - (* EApp *)
    destruct (infer_cs sctx e1 nv) as [[[s1 cs1] nv1] |] eqn:E1; [| discriminate].
    destruct (infer_cs sctx e2 nv1) as [[[s2 cs2] nv2] |] eqn:E2; [| discriminate].
    injection Hinf as <- <- <-.
    inversion Hsat as [| ? ? Heq Hrest]; subst. simpl in Heq.
    apply satisfies_app in Hrest. destruct Hrest as [Hs1 Hs2].
    pose proof (IHe1 _ _ _ _ _ E1 g Hs1) as Ht1.
    pose proof (IHe2 _ _ _ _ _ E2 g Hs2) as Ht2.
    rewrite Heq in Ht1.
    eapply T_App; [exact Ht1 | exact Ht2].
  - (* ELam *)
    destruct (infer_cs (SVar nv :: sctx) e (S nv)) as [[[sB csB] nv1] |] eqn:E1; [| discriminate].
    injection Hinf as <- <- <-.
    simpl. apply T_Lam. exact (IHe _ _ _ _ _ E1 g Hsat).
  - (* EPair *)
    destruct (infer_cs sctx e1 nv) as [[[s1 cs1] nv1] |] eqn:E1; [| discriminate].
    destruct (infer_cs sctx e2 nv1) as [[[s2 cs2] nv2] |] eqn:E2; [| discriminate].
    injection Hinf as <- <- <-.
    apply satisfies_app in Hsat. destruct Hsat as [Hs1 Hs2].
    simpl. apply T_Pair; [exact (IHe1 _ _ _ _ _ E1 g Hs1) | exact (IHe2 _ _ _ _ _ E2 g Hs2)].
  - (* EFst *)
    destruct (infer_cs sctx e nv) as [[[s0 cs0] nv0] |] eqn:E0; [| discriminate].
    injection Hinf as <- <- <-.
    inversion Hsat as [| ? ? Heq Hs0]; subst. simpl in Heq.
    pose proof (IHe _ _ _ _ _ E0 g Hs0) as Ht0. rewrite Heq in Ht0.
    eapply T_Fst. exact Ht0.
  - (* ESnd *)
    destruct (infer_cs sctx e nv) as [[[s0 cs0] nv0] |] eqn:E0; [| discriminate].
    injection Hinf as <- <- <-.
    inversion Hsat as [| ? ? Heq Hs0]; subst. simpl in Heq.
    pose proof (IHe _ _ _ _ _ E0 g Hs0) as Ht0. rewrite Heq in Ht0.
    eapply T_Snd. exact Ht0.
  - (* EObserve *)
    destruct (infer_cs sctx e nv) as [[[s0 cs0] nv0] |] eqn:E0; [| discriminate].
    injection Hinf as <- <- <-.
    inversion Hsat as [| ? ? Heq Hs0]; subst. simpl in Heq.
    pose proof (IHe _ _ _ _ _ E0 g Hs0) as Ht0. rewrite Heq in Ht0.
    apply T_Observe. exact Ht0.
  - (* EResolve *)
    apply T_Resolve. exact (IHe _ _ _ _ _ Hinf g Hsat).
  - (* EConst *)
    injection Hinf as <- <- <-. apply T_Const.
Qed.

(** Variable-scoping invariant of infer_cs for completeness: *)
Definition vars_below (bound : nat) (s : STy) : Prop :=
  forall v, In v (vars_sty s) -> v < bound.

Definition ctx_vars_below (bound : nat) (sctx : list STy) : Prop :=
  Forall (vars_below bound) sctx.

Definition cs_vars_below (bound : nat) (cs : list (STy * STy)) : Prop :=
  forall v, In v (vars_cs cs) -> v < bound.

Lemma eval_sty_ext_below : forall bound s g1 g2,
  vars_below bound s ->
  (forall v, v < bound -> g1 v = g2 v) ->
  eval_sty g1 s = eval_sty g2 s.
Proof.
  intros bound s g1 g2 Hb Hext.
  induction s; simpl; try reflexivity.
  - apply Hext, Hb. simpl. left. reflexivity.
  - f_equal; [apply IHs1 | apply IHs2]; intros v Hv; apply Hb; simpl; apply in_or_app; auto.
  - f_equal; [apply IHs1 | apply IHs2]; intros v Hv; apply Hb; simpl; apply in_or_app; auto.
  - f_equal. apply IHs. exact Hb.
  - f_equal. apply IHs. exact Hb.
Qed.

Lemma satisfies_ext_below : forall bound cs g1 g2,
  cs_vars_below bound cs ->
  (forall v, v < bound -> g1 v = g2 v) ->
  satisfies g1 cs -> satisfies g2 cs.
Proof.
  intros bound cs g1 g2 Hb Hext Hsat. unfold satisfies in *.
  induction cs as [| [a b] rest IH]; [constructor |].
  inversion Hsat as [| ? ? Hab Hrest]; subst.
  constructor.
  - simpl in *.
    assert (Ha : vars_below bound a) by (intros v Hv; apply Hb; simpl; apply in_or_app; left; exact Hv).
    assert (Hb0 : vars_below bound b) by (intros v Hv; apply Hb; simpl; apply in_or_app; right; apply in_or_app; left; exact Hv).
    rewrite <- (eval_sty_ext_below bound a g1 g2 Ha Hext).
    rewrite <- (eval_sty_ext_below bound b g1 g2 Hb0 Hext).
    exact Hab.
  - apply IH; [intros v Hv; apply Hb; simpl; rewrite !in_app_iff; right; right; exact Hv | exact Hrest].
Qed.

Lemma forall_nth_error : forall (A : Type) (P : A -> Prop) (l : list A) n x,
  Forall P l -> nth_error l n = Some x -> P x.
Proof.
  intros A P l n x H. revert n.
  induction H as [| a l Ha Hl IH]; intros [| n] Hn; simpl in Hn; try discriminate.
  - injection Hn as <-. exact Ha.
  - exact (IH n Hn).
Qed.

Lemma infer_cs_vars : forall e sctx nv sT cs nv',
  infer_cs sctx e nv = Some (sT, cs, nv') ->
  ctx_vars_below nv sctx ->
  nv <= nv' /\ vars_below nv' sT /\ cs_vars_below nv' cs.
Proof.
  induction e; intros sctx nv sT cs nv' Hinf Hctx; simpl in Hinf; try discriminate.
  - destruct (nth_error sctx v) as [s0 |] eqn:En; [| discriminate].
    injection Hinf as <- <- <-.
    split; [lia | split; [| intros x []]].
    exact (forall_nth_error _ _ _ _ _ Hctx En).
  - injection Hinf as <- <- <-. split; [lia | split; intros x []].
  - destruct (infer_cs sctx e1 nv) as [[[s1 cs1] nv1] |] eqn:E1; [| discriminate].
    destruct (infer_cs sctx e2 nv1) as [[[s2 cs2] nv2] |] eqn:E2; [| discriminate].
    injection Hinf as <- <- <-.
    destruct (IHe1 _ _ _ _ _ E1 Hctx) as [Hle1 [Hs1 Hcs1]].
    assert (Hctx1 : ctx_vars_below nv1 sctx).
    { eapply Forall_impl; [| exact Hctx]. intros s Hs x Hx. pose proof (Hs x Hx). lia. }
    destruct (IHe2 _ _ _ _ _ E2 Hctx1) as [Hle2 [Hs2 Hcs2]].
    assert (Hvc : forall x a b, In x (vars_cs (a ++ b)) -> In x (vars_cs a) \/ In x (vars_cs b)).
    { clear. intros x a b. induction a as [| [u w] a IH]; simpl; intro H; [right; exact H |].
      rewrite !in_app_iff in H |- *. destruct H as [H | [H | H]]; auto.
      destruct (IH H); auto. }
    split; [lia | split].
    + intros x [<- | []]. lia.
    + intros x Hx. simpl in Hx. rewrite !in_app_iff in Hx. simpl in Hx.
      destruct Hx as [Hx | [[Hx | [<- | []]] | Hx]].
      * pose proof (Hs1 x Hx). lia.
      * pose proof (Hs2 x Hx). lia.
      * lia.
      * destruct (Hvc x cs1 cs2 Hx) as [H | H]; [pose proof (Hcs1 x H) | pose proof (Hcs2 x H)]; lia.
  - destruct (infer_cs (SVar nv :: sctx) e (S nv)) as [[[sB csB] nv1] |] eqn:E1; [| discriminate].
    injection Hinf as <- <- <-.
    assert (Hctx' : ctx_vars_below (S nv) (SVar nv :: sctx)).
    { constructor; [intros x [<- | []]; lia |].
      eapply Forall_impl; [| exact Hctx]. intros s Hs x Hx. pose proof (Hs x Hx). lia. }
    destruct (IHe _ _ _ _ _ E1 Hctx') as [Hle1 [HsB HcsB]].
    split; [lia | split; [| exact HcsB]].
    intros x Hx. simpl in Hx. destruct Hx as [<- | Hx]; [lia | apply HsB; exact Hx].
  - destruct (infer_cs sctx e1 nv) as [[[s1 cs1] nv1] |] eqn:E1; [| discriminate].
    destruct (infer_cs sctx e2 nv1) as [[[s2 cs2] nv2] |] eqn:E2; [| discriminate].
    injection Hinf as <- <- <-.
    destruct (IHe1 _ _ _ _ _ E1 Hctx) as [Hle1 [Hs1 Hcs1]].
    assert (Hctx1 : ctx_vars_below nv1 sctx).
    { eapply Forall_impl; [| exact Hctx]. intros s Hs x Hx. pose proof (Hs x Hx). lia. }
    destruct (IHe2 _ _ _ _ _ E2 Hctx1) as [Hle2 [Hs2 Hcs2]].
    split; [lia | split].
    + intros x Hx. simpl in Hx. apply in_app_iff in Hx.
      destruct Hx as [Hx | Hx]; [pose proof (Hs1 x Hx) | pose proof (Hs2 x Hx)]; lia.
    + intros x Hx.
      assert (Hvc : forall a b, In x (vars_cs (a ++ b)) -> In x (vars_cs a) \/ In x (vars_cs b)).
      { clear. intros a b. induction a as [| [u w] a IH]; simpl; intro H; [right; exact H |].
        rewrite !in_app_iff in H |- *. destruct H as [H | [H | H]]; auto.
        destruct (IH H); auto. }
      destruct (Hvc _ _ Hx) as [H | H]; [pose proof (Hcs1 x H) | pose proof (Hcs2 x H)]; lia.
  - destruct (infer_cs sctx e nv) as [[[s0 cs0] nv0] |] eqn:E0; [| discriminate].
    injection Hinf as <- <- <-.
    destruct (IHe _ _ _ _ _ E0 Hctx) as [Hle0 [Hs0 Hcs0]].
    split; [lia | split].
    + intros x [<- | []]. lia.
    + intros x Hx. simpl in Hx. rewrite !in_app_iff in Hx. simpl in Hx.
      destruct Hx as [Hx | [<- | [<- | Hx]]].
      * pose proof (Hs0 x Hx). lia.
      * lia.
      * lia.
      * pose proof (Hcs0 x Hx). lia.
  - destruct (infer_cs sctx e nv) as [[[s0 cs0] nv0] |] eqn:E0; [| discriminate].
    injection Hinf as <- <- <-.
    destruct (IHe _ _ _ _ _ E0 Hctx) as [Hle0 [Hs0 Hcs0]].
    split; [lia | split].
    + intros x [<- | []]. lia.
    + intros x Hx. simpl in Hx. rewrite !in_app_iff in Hx. simpl in Hx.
      destruct Hx as [Hx | [<- | [<- | Hx]]].
      * pose proof (Hs0 x Hx). lia.
      * lia.
      * lia.
      * pose proof (Hcs0 x Hx). lia.
  - destruct (infer_cs sctx e nv) as [[[s0 cs0] nv0] |] eqn:E0; [| discriminate].
    injection Hinf as <- <- <-.
    destruct (IHe _ _ _ _ _ E0 Hctx) as [Hle0 [Hs0 Hcs0]].
    split; [lia | split].
    + intros x [<- | []]. lia.
    + intros x Hx. simpl in Hx. rewrite !in_app_iff in Hx. simpl in Hx.
      destruct Hx as [Hx | [<- | Hx]].
      * pose proof (Hs0 x Hx). lia.
      * lia.
      * pose proof (Hcs0 x Hx). lia.
  - exact (IHe _ _ _ _ _ Hinf Hctx).
  - injection Hinf as <- <- <-. split; [lia | split; intros x []].
Qed.

Lemma map_eval_ext_ctx : forall bound sctx g1 g2,
  ctx_vars_below bound sctx ->
  (forall v, v < bound -> g1 v = g2 v) ->
  map (eval_sty g1) sctx = map (eval_sty g2) sctx.
Proof.
  intros bound sctx g1 g2 Hctx Hext.
  induction Hctx as [| s rest Hs Hrest IH]; simpl; [reflexivity |].
  f_equal; [apply (eval_sty_ext_below bound s g1 g2 Hs Hext) | exact IH].
Qed.

(** Completeness of constraint generation: *)
Lemma infer_cs_complete : forall Gamma e T,
  expr_has_type Gamma e T ->
  forall sctx nv g0,
    ctx_vars_below nv sctx ->
    map (eval_sty g0) sctx = Gamma ->
    exists sT cs nv' g,
      infer_cs sctx e nv = Some (sT, cs, nv') /\
      (forall v, v < nv -> g v = g0 v) /\
      satisfies g cs /\
      eval_sty g sT = T.
Proof.
  induction 1; intros sctx nv g0 Hctx Hmap.
  - (* T_Var *)
    rewrite <- Hmap in H. rewrite nth_error_map in H.
    destruct (nth_error sctx x) as [s0 |] eqn:En; [| discriminate].
    simpl in H. injection H as ET.
    exists s0, [], nv, g0. simpl. rewrite En.
    split; [reflexivity | split; [intros; reflexivity | split; [constructor | exact ET]]].
  - (* T_Const *)
    exists SNat, [], nv, g0.
    split; [reflexivity | split; [intros; reflexivity | split; [constructor | reflexivity]]].
  - (* T_Lam *)
    set (g1 := fun v => if Nat.eqb v nv then T1 else g0 v).
    assert (Hctx1 : ctx_vars_below (S nv) (SVar nv :: sctx)).
    { constructor; [intros x [<- | []]; lia |].
      eapply Forall_impl; [| exact Hctx]. intros s Hs x Hx. pose proof (Hs x Hx). lia. }
    assert (Hmap1 : map (eval_sty g1) (SVar nv :: sctx) = T1 :: Gamma).
    { simpl. unfold g1 at 1. rewrite Nat.eqb_refl. f_equal.
      rewrite <- Hmap. apply (map_eval_ext_ctx nv sctx g1 g0 Hctx).
      intros v Hv. unfold g1. destruct (Nat.eqb_spec v nv); [lia | reflexivity]. }
    destruct (IHexpr_has_type (SVar nv :: sctx) (S nv) g1 Hctx1 Hmap1)
      as [sB [csB [nv' [g [Hinf [Hg [Hsat Hev]]]]]]].
    exists (SArrow (SVar nv) sB), csB, nv', g.
    simpl. rewrite Hinf. split; [reflexivity | split; [| split]].
    + intros v Hv. rewrite (Hg v ltac:(lia)). unfold g1.
      destruct (Nat.eqb_spec v nv); [lia | reflexivity].
    + exact Hsat.
    + simpl. rewrite Hev. rewrite (Hg nv ltac:(lia)). unfold g1. rewrite Nat.eqb_refl. reflexivity.
  - (* T_App *)
    destruct (IHexpr_has_type1 sctx nv g0 Hctx Hmap)
      as [s1 [cs1 [nv1 [g1 [Hinf1 [Hg1 [Hsat1 Hev1]]]]]]].
    destruct (infer_cs_vars f sctx nv s1 cs1 nv1 Hinf1 Hctx) as [Hle1 [Hs1 Hcs1]].
    assert (Hctx1 : ctx_vars_below nv1 sctx).
    { eapply Forall_impl; [| exact Hctx]. intros s Hs x Hx. pose proof (Hs x Hx). lia. }
    assert (Hmap1 : map (eval_sty g1) sctx = Gamma).
    { rewrite <- Hmap. apply (map_eval_ext_ctx nv sctx g1 g0 Hctx Hg1). }
    destruct (IHexpr_has_type2 sctx nv1 g1 Hctx1 Hmap1)
      as [s2 [cs2 [nv2 [g2 [Hinf2 [Hg2 [Hsat2 Hev2]]]]]]].
    destruct (infer_cs_vars a sctx nv1 s2 cs2 nv2 Hinf2 Hctx1) as [Hle2 [Hs2 Hcs2]].
    set (g3 := fun v => if Nat.eqb v nv2 then T2 else g2 v).
    assert (Hg3_ext : forall v, v < nv2 -> g3 v = g2 v).
    { intros v Hv. unfold g3. destruct (Nat.eqb_spec v nv2); [lia | reflexivity]. }
    exists (SVar nv2), ((s1, SArrow s2 (SVar nv2)) :: cs1 ++ cs2), (S nv2), g3.
    simpl. rewrite Hinf1, Hinf2. split; [reflexivity | split; [| split]].
    + intros v Hv. rewrite (Hg3_ext v ltac:(lia)), (Hg2 v ltac:(lia)), (Hg1 v Hv). reflexivity.
    + constructor.
      * simpl.
        assert (Hs1' : vars_below nv2 s1) by (intros x Hx; pose proof (Hs1 x Hx); lia).
        rewrite (eval_sty_ext_below nv2 s1 g3 g2 Hs1' Hg3_ext).
        rewrite (eval_sty_ext_below nv1 s1 g2 g1 Hs1 Hg2), Hev1.
        rewrite (eval_sty_ext_below nv2 s2 g3 g2 Hs2 Hg3_ext), Hev2.
        unfold g3. rewrite Nat.eqb_refl. reflexivity.
      * apply satisfies_app. split.
        -- apply (satisfies_ext_below nv2 cs1 g2 g3).
           ++ intros x Hx; pose proof (Hcs1 x Hx); lia.
           ++ intro; symmetry; apply Hg3_ext; assumption.
           ++ apply (satisfies_ext_below nv1 cs1 g1 g2 Hcs1); [intro; symmetry; apply Hg2; assumption | exact Hsat1].
        -- apply (satisfies_ext_below nv2 cs2 g2 g3 Hcs2); [intro; symmetry; apply Hg3_ext; assumption | exact Hsat2].
    + simpl. unfold g3. rewrite Nat.eqb_refl. reflexivity.
  - (* T_Pair *)
    destruct (IHexpr_has_type1 sctx nv g0 Hctx Hmap)
      as [s1 [cs1 [nv1 [g1 [Hinf1 [Hg1 [Hsat1 Hev1]]]]]]].
    destruct (infer_cs_vars e1 sctx nv s1 cs1 nv1 Hinf1 Hctx) as [Hle1 [Hs1 Hcs1]].
    assert (Hctx1 : ctx_vars_below nv1 sctx).
    { eapply Forall_impl; [| exact Hctx]. intros s Hs x Hx. pose proof (Hs x Hx). lia. }
    assert (Hmap1 : map (eval_sty g1) sctx = Gamma).
    { rewrite <- Hmap. apply (map_eval_ext_ctx nv sctx g1 g0 Hctx Hg1). }
    destruct (IHexpr_has_type2 sctx nv1 g1 Hctx1 Hmap1)
      as [s2 [cs2 [nv2 [g2 [Hinf2 [Hg2 [Hsat2 Hev2]]]]]]].
    exists (SPair s1 s2), (cs1 ++ cs2), nv2, g2.
    simpl. rewrite Hinf1, Hinf2. split; [reflexivity | split; [| split]].
    + intros v Hv. rewrite (Hg2 v ltac:(lia)), (Hg1 v Hv). reflexivity.
    + apply satisfies_app. split.
      * apply (satisfies_ext_below nv1 cs1 g1 g2 Hcs1); [intro; symmetry; apply Hg2; assumption | exact Hsat1].
      * exact Hsat2.
    + simpl. rewrite (eval_sty_ext_below nv1 s1 g2 g1 Hs1 Hg2), Hev1, Hev2. reflexivity.
  - (* T_Fst *)
    destruct (IHexpr_has_type sctx nv g0 Hctx Hmap)
      as [s0 [cs0 [nv0 [g1 [Hinf0 [Hg1 [Hsat0 Hev0]]]]]]].
    destruct (infer_cs_vars e sctx nv s0 cs0 nv0 Hinf0 Hctx) as [Hle0 [Hs0 Hcs0]].
    set (g2 := fun v => if Nat.eqb v nv0 then T1 else if Nat.eqb v (S nv0) then T2 else g1 v).
    assert (Hg2_ext : forall v, v < nv0 -> g2 v = g1 v).
    { intros v Hv. unfold g2. destruct (Nat.eqb_spec v nv0); [lia |].
      destruct (Nat.eqb_spec v (S nv0)); [lia | reflexivity]. }
    exists (SVar nv0), ((s0, SPair (SVar nv0) (SVar (S nv0))) :: cs0), (S (S nv0)), g2.
    simpl. rewrite Hinf0. split; [reflexivity | split; [| split]].
    + intros v Hv. rewrite (Hg2_ext v ltac:(lia)), (Hg1 v Hv). reflexivity.
    + constructor.
      * simpl. rewrite (eval_sty_ext_below nv0 s0 g2 g1 Hs0 Hg2_ext), Hev0.
        unfold g2. rewrite !Nat.eqb_refl.
        destruct (Nat.eqb_spec (S nv0) nv0); [lia | reflexivity].
      * apply (satisfies_ext_below nv0 cs0 g1 g2 Hcs0); [intro; symmetry; apply Hg2_ext; assumption | exact Hsat0].
    + simpl. unfold g2. rewrite Nat.eqb_refl. reflexivity.
  - (* T_Snd *)
    destruct (IHexpr_has_type sctx nv g0 Hctx Hmap)
      as [s0 [cs0 [nv0 [g1 [Hinf0 [Hg1 [Hsat0 Hev0]]]]]]].
    destruct (infer_cs_vars e sctx nv s0 cs0 nv0 Hinf0 Hctx) as [Hle0 [Hs0 Hcs0]].
    set (g2 := fun v => if Nat.eqb v nv0 then T1 else if Nat.eqb v (S nv0) then T2 else g1 v).
    assert (Hg2_ext : forall v, v < nv0 -> g2 v = g1 v).
    { intros v Hv. unfold g2. destruct (Nat.eqb_spec v nv0); [lia |].
      destruct (Nat.eqb_spec v (S nv0)); [lia | reflexivity]. }
    exists (SVar (S nv0)), ((s0, SPair (SVar nv0) (SVar (S nv0))) :: cs0), (S (S nv0)), g2.
    simpl. rewrite Hinf0. split; [reflexivity | split; [| split]].
    + intros v Hv. rewrite (Hg2_ext v ltac:(lia)), (Hg1 v Hv). reflexivity.
    + constructor.
      * simpl. rewrite (eval_sty_ext_below nv0 s0 g2 g1 Hs0 Hg2_ext), Hev0.
        unfold g2. rewrite !Nat.eqb_refl.
        destruct (Nat.eqb_spec (S nv0) nv0); [lia | reflexivity].
      * apply (satisfies_ext_below nv0 cs0 g1 g2 Hcs0); [intro; symmetry; apply Hg2_ext; assumption | exact Hsat0].
    + simpl. unfold g2. destruct (Nat.eqb_spec (S nv0) nv0); [lia |]. rewrite Nat.eqb_refl. reflexivity.
  - (* T_Observe *)
    destruct (IHexpr_has_type sctx nv g0 Hctx Hmap)
      as [s0 [cs0 [nv0 [g1 [Hinf0 [Hg1 [Hsat0 Hev0]]]]]]].
    destruct (infer_cs_vars e sctx nv s0 cs0 nv0 Hinf0 Hctx) as [Hle0 [Hs0 Hcs0]].
    set (g2 := fun v => if Nat.eqb v nv0 then T else g1 v).
    assert (Hg2_ext : forall v, v < nv0 -> g2 v = g1 v).
    { intros v Hv. unfold g2. destruct (Nat.eqb_spec v nv0); [lia | reflexivity]. }
    exists (SVar nv0), ((s0, SProcess (SVar nv0)) :: cs0), (S nv0), g2.
    simpl. rewrite Hinf0. split; [reflexivity | split; [| split]].
    + intros v Hv. rewrite (Hg2_ext v ltac:(lia)), (Hg1 v Hv). reflexivity.
    + constructor.
      * simpl. rewrite (eval_sty_ext_below nv0 s0 g2 g1 Hs0 Hg2_ext), Hev0.
        unfold g2. rewrite Nat.eqb_refl. reflexivity.
      * apply (satisfies_ext_below nv0 cs0 g1 g2 Hcs0); [intro; symmetry; apply Hg2_ext; assumption | exact Hsat0].
    + simpl. unfold g2. rewrite Nat.eqb_refl. reflexivity.
  - (* T_Resolve *)
    exact (IHexpr_has_type sctx nv g0 Hctx Hmap).
  - (* T_System *)
    exists (SSystem L), [], nv, g0.
    split; [reflexivity | split; [intros; reflexivity | split; [constructor | reflexivity]]].
Qed.

(* ---- Top-level Curry Type Inference and Type Checking Functions ---- *)

Definition default_val : nat -> Ty := fun _ => TyNat.

Definition infer_type (Gamma : TyCtx) (e : Expr) : option Ty :=
  match infer_cs (map sty_of_ty Gamma) e 0 with
  | Some (sT, cs, _) =>
      match unify cs with
      | Some sub => Some (eval_sty default_val (apply_sub sub sT))
      | None => None
      end
  | None => None
  end.

Definition check_type (Gamma : TyCtx) (e : Expr) (T : Ty) : bool :=
  match infer_cs (map sty_of_ty Gamma) e 0 with
  | Some (sT, cs, _) =>
      match unify ((sT, sty_of_ty T) :: cs) with
      | Some _ => true
      | None => false
      end
  | None => false
  end.

Lemma sty_of_ty_no_vars : forall T v, In v (vars_sty (sty_of_ty T)) -> False.
Proof.
  induction T; intros v Hv; simpl in Hv; try rewrite in_app_iff in Hv; intuition eauto.
Qed.

Lemma ctx_sty_of_ty_below_0 : forall Gamma, ctx_vars_below 0 (map sty_of_ty Gamma).
Proof.
  induction Gamma as [| T Gamma IH]; simpl; constructor.
  - intros v Hv. exfalso. exact (sty_of_ty_no_vars T v Hv).
  - exact IH.
Qed.

Lemma map_eval_sty_of_ty : forall g Gamma,
  map (eval_sty g) (map sty_of_ty Gamma) = Gamma.
Proof.
  intros g Gamma. induction Gamma as [| T Gamma IH]; simpl; [reflexivity |].
  f_equal; [apply eval_sty_of_ty | exact IH].
Qed.

(** ★ SOUNDNESS OF CURRY TYPE INFERENCE: *)
Theorem infer_type_sound : forall Gamma e T,
  infer_type Gamma e = Some T -> expr_has_type Gamma e T.
Proof.
  intros Gamma e T H. unfold infer_type in H.
  destruct (infer_cs (map sty_of_ty Gamma) e 0) as [[[sT cs] nv] |] eqn:Einf; [| discriminate].
  destruct (unify cs) as [sub |] eqn:Eun; [| discriminate].
  injection H as <-.
  pose proof (unify_sound cs sub default_val Eun) as Hsat.
  pose proof (infer_cs_sound e (map sty_of_ty Gamma) 0 sT cs nv Einf _ Hsat) as Hty.
  rewrite map_eval_sty_of_ty in Hty.
  rewrite eval_sub_eq in Hty.
  exact Hty.
Qed.

(** ★ COMPLETENESS OF CURRY TYPE INFERENCE (typable iff inference succeeds): *)
Theorem infer_type_iff : forall Gamma e,
  (exists T, infer_type Gamma e = Some T) <-> (exists T, expr_has_type Gamma e T).
Proof.
  intros Gamma e. split.
  - intros [T HT]. exists T. exact (infer_type_sound Gamma e T HT).
  - intros [T HT].
    destruct (infer_cs_complete Gamma e T HT (map sty_of_ty Gamma) 0 default_val
                (ctx_sty_of_ty_below_0 Gamma) (map_eval_sty_of_ty default_val Gamma))
      as [sT [cs [nv' [g [Einf [_ [Hsat _]]]]]]].
    unfold infer_type. rewrite Einf.
    destruct (proj2 (unify_iff_satisfiable cs) (ex_intro _ g Hsat)) as [sub Hsub].
    rewrite Hsub. eexists. reflexivity.
Qed.

(** ★ EXACT DECISION PROCEDURE FOR ANY CURRY TYPING JUDGMENT Gamma |- e : T: *)
Theorem check_type_iff : forall Gamma e T,
  check_type Gamma e T = true <-> expr_has_type Gamma e T.
Proof.
  intros Gamma e T. unfold check_type. split.
  - intro H.
    destruct (infer_cs (map sty_of_ty Gamma) e 0) as [[[sT cs] nv] |] eqn:Einf; [| discriminate].
    destruct (unify ((sT, sty_of_ty T) :: cs)) as [sub |] eqn:Eun; [| discriminate].
    pose proof (unify_sound _ sub default_val Eun) as Hsat.
    inversion Hsat as [| ? ? Heq Hcs]; subst. simpl in Heq.
    rewrite eval_sty_of_ty in Heq.
    pose proof (infer_cs_sound e (map sty_of_ty Gamma) 0 sT cs nv Einf _ Hcs) as Hty.
    rewrite map_eval_sty_of_ty in Hty.
    rewrite Heq in Hty. exact Hty.
  - intro HT.
    destruct (infer_cs_complete Gamma e T HT (map sty_of_ty Gamma) 0 default_val
                (ctx_sty_of_ty_below_0 Gamma) (map_eval_sty_of_ty default_val Gamma))
      as [sT [cs [nv' [g [Einf [_ [Hsat Hev]]]]]]].
    rewrite Einf.
    assert (Hsat_all : satisfies g ((sT, sty_of_ty T) :: cs)).
    { constructor; [simpl; rewrite eval_sty_of_ty; exact Hev | exact Hsat]. }
    destruct (proj2 (unify_iff_satisfiable ((sT, sty_of_ty T) :: cs))
                (ex_intro _ g Hsat_all)) as [sub Hsub].
    rewrite Hsub. reflexivity.
Qed.

(** ★ CONSTRUCTIVE SUMBOOL DECIDABILITY OF CURRY TYPABILITY: *)
Theorem typability_decidable : forall Gamma e,
  {T : Ty | expr_has_type Gamma e T} + {forall T, ~ expr_has_type Gamma e T}.
Proof.
  intros Gamma e. destruct (infer_type Gamma e) as [T |] eqn:E.
  - left. exists T. exact (infer_type_sound Gamma e T E).
  - right. intros T HT.
    destruct (proj2 (infer_type_iff Gamma e) (ex_intro _ T HT)) as [T' HT'].
    congruence.
Qed.

(** ★ ELEMENT-DRAWN BOUNDARIES FOR CURRY TYPABILITY AND TYPING (Chapter 15.5): *)
Theorem curry_typability_element_drawn :
  ElementDrawn (fun e : Expr => exists T, expr_has_type [] e T).
Proof.
  exists (fun e => match infer_type [] e with Some _ => true | None => false end).
  intro e. destruct (infer_type [] e) as [T |] eqn:E.
  - split; [intros _; exists T; exact (infer_type_sound [] e T E) | intros _; reflexivity].
  - split; [discriminate |].
    intro Hex. destruct (proj2 (infer_type_iff [] e) Hex) as [T' HT']. congruence.
Qed.

Theorem curry_typing_element_drawn :
  ElementDrawn (fun p : TyCtx * Expr * Ty =>
    expr_has_type (fst (fst p)) (snd (fst p)) (snd p)).
Proof.
  exists (fun p => check_type (fst (fst p)) (snd (fst p)) (snd p)).
  intros [[Gamma e] T]. simpl. apply check_type_iff.
Qed.

(** Concrete computational checks (unannotated identity lambda succeeds; self_apply and omega fail): *)
Example infer_unannotated_id :
  infer_type [] (ELam (EVar 0)) = Some (TyArrow TyNat TyNat).
Proof. vm_compute. reflexivity. Qed.

Example infer_self_apply_rejected :
  infer_type [] self_apply = None.
Proof. vm_compute. reflexivity. Qed.

Example infer_omega_rejected :
  infer_type [] omega = None.
Proof. vm_compute. reflexivity. Qed.

