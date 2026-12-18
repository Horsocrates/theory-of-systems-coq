(** * UniversalWhileAndInvariance.v — Self-interpreter, recursion, Post and K-invariance for WhileLanguage

    Elements: data trees; programs of WhileLanguage; continuation frames and stacks; description pairs
    Roles:    universal interpreter Univ; specializer smn; positive and negative semi-deciders; decoder D
    Rules:    small-step stack transition univ_step; lockstep interleaving; additive simulation bound

    Proves for the concrete language of cs/WhileLanguage.v (with no axioms and no premises about the language):
    - univ_universal: a single program Univ : prog satisfies exec Univ (N (code p) x) y <-> exec p x y;
    - smn_spec: a single program smn : prog computes code (specialize p a) from N (code p) a;
    - kleene_second_recursion_univ / kleene_second_recursion_code: Kleene's second recursion theorem;
    - while_tarski_no_total_truth_prog: no total predicate program of WhileLanguage defines ProgTrue;
    - diag_halts_is_re / complement_diag_halts_not_re / post_theorem: RE <> co-RE and Post's theorem
      (the pointwise determinacy forall x, Q x \/ ~ Q x is part of its statement);
    - kolmogorov_invariance_univ / kolmogorov_invariance_code / universal_decoders_bi_invariant:
      additive invariance of description length across all WhileLanguage decoders.

    STATUS: 47 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat List Lia Wf_nat.
From ToS Require Import cs.WhileLanguage.
Import ListNotations.

(* ========================================================================= *)
(* 1. Lazy branching combinators and totality calculus in WhileLanguage      *)
(* ========================================================================= *)

(** Guard P on (N flag s): if flag = L, return s without running P;
    if flag <> L, run P once on s and return its output. *)
Definition Guard (P : prog) : prog :=
  Seq (While (Fork (Quote L) (Seq Tl P))) Tl.

Lemma guard_L : forall P s, exec (Guard P) (N L s) s.
Proof.
  intros P s. unfold Guard.
  eapply ex_seq.
  - apply ex_stop. reflexivity.
  - apply (ex_tl (N L s)).
Qed.

Lemma tl_inv : forall x y, exec Tl x y -> y = tl x.
Proof. intros x y H. inversion H; subst; reflexivity. Qed.

Lemma guard_L_inv : forall P s y, exec (Guard P) (N L s) y -> y = s.
Proof.
  intros P s y H. unfold Guard in H.
  apply seq_inv in H. destruct H as [u [Hu Hy]].
  inversion Hu; subst; simpl in *.
  - inversion Hy; subst. reflexivity.
  - contradiction.
Qed.

Lemma guard_nonL : forall P flag s y,
  flag <> L -> exec P s y -> exec (Guard P) (N flag s) y.
Proof.
  intros P flag s y Hfl Hp. unfold Guard.
  eapply ex_seq.
  - eapply ex_loop.
    + simpl. exact Hfl.
    + apply ex_fork.
      * apply ex_quote.
      * eapply ex_seq; [apply (ex_tl (N flag s)) | exact Hp].
    + apply ex_stop. reflexivity.
  - apply (ex_tl (N L y)).
Qed.

Lemma guard_nonL_inv : forall P flag s y,
  flag <> L -> exec (Guard P) (N flag s) y -> exec P s y.
Proof.
  intros P flag s y Hfl H. unfold Guard in H.
  apply seq_inv in H. destruct H as [u [Hu Hy]].
  inversion Hu as [| | | | | | ? ? Hstop | ? ? y0 ? Hloop Hbody Hrest]; subst; simpl in *.
  - contradiction.
  - apply fork_inv in Hbody. destruct Hbody as [a [b [-> [Ha Hb]]]].
    apply quote_inv in Ha. subst a.
    apply seq_inv in Hb. destruct Hb as [s0 [Hs0 Hp]].
    apply tl_inv in Hs0. simpl in Hs0. subst s0.
    inversion Hrest as [| | | | | | ? ? Hst2 | ? ? ? ? Hlp2 _ _]; subst; simpl in *.
    + apply tl_inv in Hy. simpl in Hy. subst y. exact Hp.
    + contradiction.
Qed.

(** Lazy conditional IfL sel thenP elseP:
    evaluates b := sel x; if b = L runs thenP on x, else runs elseP on x. *)
Definition IfL (sel thenP elseP : prog) : prog :=
  Seq (Fork sel (Fork (Quote (N L L)) Id))
      (Seq (Guard (Fork (Quote L) (Seq Tl elseP)))
           (Guard thenP)).

Lemma ifL_true : forall sel thenP elseP x y,
  exec sel x L -> exec thenP x y -> exec (IfL sel thenP elseP) x y.
Proof.
  intros sel thenP elseP x y Hsel Hth. unfold IfL.
  eapply ex_seq.
  - apply ex_fork; [exact Hsel | apply ex_fork; [apply ex_quote | apply ex_id]].
  - eapply ex_seq.
    + apply guard_L.
    + apply guard_nonL; [discriminate | exact Hth].
Qed.

Lemma ifL_false : forall sel thenP elseP x b y,
  exec sel x b -> b <> L -> exec elseP x y -> exec (IfL sel thenP elseP) x y.
Proof.
  intros sel thenP elseP x b y Hsel Hb Hel. unfold IfL.
  eapply ex_seq.
  - apply ex_fork; [exact Hsel | apply ex_fork; [apply ex_quote | apply ex_id]].
  - eapply ex_seq.
    + apply guard_nonL; [exact Hb |].
      apply ex_fork; [apply ex_quote |].
      eapply ex_seq; [apply (ex_tl (N (N L L) x)) | exact Hel].
    + apply guard_L.
Qed.

Lemma ifL_inv : forall sel thenP elseP x b y,
  exec sel x b -> exec (IfL sel thenP elseP) x y ->
  (b = L /\ exec thenP x y) \/ (b <> L /\ exec elseP x y).
Proof.
  intros sel thenP elseP x b y Hsel H. unfold IfL in H.
  apply seq_inv in H. destruct H as [u [Hu H]].
  apply fork_inv in Hu. destruct Hu as [b0 [w [-> [Hb0 Hw]]]].
  assert (Eb : b0 = b) by (eapply exec_det; [exact Hb0 | exact Hsel]). subst b0.
  apply fork_inv in Hw. destruct Hw as [tag0 [x0 [-> [Htag Hx0]]]].
  apply quote_inv in Htag. apply id_inv in Hx0. subst tag0 x0.
  apply seq_inv in H. destruct H as [m [Hm Hy]].
  destruct b as [| b1 b2].
  - apply guard_L_inv in Hm. subst m.
    left. split; [reflexivity |].
    apply (guard_nonL_inv thenP (N L L) x y); [discriminate | exact Hy].
  - right. split; [discriminate |].
    apply guard_nonL_inv in Hm; [| discriminate].
    apply fork_inv in Hm. destruct Hm as [l0 [z [-> [Hl0 Hz]]]].
    apply quote_inv in Hl0. subst l0.
    apply seq_inv in Hz. destruct Hz as [x1 [Hx1 Hel]].
    apply tl_inv in Hx1. simpl in Hx1. subst x1.
    apply guard_L_inv in Hy. subst z. exact Hel.
Qed.

Definition total_prog (p : prog) : Prop := forall x, exists y, exec p x y.

Lemma total_id : total_prog Id.
Proof. intro x. exists x. apply ex_id. Qed.

Lemma total_hd : total_prog Hd.
Proof. intro x. exists (hd x). apply ex_hd. Qed.

Lemma total_tl : total_prog Tl.
Proof. intro x. exists (tl x). apply ex_tl. Qed.

Lemma total_quote : forall d, total_prog (Quote d).
Proof. intros d x. exists d. apply ex_quote. Qed.

Lemma total_fork : forall p q, total_prog p -> total_prog q -> total_prog (Fork p q).
Proof.
  intros p q Hp Hq x.
  destruct (Hp x) as [y Hy], (Hq x) as [z Hz].
  exists (N y z). apply ex_fork; assumption.
Qed.

Lemma total_seq : forall p q, total_prog p -> total_prog q -> total_prog (Seq p q).
Proof.
  intros p q Hp Hq x.
  destruct (Hp x) as [y Hy], (Hq y) as [z Hz].
  exists z. eapply ex_seq; eassumption.
Qed.

Lemma total_ifL : forall sel p q,
  total_prog sel -> total_prog p -> total_prog q -> total_prog (IfL sel p q).
Proof.
  intros sel p q Hsel Hp Hq x.
  destruct (Hsel x) as [[| b1 b2] Hb].
  - destruct (Hp x) as [y Hy]. exists y. apply ifL_true; assumption.
  - destruct (Hq x) as [y Hy]. exists y. eapply ifL_false; [exact Hb | discriminate | exact Hy].
Qed.

(* ========================================================================= *)
(* 2. Stack machine and Universal Self-Interpreter Univ : prog               *)
(* ========================================================================= *)

Definition f_eval_d (c : data) : data := N L c.
Definition f_after_left_d (c : data) : data := N (N L L) c.
Definition f_cons_d : data := N (N L (N L L)) L.

Definition p_ktop : prog := Seq Hd Hd.
Definition p_krest : prog := Seq Hd Tl.
Definition p_vs : prog := Tl.
Definition p_v0 : prog := Seq Tl Hd.
Definition p_vrest : prog := Seq Tl Tl.
Definition p_v1 : prog := Seq Tl (Seq Tl Hd).
Definition p_vrest2 : prog := Seq Tl (Seq Tl Tl).

Definition p_c : prog := Seq p_ktop Tl.
Definition p_ctag : prog := Seq p_c Hd.
Definition p_cpay : prog := Seq p_c Tl.

Definition mk_feval (pc : prog) : prog := Fork (Quote L) pc.
Definition mk_fafter (pc : prog) : prog := Fork (Quote (N L L)) pc.

Definition step_id : prog := Fork p_krest (Fork p_v0 p_vrest).
Definition step_hd : prog := Fork p_krest (Fork (Seq p_v0 Hd) p_vrest).
Definition step_tl : prog := Fork p_krest (Fork (Seq p_v0 Tl) p_vrest).
Definition step_quote : prog := Fork p_krest (Fork p_cpay p_vrest).

Definition step_fork : prog :=
  Fork (Fork (mk_feval (Seq p_cpay Hd))
             (Fork (mk_fafter (Seq p_cpay Tl)) p_krest))
       (Fork p_v0 (Fork p_v0 p_vrest)).

Definition step_seq : prog :=
  Fork (Fork (mk_feval (Seq p_cpay Hd))
             (Fork (mk_feval (Seq p_cpay Tl)) p_krest))
       p_vs.

Definition step_while : prog :=
  IfL (Seq p_v0 Hd)
      (Fork p_krest p_vs)
      (Fork (Fork (mk_feval p_cpay) (Fork (mk_feval p_c) p_krest)) p_vs).

Definition step_eval_leaf : prog :=
  IfL (Seq p_cpay Tl)
      step_id
      (IfL (Seq p_cpay (Seq Tl Tl))
           step_hd
           step_tl).

Definition p_r : prog := Seq p_ctag Tl.

Definition step_eval_compound : prog :=
  IfL p_r
      step_quote
      (IfL (Seq p_r Tl)
           step_fork
           (IfL (Seq p_r (Seq Tl Tl))
                step_seq
                step_while)).

Definition step_eval : prog :=
  IfL p_ctag step_eval_leaf step_eval_compound.

Definition step_after_left : prog :=
  Fork (Fork (mk_feval p_c) (Fork (Quote f_cons_d) p_krest))
       (Fork p_v1 (Fork p_v0 p_vrest2)).

Definition step_cons : prog :=
  Fork p_krest (Fork (Fork p_v1 p_v0) p_vrest2).

Definition univ_step : prog :=
  IfL (Seq p_ktop Hd)
      step_eval
      (IfL (Seq p_ktop (Seq Hd Tl))
           step_after_left
           step_cons).

Definition univ_init : prog :=
  Fork (Fork (Fork (Quote L) Hd) (Quote L))
       (Fork Tl (Quote L)).

Definition Univ : prog :=
  Seq univ_init (Seq (While univ_step) p_v0).

Lemma univ_step_total : total_prog univ_step.
Proof.
  unfold univ_step, step_eval, step_eval_leaf, step_eval_compound,
         step_id, step_hd, step_tl, step_quote, step_fork, step_seq, step_while,
         step_after_left, step_cons, mk_feval, mk_fafter,
         p_r, p_ctag, p_cpay, p_c, p_ktop, p_krest, p_vs, p_v0, p_vrest, p_v1, p_vrest2.
  repeat (first
    [ apply total_ifL
    | apply total_fork
    | apply total_seq
    | apply total_id
    | apply total_hd
    | apply total_tl
    | apply total_quote ]).
Qed.

Inductive frame : Type :=
  | FEval (p : prog)
  | FAfterLeft (q : prog)
  | FCons.

Definition enc_frame (f : frame) : data :=
  match f with
  | FEval p => f_eval_d (code p)
  | FAfterLeft q => f_after_left_d (code q)
  | FCons => f_cons_d
  end.

Fixpoint enc_k (ks : list frame) : data :=
  match ks with
  | [] => L
  | f :: kr => N (enc_frame f) (enc_k kr)
  end.

Ltac run_straight :=
  repeat (first
    [ apply ex_id
    | apply ex_hd
    | apply ex_tl
    | apply ex_quote
    | apply ex_fork
    | eapply ex_seq ]).

Lemma univ_init_exec : forall c x,
  exec univ_init (N c x) (N (N (f_eval_d c) L) (N x L)).
Proof.
  intros c x. unfold univ_init, f_eval_d.
  apply ex_fork.
  - apply ex_fork; [apply ex_fork; [apply ex_quote | apply (ex_hd (N c x))] | apply ex_quote].
  - apply ex_fork; [apply (ex_tl (N c x)) | apply ex_quote].
Qed.

Lemma univ_step_feval : forall p kr x vr,
  exec univ_step
       (N (enc_k (FEval p :: kr)) (N x vr))
       (match p with
        | Id => N (enc_k kr) (N x vr)
        | Hd => N (enc_k kr) (N (hd x) vr)
        | Tl => N (enc_k kr) (N (tl x) vr)
        | Quote d => N (enc_k kr) (N d vr)
        | Fork p1 p2 => N (enc_k (FEval p1 :: FAfterLeft p2 :: kr)) (N x (N x vr))
        | Seq p1 p2 => N (enc_k (FEval p1 :: FEval p2 :: kr)) (N x vr)
        | While p1 =>
            match hd x with
            | L => N (enc_k kr) (N x vr)
            | N _ _ => N (enc_k (FEval p1 :: FEval (While p1) :: kr)) (N x vr)
            end
        end).
Proof.
  intros p kr x vr.
  unfold univ_step.
  apply ifL_true; [unfold p_ktop; run_straight |].
  unfold step_eval.
  destruct p as [| | | d | p1 p2 | p1 p2 | p1].
  - apply ifL_true; [unfold p_ctag, p_c, p_ktop; run_straight |].
    unfold step_eval_leaf.
    apply ifL_true; [unfold p_cpay, p_c, p_ktop; run_straight |].
    unfold step_id, p_krest, p_v0, p_vrest; run_straight.
  - apply ifL_true; [unfold p_ctag, p_c, p_ktop; run_straight |].
    unfold step_eval_leaf.
    eapply ifL_false; [unfold p_cpay, p_c, p_ktop; run_straight | simpl; discriminate |].
    apply ifL_true; [unfold p_cpay, p_c, p_ktop; run_straight |].
    unfold step_hd, p_krest, p_v0, p_vrest; run_straight.
  - apply ifL_true; [unfold p_ctag, p_c, p_ktop; run_straight |].
    unfold step_eval_leaf.
    eapply ifL_false; [unfold p_cpay, p_c, p_ktop; run_straight | simpl; discriminate |].
    eapply ifL_false; [unfold p_cpay, p_c, p_ktop; run_straight | simpl; discriminate |].
    unfold step_tl, p_krest, p_v0, p_vrest; run_straight.
  - eapply ifL_false; [unfold p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    unfold step_eval_compound.
    apply ifL_true; [unfold p_r, p_ctag, p_c, p_ktop; run_straight |].
    unfold step_quote, p_krest, p_cpay, p_c, p_ktop, p_vrest; run_straight.
  - eapply ifL_false; [unfold p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    unfold step_eval_compound.
    eapply ifL_false; [unfold p_r, p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    apply ifL_true; [unfold p_r, p_ctag, p_c, p_ktop; run_straight |].
    unfold step_fork, mk_feval, mk_fafter, p_cpay, p_c, p_ktop, p_krest, p_v0, p_vrest; run_straight.
  - eapply ifL_false; [unfold p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    unfold step_eval_compound.
    eapply ifL_false; [unfold p_r, p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    eapply ifL_false; [unfold p_r, p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    apply ifL_true; [unfold p_r, p_ctag, p_c, p_ktop; run_straight |].
    unfold step_seq, mk_feval, p_cpay, p_c, p_ktop, p_krest, p_vs; run_straight.
  - eapply ifL_false; [unfold p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    unfold step_eval_compound.
    eapply ifL_false; [unfold p_r, p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    eapply ifL_false; [unfold p_r, p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    eapply ifL_false; [unfold p_r, p_ctag, p_c, p_ktop; run_straight | simpl; discriminate |].
    unfold step_while.
    destruct (hd x) as [| hx1 hx2] eqn:Ehx.
    + apply ifL_true.
      * eapply ex_seq; [unfold p_v0; run_straight |]. simpl.
        replace L with (hd x) by exact Ehx. apply (ex_hd x).
      * unfold p_krest, p_vs; run_straight.
    + eapply ifL_false.
      * eapply ex_seq; [unfold p_v0; run_straight | apply (ex_hd x)].
      * simpl. rewrite Ehx. discriminate.
      * unfold mk_feval, p_cpay, p_c, p_ktop, p_krest, p_vs; run_straight.
Qed.

Lemma univ_step_fafter : forall q kr y x vr,
  exec univ_step
       (N (enc_k (FAfterLeft q :: kr)) (N y (N x vr)))
       (N (enc_k (FEval q :: FCons :: kr)) (N x (N y vr))).
Proof.
  intros q kr y x vr. unfold univ_step.
  eapply ifL_false; [unfold p_ktop; run_straight | simpl; discriminate |].
  apply ifL_true; [unfold p_ktop; run_straight |].
  unfold step_after_left, mk_feval, p_c, p_ktop, p_krest, p_v1, p_v0, p_vrest2; run_straight.
Qed.

Lemma univ_step_fcons : forall kr z y vr,
  exec univ_step
       (N (enc_k (FCons :: kr)) (N z (N y vr)))
       (N (enc_k kr) (N (N y z) vr)).
Proof.
  intros kr z y vr. unfold univ_step.
  eapply ifL_false; [unfold p_ktop; run_straight | simpl; discriminate |].
  eapply ifL_false; [unfold p_ktop; run_straight | simpl; discriminate |].
  unfold step_cons, p_krest, p_v1, p_v0, p_vrest2; run_straight.
Qed.

Lemma exec_to_univ_loop : forall p x y,
  exec p x y ->
  forall kr vr z,
    exec (While univ_step) (N (enc_k kr) (N y vr)) z ->
    exec (While univ_step) (N (enc_k (FEval p :: kr)) (N x vr)) z.
Proof.
  induction 1; intros kr vr w Hcont.
  - eapply ex_loop; [simpl; discriminate | apply (univ_step_feval Id) | exact Hcont].
  - eapply ex_loop; [simpl; discriminate | apply (univ_step_feval Hd) | exact Hcont].
  - eapply ex_loop; [simpl; discriminate | apply (univ_step_feval Tl) | exact Hcont].
  - eapply ex_loop; [simpl; discriminate | apply (univ_step_feval (Quote d)) | exact Hcont].
  - eapply ex_loop; [simpl; discriminate | apply (univ_step_feval (Fork p q)) |].
    apply IHexec1.
    eapply ex_loop; [simpl; discriminate | apply univ_step_fafter |].
    apply IHexec2.
    eapply ex_loop; [simpl; discriminate | apply univ_step_fcons | exact Hcont].
  - eapply ex_loop; [simpl; discriminate | apply (univ_step_feval (Seq p q)) |].
    apply IHexec1. apply IHexec2. exact Hcont.
  - eapply ex_loop; [simpl; discriminate | |].
    + pose proof (univ_step_feval (While p) kr x vr) as Hs.
      rewrite H in Hs. exact Hs.
    + exact Hcont.
  - eapply ex_loop; [simpl; discriminate | |].
    + pose proof (univ_step_feval (While p) kr x vr) as Hs.
      destruct (hd x) eqn:Ehx; [contradiction | exact Hs].
    + apply IHexec1. apply IHexec2. exact Hcont.
Qed.

Inductive loop_n (B : prog) : nat -> data -> data -> Prop :=
  | ln_stop : forall x, hd x = L -> loop_n B 0 x x
  | ln_step : forall n x y z, hd x <> L -> exec B x y -> loop_n B n y z -> loop_n B (S n) x z.

Lemma while_iff_loop_n : forall B s z,
  exec (While B) s z <-> exists n, loop_n B n s z.
Proof.
  intros B s z. split.
  - intro H. remember (While B) as W eqn:EW.
    induction H; try discriminate EW.
    + injection EW as ->. exists 0. apply ln_stop. exact H.
    + injection EW as ->. destruct (IHexec2 eq_refl) as [n Hn].
      exists (S n). eapply ln_step; [exact H | exact H0 | exact Hn].
  - intros [n Hn]. induction Hn.
    + apply ex_stop. exact H.
    + eapply ex_loop; [exact H | exact H0 | exact IHHn].
Qed.

Lemma eval_frame_sound : forall n p kr x vr z,
  loop_n univ_step n (N (enc_k (FEval p :: kr)) (N x vr)) z ->
  exists y m, m < n /\ exec p x y /\ loop_n univ_step m (N (enc_k kr) (N y vr)) z.
Proof.
  intro n. induction n as [n IH] using (well_founded_induction lt_wf).
  intros p kr x vr z Hloop.
  inversion Hloop as [? Hhd | n1 ? s1 ? Hhd Hstep Hrest]; subst.
  { simpl in Hhd. discriminate Hhd. }
  pose proof (univ_step_feval p kr x vr) as Hdet_step.
  assert (Es1 : s1 = match p with
                     | Id => N (enc_k kr) (N x vr)
                     | Hd => N (enc_k kr) (N (hd x) vr)
                     | Tl => N (enc_k kr) (N (tl x) vr)
                     | Quote d => N (enc_k kr) (N d vr)
                     | Fork p1 p2 => N (enc_k (FEval p1 :: FAfterLeft p2 :: kr)) (N x (N x vr))
                     | Seq p1 p2 => N (enc_k (FEval p1 :: FEval p2 :: kr)) (N x vr)
                     | While p1 =>
                         match hd x with
                         | L => N (enc_k kr) (N x vr)
                         | N _ _ => N (enc_k (FEval p1 :: FEval (While p1) :: kr)) (N x vr)
                         end
                     end)
    by (eapply exec_det; [exact Hstep | exact Hdet_step]).
  subst s1.
  destruct p as [| | | d | p1 p2 | p1 p2 | p1].
  - exists x, n1. split; [lia | split; [apply ex_id | exact Hrest]].
  - exists (hd x), n1. split; [lia | split; [apply ex_hd | exact Hrest]].
  - exists (tl x), n1. split; [lia | split; [apply ex_tl | exact Hrest]].
  - exists d, n1. split; [lia | split; [apply ex_quote | exact Hrest]].
  - destruct (IH n1 ltac:(lia) p1 (FAfterLeft p2 :: kr) x (N x vr) z Hrest)
      as [y1 [m1 [Hm1 [Hp1 Hloop1]]]].
    inversion Hloop1 as [? Hhd1 | m1' ? s2 ? Hhd1 Hstep1 Hrest1]; subst.
    { simpl in Hhd1. discriminate Hhd1. }
    pose proof (univ_step_fafter p2 kr y1 x vr) as Hfa.
    assert (Es2 : s2 = N (enc_k (FEval p2 :: FCons :: kr)) (N x (N y1 vr)))
      by (eapply exec_det; [exact Hstep1 | exact Hfa]).
    subst s2.
    destruct (IH m1' ltac:(lia) p2 (FCons :: kr) x (N y1 vr) z Hrest1)
      as [y2 [m2 [Hm2 [Hp2 Hloop2]]]].
    inversion Hloop2 as [? Hhd2 | m2' ? s3 ? Hhd2 Hstep2 Hrest2]; subst.
    { simpl in Hhd2. discriminate Hhd2. }
    pose proof (univ_step_fcons kr y2 y1 vr) as Hfc.
    assert (Es3 : s3 = N (enc_k kr) (N (N y1 y2) vr))
      by (eapply exec_det; [exact Hstep2 | exact Hfc]).
    subst s3.
    exists (N y1 y2), m2'. split; [lia | split; [apply ex_fork; assumption | exact Hrest2]].
  - destruct (IH n1 ltac:(lia) p1 (FEval p2 :: kr) x vr z Hrest)
      as [u [m1 [Hm1 [Hp1 Hloop1]]]].
    destruct (IH m1 ltac:(lia) p2 kr u vr z Hloop1)
      as [y [m2 [Hm2 [Hp2 Hloop2]]]].
    exists y, m2. split; [lia | split; [eapply ex_seq; eassumption | exact Hloop2]].
  - destruct (hd x) as [| hx1 hx2] eqn:Ehx.
    + exists x, n1. split; [lia | split; [apply ex_stop; exact Ehx | exact Hrest]].
    + destruct (IH n1 ltac:(lia) p1 (FEval (While p1) :: kr) x vr z Hrest)
        as [u [m1 [Hm1 [Hp1 Hloop1]]]].
      destruct (IH m1 ltac:(lia) (While p1) kr u vr z Hloop1)
        as [y [m2 [Hm2 [Hp2 Hloop2]]]].
      exists y, m2. split; [lia | split; [| exact Hloop2]].
      eapply ex_loop; [rewrite Ehx; discriminate | exact Hp1 | exact Hp2].
Qed.

(** ★ UNIVERSAL SELF-INTERPRETER THEOREM:
    Univ : prog interprets every program code of WhileLanguage faithfully in both directions. *)
Theorem univ_universal : forall p x y,
  exec Univ (N (code p) x) y <-> exec p x y.
Proof.
  intros p x y. split; intro H.
  - unfold Univ in H.
    apply seq_inv in H. destruct H as [s0 [Hs0 H]].
    assert (Es0 : s0 = N (enc_k [FEval p]) (N x L))
      by (eapply exec_det; [exact Hs0 | apply univ_init_exec]).
    subst s0.
    apply seq_inv in H. destruct H as [sf [Hloop Hout]].
    apply while_iff_loop_n in Hloop. destruct Hloop as [n Hn].
    destruct (eval_frame_sound n p [] x L sf Hn) as [v [m [_ [Hp Hend]]]].
    inversion Hend as [? _ | ? ? ? ? Hhd _ _]; subst.
    + unfold p_v0 in Hout. apply seq_inv in Hout. destruct Hout as [vs [Hvs Hy]].
      apply tl_inv in Hvs. apply hd_inv in Hy. simpl in Hvs, Hy. subst vs y. exact Hp.
    + simpl in Hhd. contradiction.
  - unfold Univ.
    eapply ex_seq; [apply univ_init_exec |].
    eapply ex_seq.
    + change (N (N (f_eval_d (code p)) L) (N x L)) with (N (enc_k [FEval p]) (N x L)).
      eapply exec_to_univ_loop; [exact H |].
      apply ex_stop. reflexivity.
    + unfold p_v0. eapply ex_seq; [apply ex_tl | apply ex_hd].
Qed.

Corollary univ_halts_iff : forall p x,
  Halts Univ (N (code p) x) <-> Halts p x.
Proof.
  intros p x. split; intros [y Hy]; exists y; apply univ_universal; exact Hy.
Qed.

(** Connection to loop_n: Halts p x iff the universal small-step loop terminates from univ_init. *)
Lemma halts_iff_univ_loop_n : forall p x,
  Halts p x <-> exists n z, loop_n univ_step n (N (N (f_eval_d (code p)) L) (N x L)) z.
Proof.
  intros p x. rewrite <- univ_halts_iff. split.
  - intros [y Hy]. unfold Univ in Hy.
    apply seq_inv in Hy. destruct Hy as [s0 [Hs0 Hy]].
    assert (Es0 : s0 = N (N (f_eval_d (code p)) L) (N x L))
      by (eapply exec_det; [exact Hs0 | apply univ_init_exec]).
    subst s0.
    apply seq_inv in Hy. destruct Hy as [z [Hz _]].
    apply while_iff_loop_n in Hz. destruct Hz as [n Hn]. exists n, z. exact Hn.
  - intros [n [z Hn]]. exists (hd (tl z)).
    unfold Univ. eapply ex_seq; [apply univ_init_exec |].
    eapply ex_seq.
    + apply while_iff_loop_n. exists n. exact Hn.
    + unfold p_v0. eapply ex_seq; [apply ex_tl | apply ex_hd].
Qed.

(* ========================================================================= *)
(* 3. The s-m-n Specializer and Kleene's Second Recursion Theorem            *)
(* ========================================================================= *)

Definition specialize (p : prog) (a : data) : prog :=
  Seq (Fork (Quote a) Id) p.

Lemma specialize_spec : forall p a x y,
  exec (specialize p a) x y <-> exec p (N a x) y.
Proof.
  intros p a x y. unfold specialize. split; intro H.
  - apply seq_inv in H. destruct H as [u [Hu Hp]].
    apply fork_inv in Hu. destruct Hu as [c [d [-> [Hc Hd]]]].
    apply quote_inv in Hc. apply id_inv in Hd. subst c d. exact Hp.
  - eapply ex_seq; [apply ex_fork; [apply ex_quote | apply ex_id] | exact H].
Qed.

Definition smn : prog :=
  Fork (Quote (N L (N L (N L L))))
       (Fork (Fork (Quote (N L (N L L)))
                   (Fork (Fork (Quote (N L L)) Tl)
                         (Quote (code Id))))
             Hd).

Theorem smn_spec : forall p a,
  exec smn (N (code p) a) (code (specialize p a)).
Proof.
  intros p a. unfold smn, specialize. cbn [code].
  repeat (first [apply ex_fork | apply ex_quote]).
  - apply (ex_tl (N (code p) a)).
  - apply (ex_hd (N (code p) a)).
Qed.

Definition kleene_body (t : prog) : prog :=
  Seq (Fork (Seq (Fork Hd Hd) (Seq smn t)) Tl) Univ.

Definition kleene_fix (t : prog) : prog :=
  specialize (kleene_body t) (code (kleene_body t)).

(** ★ KLEENE'S SECOND RECURSION THEOREM (universal form, 0 premises): *)
Theorem kleene_second_recursion_univ : forall t d x y,
  exec t (code (kleene_fix t)) d ->
  (exec (kleene_fix t) x y <-> exec Univ (N d x) y).
Proof.
  intros t d x y Ht.
  unfold kleene_fix at 1. rewrite specialize_spec.
  set (kb := kleene_body t).
  change (kleene_fix t) with (specialize kb (code kb)) in Ht.
  unfold kb at 1. unfold kleene_body. split; intro H.
  - apply seq_inv in H. destruct H as [u [Hu H]].
    apply fork_inv in Hu. destruct Hu as [d0 [x0 [-> [Hd0 Hx0]]]].
    apply tl_inv in Hx0. cbn [tl] in Hx0. subst x0.
    apply seq_inv in Hd0. destruct Hd0 as [cc [Hcc Hd0]].
    apply fork_inv in Hcc. destruct Hcc as [c1 [c2 [-> [Hc1 Hc2]]]].
    apply hd_inv in Hc1. apply hd_inv in Hc2. cbn [hd] in Hc1, Hc2. subst c1 c2.
    apply seq_inv in Hd0. destruct Hd0 as [sc [Hsc Ht0]].
    assert (Esc : sc = code (specialize kb (code kb)))
      by (eapply exec_det; [exact Hsc | apply (smn_spec kb (code kb))]).
    subst sc.
    assert (Ed : d0 = d) by (eapply exec_det; [exact Ht0 | exact Ht]).
    subst d0. exact H.
  - eapply ex_seq; [| exact H].
    apply ex_fork; [| apply (ex_tl (N (code kb) x))].
    eapply ex_seq; [apply ex_fork; [apply (ex_hd (N (code kb) x)) | apply (ex_hd (N (code kb) x))] |].
    cbn [hd]. eapply ex_seq; [apply (smn_spec kb (code kb)) | exact Ht].
Qed.

(** ★ KLEENE'S SECOND RECURSION THEOREM (code-transformer form, 0 premises): *)
Theorem kleene_second_recursion_code : forall t : prog,
  (forall p, exists q, exec t (code p) (code q)) ->
  exists e q : prog, exec t (code e) (code q) /\ same e q.
Proof.
  intros t Htot.
  destruct (Htot (kleene_fix t)) as [q Hq].
  exists (kleene_fix t), q. split; [exact Hq |].
  intros x y.
  rewrite (kleene_second_recursion_univ t (code q) x y Hq).
  apply univ_universal.
Qed.

(* ========================================================================= *)
(* 4. Tarski's Undefinability of Computational Truth on WhileLanguage        *)
(* ========================================================================= *)

Definition ProgTrue (S : prog) : Prop := exec S L tt_.

Definition inst_prog (F G : prog) : prog := Seq (Quote (code G)) F.

Definition self_inst_code : prog :=
  Fork (Quote (N L (N L (N L L))))
       (Fork (Fork (Quote (N L L)) Id) Id).

Lemma self_inst_code_spec : forall a : prog,
  exec self_inst_code (code a) (code (inst_prog a a)).
Proof.
  intro a. unfold self_inst_code, inst_prog. cbn [code].
  repeat (first [apply ex_fork | apply ex_quote | apply ex_id]).
Qed.

Definition is_total_pred_prog (P : prog) : Prop :=
  forall x, exec P x tt_ \/ exec P x ff_.

(** ★ TARSKI'S UNDEFINABILITY ON WHILELANGUAGE (infinite Turing-complete syntax): *)
Theorem while_tarski_no_total_truth_prog :
  ~ exists Tr : prog,
      is_total_pred_prog Tr /\
      forall S : prog, exec Tr (code S) tt_ <-> ProgTrue S.
Proof.
  intros [Tr [Htot Htr]].
  set (LiarF := Seq self_inst_code (Seq Tr Not)).
  set (LiarS := inst_prog LiarF LiarF).
  destruct (Htot (code LiarS)) as [Htt | Hff].
  - assert (Htrue : ProgTrue LiarS) by (apply Htr; exact Htt).
    unfold ProgTrue, LiarS, inst_prog in Htrue.
    apply seq_inv in Htrue. destruct Htrue as [c [Hc Hlf]].
    apply quote_inv in Hc. subst c.
    unfold LiarF in Hlf. apply seq_inv in Hlf. destruct Hlf as [ci [Hci Htn]].
    assert (Eci : ci = code LiarS)
      by (eapply exec_det; [exact Hci | apply self_inst_code_spec]).
    subst ci.
    apply seq_inv in Htn. destruct Htn as [b [Hb Hnot]].
    assert (Eb : b = tt_) by (eapply exec_det; [exact Hb | exact Htt]).
    subst b.
    assert (Eff : tt_ = ff_) by (eapply exec_det; [exact Hnot | apply not_tt]).
    discriminate Eff.
  - assert (Hfalse : ProgTrue LiarS).
    { unfold ProgTrue, LiarS, inst_prog.
      eapply ex_seq; [apply ex_quote |].
      unfold LiarF. eapply ex_seq; [apply self_inst_code_spec |].
      eapply ex_seq; [exact Hff | apply not_ff]. }
    apply Htr in Hfalse.
    assert (Ett : tt_ = ff_) by (eapply exec_det; [exact Hfalse | exact Hff]).
    discriminate Ett.
Qed.

(* ========================================================================= *)
(* 5. Post's Theorem and RE <> co-RE on WhileLanguage                        *)
(* ========================================================================= *)

Definition re_data (Q : data -> Prop) : Prop :=
  exists p : prog, forall x, Q x <-> Halts p x.

Definition decidable_data (Q : data -> Prop) : Prop :=
  exists r : prog, forall x,
    (exec r x tt_ /\ Q x) \/ (exec r x ff_ /\ ~ Q x).

Definition DiagHalts (c : data) : Prop := Halts Univ (N c c).

Lemma diag_halts_on_code : forall p, DiagHalts (code p) <-> Halts p (code p).
Proof. intro p. unfold DiagHalts. apply univ_halts_iff. Qed.

Theorem diag_halts_is_re : re_data DiagHalts.
Proof.
  exists (Seq (Fork Id Id) Univ). intro c. unfold DiagHalts. split.
  - intros [y Hy]. exists y. eapply ex_seq; [apply ex_fork; apply ex_id | exact Hy].
  - intros [y Hy]. apply seq_inv in Hy. destruct Hy as [u [Hu Hy]].
    apply fork_inv in Hu. destruct Hu as [a [b [-> [Ha Hb]]]].
    apply id_inv in Ha. apply id_inv in Hb. subst a b. exists y. exact Hy.
Qed.

(** Constructive proof (0 axioms, no LEM) that the complement of DiagHalts is NOT RE. *)
Theorem complement_diag_halts_not_re : ~ re_data (fun c => ~ DiagHalts c).
Proof.
  intros [p Hp].
  pose proof (Hp (code p)) as Hc.
  rewrite diag_halts_on_code in Hc.
  destruct Hc as [H1 H2].
  assert (Hnh : ~ Halts p (code p)).
  { intro Hh. exact (H2 Hh Hh). }
  exact (Hnh (H1 Hnh)).
Qed.

Corollary re_neq_co_re : exists Q : data -> Prop,
  re_data Q /\ ~ re_data (fun x => ~ Q x).
Proof.
  exists DiagHalts. split; [exact diag_halts_is_re | exact complement_diag_halts_not_re].
Qed.

(** Every decidable predicate is RE and co-RE. *)
Lemma decidable_implies_re : forall Q, decidable_data Q -> re_data Q.
Proof.
  intros Q [r Hr].
  exists (Seq r (IfL Hd Never Id)). intro x.
  destruct (Hr x) as [[He HQ] | [He HnQ]].
  - split; intro H.
    + exists tt_. eapply ex_seq; [exact He |].
      eapply ifL_false; [apply (ex_hd tt_) | discriminate | apply ex_id].
    + exact HQ.
  - split; intro H; [contradiction | exfalso].
    destruct H as [y Hy]. apply seq_inv in Hy. destruct Hy as [b [Hb Hy]].
    assert (Eb : b = ff_) by (eapply exec_det; [exact Hb | exact He]). subst b.
    destruct (ifL_inv Hd Never Id ff_ L y (ex_hd ff_) Hy) as [[_ Hnev] | [Hne _]].
    + apply (never_diverges ff_). exists y. exact Hnev.
    + exact (Hne eq_refl).
Qed.

Lemma decidable_complement : forall Q,
  decidable_data Q -> decidable_data (fun x => ~ Q x).
Proof.
  intros Q [r Hr]. exists (Seq r Not). intro x.
  destruct (Hr x) as [[He HQ] | [He HnQ]].
  - right. split; [eapply ex_seq; [exact He | apply not_tt] | intro Hn; exact (Hn HQ)].
  - left. split; [eapply ex_seq; [exact He | apply not_ff] | exact HnQ].
Qed.

Corollary decidable_strictly_inside_re :
  (forall Q, decidable_data Q -> re_data Q) /\
  (exists Q, re_data Q /\ ~ decidable_data Q).
Proof.
  split; [exact decidable_implies_re |].
  exists DiagHalts. split; [exact diag_halts_is_re |].
  intro Hdec. apply complement_diag_halts_not_re.
  exact (decidable_implies_re _ (decidable_complement _ Hdec)).
Qed.

(** Lockstep small-step interleaver inside WhileLanguage for Post's theorem: *)
Definition post_s1 : prog := Seq Tl (Seq Tl Hd).
Definition post_s2 : prog := Seq Tl (Seq Tl Tl).

Definition post_body : prog :=
  IfL (Seq post_s1 Hd)
      (Fork (Quote L) (Fork (Quote tt_) (Fork post_s1 post_s2)))
      (IfL (Seq post_s2 Hd)
           (Fork (Quote L) (Fork (Quote ff_) (Fork post_s1 post_s2)))
           (Fork (Quote tt_)
                 (Fork (Quote L)
                       (Fork (Seq post_s1 univ_step)
                             (Seq post_s2 univ_step))))).

Definition mk_init_for (p : prog) : prog :=
  Seq (Fork (Quote (code p)) Id) univ_init.

Definition post_decider (p_yes p_no : prog) : prog :=
  Seq (Fork (Quote tt_)
            (Fork (Quote L)
                  (Fork (mk_init_for p_yes) (mk_init_for p_no))))
      (Seq (While post_body) (Seq Tl Hd)).

Lemma mk_init_for_exec : forall p x,
  exec (mk_init_for p) x (N (N (f_eval_d (code p)) L) (N x L)).
Proof.
  intros p x. unfold mk_init_for.
  eapply ex_seq; [apply ex_fork; [apply ex_quote | apply ex_id] | apply univ_init_exec].
Qed.

Lemma post_loop_yes : forall n s1 z1,
  loop_n univ_step n s1 z1 ->
  forall s2,
    (forall k w2, ~ loop_n univ_step k s2 w2) ->
    exists w, exec (While post_body) (N tt_ (N L (N s1 s2))) (N L (N tt_ w)).
Proof.
  induction 1 as [s1 Hhd1 | n s1 s1' z1 Hhd1 Hst1 Hln1 IH]; intros s2 Hno2.
  - exists (N s1 s2).
    eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
    unfold post_body. apply ifL_true.
    + eapply ex_seq; [unfold post_s1; run_straight |]. simpl.
      replace L with (hd s1) by exact Hhd1. apply (ex_hd s1).
    + unfold post_s1, post_s2; run_straight.
  - destruct (hd s2) as [| a2 b2] eqn:Eh2.
    + exfalso. apply (Hno2 0 s2). apply ln_stop. exact Eh2.
    + destruct (univ_step_total s2) as [s2' Hst2].
      assert (Hno2' : forall k w2, ~ loop_n univ_step k s2' w2).
      { intros k w2 Hk. apply (Hno2 (S k) w2).
        eapply ln_step; [rewrite Eh2; discriminate | exact Hst2 | exact Hk]. }
      destruct (IH s2' Hno2') as [w Hw].
      exists w. eapply ex_loop; [discriminate | | exact Hw].
      unfold post_body.
      eapply ifL_false.
      * eapply ex_seq; [unfold post_s1; run_straight | apply (ex_hd s1)].
      * simpl. exact Hhd1.
      * eapply ifL_false.
        -- eapply ex_seq; [unfold post_s2; run_straight | apply (ex_hd s2)].
        -- simpl. rewrite Eh2. discriminate.
        -- apply ex_fork; [apply ex_quote |].
           apply ex_fork; [apply ex_quote |].
           apply ex_fork.
           ++ eapply ex_seq; [unfold post_s1; run_straight | exact Hst1].
           ++ eapply ex_seq; [unfold post_s2; run_straight | exact Hst2].
Qed.

Lemma post_loop_no : forall n s2 z2,
  loop_n univ_step n s2 z2 ->
  forall s1,
    (forall k w1, ~ loop_n univ_step k s1 w1) ->
    exists w, exec (While post_body) (N tt_ (N L (N s1 s2))) (N L (N ff_ w)).
Proof.
  induction 1 as [s2 Hhd2 | n s2 s2' z2 Hhd2 Hst2 Hln2 IH]; intros s1 Hno1.
  - destruct (hd s1) as [| a1 b1] eqn:Eh1.
    + exfalso. apply (Hno1 0 s1). apply ln_stop. exact Eh1.
    + exists (N s1 s2).
      eapply ex_loop; [discriminate | | apply ex_stop; reflexivity].
      unfold post_body.
      eapply ifL_false.
      * eapply ex_seq; [unfold post_s1; run_straight | apply (ex_hd s1)].
      * simpl. rewrite Eh1. discriminate.
      * apply ifL_true.
        -- eapply ex_seq; [unfold post_s2; run_straight |]. simpl.
           replace L with (hd s2) by exact Hhd2. apply (ex_hd s2).
        -- unfold post_s1, post_s2; run_straight.
  - destruct (hd s1) as [| a1 b1] eqn:Eh1.
    + exfalso. apply (Hno1 0 s1). apply ln_stop. exact Eh1.
    + destruct (univ_step_total s1) as [s1' Hst1].
      assert (Hno1' : forall k w1, ~ loop_n univ_step k s1' w1).
      { intros k w1 Hk. apply (Hno1 (S k) w1).
        eapply ln_step; [rewrite Eh1; discriminate | exact Hst1 | exact Hk]. }
      destruct (IH s1' Hno1') as [w Hw].
      exists w. eapply ex_loop; [discriminate | | exact Hw].
      unfold post_body.
      eapply ifL_false.
      * eapply ex_seq; [unfold post_s1; run_straight | apply (ex_hd s1)].
      * simpl. rewrite Eh1. discriminate.
      * eapply ifL_false.
        -- eapply ex_seq; [unfold post_s2; run_straight | apply (ex_hd s2)].
        -- simpl. exact Hhd2.
        -- apply ex_fork; [apply ex_quote |].
           apply ex_fork; [apply ex_quote |].
           apply ex_fork.
           ++ eapply ex_seq; [unfold post_s1; run_straight | exact Hst1].
           ++ eapply ex_seq; [unfold post_s2; run_straight | exact Hst2].
Qed.

(** ★ POST'S THEOREM FOR WHILELANGUAGE PROGRAMS (constructive bidirectional iff):
    A predicate Q on data is decidable by a WhileLanguage program iff Q is RE,
    ~Q is RE, and Q is pointwise determinate (forall x, Q x \/ ~ Q x). *)
Theorem post_theorem : forall Q : data -> Prop,
  decidable_data Q <->
  (re_data Q /\ re_data (fun x => ~ Q x) /\ (forall x, Q x \/ ~ Q x)).
Proof.
  intro Q. split.
  - intro Hdec.
    split; [exact (decidable_implies_re Q Hdec) |].
    split; [exact (decidable_implies_re _ (decidable_complement Q Hdec)) |].
    destruct Hdec as [r Hr]. intro x.
    destruct (Hr x) as [[_ HQ] | [_ HnQ]]; [left; exact HQ | right; exact HnQ].
  - intros [[py Hpy] [[pn Hpn] Hdet]].
    exists (post_decider py pn). intro x.
    destruct (Hdet x) as [HQ | HnQ].
    + left. split; [| exact HQ].
      assert (Hhy : Halts py x) by (apply Hpy; exact HQ).
      assert (Hnn : ~ Halts pn x) by (intro Hhn; apply Hpn in Hhn; exact (Hhn HQ)).
      apply halts_iff_univ_loop_n in Hhy. destruct Hhy as [ny [zy Hny]].
      assert (Hno2 : forall k w2, ~ loop_n univ_step k (N (N (f_eval_d (code pn)) L) (N x L)) w2).
      { intros k w2 Hk. apply Hnn. apply halts_iff_univ_loop_n. exists k, w2. exact Hk. }
      destruct (post_loop_yes ny _ zy Hny _ Hno2) as [w Hw].
      unfold post_decider.
      eapply ex_seq.
      * apply ex_fork; [apply ex_quote |].
        apply ex_fork; [apply ex_quote |].
        apply ex_fork; [apply mk_init_for_exec | apply mk_init_for_exec].
      * eapply ex_seq; [exact Hw |].
        eapply ex_seq; [apply ex_tl | apply ex_hd].
    + right. split; [| exact HnQ].
      assert (Hhn : Halts pn x) by (apply Hpn; exact HnQ).
      assert (Hny : ~ Halts py x) by (intro Hhy; apply Hpy in Hhy; exact (HnQ Hhy)).
      apply halts_iff_univ_loop_n in Hhn. destruct Hhn as [nn [zn Hnn]].
      assert (Hno1 : forall k w1, ~ loop_n univ_step k (N (N (f_eval_d (code py)) L) (N x L)) w1).
      { intros k w1 Hk. apply Hny. apply halts_iff_univ_loop_n. exists k, w1. exact Hk. }
      destruct (post_loop_no nn _ zn Hnn _ Hno1) as [w Hw].
      unfold post_decider.
      eapply ex_seq.
      * apply ex_fork; [apply ex_quote |].
        apply ex_fork; [apply ex_quote |].
        apply ex_fork; [apply mk_init_for_exec | apply mk_init_for_exec].
      * eapply ex_seq; [exact Hw |].
        eapply ex_seq; [apply ex_tl | apply ex_hd].
Qed.

(* ========================================================================= *)
(* 6. Solomonoff-Kolmogorov Invariance Theorem                               *)
(* ========================================================================= *)

(** Description complexity relative to a decoder program D : prog:
    x has a D-description of size <= k when some tree d with sz d <= k satisfies exec D d x. *)
Definition desc_by (D : prog) (x : data) (k : nat) : Prop :=
  exists d : data, sz d <= k /\ exec D d x.

(** ★ SOLOMONOFF-KOLMOGOROV INVARIANCE THEOREM (universal decoder Univ):
    Univ additively dominates every decoder program D : prog with an explicit
    constant c_D = S (sz (code D)) independent of the target object x and budget k. *)
Theorem kolmogorov_invariance_univ : forall D : prog,
  exists c_D : nat, forall x k,
    desc_by D x k -> desc_by Univ x (k + c_D).
Proof.
  intro D. exists (S (sz (code D))). intros x k [d [Hsz Hd]].
  exists (N (code D) d). split.
  - simpl. lia.
  - apply univ_universal. exact Hd.
Qed.

(** Translation from any decoder D to empty-input program codes (connecting directly
    to WhileLanguage.Complex, which measures sz (code p) for exec p L x): *)
Definition empty_input_desc (x : data) (k : nat) : Prop :=
  exists p : prog, sz (code p) <= k /\ exec p L x.

Theorem kolmogorov_invariance_code : forall D : prog,
  exists c_D : nat,
    (forall x k, desc_by D x k -> empty_input_desc x (k + c_D)) /\
    (forall x k, empty_input_desc x k -> desc_by Univ x (k + 2)).
Proof.
  intro D.
  exists (13 + sz (code D)). split.
  - intros x k [d [Hsz Hd]].
    exists (Seq (Quote d) D). split.
    + simpl. lia.
    + eapply ex_seq; [apply ex_quote | exact Hd].
  - intros x k [p [Hsz Hp]].
    exists (N (code p) L). split.
    + simpl. lia.
    + apply univ_universal. exact Hp.
Qed.

(** An additively universal decoder simulates every decoder D : prog up to an additive constant. *)
Definition is_universal_decoder (U : prog) : Prop :=
  forall D : prog, exists c : nat, forall x k,
    desc_by D x k -> desc_by U x (k + c).

Theorem univ_is_universal_decoder : is_universal_decoder Univ.
Proof. exact kolmogorov_invariance_univ. Qed.

(** ★ MACHINE-INDEPENDENCE OF KOLMOGOROV COMPLEXITY UP TO O(1):
    Any two universal decoders U1 and U2 agree on all description lengths up to a single
    fixed additive constant C independent of x and k. *)
Theorem universal_decoders_bi_invariant : forall U1 U2 : prog,
  is_universal_decoder U1 ->
  is_universal_decoder U2 ->
  exists C : nat, forall x k,
    (desc_by U1 x k -> desc_by U2 x (k + C)) /\
    (desc_by U2 x k -> desc_by U1 x (k + C)).
Proof.
  intros U1 U2 HU1 HU2.
  destruct (HU2 U1) as [c12 H12].
  destruct (HU1 U2) as [c21 H21].
  exists (c12 + c21). intros x k. split; intro H.
  - destruct (H12 x k H) as [d [Hsz Hd]]. exists d. split; [lia | exact Hd].
  - destruct (H21 x k H) as [d [Hsz Hd]]. exists d. split; [lia | exact Hd].
Qed.
