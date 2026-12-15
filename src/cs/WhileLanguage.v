(** * WhileLanguage.v — A small language with a loop; its programs are data

    Elements: binary trees (data); the seven constructions of a program; the code of a program, again a tree
    Roles:    input, program, answer (yes = tt_, no = ff_); the same tree may stand as an input and as the code of a program
    Rules:    exec, the steps in their order; a decider is a PROGRAM of the language, and it has to stop on every input

    Nothing is assumed about the language: it is defined here, and the theorems quantify over its programs.

    no_program_decides_halting     no program decides whether a program stops on an input;
    no_program_decides_semantics   Rice: no program decides a property of behaviour that some programs
                                   have and some do not;
    no_program_outputs_complex     Berry: no program turns every bound into an object whose shortest
                                   description is longer than the bound;
    no_program_decides_complexity  no program decides whether the shortest description of x is longer than d.

    STATUS: 33 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat List Lia.
Import ListNotations.

(* ---------------------------------------------------------------- data, programs *)
Inductive data : Type := L : data | N : data -> data -> data.

Inductive prog : Type :=
  | Id    : prog
  | Hd    : prog
  | Tl    : prog
  | Quote : data -> prog
  | Fork  : prog -> prog -> prog
  | Seq   : prog -> prog -> prog
  | While : prog -> prog.

Definition hd (d : data) : data := match d with L => L | N a _ => a end.
Definition tl (d : data) : data := match d with L => L | N _ b => b end.

(* Big-step semantics: exec p x y -- program p started on x stops with y. *)
Inductive exec : prog -> data -> data -> Prop :=
  | ex_id    : forall x, exec Id x x
  | ex_hd    : forall x, exec Hd x (hd x)
  | ex_tl    : forall x, exec Tl x (tl x)
  | ex_quote : forall d x, exec (Quote d) x d
  | ex_fork  : forall p q x y z, exec p x y -> exec q x z -> exec (Fork p q) x (N y z)
  | ex_seq   : forall p q x y z, exec p x y -> exec q y z -> exec (Seq p q) x z
  | ex_stop  : forall p x, hd x = L -> exec (While p) x x
  | ex_loop  : forall p x y z, hd x <> L -> exec p x y -> exec (While p) y z ->
                 exec (While p) x z.

Definition Halts (p : prog) (x : data) : Prop := exists y, exec p x y.

Lemma exec_det : forall p x y, exec p x y -> forall z, exec p x z -> y = z.
Proof.
  induction 1; intros w Hw; inversion Hw; subst; try reflexivity; try contradiction.
  - f_equal; auto.
  - apply IHexec2. replace y with y0; [assumption | symmetry; auto].
  - apply IHexec2. replace y with y0; [assumption | symmetry; auto].
Qed.

(* ---------------------------------------------------------------- programs as data *)
Definition tt_ : data := N (N L L) L.   (* "yes": the loop test is true on it *)
Definition ff_ : data := N L L.         (* "no" *)

Fixpoint code (p : prog) : data :=
  match p with
  | Id => N L (N L L)
  | Hd => N L (N L (N L L))
  | Tl => N L (N L (N L (N L L)))
  | Quote d => N (N L L) d
  | Fork p q => N (N L (N L L)) (N (code p) (code q))
  | Seq p q => N (N L (N L (N L L))) (N (code p) (code q))
  | While p => N (N L (N L (N L (N L L)))) (code p)
  end.

Lemma code_injective : forall p q, code p = code q -> p = q.
Proof.
  induction p; destruct q; simpl; intro H; inversion H; subst; try reflexivity; f_equal; auto.
Qed.

(* ---------------------------------------------------------------- a program that never stops *)
Definition Loop : prog := While Id.

Lemma loop_never : forall p x y, exec p x y -> p = Loop -> hd x <> L -> False.
Proof.
  induction 1; intros E Hx; try discriminate E.
  - contradiction.
  - injection E as E. subst p. inversion H0; subst. apply IHexec2; [reflexivity | exact Hx].
Qed.

Lemma loop_diverges : forall x, hd x <> L -> ~ Halts Loop x.
Proof. intros x Hx [y Hy]. exact (loop_never _ _ _ Hy eq_refl Hx). Qed.

(* ---------------------------------------------------------------- reading a run back *)
Lemma seq_inv : forall p q x z, exec (Seq p q) x z -> exists y, exec p x y /\ exec q y z.
Proof. intros p q x z H. inversion H; subst. eauto. Qed.

Lemma fork_inv : forall p q x w, exec (Fork p q) x w ->
  exists y z, w = N y z /\ exec p x y /\ exec q x z.
Proof. intros p q x w H. inversion H; subst. eauto. Qed.

Lemma id_inv : forall x y, exec Id x y -> y = x.
Proof. intros x y H. inversion H; subst; reflexivity. Qed.
Lemma hd_inv : forall x y, exec Hd x y -> y = hd x.
Proof. intros x y H. inversion H; subst; reflexivity. Qed.
Lemma quote_inv : forall d x y, exec (Quote d) x y -> y = d.
Proof. intros d x y H. inversion H; subst; reflexivity. Qed.

(* ---------------------------------------------------------------- halting *)
(* r decides halting: on every pair (program, input) it stops with yes or no, correctly. *)
Definition decides_halting (r : prog) : Prop :=
  forall p x, (exec r (N (code p) x) tt_ /\ Halts p x)
           \/ (exec r (N (code p) x) ff_ /\ ~ Halts p x).

Definition diag (r : prog) : prog := Seq (Fork Id Id) (Seq r Loop).

Theorem no_program_decides_halting : ~ exists r, decides_halting r.
Proof.
  intros [r Hr]. destruct (Hr (diag r) (code (diag r))) as [[He Hh] | [He Hn]].
  - destruct Hh as [y Hy]. unfold diag in Hy at 1.
    apply seq_inv in Hy. destruct Hy as [u [Hu Hy]].
    apply fork_inv in Hu. destruct Hu as [a [b [-> [Ha Hb]]]].
    apply id_inv in Ha. apply id_inv in Hb. subst a b.
    apply seq_inv in Hy. destruct Hy as [v [Hv Hy]].
    assert (E : v = tt_) by (eapply exec_det; [exact Hv | exact He]). subst v.
    apply (loop_diverges tt_); [discriminate | exists y; exact Hy].
  - apply Hn. exists ff_. unfold diag at 1.
    eapply ex_seq; [apply ex_fork; apply ex_id |].
    eapply ex_seq; [exact He |]. apply ex_stop. reflexivity.
Qed.

(* ---------------------------------------------------------------- Rice *)
Definition same (p q : prog) : Prop := forall x y, exec p x y <-> exec q x y.

(* r decides a property of programs *)
Definition decides (r : prog) (P : prog -> Prop) : Prop :=
  forall p, (exec r (code p) tt_ /\ P p) \/ (exec r (code p) ff_ /\ ~ P p).

(* "run p on x, forget the answer, then run q on the own input" *)
Definition after (p : prog) (x : data) (q : prog) : prog :=
  Seq (Fork Id (Seq (Quote x) p)) (Seq Hd q).

Lemma after_inv : forall p x q a b, exec (after p x q) a b -> Halts p x /\ exec q a b.
Proof.
  intros p x q a b H. unfold after in H.
  apply seq_inv in H. destruct H as [u [Hu H]].
  apply fork_inv in Hu. destruct Hu as [c [d [-> [Hc Hd]]]]. apply id_inv in Hc. subst c.
  apply seq_inv in Hd. destruct Hd as [e [He Hd]]. apply quote_inv in He. subst e.
  apply seq_inv in H. destruct H as [g [Hg H]]. apply hd_inv in Hg. subst g.
  split; [exists d; exact Hd | exact H].
Qed.

Lemma after_halts : forall p x q, Halts p x -> same (after p x q) q.
Proof.
  intros p x q [v Hv] a b. split; intro H.
  - exact (proj2 (after_inv p x q a b H)).
  - unfold after. eapply ex_seq.
    + apply ex_fork; [apply ex_id |]. eapply ex_seq; [apply ex_quote | exact Hv].
    + eapply ex_seq; [apply (ex_hd (N a v)) | exact H].
Qed.

Definition Never : prog := Seq (Quote tt_) Loop.

Lemma never_diverges : forall a, ~ Halts Never a.
Proof.
  intros a [b H]. apply seq_inv in H. destruct H as [c [Hc H]].
  apply quote_inv in Hc. subst c.
  apply (loop_diverges tt_); [discriminate | exists b; exact H].
Qed.

Lemma after_diverges : forall p x q, ~ Halts p x -> same (after p x q) Never.
Proof.
  intros p x q Hn a b. split; intro H; exfalso.
  - exact (Hn (proj1 (after_inv p x q a b H))).
  - apply (never_diverges a). exists b. exact H.
Qed.

(* the program that BUILDS the code of [after p x q] from the pair (code p, x) *)
Definition build (q : prog) : prog :=
  Fork (Quote (N L (N L (N L L))))
    (Fork (Fork (Quote (N L (N L L)))
             (Fork (Quote (code Id))
                (Fork (Quote (N L (N L (N L L))))
                   (Fork (Fork (Quote (N L L)) Tl) Hd))))
          (Quote (code (Seq Hd q)))).

Lemma build_ok : forall p x q, exec (build q) (N (code p) x) (code (after p x q)).
Proof.
  intros p x q. unfold build, after. cbn [code].
  repeat (first [apply ex_fork | apply ex_quote]).
  - apply (ex_tl (N (code p) x)).
  - apply (ex_hd (N (code p) x)).
Qed.

(* swap the two answers *)
Definition Not : prog :=
  Seq (Fork Hd (Quote tt_)) (Seq (While (Quote (N L ff_))) Tl).

Lemma not_tt : exec Not tt_ ff_.
Proof.
  unfold Not. eapply ex_seq; [apply ex_fork; [apply ex_hd | apply ex_quote] |].
  eapply ex_seq; [eapply ex_loop; [discriminate | apply ex_quote | apply ex_stop; reflexivity] |].
  apply (ex_tl (N L ff_)).
Qed.

Lemma not_ff : exec Not ff_ tt_.
Proof.
  unfold Not. eapply ex_seq; [apply ex_fork; [apply ex_hd | apply ex_quote] |].
  eapply ex_seq; [apply ex_stop; reflexivity |]. apply (ex_tl (N L tt_)).
Qed.

(* A decider answers "yes, and P" or "no, and not P": so for the assembled program its
   answer says on which side it lies.  If p does not halt, the assembled program behaves
   as Never; hence the answer "other side than Never" gives ~ ~ Halts only.  The positive
   half is obtained by running p beside: the reduction is stated for ~ Halts. *)
Definition decides_weakly (r : prog) : Prop :=
  forall p x, (exec r (N (code p) x) tt_ /\ ~ ~ Halts p x)
           \/ (exec r (N (code p) x) ff_ /\ ~ Halts p x).

(* the weak form is already impossible: the diagonal argument ends in False *)
Theorem no_program_decides_halting_weakly : ~ exists r, decides_weakly r.
Proof.
  intros [r Hr]. destruct (Hr (diag r) (code (diag r))) as [[He Hh] | [He Hn]].
  - apply Hh. intros [y Hy]. unfold diag in Hy at 1.
    apply seq_inv in Hy. destruct Hy as [u [Hu Hy]].
    apply fork_inv in Hu. destruct Hu as [a [b [-> [Ha Hb]]]].
    apply id_inv in Ha. apply id_inv in Hb. subst a b.
    apply seq_inv in Hy. destruct Hy as [v [Hv Hy]].
    assert (E : v = tt_) by (eapply exec_det; [exact Hv | exact He]). subst v.
    apply (loop_diverges tt_); [discriminate | exists y; exact Hy].
  - apply Hn. exists ff_. unfold diag at 1.
    eapply ex_seq; [apply ex_fork; apply ex_id |].
    eapply ex_seq; [exact He |]. apply ex_stop. reflexivity.
Qed.

Theorem no_program_decides_semantics :
  forall P : prog -> Prop,
    (forall p q, same p q -> (P p <-> P q)) ->
    (exists p, P p) -> (exists p, ~ P p) ->
    ~ exists r, decides r P.
Proof.
  intros P Hext [py Hy] [pn Hn] [r Hr].
  apply no_program_decides_halting_weakly.
  destruct (Hr Never) as [[_ HN] | [_ HN]].
  - exists (Seq (build pn) (Seq r Not)). intros p x.
    destruct (Hr (after p x pn)) as [[He HP] | [He HP]].
    + right. split.
      * eapply ex_seq; [apply build_ok |]. eapply ex_seq; [exact He | apply not_tt].
      * intro Hh. apply Hn. apply (Hext _ _ (after_halts p x pn Hh)). exact HP.
    + left. split.
      * eapply ex_seq; [apply build_ok |]. eapply ex_seq; [exact He | apply not_ff].
      * intro Hh. apply HP. apply (Hext _ _ (after_diverges p x pn Hh)). exact HN.
  - exists (Seq (build py) r). intros p x.
    destruct (Hr (after p x py)) as [[He HP] | [He HP]].
    + left. split; [eapply ex_seq; [apply build_ok | exact He] |].
      intro Hh. apply HN. apply (Hext _ _ (after_diverges p x py Hh)). exact HP.
    + right. split; [eapply ex_seq; [apply build_ok | exact He] |].
      intro Hh. apply HP. apply (Hext _ _ (after_halts p x py Hh)). exact Hy.
Qed.

(* ---------------------------------------------------------------- shortest descriptions *)
Fixpoint sz (d : data) : nat := match d with L => 1 | N a b => S (sz a + sz b) end.
Fixpoint num (n : nat) : data := match n with O => L | S m => N L (num m) end.

Lemma sz_num : forall n, sz (num n) = S (2 * n).
Proof. induction n; simpl in *; lia. Qed.

Lemma num_injective : forall m n, num m = num n -> m = n.
Proof. induction m; destruct n; simpl; intro H; inversion H; auto. Qed.

(* x is complex over the bound d: every program that outputs x (from the empty input)
   is longer than d.  In the usual notation: K(x) > |d|. *)
Definition Complex (x d : data) : Prop := forall p, exec p L x -> sz d < sz (code p).

(* No program PRODUCES a complex object from a bound (Berry's description). *)
Theorem no_program_outputs_complex :
  ~ exists r, forall d, exists x, exec r d x /\ Complex x d.
Proof.
  intros [r Hr].
  set (q := fun d => Seq (Quote d) (Seq (Fork Id Id) r)).
  set (c := sz (code (q L))).
  destruct (Hr (N (num c) (num c))) as [x [Hx HK]].
  assert (Hq : exec (q (num c)) L x).
  { unfold q. eapply ex_seq; [apply ex_quote |].
    eapply ex_seq; [apply ex_fork; apply ex_id | exact Hx]. }
  specialize (HK _ Hq). revert HK.
  assert (E : sz (code (q (num c))) = c + 2 * c).
  { unfold c at 2 3. unfold c at 1. unfold q. cbn [code sz]. fold c.
    rewrite sz_num. lia. }
  rewrite E. cbn [sz]. rewrite sz_num. lia.
Qed.

(* finitely many programs of a bounded size *)
Lemma datas_bounded : forall n, exists l : list data, forall d, sz d <= n -> In d l.
Proof.
  induction n as [| n [l Hl]].
  - exists []. intros [|a b] H; simpl in H; lia.
  - exists (L :: map (fun ab => N (fst ab) (snd ab)) (list_prod l l)).
    intros [| a b] H; [left; reflexivity | right].
    simpl in H. apply in_map_iff. exists (a, b). split; [reflexivity |].
    apply in_prod; apply Hl; lia.
Qed.

Lemma progs_bounded : forall n, exists l : list prog, forall p, sz (code p) <= n -> In p l.
Proof.
  intro n. destruct (datas_bounded n) as [ds Hds]. induction n as [| n IH].
  - exists []. intros p H. destruct p; simpl in H; lia.
  - destruct IH as [l Hl]. { intros d Hd. apply Hds. lia. }
    exists ([Id; Hd; Tl] ++ map Quote ds ++ map While l
            ++ map (fun pq => Fork (fst pq) (snd pq)) (list_prod l l)
            ++ map (fun pq => Seq (fst pq) (snd pq)) (list_prod l l)).
    intros p H. repeat rewrite in_app_iff.
    destruct p; cbn [code sz] in H; simpl; auto 8.
    + do 1 right; left. apply in_map. apply Hds. lia.
    + do 3 right; left. apply in_map_iff. exists (p1, p2). split; [reflexivity |].
      apply in_prod; apply Hl; lia.
    + do 4 right. apply in_map_iff. exists (p1, p2). split; [reflexivity |].
      apply in_prod; apply Hl; lia.
    + do 2 right; left. apply in_map. apply Hl. lia.
Qed.

Lemma nn_all_below : forall (Q : nat -> Prop) M,
  (forall m, m < M -> ~ ~ Q m) -> ~ ~ (forall m, m < M -> Q m).
Proof.
  intros Q M. induction M as [| M IH]; intros H K.
  - apply K. intros m Hm. lia.
  - apply IH; [intros m Hm; apply H; lia |]. intro HM.
    apply (H M); [lia |]. intro QM. apply K. intros m Hm.
    destruct (Nat.eq_dec m M) as [-> | Hne]; [exact QM | apply HM; lia].
Qed.

Lemma pigeon : forall (l : list prog) (S : list nat),
  NoDup S -> (forall m, In m S -> exists p, In p l /\ exec p L (num m)) ->
  length S <= length l.
Proof.
  intros l S HS H.
  assert (G : exists ps, length ps = length S /\ NoDup ps /\
                (forall p, In p ps -> In p l /\ exists m, In m S /\ exec p L (num m))).
  { induction HS as [| m S Hm HS IH].
    - exists []. split; [reflexivity | split; [constructor | intros p []]].
    - destruct IH as [ps [Hlen [Hnd Hps]]]. { intros k Hk. apply H. right. exact Hk. }
      destruct (H m (or_introl eq_refl)) as [p [Hp He]].
      exists (p :: ps). split; [simpl; lia | split].
      + constructor; [| exact Hnd]. intro Hin. destruct (Hps p Hin) as [_ [k [Hk Hek]]].
        assert (num m = num k) by (eapply exec_det; eassumption).
        apply num_injective in H0. subst k. contradiction.
      + intros q [<- | Hq].
        * split; [exact Hp | exists m; split; [left; reflexivity | exact He]].
        * destruct (Hps q Hq) as [Hql [k [Hk Hek]]].
          split; [exact Hql | exists k; split; [right; exact Hk | exact Hek]]. }
  destruct G as [ps [Hlen [Hnd Hps]]]. rewrite <- Hlen.
  apply NoDup_incl_length; [exact Hnd | intros p Hp; exact (proj1 (Hps p Hp))].
Qed.

(* among enough numerals not all are short *)
Lemma not_all_numerals_short : forall d, exists M, ~ (forall m, m < M -> ~ Complex (num m) d).
Proof.
  intro d. destruct (progs_bounded (sz d)) as [l Hl].
  exists (S (length l)). intro H.
  assert (K : forall m, m < S (length l) -> ~ ~ (exists p, In p l /\ exec p L (num m))).
  { intros m Hm Hno. apply (H m Hm). intros p Hp.
    destruct (Nat.lt_ge_cases (sz d) (sz (code p))) as [Hlt | Hge]; [exact Hlt |].
    exfalso. apply Hno. exists p. split; [apply Hl; exact Hge | exact Hp]. }
  apply (nn_all_below _ _ K). intro A.
  assert (length (seq 0 (S (length l))) <= length l).
  { apply pigeon; [apply seq_NoDup |]. intros m Hm. apply A. apply in_seq in Hm. lia. }
  rewrite length_seq in H0. lia.
Qed.

(* r decides "K(x) > |d|" *)
Definition decides_complex (r : prog) : Prop :=
  forall x d, (exec r (N x d) tt_ /\ Complex x d)
           \/ (exec r (N x d) ff_ /\ ~ Complex x d).

Section Search.
  Variable r : prog.
  Hypothesis Hr : decides_complex r.

  Definition attach : prog := Fork (Seq r (Seq Not Hd)) Id.
  Definition body : prog := Seq Tl (Seq (Fork (Fork (Quote L) Hd) Tl) attach).
  Definition search : prog :=
    Seq (Fork (Quote L) Id) (Seq attach (Seq (While body) (Seq Tl Hd))).

  Lemma attach_found : forall x d, Complex x d ->
    exec attach (N x d) (N L (N x d)).
  Proof.
    intros x d H. destruct (Hr x d) as [[He _] | [_ Hn]]; [| contradiction].
    apply ex_fork; [| apply ex_id]. eapply ex_seq; [exact He |].
    eapply ex_seq; [apply not_tt | apply (ex_hd ff_)].
  Qed.

  Lemma attach_next : forall x d, ~ Complex x d ->
    exec attach (N x d) (N (N L L) (N x d)).
  Proof.
    intros x d H. destruct (Hr x d) as [[_ Hy] | [He _]]; [contradiction |].
    apply ex_fork; [| apply ex_id]. eapply ex_seq; [exact He |].
    eapply ex_seq; [apply not_ff | apply (ex_hd tt_)].
  Qed.

  Lemma loop_finds : forall d n k, Complex (num (k + n)) d ->
    exists x y, exec attach (N (num k) d) y /\
                exec (While body) y (N L (N x d)) /\ Complex x d.
  Proof.
    intros d n. induction n as [| n IH]; intros k H.
    - rewrite Nat.add_0_r in H. exists (num k), (N L (N (num k) d)).
      split; [apply attach_found; exact H |].
      split; [apply ex_stop; reflexivity | exact H].
    - destruct (Hr (num k) d) as [[_ Hy] | [_ Hn]].
      + exists (num k), (N L (N (num k) d)).
        split; [apply attach_found; exact Hy |].
        split; [apply ex_stop; reflexivity | exact Hy].
      + replace (k + S n) with (S k + n) in H by lia.
        destruct (IH (S k) H) as [x [y [Ha [Hw Hx]]]].
        exists x, (N (N L L) (N (num k) d)).
        split; [apply attach_next; exact Hn |]. split; [| exact Hx].
        eapply ex_loop; [discriminate | | exact Hw].
        unfold body. eapply ex_seq; [apply (ex_tl (N (N L L) (N (num k) d))) |].
        eapply ex_seq; [| exact Ha].
        apply ex_fork.
        * apply ex_fork; [apply ex_quote | apply (ex_hd (N (num k) d))].
        * apply (ex_tl (N (num k) d)).
  Qed.

  Lemma a_complex_numeral : forall d, exists m, Complex (num m) d.
  Proof.
    intro d. destruct (not_all_numerals_short d) as [M HM].
    assert (G : forall K, (exists m, Complex (num m) d) \/
                          (forall m, m < K -> ~ Complex (num m) d)).
    { induction K as [| K [IH | IH]].
      - right. intros m Hm. lia.
      - left. exact IH.
      - destruct (Hr (num K) d) as [[_ Hy] | [_ Hn]]; [left; exists K; exact Hy | right].
        intros m Hm. destruct (Nat.eq_dec m K) as [-> | Hne]; [exact Hn | apply IH; lia]. }
    destruct (G M) as [H | H]; [exact H | contradiction].
  Qed.

  Lemma search_finds : forall d, exists x, exec search d x /\ Complex x d.
  Proof.
    intro d. destruct (a_complex_numeral d) as [m Hm].
    destruct (loop_finds d m 0 Hm) as [x [y [Ha [Hw Hx]]]].
    exists x. split; [| exact Hx]. unfold search.
    eapply ex_seq; [apply ex_fork; [apply ex_quote | apply ex_id] |].
    eapply ex_seq; [exact Ha |]. eapply ex_seq; [exact Hw |].
    eapply ex_seq; [apply (ex_tl (N L (N x d))) | apply (ex_hd (N x d))].
  Qed.
End Search.

Theorem no_program_decides_complexity : ~ exists r, decides_complex r.
Proof.
  intros [r Hr]. apply no_program_outputs_complex.
  exists (search r). exact (search_finds r Hr).
Qed.
