(** * ContextFreeLanguages.v — The class of context-free languages; regular languages lie strictly inside

    Elements: words over two letters; rules of a grammar; states of an automaton
    Roles:    variable and letter of a grammar; a state in the part of a variable
    Rules:    derivation by finitely many rules

    regular_is_context_free                     the automaton is read as a grammar;
    regular_strictly_inside_context_free        the inclusion is strict (a^n b^n);
    regular_complement / _intersection / _union closure, the finiteness of the states included;
    pumping_lemma                               for every long enough word of a regular language.

    STATUS: 15 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List Bool Lia PeanoNat Wf_nat.
From ToS Require Import cs.RegularElementFloor cs.PumpingRoleLimit cs.PumpingPigeonhole cs.ChomskyHierarchy.
Import ListNotations.

(* ------------------------------------------------------------------ grammars *)
(* a letter of the alphabet or a variable of the grammar *)
Inductive sym (V : Type) : Type := T (b : bool) | NT (v : V).
Arguments T {V} b. Arguments NT {V} v.

(* a context-free grammar: a start variable and FINITELY many rules "variable -> string" *)
Record Grammar := mkGrammar {
  gvar   : Type;
  gstart : gvar;
  grules : list (gvar * list (sym gvar))
}.

(* gen G s w -- the word w is derived from the string s *)
Inductive gen (G : Grammar) : list (sym (gvar G)) -> list bool -> Prop :=
  | g_nil  : gen G [] []
  | g_char : forall b s w, gen G s w -> gen G (T b :: s) (b :: w)
  | g_rule : forall v rhs s u w, In (v, rhs) (grules G) -> gen G rhs u -> gen G s w ->
               gen G (NT v :: s) (u ++ w).

Definition language (G : Grammar) (w : list bool) : Prop := gen G [NT (gstart G)] w.

Definition context_free (Q : list bool -> Prop) : Prop :=
  exists G, forall w, language G w <-> Q w.

Lemma gen_nil_inv : forall G w, gen G [] w -> w = [].
Proof. intros G w H. inversion H; subst. reflexivity. Qed.

Lemma gen_char_inv : forall G b s w, gen G (T b :: s) w -> exists u, w = b :: u /\ gen G s u.
Proof. intros G b s w H. inversion H; subst. eauto. Qed.

Lemma gen_rule_inv : forall G v s w, gen G (NT v :: s) w ->
  exists rhs u t, w = u ++ t /\ In (v, rhs) (grules G) /\ gen G rhs u /\ gen G s t.
Proof. intros G v s w H. inversion H; subst. eauto 8. Qed.

Lemma gen_nt_inv : forall G v w, gen G [NT v] w ->
  exists rhs, In (v, rhs) (grules G) /\ gen G rhs w.
Proof.
  intros G v w H. apply gen_rule_inv in H. destruct H as [rhs [u [t [-> [Hin [Hu Ht]]]]]].
  apply gen_nil_inv in Ht. subst t. rewrite app_nil_r. eauto.
Qed.

Lemma gen_nt : forall G v rhs w, In (v, rhs) (grules G) -> gen G rhs w -> gen G [NT v] w.
Proof.
  intros G v rhs w Hin H. rewrite <- (app_nil_r w).
  eapply g_rule; [exact Hin | exact H | apply g_nil].
Qed.

(* ------------------------------------------------------------------ regular => context-free *)
Section RightLinear.
  Variable Q : Type.
  Variable delta : Q -> bool -> Q.
  Variable acc : Q -> bool.
  Variable q0 : Q.
  Variable enum : list Q.
  Hypothesis enum_complete : forall q, In q enum.

  Definition state_rules (q : Q) : list (Q * list (sym Q)) :=
    (q, [T false; NT (delta q false)]) :: (q, [T true; NT (delta q true)])
    :: (if acc q then [(q, [])] else []).

  Definition automaton_grammar : Grammar := mkGrammar Q q0 (flat_map state_rules enum).

  Lemma rule_iff : forall q rhs, In (q, rhs) (grules automaton_grammar) <->
    (exists b, rhs = [T b; NT (delta q b)]) \/ (rhs = [] /\ acc q = true).
  Proof.
    intros q rhs. cbn [grules automaton_grammar]. rewrite in_flat_map. split.
    - intros [p [_ Hp]]. unfold state_rules in Hp. simpl in Hp.
      destruct Hp as [E | [E | Hp]].
      + injection E as -> <-. left. exists false. reflexivity.
      + injection E as -> <-. left. exists true. reflexivity.
      + destruct (acc p) eqn:Ea; [| destruct Hp].
        destruct Hp as [E | []]. injection E as -> <-. right. split; [reflexivity | exact Ea].
    - intros H. exists q. split; [apply enum_complete |]. unfold state_rules. simpl.
      destruct H as [[[|] ->] | [-> Ha]]; [right; left | left | right; right; rewrite Ha; left];
        reflexivity.
  Qed.

  Lemma automaton_grammar_spec : forall w q,
    gen automaton_grammar [@NT (gvar automaton_grammar) q] w <-> accepts delta acc q w = true.
  Proof.
    induction w as [| b w IH]; intro q; split; intro H.
    - apply gen_nt_inv in H. destruct H as [rhs [Hin H]]. apply rule_iff in Hin.
      destruct Hin as [[b ->] | [-> Ha]]; [inversion H | exact Ha].
    - eapply gen_nt; [apply rule_iff; right; split; [reflexivity | exact H] | apply g_nil].
    - apply gen_nt_inv in H. destruct H as [rhs [Hin H]]. apply rule_iff in Hin.
      destruct Hin as [[c ->] | [-> Ha]]; [| inversion H].
      inversion H; subst. apply (IH (delta q b)).
      match goal with K : gen _ [NT _] w |- _ => exact K end.
    - eapply gen_nt; [apply rule_iff; left; exists b; reflexivity |].
      apply g_char. apply IH. exact H.
  Qed.
End RightLinear.

Theorem regular_is_context_free : forall P, regular_recognized P -> context_free P.
Proof.
  intros P [Q [_ [delta [acc [q0 [enum [Hen Hacc]]]]]]].
  exists (automaton_grammar Q delta acc q0 enum). intro w. unfold language.
  rewrite <- Hacc. apply (automaton_grammar_spec Q delta acc q0 enum Hen w q0).
Qed.

(* ------------------------------------------------------------------ a^n b^n is context-free *)
Definition anbn_grammar : Grammar :=
  mkGrammar unit tt [(tt, []); (tt, [T false; NT tt; T true])].

Lemma anbn_grammar_spec : forall w, language anbn_grammar w <-> CFG_anbn w.
Proof.
  intro w. unfold language. split.
  - intro H. remember (length w) as n eqn:En. revert w En H.
    induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf). intros w En H.
    apply gen_nt_inv in H. destruct H as [rhs [Hin H]]. simpl in Hin.
    destruct Hin as [E | [E | []]]; injection E as <-.
    + apply gen_nil_inv in H. subst w. apply cfg_eps.
    + apply gen_char_inv in H. destruct H as [u [-> Hu]].
      apply gen_rule_inv in Hu. destruct Hu as [r [x [y [-> [Hr [Hx Hy]]]]]].
      apply gen_char_inv in Hy. destruct Hy as [z [-> Hz]]. apply gen_nil_inv in Hz. subst z.
      apply cfg_wrap. eapply IH; [| reflexivity |].
      * subst n. simpl. rewrite length_app. simpl. lia.
      * exact (gen_nt anbn_grammar tt r x Hr Hx).
  - intro H. induction H.
    + eapply gen_nt; [left; reflexivity | apply g_nil].
    + eapply gen_nt; [right; left; reflexivity |]. apply g_char.
      apply gen_nt_inv in IHCFG_anbn. destruct IHCFG_anbn as [rhs [Hin Hg]].
      eapply g_rule; [exact Hin | exact Hg |]. apply g_char. apply g_nil.
Qed.

(* STRICT INCLUSION: every regular language is context-free, and a^n b^n is
   context-free without being regular. *)
Theorem regular_strictly_inside_context_free :
  (forall P, regular_recognized P -> context_free P) /\
  (exists P, context_free P /\ ~ regular_recognized P).
Proof.
  split; [exact regular_is_context_free |].
  exists (fun w => CFG_anbn w). split.
  - exists anbn_grammar. exact anbn_grammar_spec.
  - exact (proj2 regular_subsetneq_context_free).
Qed.

(* ------------------------------------------------------------------ closure of the regular class *)
Theorem regular_complement : forall P, regular_recognized P -> regular_recognized (fun w => ~ P w).
Proof.
  intros P [Q [eqd [delta [acc [q0 [enum [Hen Hacc]]]]]]].
  exists Q, eqd, delta, (fun q => negb (acc q)), q0, enum. split; [exact Hen |].
  intro w. rewrite <- Hacc. unfold accepts. rewrite negb_true_iff.
  destruct (acc (run delta q0 w)); split; intro H; congruence.
Qed.

Definition prod_dec {A B : Type} (da : forall x y : A, {x = y} + {x <> y})
  (db : forall x y : B, {x = y} + {x <> y}) : forall x y : A * B, {x = y} + {x <> y}.
Proof. intros [a b] [c d]. destruct (da a c); destruct (db b d); [left | right | right | right]; congruence. Defined.

Theorem regular_intersection : forall P R, regular_recognized P -> regular_recognized R ->
  regular_recognized (fun w => P w /\ R w).
Proof.
  intros P R [Q1 [e1 [d1 [a1 [s1 [l1 [H1 A1]]]]]]] [Q2 [e2 [d2 [a2 [s2 [l2 [H2 A2]]]]]]].
  exists (Q1 * Q2)%type, (prod_dec e1 e2), (dprod d1 d2),
         (fun q => a1 (fst q) && a2 (snd q)), (s1, s2), (list_prod l1 l2).
  split; [intros [a b]; apply in_prod; [apply H1 | apply H2] |].
  intro w. rewrite <- A1, <- A2. unfold accepts. rewrite run_prod. simpl. apply andb_true_iff.
Qed.

Theorem regular_union : forall P R, regular_recognized P -> regular_recognized R ->
  regular_recognized (fun w => P w \/ R w).
Proof.
  intros P R [Q1 [e1 [d1 [a1 [s1 [l1 [H1 A1]]]]]]] [Q2 [e2 [d2 [a2 [s2 [l2 [H2 A2]]]]]]].
  exists (Q1 * Q2)%type, (prod_dec e1 e2), (dprod d1 d2),
         (fun q => a1 (fst q) || a2 (snd q)), (s1, s2), (list_prod l1 l2).
  split; [intros [a b]; apply in_prod; [apply H1 | apply H2] |].
  intro w. rewrite <- A1, <- A2. unfold accepts. rewrite run_prod. simpl. apply orb_true_iff.
Qed.

(* ------------------------------------------------------------------ the pumping lemma *)
Lemma repetition : forall (Q : Type) (eqd : forall x y : Q, {x = y} + {x <> y})
                          (f : nat -> Q) (enum : list Q),
  (forall q, In q enum) ->
  exists i j, i < j /\ j <= length enum /\ f i = f j.
Proof.
  intros Q eqd f enum Hen.
  assert (G : forall l, NoDup l -> ~ NoDup (map f l) ->
                exists x y, In x l /\ In y l /\ x <> y /\ f x = f y).
  { induction l as [| x l IH]; intros Hl Hm; [exfalso; apply Hm; constructor |].
    inversion Hl; subst. destruct (in_dec eqd (f x) (map f l)) as [Hin | Hout].
    - apply in_map_iff in Hin. destruct Hin as [y [Hy Hyl]].
      exists x, y. repeat split; [left; reflexivity | right; exact Hyl | | symmetry; exact Hy].
      intros ->. contradiction.
    - destruct IH as [a [b [Ha [Hb [Hab Hf]]]]]; [assumption | |].
      + intro K. apply Hm. constructor; assumption.
      + exists a, b. repeat split; [right; exact Ha | right; exact Hb | exact Hab | exact Hf]. }
  destruct (G (seq 0 (S (length enum)))) as [x [y [Hx [Hy [Hxy Hf]]]]].
  - apply seq_NoDup.
  - intro K. assert (L : length (map f (seq 0 (S (length enum)))) <= length enum).
    { apply NoDup_incl_length; [exact K | intros q _; apply Hen]. }
    rewrite length_map, length_seq in L. lia.
  - apply in_seq in Hx. apply in_seq in Hy.
    destruct (Nat.lt_ge_cases x y); [exists x, y | exists y, x]; repeat split; try lia; congruence.
Qed.

Theorem pumping_lemma : forall P, regular_recognized P ->
  exists k, forall w, P w -> k <= length w ->
    exists x y z, w = x ++ y ++ z /\ 1 <= length y /\ length (x ++ y) <= k /\
                  forall i, P (x ++ repeat_word y i ++ z).
Proof.
  intros P [Q [eqd [delta [acc [q0 [enum [Hen Hacc]]]]]]].
  exists (length enum). intros w Hw Hlen.
  destruct (repetition Q eqd (fun n => run delta q0 (firstn n w)) enum Hen)
    as [i [j [Hij [Hj Hf]]]].
  set (x := firstn i w). set (y := skipn i (firstn j w)). set (z := skipn j w).
  assert (Exy : firstn j w = x ++ y).
  { unfold x, y. rewrite <- (firstn_skipn i (firstn j w)) at 1.
    f_equal. rewrite firstn_firstn. f_equal. lia. }
  exists x, y, z. split; [rewrite app_assoc, <- Exy; symmetry; apply firstn_skipn |].
  split; [unfold y; rewrite length_skipn, length_firstn; lia |].
  split; [rewrite <- Exy, length_firstn; lia |].
  intro n. apply Hacc. apply Hacc in Hw.
  assert (Eloop : run delta (run delta q0 x) y = run delta q0 x).
  { rewrite <- run_app, <- Exy. symmetry. exact Hf. }
  unfold accepts in *. rewrite run_app, run_app.
  assert (Ep : run delta (run delta q0 x) (repeat_word y n) = run delta q0 x).
  { apply loop_pump. exact Eloop. }
  rewrite Ep. rewrite <- (firstn_skipn j w), Exy, run_app, run_app, Eloop in Hw. exact Hw.
Qed.
