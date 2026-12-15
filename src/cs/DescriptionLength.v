(** * DescriptionLength.v — the length of the shortest description: what is counted, and what is
      approached from above

    WHAT IS PROVED
      1. COUNTING, for every way D of reading descriptions (a function or a relation with one result):
           described_strings_are_few    among any different strings described by fewer than m bits
                                        there are fewer than 2^m;
           few_strings_save_c_bits      of the 2^n strings of length n fewer than 2^(n-c) save more
                                        than c bits: a share below 1/2^c;
           some_string_is_not_shortened for a reading that always stops such a string is FOUND by search;
           no_code_shortens_every_string   a lossless code that shortens one string of length n leaves
                                        another of the same length not shortened.
      2. THE PROCESS.  For the language of WhileLanguage.v a run with a bounded number of steps is a
         finite computation (run, run_is_exec).  The stage s of the description length of x is the
         least size of a program among the first ones that gives x within s steps:
           stage_is_a_description       every stage is the size of a real description of x;
           stage_does_not_grow          the stages go down or stand still;
           stage_reaches_every_description   every description is taken into account from some stage on;
           complex_iff_every_stage      "the shortest description is longer than d" = every stage is.
      3. THE PRICE OF THE WORD "THE SHORTEST".
           shortest_description_settles         with LPO the stages settle and the last value is the
                                        size of a shortest description;
           shortest_description_not_not         without any premise: it is not the case that there is none;
           a_bound_for_settling_decides         a rule that names, for every x, a stage after which
                                        nothing moves would decide complexity; no program of the
                                        language does (WhileLanguage.no_program_decides_complexity).

    E/R/R
      Rules    the reading of a description; the search over programs and steps, in their order
      Roles    "description of x", "the shortest description"
      Elements strings, programs, the values of the stages
      P4       the shortest description is a role-limit: its upper bounds are computed stage by stage,
               and a rule that named the last of them would decide complexity

    STATUS: 32 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat Compare_dec List Lia Bool FinFun.
From ToS Require Import cs.WhileLanguage.
From ToS Require foundation.RoleLimitLadder.
Import ListNotations.

(* ===================================================================== *)
(*  1. Counting                                                            *)
(* ===================================================================== *)

Fixpoint strings (n : nat) : list (list bool) :=
  match n with O => [[]] | S m => map (cons false) (strings m) ++ map (cons true) (strings m) end.
Fixpoint shorter (n : nat) : list (list bool) :=
  match n with O => [] | S m => shorter m ++ strings m end.

Lemma strings_in : forall n x, In x (strings n) <-> length x = n.
Proof.
  induction n as [| n IH]; intro x; simpl.
  - split; [ intros [<- | []]; reflexivity | destruct x; [ left; reflexivity | discriminate ] ].
  - rewrite in_app_iff, !in_map_iff. split.
    + intros [[y [<- H]] | [y [<- H]]]; simpl; f_equal; apply IH; exact H.
    + destruct x as [| b x]; [ discriminate | ]. intro H. injection H as H. apply IH in H.
      destruct b; [ right | left ]; exists x; split; auto.
Qed.

Lemma strings_length : forall n, length (strings n) = 2 ^ n.
Proof. induction n as [| n IH]; [ reflexivity | ]. simpl. rewrite length_app, !length_map, IH. lia. Qed.

Lemma strings_nodup : forall n, NoDup (strings n).
Proof.
  induction n as [| n IH]; simpl; [ constructor; [ intros [] | constructor ] | ].
  apply NoDup_app.
  - apply Injective_map_NoDup; [ intros a b H; congruence | exact IH ].
  - apply Injective_map_NoDup; [ intros a b H; congruence | exact IH ].
  - intros x H1 H2. apply in_map_iff in H1. apply in_map_iff in H2.
    destruct H1 as [a [<- _]], H2 as [b [E _]]. discriminate.
Qed.

Lemma shorter_in : forall n x, In x (shorter n) <-> length x < n.
Proof.
  induction n as [| n IH]; intro x; simpl; [ lia | ]. rewrite in_app_iff, IH, strings_in. lia.
Qed.

Lemma shorter_length : forall n, S (length (shorter n)) = 2 ^ n.
Proof. induction n as [| n IH]; [ reflexivity | ]. simpl. rewrite length_app, strings_length. lia. Qed.

(** Different results come from different descriptions. *)
Lemma described_are_not_more : forall (P X : Type) (D : P -> X -> Prop),
  (forall p x y, D p x -> D p y -> x = y) ->
  forall (ps : list P) (l : list X), NoDup l -> (forall x, In x l -> exists p, In p ps /\ D p x) ->
  length l <= length ps.
Proof.
  intros P X D HD ps l Hl H.
  assert (G : exists qs, length qs = length l /\ NoDup qs /\
                (forall q, In q qs -> In q ps /\ exists x, In x l /\ D q x)).
  { induction Hl as [| x l Hx Hl IH].
    - exists []. split; [ reflexivity | split; [ constructor | intros q [] ] ].
    - destruct IH as [qs [E [N1 Q]]]; [ intros y Hy; apply H; right; exact Hy | ].
      destruct (H x (or_introl eq_refl)) as [p [Hp Dp]]. exists (p :: qs). split; [ simpl; lia | split ].
      + constructor; [ | exact N1 ]. intro Hin. destruct (Q p Hin) as [_ [y [Hy Dy]]].
        apply Hx. rewrite (HD p x y Dp Dy). exact Hy.
      + intros q [<- | Hq].
        * split; [ exact Hp | ]. exists x. split; [ left; reflexivity | exact Dp ].
        * destruct (Q q Hq) as [Q1 [y [Hy Dy]]]. split; [ exact Q1 | ]. exists y. split; [ right; exact Hy | exact Dy ]. }
  destruct G as [qs [E [N1 Q]]]. rewrite <- E. apply NoDup_incl_length; [ exact N1 | ].
  intros q Hq. exact (proj1 (Q q Hq)).
Qed.

Theorem described_strings_are_few : forall (X : Type) (D : list bool -> X -> Prop),
  (forall p x y, D p x -> D p y -> x = y) -> forall m (l : list X), NoDup l ->
  (forall x, In x l -> exists p, length p < m /\ D p x) -> length l < 2 ^ m.
Proof.
  intros X D HD m l Hl H. rewrite <- shorter_length. apply Nat.lt_succ_r.
  apply (described_are_not_more _ _ D HD); [ exact Hl | ]. intros x Hx.
  destruct (H x Hx) as [p [Hp Dp]]. exists p. split; [ apply shorter_in; exact Hp | exact Dp ].
Qed.

(** Of the 2^n strings of length n a share below 1/2^c saves more than c bits. *)
Theorem few_strings_save_c_bits : forall D : list bool -> list bool -> Prop,
  (forall p x y, D p x -> D p y -> x = y) -> forall n c (l : list (list bool)), NoDup l -> c <= n ->
  (forall x, In x l -> length x = n /\ exists p, length p + c < n /\ D p x) ->
  length l * 2 ^ c < length (strings n).
Proof.
  intros D HD n c l Hl Hc H. rewrite strings_length.
  assert (K : length l < 2 ^ (n - c)).
  { apply (described_strings_are_few _ D HD); [ exact Hl | ]. intros x Hx.
    destruct (H x Hx) as [_ [p [Hp Dp]]]. exists p. split; [ lia | exact Dp ]. }
  replace (2 ^ n) with (2 ^ (n - c) * 2 ^ c) by (rewrite <- Nat.pow_add_r; f_equal; lia).
  apply Nat.mul_lt_mono_pos_r; [ | exact K ]. apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia.
Qed.

(** Not every string of length n is described in fewer than n bits; nothing is asked of D but one result. *)
Theorem not_every_string_is_shortened : forall D : list bool -> list bool -> Prop,
  (forall p x y, D p x -> D p y -> x = y) -> forall n,
  ~ (forall x, length x = n -> exists p, length p < n /\ D p x).
Proof.
  intros D HD n H. pose proof (described_strings_are_few _ D HD n (strings n) (strings_nodup n)) as K.
  rewrite strings_length in K. specialize (K ltac:(intros x Hx; apply H; apply strings_in; exact Hx)). lia.
Qed.

Definition same_string (x y : list bool) : bool := if list_eq_dec Bool.bool_dec x y then true else false.

Lemma same_string_spec : forall x y, same_string x y = true <-> x = y.
Proof. intros x y. unfold same_string. destruct (list_eq_dec Bool.bool_dec x y); split; intro H; congruence. Qed.

(** For a reading that always stops (with a string or with a refusal) the string is FOUND. *)
Theorem some_string_is_not_shortened : forall (D : list bool -> option (list bool)) n,
  { x | length x = n /\ forall p, length p < n -> D p <> Some x }.
Proof.
  intros D n.
  set (says := fun x p => match D p with Some y => same_string x y | None => false end).
  assert (Sp : forall x p, says x p = true <-> D p = Some x).
  { intros x p. unfold says. destruct (D p) as [y |]; [ | split; discriminate ].
    rewrite same_string_spec. split; intro H; congruence. }
  destruct (find (fun x => negb (existsb (says x) (shorter n))) (strings n)) as [x |] eqn:F.
  - exists x. apply find_some in F. destruct F as [F1 F2]. split; [ apply strings_in; exact F1 | ].
    intros p Hp E. apply negb_true_iff in F2. apply Sp in E.
    assert (existsb (says x) (shorter n) = true) by (apply existsb_exists; exists p; split; [ apply shorter_in; exact Hp | exact E ]).
    congruence.
  - exfalso. apply (not_every_string_is_shortened (fun p x => D p = Some x) ltac:(intros; congruence) n).
    intros x Hx. pose proof (find_none _ _ F x (proj2 (strings_in n x) Hx)) as K. cbv beta in K.
    apply negb_false_iff in K. apply existsb_exists in K. destruct K as [p [Hp E]].
    exists p. split; [ apply shorter_in; exact Hp | apply Sp; exact E ].
Qed.

(** A CODE: every string of length n gets its own word; some word is not shorter than n. *)
Theorem no_code_shortens_every_string : forall enc : list bool -> list bool,
  (forall x y, enc x = enc y -> x = y) -> forall n, { x | length x = n /\ n <= length (enc x) }.
Proof.
  intros enc Hi n. destruct (find (fun x => n <=? length (enc x)) (strings n)) as [x |] eqn:F.
  - exists x. apply find_some in F. destruct F as [F1 F2]. split; [ apply strings_in; exact F1 | apply Nat.leb_le; exact F2 ].
  - exfalso. apply (not_every_string_is_shortened (fun p x => enc x = p) ltac:(intros p x y H1 H2; apply Hi; congruence) n).
    intros x Hx. exists (enc x). split; [ | reflexivity ].
    pose proof (find_none _ _ F x (proj2 (strings_in n x) Hx)) as K. apply Nat.leb_gt in K. exact K.
Qed.

(* ===================================================================== *)
(*  2. The process of the description length                               *)
(* ===================================================================== *)

(** A run with at most n nested steps: a finite computation. *)
Fixpoint run (n : nat) (p : prog) (x : data) : option data :=
  match n with
  | O => None
  | S m =>
    match p with
    | Id => Some x
    | Hd => Some (hd x)
    | Tl => Some (tl x)
    | Quote d => Some d
    | Fork p q => match run m p x, run m q x with Some y, Some z => Some (N y z) | _, _ => None end
    | Seq p q => match run m p x with Some y => run m q y | None => None end
    | While p => match hd x with
                 | L => Some x
                 | _ => match run m p x with Some y => run m (While p) y | None => None end
                 end
    end
  end.

Lemma run_sound : forall n p x y, run n p x = Some y -> exec p x y.
Proof.
  induction n as [| n IH]; intros p x y H; [ discriminate | ]. destruct p as [| | | d | p q | p q | p]; cbn [run] in H.
  - injection H as <-. constructor.
  - injection H as <-. constructor.
  - injection H as <-. constructor.
  - injection H as <-. constructor.
  - destruct (run n p x) eqn:E1; [ | discriminate ]. destruct (run n q x) eqn:E2; [ | discriminate ].
    injection H as <-. constructor; apply IH; assumption.
  - destruct (run n p x) eqn:E1; [ | discriminate ]. eapply ex_seq; apply IH; eassumption.
  - destruct (hd x) eqn:E0; [ injection H as <-; apply ex_stop; exact E0 | ].
    destruct (run n p x) eqn:E1; [ | discriminate ].
    eapply ex_loop; [ congruence | apply IH; exact E1 | apply IH; exact H ].
Qed.

Lemma run_more : forall n p x y, run n p x = Some y -> forall m, n <= m -> run m p x = Some y.
Proof.
  induction n as [| n IH]; intros p x y H m Hm; [ discriminate | ]. destruct m as [| m]; [ lia | ].
  assert (Hm' : n <= m) by lia. destruct p as [| | | d | p q | p q | p]; cbn [run] in *; try exact H.
  - destruct (run n p x) as [u |] eqn:E1; [ | discriminate ]. destruct (run n q x) as [v |] eqn:E2; [ | discriminate ].
    rewrite (IH _ _ _ E1 m Hm'), (IH _ _ _ E2 m Hm'). exact H.
  - destruct (run n p x) as [u |] eqn:E1; [ | discriminate ]. rewrite (IH _ _ _ E1 m Hm'). exact (IH _ _ _ H m Hm').
  - destruct (hd x) eqn:E0; [ exact H | ]. destruct (run n p x) as [u |] eqn:E1; [ | discriminate ].
    rewrite (IH _ _ _ E1 m Hm'). exact (IH _ _ _ H m Hm').
Qed.

Lemma run_complete : forall p x y, exec p x y -> exists n, run n p x = Some y.
Proof.
  intros p x y H. induction H as [ x | x | x | d x | p q x y z H1 [n1 E1] H2 [n2 E2] | p q x y z H1 [n1 E1] H2 [n2 E2]
                                 | p x Hx | p x y z Hx H1 [n1 E1] H2 [n2 E2] ].
  - exists 1. reflexivity.
  - exists 1. reflexivity.
  - exists 1. reflexivity.
  - exists 1. reflexivity.
  - exists (S (n1 + n2)). cbn [run]. rewrite (run_more _ _ _ _ E1), (run_more _ _ _ _ E2) by lia. reflexivity.
  - exists (S (n1 + n2)). cbn [run]. rewrite (run_more _ _ _ _ E1) by lia. apply (run_more _ _ _ _ E2). lia.
  - exists 1. cbn [run]. rewrite Hx. reflexivity.
  - exists (S (n1 + n2)). cbn [run]. destruct (hd x) eqn:E0; [ congruence | ].
    rewrite (run_more _ _ _ _ E1) by lia. apply (run_more _ _ _ _ E2). lia.
Qed.

(** THE RUN WITH A BOUND is the language itself. *)
Theorem run_is_exec : forall p x y, exec p x y <-> exists n, run n p x = Some y.
Proof. intros p x y. split; [ apply run_complete | intros [n H]; exact (run_sound n p x y H) ]. Qed.

(** The list of the programs of depth below n; every program is in it from some n on. *)
Fixpoint datas (n : nat) : list data :=
  match n with O => [] | S m => L :: map (fun ab => N (fst ab) (snd ab)) (list_prod (datas m) (datas m)) end.
Fixpoint progs (n : nat) : list prog :=
  match n with
  | O => []
  | S m => [Id; Hd; Tl] ++ map Quote (datas m) ++ map While (progs m)
           ++ map (fun pq => Fork (fst pq) (snd pq)) (list_prod (progs m) (progs m))
           ++ map (fun pq => Seq (fst pq) (snd pq)) (list_prod (progs m) (progs m))
  end.

Lemma datas_all : forall d, exists n, forall m, n <= m -> In d (datas m).
Proof.
  induction d as [| a [n1 H1] b [n2 H2]].
  - exists 1. intros [| m] Hm; [ lia | left; reflexivity ].
  - exists (S (n1 + n2)). intros [| m] Hm; [ lia | ]. right. apply in_map_iff. exists (a, b).
    split; [ reflexivity | apply in_prod; [ apply H1 | apply H2 ]; lia ].
Qed.

Lemma progs_all : forall p, exists n, forall m, n <= m -> In p (progs m).
Proof.
  induction p as [| | | d | p [n1 H1] q [n2 H2] | p [n1 H1] q [n2 H2] | p [n1 H1]].
  - exists 1. intros [| m] Hm; [ lia | ]. cbn [progs]. apply in_or_app. left. simpl. auto.
  - exists 1. intros [| m] Hm; [ lia | ]. cbn [progs]. apply in_or_app. left. simpl. auto.
  - exists 1. intros [| m] Hm; [ lia | ]. cbn [progs]. apply in_or_app. left. simpl. auto.
  - destruct (datas_all d) as [n H]. exists (S n). intros [| m] Hm; [ lia | ]. cbn [progs].
    rewrite !in_app_iff. right; left. apply in_map. apply H. lia.
  - exists (S (n1 + n2)). intros [| m] Hm; [ lia | ]. cbn [progs]. rewrite !in_app_iff.
    right; right; right; left. apply in_map_iff. exists (p, q).
    split; [ reflexivity | apply in_prod; [ apply H1 | apply H2 ]; lia ].
  - exists (S (n1 + n2)). intros [| m] Hm; [ lia | ]. cbn [progs]. rewrite !in_app_iff.
    right; right; right; right. apply in_map_iff. exists (p, q).
    split; [ reflexivity | apply in_prod; [ apply H1 | apply H2 ]; lia ].
  - exists (S n1). intros [| m] Hm; [ lia | ]. cbn [progs]. rewrite !in_app_iff.
    right; right; left. apply in_map. apply H1. lia.
Qed.

Definition data_eq_dec : forall x y : data, {x = y} + {x <> y}.
Proof. decide equality. Defined.

(** p gives x within s steps. *)
Definition gives (s : nat) (x : data) (p : prog) : bool :=
  match run s p L with Some y => if data_eq_dec y x then true else false | None => false end.

Lemma gives_spec : forall s x p, gives s x p = true <-> run s p L = Some x.
Proof.
  intros s x p. unfold gives. destruct (run s p L) as [y |]; [ | split; discriminate ].
  destruct (data_eq_dec y x); split; intro H; congruence.
Qed.

(** The least size in a list, starting from a known one. *)
Definition least (b : nat) (l : list prog) : nat := fold_right (fun p a => Nat.min (sz (code p)) a) b l.

Lemma least_le : forall b l, least b l <= b.
Proof. intros b l. induction l as [| p l IH]; simpl; lia. Qed.
Lemma least_in : forall b l p, In p l -> least b l <= sz (code p).
Proof. intros b l p. induction l as [| q l IH]; intros []; simpl; [ subst; lia | specialize (IH H); lia ]. Qed.
Lemma least_reached : forall b l, least b l = b \/ exists p, In p l /\ least b l = sz (code p).
Proof.
  intros b l. induction l as [| q l IH]; [ left; reflexivity | ]. simpl.
  destruct (Nat.min_dec (sz (code q)) (least b l)) as [E | E]; rewrite E.
  - right. exists q. split; [ left; reflexivity | reflexivity ].
  - destruct IH as [IH | [p [Hp IH]]]; [ left; exact IH | right; exists p; split; [ right; exact Hp | exact IH ] ].
Qed.

(** THE VALUE BY THE STAGE s: the programs of the first s lists, s steps for each; the bound is the
    program that just names x. *)
Fixpoint stage (x : data) (s : nat) : nat :=
  match s with
  | O => sz (code (Quote x))
  | S t => least (stage x t) (filter (gives (S t) x) (progs (S t)))
  end.

Theorem stage_is_a_description : forall x s, exists p, exec p L x /\ sz (code p) = stage x s.
Proof.
  intros x s. induction s as [| s [p [H E]]].
  - exists (Quote x). split; [ constructor | reflexivity ].
  - cbn [stage]. destruct (least_reached (stage x s) (filter (gives (S s) x) (progs (S s)))) as [R | [q [Hq R]]].
    + exists p. split; [ exact H | rewrite R; exact E ].
    + apply filter_In in Hq. destruct Hq as [_ Hq]. apply gives_spec in Hq.
      exists q. split; [ exact (run_sound _ _ _ _ Hq) | symmetry; exact R ].
Qed.

Theorem stage_does_not_grow : forall x s t, s <= t -> stage x t <= stage x s.
Proof.
  intros x s t H. induction H as [| t H IH]; [ lia | ]. cbn [stage].
  pose proof (least_le (stage x t) (filter (gives (S t) x) (progs (S t)))). lia.
Qed.

Theorem stage_reaches_every_description : forall p x, exec p L x ->
  exists s, forall t, s <= t -> stage x t <= sz (code p).
Proof.
  intros p x H. apply run_complete in H. destruct H as [n Hn]. destruct (progs_all p) as [m Hm].
  exists (S (n + m)). intros t Ht. eapply Nat.le_trans; [ apply (stage_does_not_grow x (S (n + m)) t Ht) | ].
  cbn [stage]. apply least_in. apply filter_In. split; [ apply Hm; lia | ].
  apply gives_spec. apply (run_more _ _ _ _ Hn). lia.
Qed.

(** "Longer than d" is a statement about every stage. *)
Theorem complex_iff_every_stage : forall x d, Complex x d <-> forall s, sz d < stage x s.
Proof.
  intros x d. split.
  - intros H s. destruct (stage_is_a_description x s) as [p [Hp E]]. rewrite <- E. apply H. exact Hp.
  - intros H p Hp. destruct (stage_reaches_every_description p x Hp) as [s Hs].
    specialize (H s). specialize (Hs s (le_n s)). lia.
Qed.

(* ===================================================================== *)
(*  3. The price of "the shortest"                                         *)
(* ===================================================================== *)

Definition shortest (x : data) (k : nat) : Prop :=
  (exists p, exec p L x /\ sz (code p) = k) /\ forall p, exec p L x -> k <= sz (code p).

Lemma settled_is_shortest : forall x s, (forall t, s <= t -> stage x t = stage x s) -> shortest x (stage x s).
Proof.
  intros x s H. split; [ apply stage_is_a_description | ]. intros p Hp.
  destruct (stage_reaches_every_description p x Hp) as [u Hu].
  rewrite <- (H (s + u)) by lia. apply Hu. lia.
Qed.

(** A process of whole numbers that does not grow settles — with LPO. *)
Lemma not_growing_settles : RoleLimitLadder.LPO -> forall f : nat -> nat, (forall s t, s <= t -> f t <= f s) ->
  exists s, forall t, s <= t -> f t = f s.
Proof.
  intros LPO f Hf.
  assert (G : forall b s, f s <= b -> exists u, forall t, u <= t -> f t = f u).
  { induction b as [| b IH]; intros s Hs.
    - exists s. intros t Ht. pose proof (Hf s t Ht). lia.
    - destruct (LPO (fun n => f n <=? b)) as [[n Hn] | Hn].
      + apply Nat.leb_le in Hn. exact (IH n Hn).
      + exists s. intros t Ht. pose proof (Hf s t Ht). pose proof (Hn t) as H1. pose proof (Hn s) as H2.
        apply Nat.leb_gt in H1. apply Nat.leb_gt in H2. lia. }
  exact (G (f 0) 0 (le_n _)).
Qed.

Theorem shortest_description_settles : RoleLimitLadder.LPO -> forall x,
  exists s, (forall t, s <= t -> stage x t = stage x s) /\ shortest x (stage x s).
Proof.
  intros LPO x. destruct (not_growing_settles LPO (stage x) (stage_does_not_grow x)) as [s Hs].
  exists s. split; [ exact Hs | apply settled_is_shortest; exact Hs ].
Qed.

(** Without any premise: there cannot fail to be one. *)
Theorem shortest_description_not_not : forall x, ~ ~ exists k, shortest x k.
Proof.
  intros x K.
  assert (G : forall b, ~ exists p, exec p L x /\ sz (code p) <= b).
  { induction b as [| b IH]; intros [p [Hp Hb]].
    - destruct (code p); simpl in Hb; lia.
    - apply K. exists (S b). split.
      + exists p. split; [ exact Hp | ]. destruct (Nat.eq_dec (sz (code p)) (S b)) as [E | E]; [ exact E | ].
        exfalso. apply IH. exists p. split; [ exact Hp | lia ].
      + intros q Hq. destruct (Nat.le_gt_cases (S b) (sz (code q))) as [A | A]; [ exact A | ].
        exfalso. apply IH. exists q. split; [ exact Hq | lia ]. }
  apply (G (sz (code (Quote x)))). exists (Quote x). split; [ constructor | lia ].
Qed.

(** A RULE THAT NAMES THE LAST STAGE would decide complexity. *)
Theorem a_bound_for_settling_decides : forall bound : data -> nat,
  (forall x t, bound x <= t -> stage x t = stage x (bound x)) ->
  forall x d, { Complex x d } + { ~ Complex x d }.
Proof.
  intros bound H x d. destruct (settled_is_shortest x (bound x) (H x)) as [_ Hmin].
  destruct (le_lt_dec (stage x (bound x)) (sz d)) as [A | A].
  - right. intro C. pose proof (proj1 (complex_iff_every_stage x d) C (bound x)). lia.
  - left. intros p Hp. specialize (Hmin p Hp). lia.
Qed.

(** THE TWO SIDES TOGETHER: every stage is computed, and no program of the language says whether the
    value is still above a given bound. *)
Theorem description_length_is_a_role_limit :
  (forall x s, exists p, exec p L x /\ sz (code p) = stage x s) /\
  (forall x s t, s <= t -> stage x t <= stage x s) /\
  (forall x d, Complex x d <-> forall s, sz d < stage x s) /\
  ~ exists r, decides_complex r.
Proof.
  split; [ exact stage_is_a_description | split; [ exact stage_does_not_grow | split ] ].
  - exact complex_iff_every_stage.
  - exact no_program_decides_complexity.
Qed.
