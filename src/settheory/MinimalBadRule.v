(** * MinimalBadRule.v — A history kept as a RULE; the minimal bad history without choice
    Elements: finite beginnings of a history (lists) — what there is at every
              stage; elements of a type [A] placed in ONE fixed order (an
              injective code into nat)
    Roles:    a history as a role-limit: a rule "stage — element", total and
              single-valued ([rseq], [is_rseq]); the function nat -> A is
              never formed.  A "bad" history: no earlier element is related
              to a later one.  The "minimal" bad history.
    Rules:    a single-valued step rule unfolds into one process: every finite
              beginning exists, is unique, and the beginnings are nested
              ([Start], [run]).  L5 — the fixed order — makes the step of the
              minimal bad history single-valued ([mstep_fun], no axiom).  The
              existence of the step is L3 on a statement about the whole
              unfolding ([mstep_tot], [classic]).
    Status:   first brick of the line "Kruskal's theorem with L5 in place of
              choice" (audit of the foundation layer, author's decision 100-a,
              2026-12-06).  Target of the line: [kruskal_full_statement]
              (settheory/KruskalFull.v).  Not yet used by other files.
    STATUS: 24 Qed, 0 Admitted, 0 axioms beyond [classic]
    Author: Horsocrates | Date: December 2026

    WHAT IS PROVED (checked by Print Assumptions; 17 statements are closed
    under the global context, 7 rest on [classic] alone):
      without axioms — the rule tool ([start_unique], [start_exists],
        [run_is_rseq], [start_nth_run], [run_in_start]): a total single-valued
        rule gives one process; splicing a beginning with a history
        ([splice_is_rseq]); the step of the minimal bad history is
        single-valued ([mstep_fun]); its elements stay in the domain
        ([min_bad_in_dom]); its minimality ([min_bad_minimal]);
      on [classic] alone — the least-number principle ([least_nat]); the step
        of the minimal bad history exists ([mstep_tot]); hence the minimal bad
        history is a history ([min_bad_is_rseq]), is bad ([min_bad_is_bad]),
        and every stage of it is the least possible ([min_bad_stage]); the
        minimal-bad-history lemma ([parts_rwqo]): the proper parts of its
        elements (children of trees, tails of words) are well-quasi-ordered.
    Neither [L4_witness] nor any choice principle is used: the classical
    argument picks "a least element" where here the least element is ONE.

    P4 reading.  The classical proof takes the minimal bad sequence as a
    completed object, a function nat -> A; to form it one needs dependent
    choice (or unique choice after fixing an order).  Here it stays a rule
    known through its finite beginnings: a rule is there, an element-function
    is not.  What remains as the price is the question asked at every step —
    "can this beginning be continued by a history with no pair?" — a statement
    about the whole unfolding, answered by L3 ([classic]).
*)

From Stdlib Require Import Arith Lia List.
From ToS Require Import ToS_Axioms.
Import ListNotations.

(* ================================================================== *)
(** ** The least-number principle (L3)                                 *)
(* ================================================================== *)

Lemma least_nat : forall P : nat -> Prop,
  (exists n, P n) -> exists n, P n /\ forall m, P m -> n <= m.
Proof.
  intros P [n Hn].
  assert (H : forall k, (exists m, m <= k /\ P m) ->
                        exists n0, P n0 /\ forall m, P m -> n0 <= m).
  { induction k as [|k IH].
    - intros [m [Hm Pm]]. exists 0. assert (m = 0) by lia. subst.
      split; [exact Pm | intros; lia].
    - intros [m [Hm Pm]].
      destruct (classic (exists m', m' <= k /\ P m')) as [He | Hne].
      + exact (IH He).
      + exists m. split; [exact Pm|]. intros m' Pm'.
        destruct (le_gt_dec m m') as [Hle|Hgt]; [exact Hle|].
        exfalso. apply Hne. exists m'. split; [lia | exact Pm']. }
  apply (H n). exists n. split; [lia | exact Hn].
Qed.

(* ================================================================== *)
(** ** A history as a rule                                             *)
(* ================================================================== *)

(** A history given by a rule: a relation "stage — element". *)
Definition rseq (A : Type) : Type := nat -> A -> Prop.

(** The rule is a history when it is total and single-valued. *)
Definition is_rseq {A : Type} (s : rseq A) : Prop :=
  (forall n, exists a, s n a) /\ (forall n a b, s n a -> s n b -> a = b).

(** Every function is such a rule. *)
Definition of_fun {A : Type} (f : nat -> A) : rseq A := fun n a => f n = a.

Lemma of_fun_is_rseq : forall (A : Type) (f : nat -> A), is_rseq (of_fun f).
Proof.
  intros A f. split.
  - intro n. exists (f n). reflexivity.
  - intros n a b Ha Hb. unfold of_fun in Ha, Hb. congruence.
Qed.

(** A pair: an earlier element related to a later one. *)
Definition rgood {A : Type} (R : A -> A -> Prop) (s : rseq A) : Prop :=
  exists i j a b, i < j /\ s i a /\ s j b /\ R a b.

(** Well-quasi-order on a domain [P], stated for histories given by rules. *)
Definition rwqo {A : Type} (P : A -> Prop) (R : A -> A -> Prop) : Prop :=
  forall s : rseq A, is_rseq s -> (forall n a, s n a -> P a) -> rgood R s.

(** The statement for rules gives the usual statement for functions. *)
Lemma rwqo_functions :
  forall (A : Type) (P : A -> Prop) (R : A -> A -> Prop),
  rwqo P R ->
  forall f : nat -> A, (forall n, P (f n)) -> exists i j, i < j /\ R (f i) (f j).
Proof.
  intros A P R H f Hf.
  destruct (H (of_fun f) (of_fun_is_rseq A f)) as [i [j [a [b [Hij [Ha [Hb HR]]]]]]].
  - intros n a Ha. unfold of_fun in Ha. subst a. apply Hf.
  - unfold of_fun in Ha, Hb. subst a b. exists i, j. split; assumption.
Qed.

(** A finite beginning followed by the tail of another history. *)
Definition splice {A : Type} (l : list A) (g : rseq A) (i0 : nat) : rseq A :=
  fun n x => (n < length l /\ nth_error l n = Some x)
          \/ (length l <= n /\ g (i0 + (n - length l)) x).

Lemma splice_is_rseq :
  forall (A : Type) (l : list A) (g : rseq A) (i0 : nat),
  is_rseq g -> is_rseq (splice l g i0).
Proof.
  intros A l g i0 [Gt Gf]. split.
  - intro n. destruct (lt_dec n (length l)) as [Hlt | Hge].
    + destruct (nth_error l n) as [x|] eqn:E.
      * exists x. left. split; [exact Hlt | exact E].
      * apply nth_error_None in E. lia.
    + destruct (Gt (i0 + (n - length l))) as [x Hx]. exists x. right.
      split; [lia | exact Hx].
  - intros n x y [[Hn Hx] | [Hn Hx]] [[Hn' Hy] | [Hn' Hy]].
    + congruence.
    + lia.
    + lia.
    + exact (Gf _ x y Hx Hy).
Qed.

Lemma splice_starts_snoc :
  forall (A : Type) (l : list A) (g : rseq A) (i0 : nat) (b : A),
  g i0 b -> forall n x, nth_error (l ++ [b]) n = Some x -> splice l g i0 n x.
Proof.
  intros A l g i0 b Hb n x Hn.
  destruct (lt_dec n (length l)) as [Hlt|Hge].
  - rewrite nth_error_app1 in Hn by exact Hlt. left. split; assumption.
  - rewrite nth_error_app2 in Hn by lia.
    destruct (n - length l) as [|k] eqn:E.
    + simpl in Hn. injection Hn as <-. right. split; [lia|].
      rewrite E. rewrite Nat.add_0_r. exact Hb.
    + simpl in Hn. destruct k; simpl in Hn; discriminate Hn.
Qed.

(* ================================================================== *)
(** ** A single-valued rule unfolds into one process                   *)
(* ================================================================== *)

Section Rule.
  Variable A : Type.
  (** the rule: after the beginning [l] the next element is [a] *)
  Variable step : list A -> A -> Prop.

  (** the finite beginnings produced by the rule *)
  Inductive Start : list A -> Prop :=
  | start_nil : Start []
  | start_snoc : forall l a, Start l -> step l a -> Start (l ++ [a]).

  Lemma start_snoc_inv : forall l a, Start (l ++ [a]) -> Start l /\ step l a.
  Proof.
    intros l a H. inversion H as [E | l' a' Hl' Hs' E].
    - destruct l; discriminate E.
    - apply app_inj_tail in E. destruct E as [El Ea]. subst l' a'.
      split; assumption.
  Qed.

  Hypothesis step_fun :
    forall l a b, Start l -> step l a -> step l b -> a = b.

  (** the beginning of a given length is ONE *)
  Lemma start_unique :
    forall l1, Start l1 -> forall l2, Start l2 -> length l1 = length l2 -> l1 = l2.
  Proof.
    intros l1 H1. induction H1 as [|l a Hl IH Ha]; intros l2 H2 Hlen.
    - destruct H2 as [|l' a' Hl' Ha']; [reflexivity|].
      rewrite length_app in Hlen. simpl in Hlen. lia.
    - destruct H2 as [|l' a' Hl' Ha'].
      + rewrite length_app in Hlen. simpl in Hlen. lia.
      + rewrite !length_app in Hlen. simpl in Hlen.
        assert (El : l = l') by (apply IH; [exact Hl' | lia]). subst l'.
        assert (Ea : a = a') by (exact (step_fun l a a' Hl Ha Ha')). subst a'.
        reflexivity.
  Qed.

  Hypothesis step_tot : forall l, Start l -> exists a, step l a.

  (** the beginning of every length exists *)
  Lemma start_exists : forall n, exists l, Start l /\ length l = n.
  Proof.
    induction n as [|n [l [Hl Hlen]]].
    - exists []. split; [exact start_nil | reflexivity].
    - destruct (step_tot l Hl) as [a Ha]. exists (l ++ [a]). split.
      + exact (start_snoc l a Hl Ha).
      + rewrite length_app. simpl. lia.
  Qed.

  (** the process the rule unfolds into: its n-th element is the step
      taken after the beginning of length n *)
  Definition run : rseq A :=
    fun n a => exists l, Start l /\ length l = n /\ step l a.

  Lemma run_is_rseq : is_rseq run.
  Proof.
    split.
    - intro n. destruct (start_exists n) as [l [Hl Hlen]].
      destruct (step_tot l Hl) as [a Ha]. exists a, l.
      split; [exact Hl | split; [exact Hlen | exact Ha]].
    - intros n a b [l1 [H1 [L1 S1]]] [l2 [H2 [L2 S2]]].
      assert (E : l1 = l2) by (apply start_unique; [exact H1 | exact H2 | lia]).
      subst l2. exact (step_fun l1 a b H1 S1 S2).
  Qed.

  (** the beginnings are the beginnings of that one process *)
  Lemma start_nth_run :
    forall l, Start l -> forall i a, nth_error l i = Some a -> run i a.
  Proof.
    intros l Hl. induction Hl as [|l a Hl IH Ha]; intros i x Hi.
    - destruct i; simpl in Hi; discriminate Hi.
    - destruct (lt_dec i (length l)) as [Hlt|Hge].
      + rewrite nth_error_app1 in Hi by exact Hlt. exact (IH i x Hi).
      + rewrite nth_error_app2 in Hi by lia.
        destruct (i - length l) as [|k] eqn:E.
        * simpl in Hi. injection Hi as <-. exists l.
          split; [exact Hl | split; [lia | exact Ha]].
        * simpl in Hi. destruct k; simpl in Hi; discriminate Hi.
  Qed.

  Lemma run_in_start :
    forall l, Start l -> forall i a, i < length l -> run i a -> nth_error l i = Some a.
  Proof.
    intros l Hl i a Hi Hr.
    destruct (nth_error l i) as [b|] eqn:E.
    - f_equal. destruct run_is_rseq as [_ Hf].
      exact (Hf i b a (start_nth_run l Hl i b E) Hr).
    - apply nth_error_None in E. lia.
  Qed.
End Rule.

(* ================================================================== *)
(** ** The minimal bad history: L5 in place of choice                  *)
(* ================================================================== *)

Section MinimalBad.
  Variable A : Type.
  (** L5: one fixed order on A — an injective code into nat *)
  Variable code : A -> nat.
  Hypothesis code_inj : forall a b, code a = code b -> a = b.
  (** the domain of the histories and the relation *)
  Variable P : A -> Prop.
  Variable R : A -> A -> Prop.

  Definition in_dom (s : rseq A) : Prop := forall n a, s n a -> P a.

  Definition starts (l : list A) (s : rseq A) : Prop :=
    forall n a, nth_error l n = Some a -> s n a.

  (** the beginning [l] can be continued by a history with no pair *)
  Definition extendable (l : list A) : Prop :=
    exists s, is_rseq s /\ in_dom s /\ starts l s /\ ~ rgood R s.

  Lemma extendable_nil :
    (exists s, is_rseq s /\ in_dom s /\ ~ rgood R s) -> extendable [].
  Proof.
    intros [s [Hs [Hd Hb]]]. exists s.
    split; [exact Hs | split; [exact Hd | split; [ | exact Hb]]].
    intros n a Hn. destruct n; simpl in Hn; discriminate Hn.
  Qed.

  (** the step of the minimal bad history: the LEAST element (by the fixed
      order) that keeps the beginning extendable *)
  Definition mstep (l : list A) (a : A) : Prop :=
    extendable (l ++ [a]) /\ forall b, extendable (l ++ [b]) -> code a <= code b.

  (** L5: the step is single-valued.  No axiom. *)
  Lemma mstep_fun : forall l a b, mstep l a -> mstep l b -> a = b.
  Proof.
    intros l a b [Ea Ma] [Eb Mb]. apply code_inj.
    apply Nat.le_antisymm; [exact (Ma b Eb) | exact (Mb a Ea)].
  Qed.

  Lemma extendable_next : forall l, extendable l -> exists a, extendable (l ++ [a]).
  Proof.
    intros l [s [Hs [Hd [Hst Hb]]]].
    destruct (proj1 Hs (length l)) as [a Ha].
    exists a, s. split; [exact Hs | split; [exact Hd | split; [ | exact Hb]]].
    intros n x Hn.
    destruct (lt_dec n (length l)) as [Hlt|Hge].
    - rewrite nth_error_app1 in Hn by exact Hlt. exact (Hst n x Hn).
    - rewrite nth_error_app2 in Hn by lia.
      destruct (n - length l) as [|k] eqn:E.
      + simpl in Hn. injection Hn as <-. replace n with (length l) by lia. exact Ha.
      + simpl in Hn. destruct k; simpl in Hn; discriminate Hn.
  Qed.

  (** L3: the step exists.  The question "is this beginning extendable?" is a
      statement about the whole unfolding; [classic] answers it. *)
  Lemma mstep_tot : forall l, extendable l -> exists a, mstep l a.
  Proof.
    intros l He. destruct (extendable_next l He) as [a0 Ha0].
    destruct (least_nat (fun c => exists b, code b = c /\ extendable (l ++ [b])))
      as [c [[a [Hc Ha]] Hleast]].
    { exists (code a0), a0. split; [reflexivity | exact Ha0]. }
    exists a. split; [exact Ha|].
    intros b Hb. rewrite Hc. apply Hleast. exists b. split; [reflexivity | exact Hb].
  Qed.

  (** from here on: there is a bad history in the domain *)
  Hypothesis bad_exists : extendable [].

  Lemma start_extendable : forall l, Start A mstep l -> extendable l.
  Proof.
    intros l H. destruct H as [|l a Hl [He _]]; [exact bad_exists | exact He].
  Qed.

  Lemma min_step_fun :
    forall l a b, Start A mstep l -> mstep l a -> mstep l b -> a = b.
  Proof. intros l a b _. exact (mstep_fun l a b). Qed.

  Lemma min_step_tot : forall l, Start A mstep l -> exists a, mstep l a.
  Proof. intros l H. exact (mstep_tot l (start_extendable l H)). Qed.

  (** the minimal bad history — the process of the rule [mstep] *)
  Definition min_bad : rseq A := run A mstep.

  Theorem min_bad_is_rseq : is_rseq min_bad.
  Proof. exact (run_is_rseq A mstep min_step_fun min_step_tot). Qed.

  Theorem min_bad_in_dom : in_dom min_bad.
  Proof.
    intros n a [l [Hl [Hlen [[s [Hs [Hd [Hst Hb]]]] _]]]].
    apply (Hd n). apply Hst. rewrite nth_error_app2 by lia.
    replace (n - length l) with 0 by lia. reflexivity.
  Qed.

  Theorem min_bad_is_bad : ~ rgood R min_bad.
  Proof.
    intros [i [j [a [b [Hij [Ha [Hb HR]]]]]]].
    destruct (start_exists A mstep min_step_tot (S j)) as [l [Hl Hlen]].
    destruct (start_extendable l Hl) as [s [Hs [Hd [Hst Hbad]]]].
    apply Hbad. exists i, j, a, b.
    split; [exact Hij | split; [ | split; [ | exact HR]]].
    - apply Hst.
      apply (run_in_start A mstep min_step_fun min_step_tot l Hl); [lia | exact Ha].
    - apply Hst.
      apply (run_in_start A mstep min_step_fun min_step_tot l Hl); [lia | exact Hb].
  Qed.

  (** minimality of a step: nothing smaller keeps the beginning extendable *)
  Theorem min_bad_minimal :
    forall l a, mstep l a ->
    forall b, code b < code a -> ~ extendable (l ++ [b]).
  Proof.
    intros l a [_ Hmin] b Hlt He. specialize (Hmin b He). lia.
  Qed.

  (** every stage of the minimal bad history, with its finite beginning *)
  Theorem min_bad_stage :
    forall n a, min_bad n a ->
    exists l, length l = n
      /\ (forall i x, nth_error l i = Some x <-> (i < n /\ min_bad i x))
      /\ extendable (l ++ [a])
      /\ (forall b, code b < code a -> ~ extendable (l ++ [b])).
  Proof.
    intros n a [l [Hl [Hlen Hstep]]]. exists l.
    split; [exact Hlen | split; [ | split; [exact (proj1 Hstep) | ]]].
    - intros i x. split.
      + intro Hi. split.
        * rewrite <- Hlen. apply nth_error_Some. rewrite Hi. discriminate.
        * exact (start_nth_run A mstep l Hl i x Hi).
      + intros [Hi Hr].
        apply (run_in_start A mstep min_step_fun min_step_tot l Hl); [lia | exact Hr].
    - exact (min_bad_minimal l a Hstep).
  Qed.
  (* ---------------------------------------------------------------- *)
  (** *** The parts of the minimal bad history are well-quasi-ordered  *)
  (* ---------------------------------------------------------------- *)

  (** [sub b a]: b is a proper part of a (a child of a tree, the tail of a
      word).  A part comes earlier in the fixed order; what is related to a
      part is related to the whole; the domain is closed under parts. *)
  Variable sub : A -> A -> Prop.
  Hypothesis sub_code : forall b a, sub b a -> code b < code a.
  Hypothesis sub_R : forall x b a, R x b -> sub b a -> R x a.
  Hypothesis sub_dom : forall b a, sub b a -> P a -> P b.

  Definition part (b : A) : Prop := exists n a, min_bad n a /\ sub b a.

  (** The minimal-bad-history lemma: every history of parts has a pair.
      Otherwise the beginning of the minimal bad history up to the least
      stage that has a part in the history, continued by that history, would
      be a bad history with a smaller element at that stage. *)
  Theorem parts_rwqo : rwqo part R.
  Proof.
    intros g Hg Hgd.
    destruct (classic (rgood R g)) as [Hgood | Hbad]; [exact Hgood | exfalso].
    destruct (least_nat (fun n => exists i b a, g i b /\ min_bad n a /\ sub b a))
      as [k [[i0 [b0 [a0 [Hg0 [Hm0 Hs0]]]]] Hleast]].
    { destruct (proj1 Hg 0) as [b Hb]. destruct (Hgd 0 b Hb) as [n [a [Hm Hs]]].
      exists n, 0, b, a. split; [exact Hb | split; [exact Hm | exact Hs]]. }
    destruct (min_bad_stage k a0 Hm0) as [l [Hlen [Hl [_ Hmin]]]].
    apply (Hmin b0 (sub_code b0 a0 Hs0)).
    exists (splice l g i0).
    split; [exact (splice_is_rseq A l g i0 Hg) | split; [ | split ] ].
    - intros n x [[Hn Hx] | [Hn Hx]].
      + exact (min_bad_in_dom n x (proj2 (proj1 (Hl n x) Hx))).
      + destruct (Hgd _ x Hx) as [n' [a' [Hm' Hs']]].
        exact (sub_dom x a' Hs' (min_bad_in_dom n' a' Hm')).
    - exact (splice_starts_snoc A l g i0 b0 Hg0).
    - intros [i [j [x [y [Hij [Hx [Hy HR]]]]]]].
      destruct Hx as [[Hi Hx] | [Hi Hx]]; destruct Hy as [[Hj Hy] | [Hj Hy]].
      + apply min_bad_is_bad. exists i, j, x, y.
        split; [exact Hij | split; [exact (proj2 (proj1 (Hl i x) Hx))
          | split; [exact (proj2 (proj1 (Hl j y) Hy)) | exact HR]]].
      + destruct (Hgd _ y Hy) as [n' [a' [Hm' Hs']]].
        assert (Hk : k <= n').
        { apply Hleast. exists (i0 + (j - length l)), y, a'.
          split; [exact Hy | split; [exact Hm' | exact Hs']]. }
        apply min_bad_is_bad. exists i, n', x, a'.
        split; [lia | split; [exact (proj2 (proj1 (Hl i x) Hx))
          | split; [exact Hm' | exact (sub_R x y a' HR Hs')]]].
      + lia.
      + apply Hbad. exists (i0 + (i - length l)), (i0 + (j - length l)), x, y.
        split; [lia | split; [exact Hx | split; [exact Hy | exact HR]]].
  Qed.
End MinimalBad.
