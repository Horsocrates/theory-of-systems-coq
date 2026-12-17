(** * GroundedReturn.v — revision along sufficient grounds under doubt

    When a unit in a recorded course of reasoning is placed under doubt, what
    else must be revised?  In [ReasoningConstitution.v] and [StageProcess.v],
    [go_back] drops the target step and every step after it.  That tail return
    never misses a unit whose ground was lost ([tail_return_misses_nothing]),
    yet it can drop units that did not rely on the doubted step: returning to
    step 0 (the foundation) clears steps 1..4 even though [takes] gives them
    no dependence on step 0.

    Here revision follows recorded grounds.  A [Ground] lists premises
    [gr_from] that together suffice for [gr_to]; several grounds with the same
    [gr_to] act as alternatives.  Under a list [doubt] of units under revision,
    [stands] is the least set containing undoubted [given] units and closed
    under undoubted grounds whose premises all stand.  Exactly those units fall
    that are doubted themselves or have lost every sufficient ground
    ([falls_exactly_without_grounds]).  An iterative check in rounds
    ([standing]) decides [stands] within [length gs] rounds without classical
    assumptions ([rounds_suffice], [stands_decided], [stands_or_not]).

    Elements: unit identifiers ([nat], indexing records or stages); sufficient
              grounds ([Ground], pairing a premise list [gr_from : list nat]
              with a conclusion [gr_to : nat]); finite lists of accepted
              starting units ([given]), recorded grounds ([gs]), doubted units
              ([doubt]), and round snapshots ([standing doubt n]).
    Roles:    [gr_from] and [gr_to] — the premise-supplying and conclusion-naming
              functions of a ground; [stands] and [revised] — the standing and
              revision relations under [doubt]; [rests_on] — the downward
              dependency reachability relation along [gs]; [standing] — the
              round-by-round propagation function; [table_grounds] — the
              reading of a stage dependence function [tk] over [0..last] as a
              list of grounds.
    Rules:    a doubted unit does not stand ([doubted_does_not_stand]); a unit
              stands only from [given] or from at least one recorded ground
              whose premises all stand ([stands_has_a_ground],
              [stands_is_least]); adding doubts only removes standing units
              ([fewer_doubts_keep_more]); propagation stabilizes in at most
              [length gs] rounds ([rounds_suffice]); under [grounds_earlier] on
              a stage table, each stage has a single ground and stands under
              [[j]] iff it does not rest on [j] ([table_return_keeps_exactly]);
              two units that name only each other as ground do not stand
              ([a_circle_grounds_nothing]), and copying a dependent path adds
              no independent support ([a_copy_restores_nothing]).
    Status:   inductive characterization of standing, finite round stabilization
              and constructive decidability, exact characterization of falling
              and revision, bridge to [StageProcess] and
              [ReasoningConstitution], and examples on alternative, copied, and
              cyclic grounds.
    STATUS: 44 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: determine which units must be revised when a subset of units is
      placed under doubt, keeping every unit that still retains an undoubted
      sufficient ground and revising every unit that has lost all of them.
    Rules (given first):
      - Inductive closure and minimality ([stands], [stands_is_least]):
        standing starts from undoubted [given] units and from grounds with no
        premises (a stage that takes nothing), and propagates only through
        grounds in [gs] whose premises all stand and whose conclusion is not
        doubted.
      - Loss of all grounds ([falls_exactly_without_grounds]): a unit fails to
        stand iff it is in [doubt], or it is outside [given] and every ground
        for it in [gs] has at least one premise that fails to stand.
      - Finite stabilization ([rounds_suffice]): each productive round activates
        at least one additional ground from [gs], bounding stabilization by
        [length gs] rounds and giving constructive decidability
        ([stands_decided], [stands_or_not]).
      - Acyclic stage tables ([grounds_earlier]): when each stage [k <= last]
        takes only earlier stages, every stage stands prior to doubt
        ([table_stage_stands]), single-target revision matches dependency
        reachability ([table_return_keeps_exactly]), and revised stages lie in
        the tail [j <= k] ([tail_return_misses_nothing]).
    Roles (the functions the rules call for): projecting premises and
      conclusion of a ground ([gr_from], [gr_to]); testing list membership
      ([memb]); propagating standing units round by round ([standing]); mapping
      a stage table [tk] over [0..last] into recorded grounds
      ([table_grounds]); comparing ground-based revision with tail truncation
      ([go_back]).
    Elements (selected for the roles): natural-number unit indices, records of
      type [Ground], finite lists [given], [gs], [doubt], and stage tables
      [(last, tk)] including the eight-step reasoning table [(7, takes)] and
      small concrete ground graphs ([two_paths], [copied_path], [circle]).
    P4 diagnostic (finite process and structural checks):
      - round-by-round evaluation [standing doubt n] only appends
        ([rounds_only_add]) and reaches full inductive closure at the finite
        horizon [n = length gs] ([rounds_suffice]);
      - resting on a doubted premise along one path does not force revision
        when an independent ground remains ([resting_is_not_falling],
        [second_path_keeps]), whereas doubting both paths together brings the
        conclusion down ([two_doubts_together]);
      - duplicating a path that still flows from the doubted unit does not
        preserve standing ([a_copy_restores_nothing]), and two units that name
        only each other as ground do not stand ([a_circle_grounds_nothing]).
    Boundaries:
      1. Not standing ([~ stands doubt x]) does not mean false: the conclusion
         has no active ground in the record, while its negation is not proved.
      2. Whether a ground is substantively sufficient by its content is not
         checked by this file: the record of grounds is given as input.
      3. Case analysis is not modelled.  If only "B or C" is known and a
         conclusion follows from each branch, this must be recorded as a
         separate ground.
      4. This file does not claim that the program returns in this manner.
         [go_back] in the accepted files remains unchanged.
*)

From Stdlib Require Import List Arith Lia Bool Relations.
Import ListNotations.
From ToS Require Import foundation.ReasoningConstitution.
From ToS Require Import foundation.StageProcess.

(** One sufficient ground of a unit: the units it rests on, taken together.
    Several grounds with the same [gr_to] are alternatives. *)
Record Ground := mkGround { gr_from : list nat; gr_to : nat }.

Section Grounds.
  Variable given : list nat.        (* units accepted without a ground inside the record *)
  Variable gs : list Ground.        (* the recorded grounds *)

  (** A unit stands while the units of [doubt] are under revision. *)
  Inductive stands (doubt : list nat) : nat -> Prop :=
    | stands_given : forall x, In x given -> ~ In x doubt -> stands doubt x
    | stands_ground : forall g, In g gs -> ~ In (gr_to g) doubt ->
        (forall p, In p (gr_from g) -> stands doubt p) -> stands doubt (gr_to g).

  (** The unit stood before the doubt and does not stand under it. *)
  Definition revised (doubt : list nat) (x : nat) : Prop :=
    stands [] x /\ ~ stands doubt x.

  (** [rests_on x d]: the record leads from [x] down to [d]. *)
  Inductive rests_on : nat -> nat -> Prop :=
    | rests_refl : forall x, rests_on x x
    | rests_step : forall g p d, In g gs -> In p (gr_from g) -> rests_on p d ->
        rests_on (gr_to g) d.

  Definition memb (x : nat) (l : list nat) : bool := existsb (Nat.eqb x) l.

  (** The check in rounds: round [S n] adds to round [n] all that round [n] grounds. *)
  Fixpoint standing (doubt : list nat) (n : nat) : list nat :=
    match n with
    | O => filter (fun x => negb (memb x doubt)) given
    | S m =>
        let l := standing doubt m in
        l ++ map gr_to (filter (fun g =>
               negb (memb (gr_to g) doubt) && forallb (fun p => memb p l) (gr_from g)) gs)
    end.

  (* ---------------------------------------------------------------- *)
  (** ** Boolean membership helpers                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma memb_true_iff : forall x l, memb x l = true <-> In x l.
  Proof.
    intros x l. unfold memb. rewrite existsb_exists. split.
    - intros [y [Hy Heq]]. apply Nat.eqb_eq in Heq. subst y. exact Hy.
    - intros Hx. exists x. split; [exact Hx | apply Nat.eqb_refl].
  Qed.

  Lemma memb_false_iff : forall x l, memb x l = false <-> ~ In x l.
  Proof.
    intros x l. rewrite <- not_true_iff_false, memb_true_iff. reflexivity.
  Qed.

  (* ================================================================ *)
  (** ** 1. What it means to stand                                     *)
  (* ================================================================ *)

  Theorem fewer_doubts_keep_more : forall d d' x,
    (forall y, In y d -> In y d') ->
    stands d' x -> stands d x.
  Proof.
    intros d d' x Hsub Hst.
    induction Hst as [x Hgiv Hnd' | g Hgs Hnd' Hp IHp].
    - apply stands_given; [exact Hgiv | intros Hnd; exact (Hnd' (Hsub x Hnd))].
    - apply stands_ground; [exact Hgs | intros Hnd; exact (Hnd' (Hsub (gr_to g) Hnd)) | exact IHp].
  Qed.

  Theorem doubted_does_not_stand : forall d x,
    In x d -> ~ stands d x.
  Proof.
    intros d x Hin Hst.
    destruct Hst as [x _ Hnd | g _ Hnd _]; contradiction.
  Qed.

  Theorem stands_has_a_ground : forall d x,
    stands d x ->
    In x given \/ exists g, In g gs /\ gr_to g = x /\
      forall p, In p (gr_from g) -> stands d p.
  Proof.
    intros d x Hst.
    destruct Hst as [x Hgiv _ | g Hgs _ Hp].
    - left. exact Hgiv.
    - right. exists g. repeat split; auto.
  Qed.

  Theorem stands_is_least : forall d (K : nat -> Prop),
    (forall x, In x given -> ~ In x d -> K x) ->
    (forall g, In g gs -> ~ In (gr_to g) d -> (forall p, In p (gr_from g) -> K p) -> K (gr_to g)) ->
    forall x, stands d x -> K x.
  Proof.
    intros d K Hgiv Hgr x Hst.
    induction Hst as [x H1 H2 | g H1 H2 Hp IHp].
    - exact (Hgiv x H1 H2).
    - exact (Hgr g H1 H2 IHp).
  Qed.

  (* ================================================================ *)
  (** ** 2. The check in rounds is finite                              *)
  (* ================================================================ *)

  Lemma ground_ready_iff : forall d l g,
    negb (memb (gr_to g) d) && forallb (fun p => memb p l) (gr_from g) = true <->
    ~ In (gr_to g) d /\ (forall p, In p (gr_from g) -> In p l).
  Proof.
    intros d l g.
    rewrite andb_true_iff, negb_true_iff, memb_false_iff, forallb_forall.
    split; intros [Hnd Hall]; split; try exact Hnd;
      intros p Hp; specialize (Hall p Hp); rewrite memb_true_iff in *; exact Hall.
  Qed.

  Theorem round_is_sound : forall d n x,
    In x (standing d n) -> stands d x.
  Proof.
    intros d n. induction n as [|m IH]; intros x Hx; simpl in Hx.
    - apply filter_In in Hx as [Hgiv Hnb].
      rewrite negb_true_iff, memb_false_iff in Hnb.
      exact (stands_given d x Hgiv Hnb).
    - apply in_app_iff in Hx as [Hx | Hx].
      + exact (IH x Hx).
      + apply in_map_iff in Hx as [g [Hto Hfil]]. subst x.
        apply filter_In in Hfil as [Hgs Hact].
        apply ground_ready_iff in Hact as [Hnd Hall].
        apply (stands_ground d g Hgs Hnd).
        intros p Hp. exact (IH p (Hall p Hp)).
  Qed.

  Theorem rounds_only_add : forall d n x,
    In x (standing d n) -> In x (standing d (S n)).
  Proof.
    intros d n x Hx. simpl. apply in_app_iff. left. exact Hx.
  Qed.

  Lemma rounds_mono : forall d m n x,
    m <= n -> In x (standing d m) -> In x (standing d n).
  Proof.
    intros d m n x Hle Hx. induction Hle as [|n Hle IH].
    - exact Hx.
    - apply rounds_only_add. exact IH.
  Qed.

  Lemma filter_length_le : forall (A : Type) (f : A -> bool) (l : list A),
    length (filter f l) <= length l.
  Proof.
    intros A f l. induction l as [|a l IH]; simpl; [lia |].
    destruct (f a); simpl; lia.
  Qed.

  Lemma filter_sub_length : forall (A : Type) (f1 f2 : A -> bool) (l : list A),
    (forall a, In a l -> f1 a = true -> f2 a = true) ->
    length (filter f1 l) <= length (filter f2 l) /\
    (length (filter f1 l) = length (filter f2 l) -> filter f1 l = filter f2 l).
  Proof.
    intros A f1 f2 l. induction l as [|a l IH]; intros Hsub; simpl.
    - split; [lia | reflexivity].
    - assert (IH' : length (filter f1 l) <= length (filter f2 l) /\
                    (length (filter f1 l) = length (filter f2 l) -> filter f1 l = filter f2 l)).
      { apply IH. intros x Hx. apply Hsub. right. exact Hx. }
      destruct IH' as [Hle Heq].
      destruct (f1 a) eqn:E1, (f2 a) eqn:E2; simpl.
      + split; [lia | intros H; f_equal; apply Heq; lia].
      + exfalso. specialize (Hsub a (or_introl eq_refl) E1). congruence.
      + split; [lia | intros H; lia].
      + exact (conj Hle Heq).
  Qed.

  Lemma bounded_ascent_stops : forall (f : nat -> nat) (L : nat),
    (forall n, f n <= f (S n)) ->
    (forall n, f n <= L) ->
    forall rem k, k + rem = L -> 1 + k <= f k ->
    exists i, i < L /\ f i = f (S i).
  Proof.
    intros f L Hmono Hbound rem.
    induction rem as [|rem IH]; intros k Hsum Hfk.
    - assert (Hk : k = L) by lia. subst k.
      pose proof (Hbound L). lia.
    - destruct (Nat.eq_dec (f k) (f (S k))) as [Heq | Hneq].
      + exists k. split; [lia | exact Heq].
      + pose proof (Hmono k).
        apply (IH (S k)); lia.
  Qed.

  Lemma round_stabilizes : forall d,
    exists m, m <= length gs /\
      forall g, In g gs -> ~ In (gr_to g) d ->
        (forall p, In p (gr_from g) -> In p (standing d m)) ->
        In (gr_to g) (standing d m).
  Proof.
    intros d.
    set (pred := fun n (g : Ground) =>
      negb (memb (gr_to g) d) && forallb (fun p => memb p (standing d n)) (gr_from g)).
    set (f := fun n => length (filter (pred n) gs)).
    assert (Hsub : forall n a, In a gs -> pred n a = true -> pred (S n) a = true).
    { intros n a _ Ha. unfold pred in *.
      apply ground_ready_iff in Ha as [Hnd Hall].
      apply ground_ready_iff. split; [exact Hnd |].
      intros p Hp. apply rounds_only_add, Hall, Hp. }
    assert (Hmono : forall n, f n <= f (S n)).
    { intros n. unfold f. exact (proj1 (filter_sub_length Ground (pred n) (pred (S n)) gs (Hsub n))). }
    assert (Hbound : forall n, f n <= length gs).
    { intros n. unfold f. apply filter_length_le. }
    destruct (Nat.eq_dec (f 0) 0) as [Hz | Hnz].
    - exists 0. split; [lia |].
      intros g Hgs Hnd Hall.
      assert (Hp0 : pred 0 g = true).
      { unfold pred. apply ground_ready_iff. exact (conj Hnd Hall). }
      assert (Hin : In g (filter (pred 0) gs)) by (apply filter_In; exact (conj Hgs Hp0)).
      unfold f in Hz.
      destruct (filter (pred 0) gs) as [|h t]; [contradiction | simpl in Hz; lia].
    - destruct (bounded_ascent_stops f (length gs) Hmono Hbound (length gs) 0 eq_refl)
        as [i [Hi Heq]]; [lia |].
      exists (S i). split; [lia |].
      intros g Hgs Hnd Hall.
      assert (Hpsi : pred (S i) g = true).
      { unfold pred. apply ground_ready_iff. exact (conj Hnd Hall). }
      assert (Hfeq : filter (pred i) gs = filter (pred (S i)) gs).
      { exact (proj2 (filter_sub_length Ground (pred i) (pred (S i)) gs (Hsub i)) Heq). }
      assert (Hin : In g (filter (pred i) gs)).
      { rewrite Hfeq. apply filter_In. exact (conj Hgs Hpsi). }
      unfold pred in Hin. simpl.
      apply in_app_iff. right. apply in_map_iff.
      exists g. exact (conj eq_refl Hin).
  Qed.

  Theorem rounds_suffice : forall d x,
    stands d x -> In x (standing d (length gs)).
  Proof.
    intros d x Hst.
    destruct (round_stabilizes d) as [m [Hm Hclosed]].
    apply (rounds_mono d m (length gs) x Hm).
    revert x Hst.
    apply stands_is_least.
    - intros y Hgiv Hnd.
      apply (rounds_mono d 0 m y); [lia |].
      simpl. apply filter_In.
      rewrite negb_true_iff, memb_false_iff.
      exact (conj Hgiv Hnd).
    - exact Hclosed.
  Qed.

  Theorem stands_decided : forall d x,
    stands d x <-> In x (standing d (length gs)).
  Proof.
    intros d x. split; [apply rounds_suffice | apply round_is_sound].
  Qed.

  Theorem stands_or_not : forall d x,
    stands d x \/ ~ stands d x.
  Proof.
    intros d x. rewrite stands_decided, <- memb_true_iff.
    destruct (memb x (standing d (length gs))); [left; reflexivity | right; discriminate].
  Qed.

  (* ================================================================ *)
  (** ** 3. What gets revised                                          *)
  (* ================================================================ *)

  Lemma all_stand_or_one_falls : forall d ps,
    (forall p, In p ps -> stands d p) \/ (exists p, In p ps /\ ~ stands d p).
  Proof.
    intros d ps. induction ps as [|p ps IH].
    - left. intros p [].
    - destruct (stands_or_not d p) as [Hp | Hnp].
      + destruct IH as [Hall | [q [Hq Hnq]]].
        * left. intros q [Heq | Hq]; [subst q; exact Hp | exact (Hall q Hq)].
        * right. exists q. split; [right; exact Hq | exact Hnq].
      + right. exists p. split; [left; reflexivity | exact Hnp].
  Qed.

  Theorem falls_exactly_without_grounds : forall d x,
    ~ stands d x <->
    In x d \/ (~ In x given /\ forall g, In g gs -> gr_to g = x ->
      exists p, In p (gr_from g) /\ ~ stands d p).
  Proof.
    intros d x. split.
    - intros Hnst.
      destruct (memb x d) eqn:Ed.
      + left. apply memb_true_iff. exact Ed.
      + apply memb_false_iff in Ed.
        right. split.
        * intros Hgiv. exact (Hnst (stands_given d x Hgiv Ed)).
        * intros g Hgs Hto. subst x.
          destruct (all_stand_or_one_falls d (gr_from g)) as [Hall | Hfall].
          -- exfalso. exact (Hnst (stands_ground d g Hgs Ed Hall)).
          -- exact Hfall.
    - intros [Hxd | [Hngiv Hngr]] Hst.
      + exact (doubted_does_not_stand d x Hxd Hst).
      + destruct Hst as [x Hgiv _ | g Hgs _ Hp].
        * exact (Hngiv Hgiv).
        * destruct (Hngr g Hgs eq_refl) as [p [Hpin Hnp]].
          exact (Hnp (Hp p Hpin)).
  Qed.

  Lemma all_stand_or_one_rests : forall d ps,
    (forall p, In p ps -> stands d p \/ exists y, In y d /\ rests_on p y) ->
    (forall p, In p ps -> stands d p) \/
    (exists p y, In p ps /\ In y d /\ rests_on p y).
  Proof.
    intros d ps. induction ps as [|p ps IH]; intros Hps.
    - left. intros p [].
    - destruct (Hps p (or_introl eq_refl)) as [Hp | [y [Hy Hry]]].
      + destruct (IH (fun q Hq => Hps q (or_intror Hq))) as [Hall | [q [y [Hq [Hy Hry]]]]].
        * left. intros q [Heq | Hq]; [subst q; exact Hp | exact (Hall q Hq)].
        * right. exists q, y. split; [right; exact Hq | exact (conj Hy Hry)].
      + right. exists p, y. split; [left; reflexivity | exact (conj Hy Hry)].
  Qed.

  Lemma stands_or_rests_on_doubted : forall d x,
    stands [] x -> stands d x \/ exists y, In y d /\ rests_on x y.
  Proof.
    intros d x Hst0.
    induction Hst0 as [x Hgiv _ | g Hgs _ Hp IHp].
    - destruct (memb x d) eqn:Ed.
      + right. exists x. split; [apply memb_true_iff; exact Ed | apply rests_refl].
      + left. apply stands_given; [exact Hgiv | apply memb_false_iff; exact Ed].
    - destruct (memb (gr_to g) d) eqn:Ed.
      + right. exists (gr_to g). split; [apply memb_true_iff; exact Ed | apply rests_refl].
      + destruct (all_stand_or_one_rests d (gr_from g) IHp)
          as [Hall | [p [y [Hpin [Hy Hry]]]]].
        * left. apply stands_ground; [exact Hgs | apply memb_false_iff; exact Ed | exact Hall].
        * right. exists y. split; [exact Hy | exact (rests_step g p y Hgs Hpin Hry)].
  Qed.

  Theorem revised_rests_on_a_doubted : forall d x,
    revised d x -> exists y, In y d /\ rests_on x y.
  Proof.
    intros d x [Hst0 Hnst].
    destruct (stands_or_rests_on_doubted d x Hst0) as [Hst | Hex];
      [contradiction | exact Hex].
  Qed.

  Theorem independent_stays : forall d x,
    stands [] x ->
    (forall y, In y d -> ~ rests_on x y) ->
    stands d x.
  Proof.
    intros d x Hst0 Hind.
    destruct (stands_or_rests_on_doubted d x Hst0) as [Hst | [y [Hy Hry]]];
      [exact Hst | exfalso; exact (Hind y Hy Hry)].
  Qed.

  Theorem another_ground_keeps : forall d g,
    In g gs -> ~ In (gr_to g) d ->
    (forall p, In p (gr_from g) -> stands [] p) ->
    (forall p y, In p (gr_from g) -> In y d -> ~ rests_on p y) ->
    stands d (gr_to g).
  Proof.
    intros d g Hgs Hnd Hp0 Hind.
    apply (stands_ground d g Hgs Hnd).
    intros p Hpin.
    exact (independent_stays d p (Hp0 p Hpin) (fun y => Hind p y Hpin)).
  Qed.

  Theorem single_ground_falls :
    (forall g h, In g gs -> In h gs -> gr_to g = gr_to h -> g = h) ->
    (forall g, In g gs -> ~ In (gr_to g) given) ->
    forall d x y, In y d -> rests_on x y -> ~ stands d x.
  Proof.
    intros Huniq Hngiv d x y Hyd Hrest.
    induction Hrest as [x | g p z Hgs Hpin Hrest IH].
    - exact (doubted_does_not_stand d x Hyd).
    - specialize (IH Hyd).
      intros Hst.
      destruct (stands_has_a_ground d (gr_to g) Hst)
        as [Hgiv | [h [Hhs [Hto Hhp]]]].
      + exact (Hngiv g Hgs Hgiv).
      + assert (Heq : g = h) by (apply Huniq; [exact Hgs | exact Hhs | symmetry; exact Hto]).
        subst h. exact (IH (Hhp p Hpin)).
  Qed.

End Grounds.

(* ================================================================== *)
(** ** 4. Stage tables as records of grounds                           *)
(* ================================================================== *)

(** A stage table read as a record of grounds: each stage rests on all it takes. *)
Definition table_grounds (last : nat) (tk : nat -> list nat) : list Ground :=
  map (fun k => mkGround (tk k) k) (seq 0 (S last)).

Lemma in_table_grounds_iff : forall last tk g,
  In g (table_grounds last tk) <->
  exists k, k <= last /\ g = mkGround (tk k) k.
Proof.
  intros last tk g. unfold table_grounds. rewrite in_map_iff. split.
  - intros [k [Heq Hin]]. apply in_seq in Hin.
    exists k. split; [lia | symmetry; exact Heq].
  - intros [k [Hk Heq]]. exists k.
    split; [symmetry; exact Heq | apply in_seq; lia].
Qed.

Lemma table_grounds_unique : forall last tk g h,
  In g (table_grounds last tk) ->
  In h (table_grounds last tk) ->
  gr_to g = gr_to h -> g = h.
Proof.
  intros last tk g h Hg Hh Hto.
  apply in_table_grounds_iff in Hg as [kg [_ Eg]].
  apply in_table_grounds_iff in Hh as [kh [_ Eh]].
  subst g h. simpl in Hto. subst kh. reflexivity.
Qed.

Lemma table_stage_stands_below : forall last tk,
  grounds_earlier last tk ->
  forall bound k, k < bound -> k <= last ->
  stands [] (table_grounds last tk) [] k.
Proof.
  intros last tk Hge bound.
  induction bound as [|bound IH]; intros k Hlt Hle; [lia |].
  apply (stands_ground [] (table_grounds last tk) [] (mkGround (tk k) k)).
  - apply in_table_grounds_iff. exists k. exact (conj Hle eq_refl).
  - intros [].
  - intros p Hp.
    pose proof (Hge k p Hle Hp) as Hpk.
    apply IH; lia.
Qed.

Theorem table_stage_stands : forall last tk,
  grounds_earlier last tk ->
  forall k, k <= last -> stands [] (table_grounds last tk) [] k.
Proof.
  intros last tk Hge k Hle.
  exact (table_stage_stands_below last tk Hge (S k) k (Nat.lt_succ_diag_r k) Hle).
Qed.

Theorem table_return_keeps_exactly : forall last tk,
  grounds_earlier last tk ->
  forall j k, k <= last ->
  (stands [] (table_grounds last tk) [j] k <->
   ~ rests_on (table_grounds last tk) k j).
Proof.
  intros last tk Hge j k Hk. split.
  - intros Hst Hrest.
    apply (single_ground_falls [] (table_grounds last tk)
             (table_grounds_unique last tk)
             (fun g _ H => H)
             [j] k j (or_introl eq_refl) Hrest Hst).
  - intros Hnrest.
    apply (independent_stays [] (table_grounds last tk) [j] k).
    + exact (table_stage_stands last tk Hge k Hk).
    + intros y [Heq | []]. subst y. exact Hnrest.
Qed.

Lemma table_rests_on_le : forall last tk,
  grounds_earlier last tk ->
  forall k j, rests_on (table_grounds last tk) k j -> j <= k.
Proof.
  intros last tk Hge k j Hrest.
  induction Hrest as [x | g p d Hgs Hp _ IH]; [lia |].
  apply in_table_grounds_iff in Hgs as [k0 [Hk0 Eg]].
  subst g. simpl in *.
  pose proof (Hge k0 p Hk0 Hp). lia.
Qed.

Theorem tail_return_misses_nothing : forall last tk,
  grounds_earlier last tk ->
  forall j k, revised [] (table_grounds last tk) [j] k -> j <= k.
Proof.
  intros last tk Hge j k Hrev.
  destruct (revised_rests_on_a_doubted [] (table_grounds last tk) [j] k Hrev)
    as [y [[Heq | []] Hrest]].
  subst y. exact (table_rests_on_le last tk Hge k j Hrest).
Qed.

(* ================================================================== *)
(** ** 5. The eight-step table of reasoning                            *)
(* ================================================================== *)

Lemma pass_domain_check :
  forallb (fun j =>
    forallb (fun k =>
      Bool.eqb (memb k (standing [] (table_grounds 7 takes) [j]
                         (length (table_grounds 7 takes))))
               (k <? j))
      (seq 0 8))
    (seq 1 7) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem pass_return_to_a_domain : forall j k,
  1 <= j <= 7 -> k <= 7 ->
  (stands [] (table_grounds 7 takes) [j] k <-> k < j).
Proof.
  intros j k Hj Hk.
  pose proof pass_domain_check as Hc.
  assert (Hj_in : In j (seq 1 7)) by (apply in_seq; lia).
  assert (Hk_in : In k (seq 0 8)) by (apply in_seq; lia).
  rewrite forallb_forall in Hc. specialize (Hc j Hj_in).
  rewrite forallb_forall in Hc. specialize (Hc k Hk_in).
  assert (Heq : memb k (standing [] (table_grounds 7 takes) [j]
                         (length (table_grounds 7 takes))) = (k <? j)).
  { destruct (memb k (standing [] (table_grounds 7 takes) [j]
                       (length (table_grounds 7 takes)))), (k <? j);
      simpl in Hc; congruence. }
  rewrite stands_decided, <- memb_true_iff, Heq, Nat.ltb_lt.
  reflexivity.
Qed.

Lemma pass_foundation_check :
  forallb (fun k =>
    Bool.eqb (memb k (standing [] (table_grounds 7 takes) [0]
                       (length (table_grounds 7 takes))))
             ((1 <=? k) && (k <=? 4)))
    (seq 0 8) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem pass_return_to_the_foundation : forall k,
  k <= 7 ->
  (stands [] (table_grounds 7 takes) [0] k <-> 1 <= k <= 4).
Proof.
  intros k Hk.
  pose proof pass_foundation_check as Hc.
  assert (Hk_in : In k (seq 0 8)) by (apply in_seq; lia).
  rewrite forallb_forall in Hc. specialize (Hc k Hk_in).
  assert (Heq : memb k (standing [] (table_grounds 7 takes) [0]
                         (length (table_grounds 7 takes))) =
                ((1 <=? k) && (k <=? 4))).
  { destruct (memb k (standing [] (table_grounds 7 takes) [0]
                       (length (table_grounds 7 takes)))),
             ((1 <=? k) && (k <=? 4));
      simpl in Hc; congruence. }
  rewrite stands_decided, <- memb_true_iff, Heq, andb_true_iff, !Nat.leb_le.
  reflexivity.
Qed.

Theorem go_back_to_the_foundation_keeps_nothing :
  forall (Rec : Type) (s : PassState Rec) n,
  ps_recs Rec (go_back Rec s 0 n) = [].
Proof.
  intros Rec s n. reflexivity.
Qed.

(* ================================================================== *)
(** ** 6. Examples: alternative paths, combined doubts, copy, circle   *)
(* ================================================================== *)

(** The example: 0 and 1 together, or 2 alone, ground 3; 3 grounds 4. *)
Definition two_paths : list Ground :=
  [mkGround [0; 1] 3; mkGround [2] 3; mkGround [3] 4].
(** The second path is a copy of what rests on 0. *)
Definition copied_path : list Ground :=
  [mkGround [0; 1] 3; mkGround [0] 2; mkGround [2] 3].
(** Two units that name each other as their ground. *)
Definition circle : list Ground := [mkGround [1] 0; mkGround [0] 1].

Lemma stands_by_check : forall given gs d x,
  memb x (standing given gs d (length gs)) = true ->
  stands given gs d x.
Proof.
  intros given gs d x H. apply stands_decided, memb_true_iff. exact H.
Qed.

Lemma falls_by_check : forall given gs d x,
  memb x (standing given gs d (length gs)) = false ->
  ~ stands given gs d x.
Proof.
  intros given gs d x H Hst.
  apply stands_decided in Hst. rewrite <- memb_true_iff in Hst. congruence.
Qed.

Theorem second_path_keeps :
  stands [0; 1; 2] two_paths [0] 3 /\ stands [0; 1; 2] two_paths [0] 4.
Proof.
  split; apply stands_by_check; vm_compute; reflexivity.
Qed.

Theorem two_doubts_together :
  stands [0; 1; 2] two_paths [0] 3 /\
  stands [0; 1; 2] two_paths [2] 3 /\
  ~ stands [0; 1; 2] two_paths [0; 2] 3 /\
  ~ stands [0; 1; 2] two_paths [0; 2] 4.
Proof.
  repeat split;
    (apply stands_by_check || apply falls_by_check);
    vm_compute; reflexivity.
Qed.

Theorem resting_is_not_falling :
  rests_on two_paths 3 0 /\ stands [0; 1; 2] two_paths [0] 3.
Proof.
  split.
  - apply (rests_step two_paths (mkGround [0; 1] 3) 0 0).
    + left. reflexivity.
    + left. reflexivity.
    + apply rests_refl.
  - apply stands_by_check; vm_compute; reflexivity.
Qed.

Theorem a_copy_restores_nothing :
  stands [0; 1] copied_path [] 3 /\ ~ stands [0; 1] copied_path [0] 3.
Proof.
  split; [apply stands_by_check | apply falls_by_check]; vm_compute; reflexivity.
Qed.

Theorem a_circle_grounds_nothing :
  ~ stands [] circle [] 0 /\ ~ stands [] circle [] 1.
Proof.
  split; apply falls_by_check; vm_compute; reflexivity.
Qed.
