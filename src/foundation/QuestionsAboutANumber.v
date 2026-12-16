(** * QuestionsAboutANumber.v -- what a yes/no question costs when it is asked about a number given
      by a process, and not about its record.

    Part XX.  The boundary of finitization is read there by one scheme: a question is decided where
    its object is finitely given.  This file proves the scheme for numbers.  Let a question have one
    answer on all records of one number, and let the answers differ at least on two numbers.  Then a
    procedure that answers it for every number gives WLPO.  So no question of this kind is free:
    neither "is it zero", nor "what is its integer part", nor "what is its first digit".  The price
    is exact for the question "is it equal to a given rational number" on numbers with a known rate.
    A question with a margin is free, and its answer belongs to the record.

    ============ E/R/R ============
      Rules (L5): halving -- between two numbers with different answers there is a number at which the
                  answers part; a search g, placed at that number, is read off by the question.
      Roles (L4): the number (one for all records) and the record (one of many); the answer may belong
                  to the first or to the second.
      Elements  : rational values of a process at each step.
    P4: the whole number is never on the table; the finite part decides the question with a margin.

    KNOWN: Ishihara -- a discontinuous function on a complete space, in particular a non-constant
    function from numbers to {yes, no}, gives WLPO.  The argument here is his; choice is not used: the
    halving is computed by the answers of the function itself.
    NEW in this library: the theorem for the Cauchy processes of CauchyReal.v, for answers of any type
    with decidable equality; the exact price of equality; the margin question and its two records.

    STATUS: 35 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qround Lia Lqa Arith ZArith.
From ToS Require Import CauchyReal.
From ToS Require Import RealField.
From ToS Require Import cs.BoundaryDecidability.
From ToS Require Import foundation.RoleLimitLadder.

Open Scope Q_scope.
Local Open Scope cauchy_scope.

(* ===================================================================== *)
(** ** Part I: halves and the first firing of a search                    *)
(* ===================================================================== *)

Fixpoint half (n : nat) : Q := match n with O => 1 | S k => half k * (1 # 2) end.

Lemma half_pos : forall n, 0 < half n.
Proof. induction n as [ | n IH ]; simpl; lra. Qed.

Lemma half_le : forall m n, (m <= n)%nat -> half n <= half m.
Proof.
  intros m n H. induction H as [ | n H IH ]; [ apply Qle_refl | ].
  simpl. pose proof (half_pos n). lra.
Qed.

Lemma half_below : forall n, half n <= 1 # Pos.of_succ_nat n.
Proof.
  induction n as [ | n IH ]; [ simpl; lra | ].
  simpl half. apply Qle_trans with ((1 # Pos.of_succ_nat n) * (1 # 2)); [ lra | ].
  unfold Qle, Qmult. simpl Qnum. simpl Qden. rewrite !Pos2Z.inj_mul, !Zpos_P_of_succ_nat. lia.
Qed.

Lemma half_small : forall eps, 0 < eps -> exists N, half N < eps.
Proof.
  intros [p q] H. exists (Pos.to_nat q).
  apply Qle_lt_trans with (1 # Pos.of_succ_nat (Pos.to_nat q)); [ apply half_below | ].
  unfold Qlt in *. simpl in *. rewrite Zpos_P_of_succ_nat, positive_nat_Z. nia.
Qed.

Fixpoint first (g : nat -> bool) (m : nat) : option nat :=
  match m with
  | O => if g O then Some O else None
  | S k => match first g k with
           | Some i => Some i
           | None => if g (S k) then Some (S k) else None
           end
  end.

Lemma first_none : forall g m, first g m = None -> forall k, (k <= m)%nat -> g k = false.
Proof.
  intros g m. induction m as [ | m IH ]; simpl; intros H k Hk.
  - replace k with O by lia. destruct (g O); [ discriminate H | reflexivity ].
  - destruct (first g m) as [i | ] eqn:E; [ discriminate H | ].
    destruct (Nat.eq_dec k (S m)) as [-> | Hne].
    + destruct (g (S m)); [ discriminate H | reflexivity ].
    + apply IH; [ reflexivity | lia ].
Qed.

Lemma first_some : forall g m k, first g m = Some k -> (k <= m)%nat /\ g k = true.
Proof.
  intros g m. induction m as [ | m IH ]; simpl; intros k H.
  - destruct (g O) eqn:E; [ injection H as <-; split; [ lia | exact E ] | discriminate H ].
  - destruct (first g m) as [i | ] eqn:E.
    + destruct (IH k H). split; [ lia | assumption ].
    + destruct (g (S m)) eqn:E2; [ injection H as <-; split; [ lia | exact E2 ] | discriminate H ].
Qed.

Lemma first_stays : forall g n m k, (n <= m)%nat -> first g n = Some k -> first g m = Some k.
Proof.
  intros g n m k Hnm H. induction Hnm as [ | m Hnm IH ]; [ exact H | ]. simpl. rewrite IH. reflexivity.
Qed.

Lemma first_later : forall g n m k, first g n = None -> first g m = Some k -> (n < k)%nat.
Proof.
  intros g n m k H1 H2. destruct (first_some g m k H2) as [_ H3].
  destruct (le_lt_dec k n) as [H | H]; [ | exact H ].
  rewrite (first_none g n H1 k H) in H3. discriminate H3.
Qed.

Lemma first_found : forall g n, g n = true -> exists k, first g n = Some k.
Proof.
  intros g n H. destruct (first g n) as [k | ] eqn:E; [ exists k; reflexivity | ].
  rewrite (first_none g n E n (Nat.le_refl n)) in H. discriminate H.
Qed.

(* ===================================================================== *)
(** ** Part II: a question about a number                                 *)
(* ===================================================================== *)

Section AQuestion.

Variable X : Type.
Variable X_dec : forall a b : X, {a = b} + {a <> b}.
Variable f : CauchySeq -> X.
Hypothesis f_number : forall a b, a ~~ b -> f a = f b.
Variables x y : CauchySeq.
Hypothesis f_parts : f x <> f y.

(** the number at the share t of the way from x to y *)
Definition at_share (t : CauchySeq) : CauchySeq := cauchy_add x (cauchy_mul t (cauchy_sub y x)).

Lemma at_share_compat : forall s t, s ~~ t -> f (at_share s) = f (at_share t).
Proof.
  intros s t H. apply f_number. unfold at_share.
  apply cauchy_add_compat; [ apply cauchy_equiv_refl | ].
  apply cauchy_mul_compat; [ exact H | apply cauchy_equiv_refl ].
Qed.

Lemma at_share_0 : f (at_share (cauchy_const 0)) = f x.
Proof.
  apply f_number. intros eps Heps. exists O. intros n _.
  match goal with |- Qabs ?e < _ => assert (E : e == 0) by (unfold at_share, cauchy_add, cauchy_mul, cauchy_sub, cauchy_neg, cauchy_const; cbn [cs_seq]; ring); rewrite E end.
  exact Heps.
Qed.

Lemma at_share_1 : f (at_share (cauchy_const 1)) = f y.
Proof.
  apply f_number. intros eps Heps. exists O. intros n _.
  assert (E : cs_seq (at_share (cauchy_const 1)) n - cs_seq y n == 0).
  { change (cs_seq x n + 1 * (cs_seq y n + - cs_seq x n) - cs_seq y n == 0). ring. }
  rewrite E. exact Heps.
Qed.

Fixpoint ends (n : nat) : Q * Q :=
  match n with
  | O => (0, 1)
  | S k => let m := (fst (ends k) + snd (ends k)) * (1 # 2) in
           if X_dec (f (at_share (cauchy_const m))) (f x) then (m, snd (ends k)) else (fst (ends k), m)
  end.

Definition lo n := fst (ends n).
Definition hi n := snd (ends n).

Lemma ends_answers : forall n,
  f (at_share (cauchy_const (lo n))) = f x /\ f (at_share (cauchy_const (hi n))) <> f x.
Proof.
  unfold lo, hi. induction n as [ | n [IH1 IH2] ]; simpl.
  - rewrite at_share_0, at_share_1. split; [ reflexivity | intros H; apply f_parts; symmetry; exact H ].
  - destruct (X_dec _ (f x)) as [E | E]; simpl; split; assumption.
Qed.

Lemma ends_width : forall n, hi n - lo n == half n.
Proof.
  unfold lo, hi. induction n as [ | n IH ]; simpl; [ ring | ].
  destruct (X_dec _ (f x)); simpl; rewrite <- IH; ring.
Qed.

Lemma ends_step : forall n, lo n <= lo (S n) /\ hi (S n) <= hi n.
Proof.
  intros n. pose proof (ends_width n) as W. pose proof (half_pos n) as P. unfold lo, hi in *. simpl.
  destruct (X_dec _ (f x)); simpl; split; lra.
Qed.

Lemma ends_nested : forall n m, (n <= m)%nat -> lo n <= lo m /\ lo m <= hi m /\ hi m <= hi n.
Proof.
  intros n m H. induction H as [ | m H IH ].
  - pose proof (ends_width n). pose proof (half_pos n). split; [ | split ]; lra.
  - pose proof (ends_step m). pose proof (ends_width (S m)). pose proof (half_pos (S m)).
    destruct IH as [I1 [I2 I3]]. split; [ | split ]; lra.
Qed.

(** the shares at which the answers part *)
Lemma parting_is_cauchy : is_cauchy lo.
Proof.
  intros eps Heps. destruct (half_small eps Heps) as [N HN]. exists N. intros m n Hm Hn.
  destruct (ends_nested N m Hm) as [A1 [A2 A3]]. destruct (ends_nested N n Hn) as [B1 [B2 B3]].
  pose proof (ends_width N). apply Qabs_Qlt_condition. split; lra.
Qed.

Definition parting : CauchySeq := mkCauchy lo parting_is_cauchy.

(** the end at which the answer differs from the answer at the parting number *)
Definition other (n : nat) : Q := if X_dec (f (at_share parting)) (f x) then hi n else lo n.

Lemma other_answer : forall n, f (at_share (cauchy_const (other n))) <> f (at_share parting).
Proof.
  intros n. unfold other. destruct (ends_answers n) as [A B].
  destruct (X_dec (f (at_share parting)) (f x)) as [E | E].
  - rewrite E. exact B.
  - rewrite A. intros H. apply E. symmetry. exact H.
Qed.

Lemma other_between : forall n k, (n <= k)%nat -> lo n <= other k /\ other k <= hi n.
Proof.
  intros n k H. destruct (ends_nested n k H) as [A [B C]]. unfold other.
  destruct (X_dec (f (at_share parting)) (f x)); split; lra.
Qed.

(** the number that goes to the parting number and turns aside when the search fires *)
Definition turning_seq (g : nat -> bool) (m : nat) : Q :=
  match first g m with Some k => other k | None => lo m end.

Lemma turning_is_cauchy : forall g, is_cauchy (turning_seq g).
Proof.
  intros g eps Heps. destruct (half_small eps Heps) as [N HN]. exists N.
  assert (K : forall m, (N <= m)%nat ->
            turning_seq g m == turning_seq g N \/ (first g N = None /\ lo N <= turning_seq g m /\ turning_seq g m <= hi N)).
  { intros m Hm. unfold turning_seq. destruct (first g N) as [k | ] eqn:E.
    - left. rewrite (first_stays g N m k Hm E). reflexivity.
    - right. split; [ reflexivity | ]. destruct (first g m) as [k | ] eqn:E2.
      + apply other_between. pose proof (first_later g N m k E E2). lia.
      + destruct (ends_nested N m Hm) as [A [B C]]. split; lra. }
  assert (K0 : first g N = None -> turning_seq g N == lo N) by (intros E; unfold turning_seq; rewrite E; reflexivity).
  pose proof (ends_width N) as W. pose proof (half_pos N) as P.
  intros m n Hm Hn. destruct (K m Hm) as [A | [E [A1 A2]]]; destruct (K n Hn) as [B | [E' [B1 B2]]].
  - rewrite A, B. setoid_replace (turning_seq g N - turning_seq g N) with 0 by ring. exact Heps.
  - rewrite A, (K0 E'). apply Qabs_Qlt_condition. split; lra.
  - rewrite B, (K0 E). apply Qabs_Qlt_condition. split; lra.
  - apply Qabs_Qlt_condition. split; lra.
Qed.

Definition turning (g : nat -> bool) : CauchySeq := mkCauchy _ (turning_is_cauchy g).

Lemma turning_quiet : forall g, (forall n, g n = false) -> turning g ~~ parting.
Proof.
  intros g H eps Heps. exists O. intros n _. change (Qabs (turning_seq g n - lo n) < eps). unfold turning_seq.
  destruct (first g n) as [k | ] eqn:E.
  - destruct (first_some g n k E) as [_ H1]. rewrite H in H1. discriminate H1.
  - setoid_replace (lo n - lo n) with 0 by ring. exact Heps.
Qed.

Lemma turning_fired : forall g n, g n = true -> exists k, turning g ~~ cauchy_const (other k).
Proof.
  intros g n H. destruct (first_found g n H) as [k Hk]. exists k.
  intros eps Heps. exists n. intros m Hm. change (Qabs (turning_seq g m - other k) < eps).
  unfold turning_seq. rewrite (first_stays g n m k Hm Hk).
  setoid_replace (other k - other k) with 0 by ring. exact Heps.
Qed.

(** The question answers every search. *)
Theorem the_question_reads_the_search : forall g : nat -> bool,
  (f (at_share (turning g)) = f (at_share parting)) <-> (forall n, g n = false).
Proof.
  intros g. split.
  - intros H n. destruct (g n) eqn:E; [ exfalso | reflexivity ].
    destruct (turning_fired g n E) as [k Hk]. apply (other_answer k).
    rewrite <- (at_share_compat _ _ Hk). exact H.
  - intros H. apply at_share_compat. exact (turning_quiet g H).
Qed.

End AQuestion.

(** Every question whose answer belongs to the number and is not one for all numbers costs WLPO. *)
Theorem every_real_question_costs_WLPO :
  forall (X : Type) (X_dec : forall a b : X, {a = b} + {a <> b}) (f : CauchySeq -> X),
    (forall a b, a ~~ b -> f a = f b) ->
    (exists a b, f a <> f b) ->
    WLPO.
Proof.
  intros X X_dec f Hf [a [b Hab]] g.
  pose proof (the_question_reads_the_search X X_dec f Hf a b Hab g) as K.
  destruct (X_dec (f (at_share a b (turning X X_dec f a b g)))
                  (f (at_share a b (parting X X_dec f a b)))) as [E | E].
  - left. apply K. exact E.
  - right. intros H. apply E. apply K. exact H.
Qed.

(* ===================================================================== *)
(** ** Part III: what follows for single questions                        *)
(* ===================================================================== *)

(** A side of numbers with a number on it and a number off it. *)
Corollary a_drawn_side_of_numbers_costs_WLPO : forall Side : CauchySeq -> Prop,
  (forall a b, a ~~ b -> Side a -> Side b) ->
  (exists a, Side a) -> (exists b, ~ Side b) ->
  ElementDrawn Side -> WLPO.
Proof.
  intros Side Hext [a Ha] [b Hb] [d Hd].
  apply (every_real_question_costs_WLPO bool Bool.bool_dec d).
  - intros u v Huv. destruct (d u) eqn:Eu; destruct (d v) eqn:Ev; try reflexivity; exfalso.
    + assert (H : Side v) by (apply (Hext u v Huv), Hd; exact Eu). apply Hd in H. congruence.
    + assert (H : Side u) by (apply (Hext v u (cauchy_equiv_sym _ _ Huv)), Hd; exact Ev).
      apply Hd in H. congruence.
  - exists a, b. intros E. apply Hb, Hd. rewrite <- E. apply Hd. exact Ha.
Qed.

(** "Is the process an element?" -- equality with a given rational number. *)
Corollary equality_with_a_rational_costs_WLPO : forall q : Q,
  ElementDrawn (fun a : CauchySeq => a ~~ cauchy_const q) -> WLPO.
Proof.
  intros q. apply a_drawn_side_of_numbers_costs_WLPO.
  - intros a b Hab Ha. exact (cauchy_equiv_trans _ _ _ (cauchy_equiv_sym _ _ Hab) Ha).
  - exists (cauchy_const q). apply cauchy_equiv_refl.
  - exists (cauchy_const (q + 1)). intros H. destruct (H 1 ltac:(lra)) as [N HN].
    specialize (HN N (Nat.le_refl N)). cbn [cauchy_const cs_seq] in HN. apply Qabs_Qlt_condition in HN. lra.
Qed.

(** The integer part, as a function of the number. *)
Corollary the_integer_part_costs_WLPO : forall whole : CauchySeq -> Z,
  (forall a b, a ~~ b -> whole a = whole b) ->
  (forall q, whole (cauchy_const q) = Qfloor q) ->
  WLPO.
Proof.
  intros whole Hext Hq. apply (every_real_question_costs_WLPO Z Z.eq_dec whole Hext).
  exists (cauchy_const 0), (cauchy_const 1). rewrite !Hq. discriminate.
Qed.

(** A code of numbers by yes/no processes that tells different numbers apart: its absence is not
    refuted, and a search that cannot be empty turns it into WLPO. *)
Corollary a_code_of_numbers_costs_WLPO : forall code : CauchySeq -> nat -> bool,
  (forall a b, a ~~ b -> forall n, code a n = code b n) ->
  (forall a b, (forall n, code a n = code b n) -> a ~~ b) ->
  (~ ~ WLPO) /\ (MP -> WLPO).
Proof.
  intros code Hext Hinj.
  assert (K : forall n, code (cauchy_const 0) n <> code (cauchy_const 1) n -> WLPO).
  { intros n Hn. apply (every_real_question_costs_WLPO bool Bool.bool_dec (fun a => code a n)).
    - intros a b Hab. exact (Hext a b Hab n).
    - exists (cauchy_const 0), (cauchy_const 1). exact Hn. }
  assert (D : ~ (forall n, code (cauchy_const 0) n = code (cauchy_const 1) n)).
  { intros H. destruct (Hinj _ _ H (1 # 2) ltac:(lra)) as [N HN].
    specialize (HN N (Nat.le_refl N)). cbn [cauchy_const cs_seq] in HN. apply Qabs_Qlt_condition in HN. lra. }
  split.
  - intros Hno. apply D. intros n. destruct (Bool.bool_dec (code (cauchy_const 0) n) (code (cauchy_const 1) n)) as [E | E];
      [ exact E | exfalso; exact (Hno (K n E)) ].
  - intros Hmp.
    destruct (Hmp (fun n => negb (Bool.eqb (code (cauchy_const 0) n) (code (cauchy_const 1) n)))) as [n Hn].
    + intros H. apply D. intros n. specialize (H n). apply Bool.negb_false_iff in H. apply Bool.eqb_prop in H. exact H.
    + apply (K n). intros E. rewrite E, Bool.eqb_reflx in Hn. discriminate Hn.
Qed.

(* ===================================================================== *)
(** ** Part IV: the exact price of equality                               *)
(* ===================================================================== *)

(** a process whose rate is known: from step k on the values stay within half k *)
Definition rated (a : nat -> Q) : Prop :=
  forall k m n, (k <= m)%nat -> (k <= n)%nat -> Qabs (a m - a n) <= half k.

Definition goes_to (a : nat -> Q) (q : Q) : Prop :=
  forall eps, 0 < eps -> exists N, forall n, (N <= n)%nat -> Qabs (a n - q) < eps.

Lemma rated_is_cauchy : forall a, rated a -> is_cauchy a.
Proof.
  intros a H eps Heps. destruct (half_small eps Heps) as [N HN]. exists N. intros m n Hm Hn.
  apply Qle_lt_trans with (half N); [ exact (H N m n Hm Hn) | exact HN ].
Qed.

Lemma rated_goes_to : forall a q, rated a -> (goes_to a q <-> forall n, Qabs (a n - q) <= half n).
Proof.
  intros a q H. split.
  - intros Hq n. destruct (Qlt_le_dec (half n) (Qabs (a n - q))) as [C | C]; [ exfalso | exact C ].
    destruct (Hq (Qabs (a n - q) - half n) ltac:(lra)) as [N HN].
    specialize (HN (Nat.max n N) (Nat.le_max_r n N)).
    pose proof (H n n (Nat.max n N) (Nat.le_refl n) (Nat.le_max_l n N)) as H1.
    pose proof (Qabs_triangle (a n - a (Nat.max n N)) (a (Nat.max n N) - q)) as T.
    setoid_replace (a n - a (Nat.max n N) + (a (Nat.max n N) - q)) with (a n - q) in T by ring. lra.
  - intros Hn eps Heps. destruct (half_small eps Heps) as [N HN]. exists N. intros n Hle.
    apply Qle_lt_trans with (half n); [ exact (Hn n) | ].
    apply Qle_lt_trans with (half N); [ exact (half_le N n Hle) | exact HN ].
Qed.

(** the number 0, unless the search fires *)
Definition signal (g : nat -> bool) (m : nat) : Q := match first g m with Some k => half k | None => 0 end.

Lemma signal_rated : forall g, rated (signal g).
Proof.
  intros g.
  assert (K : forall k m, (k <= m)%nat -> signal g m == signal g k \/ (first g k = None /\ 0 <= signal g m /\ signal g m <= half k)).
  { intros k m H. unfold signal. destruct (first g k) as [i | ] eqn:E.
    - left. rewrite (first_stays g k m i H E). reflexivity.
    - right. split; [ reflexivity | ]. pose proof (half_pos k). destruct (first g m) as [i | ] eqn:E2; [ | lra ].
      pose proof (first_later g k m i E E2). pose proof (half_pos i).
      split; [ lra | apply half_le; lia ]. }
  intros k m n Hm Hn.
  assert (K0 : first g k = None -> signal g k == 0) by (intros E; unfold signal; rewrite E; reflexivity).
  pose proof (half_pos k) as P.
  destruct (K k m Hm) as [A | [E [A1 A2]]]; destruct (K k n Hn) as [B | [E' [B1 B2]]]; apply Qabs_Qle_condition.
  - rewrite A, B. split; lra.
  - rewrite A, (K0 E'). split; lra.
  - rewrite B, (K0 E). split; lra.
  - split; lra.
Qed.

Lemma signal_silent : forall g, goes_to (signal g) 0 <-> forall n, g n = false.
Proof.
  intros g. split.
  - intros H n. destruct (g n) eqn:E; [ exfalso | reflexivity ].
    destruct (first_found g n E) as [k Hk]. destruct (H (half k) (half_pos k)) as [N HN].
    specialize (HN (Nat.max n N) (Nat.le_max_r n N)). unfold signal in HN.
    rewrite (first_stays g n (Nat.max n N) k (Nat.le_max_l n N) Hk) in HN.
    pose proof (half_pos k). apply Qabs_Qlt_condition in HN. lra.
  - intros H eps Heps. exists O. intros n _. unfold signal. destruct (first g n) as [k | ] eqn:E.
    + destruct (first_some g n k E) as [_ H1]. rewrite H in H1. discriminate H1.
    + exact Heps.
Qed.

(** "Is the number equal to the given rational number?", for numbers with a known rate: WLPO, exactly. *)
Theorem equality_of_rated_numbers_is_WLPO :
  WLPO <-> (forall (a : nat -> Q) (q : Q), rated a -> goes_to a q \/ ~ goes_to a q).
Proof.
  split.
  - intros W a q Ha. destruct (W (fun n => negb (Qle_bool (Qabs (a n - q)) (half n)))) as [H | H].
    + left. apply (rated_goes_to a q Ha). intros n. specialize (H n). apply Bool.negb_false_iff in H.
      apply Qle_bool_iff. exact H.
    + right. intros C. apply H. intros n. apply Bool.negb_false_iff. apply Qle_bool_iff.
      apply (rated_goes_to a q Ha). exact C.
  - intros H g. destruct (H (signal g) 0 (signal_rated g)) as [C | C].
    + left. apply signal_silent. exact C.
    + right. intros A. apply C. apply signal_silent. exact A.
Qed.

(* ===================================================================== *)
(** ** Part V: the question with a margin is free                         *)
(* ===================================================================== *)

Definition below (a : nat -> Q) (q : Q) : Prop :=
  exists gap N, 0 < gap /\ forall n, (N <= n)%nat -> a n + gap <= q.
Definition above (a : nat -> Q) (q : Q) : Prop :=
  exists gap N, 0 < gap /\ forall n, (N <= n)%nat -> q + gap <= a n.

(** For p < q one finite step answers "below q" or "above p"; at a number between them two records of
    one number get different answers. *)
Theorem the_margin_question_is_free : forall p q : Q, p < q ->
  exists d : (nat -> Q) -> bool,
    (forall a, rated a -> (d a = true -> below a q) /\ (d a = false -> above a p)) /\
    (exists a b, rated a /\ rated b /\ goes_to a ((p + q) * (1 # 2)) /\ goes_to b ((p + q) * (1 # 2)) /\
                 d a = true /\ d b = false).
Proof.
  intros p q Hpq. set (mid := (p + q) * (1 # 2)). set (gap := (q - p) * (1 # 4)).
  assert (Hg : 0 < gap) by (unfold gap; lra).
  destruct (half_small gap Hg) as [N HN].
  exists (fun a => if Qlt_le_dec (a N) mid then true else false). split.
  - intros a Ha. destruct (Qlt_le_dec (a N) mid) as [C | C]; split; intros E; try discriminate E.
    + exists gap, N. split; [ exact Hg | ]. intros n Hn.
      pose proof (Ha N n N Hn (Nat.le_refl N)) as H. apply Qabs_Qle_condition in H.
      unfold mid, gap in *. lra.
    + exists gap, N. split; [ exact Hg | ]. intros n Hn.
      pose proof (Ha N n N Hn (Nat.le_refl N)) as H. apply Qabs_Qle_condition in H.
      unfold mid, gap in *. lra.
  - exists (fun n => mid - half n), (fun _ => mid).
    assert (Rc : forall m, goes_to (fun _ => m) m).
    { intros m eps Heps. exists O. intros n _. setoid_replace (m - m) with 0 by ring. exact Heps. }
    split; [ | split; [ | split; [ | split; [ exact (Rc mid) | split ] ] ] ].
    + intros k m n Hm Hn. pose proof (half_le k m Hm). pose proof (half_le k n Hn).
      pose proof (half_pos m). pose proof (half_pos n). apply Qabs_Qle_condition. split; lra.
    + intros k m n _ _. setoid_replace (mid - mid) with 0 by ring. apply Qlt_le_weak. exact (half_pos k).
    + intros eps Heps. destruct (half_small eps Heps) as [M HM]. exists M. intros n Hn.
      pose proof (half_le M n Hn). pose proof (half_pos n). apply Qabs_Qlt_condition. split; lra.
    + destruct (Qlt_le_dec (mid - half N) mid) as [C | C]; [ reflexivity | pose proof (half_pos N); lra ].
    + destruct (Qlt_le_dec mid mid) as [C | C]; [ lra | reflexivity ].
Qed.

(* ===================================================================== *)
(** ** Part VI: together                                                  *)
(* ===================================================================== *)

Theorem the_number_and_its_record :
  (forall Side : CauchySeq -> Prop, (forall a b, a ~~ b -> Side a -> Side b) ->
     (exists a, Side a) -> (exists b, ~ Side b) -> ElementDrawn Side -> WLPO) /\
  (WLPO <-> (forall (a : nat -> Q) (q : Q), rated a -> goes_to a q \/ ~ goes_to a q)) /\
  (forall p q : Q, p < q -> exists d : (nat -> Q) -> bool,
     (forall a, rated a -> (d a = true -> below a q) /\ (d a = false -> above a p)) /\
     (exists a b, rated a /\ rated b /\ goes_to a ((p + q) * (1 # 2)) /\ goes_to b ((p + q) * (1 # 2)) /\
                  d a = true /\ d b = false)).
Proof.
  split; [ exact a_drawn_side_of_numbers_costs_WLPO | split ].
  - exact equality_of_rated_numbers_is_WLPO.
  - exact the_margin_question_is_free.
Qed.
