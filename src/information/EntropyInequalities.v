(** * EntropyInequalities.v — the inequalities of the information theory in whole numbers: no logarithm is used

    WHAT IS PROVED
      CompressionLimit.v has the inequality of Gibbs in whole numbers (gibbs_integer).  A distribution
      is given by counts c_i with the sum N; "minus the sum of p log p, N times" is the logarithm of
      N^N / prod c_i^c_i, so an inequality between entropies is an inequality between two whole numbers.
        gibbs_equality        equality in Gibbs' inequality holds only for proportional counts:
                              the distance of Kullback and Leibler is zero only between equal distributions
        uniform_is_greatest   N^N <= k^N * prod c_i^c_i : on k outcomes no distribution has more
                              uncertainty than the even one; equality only for equal counts
        mutual_information_nonneg    prod (r_x s_y)^c_xy <= N^N prod c_xy^c_xy : the mutual information
                              is not negative
        mutual_information_zero_iff  it is zero only when N c_xy = r_x s_y : when the two are independent
        joint_at_most_the_sum        prod r_x^r_x * prod s_y^s_y <= N^N prod c_xy^c_xy : the uncertainty
                              of a pair is at most the sum of the two
        entropy_is_one_comparison    for the process H of EntropyUniqueness.v: N * H and
                              lg (N^N) - lg (prod n_i^n_i) have one limit
        entropy_at_most_even  so H <= lg k in the limit; H is not negative at every stage
                                                                          [entropy_nonneg]

    E/R/R
      Rules    the comparison of the product of powers with the power of the sum
      Roles    "the greatest uncertainty", "what is common to two systems"
      Elements whole counts and their whole powers

    STATUS: 33 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat List Lia Bool ZArith QArith Qabs Lqa Setoid.
From ToS Require Import stdlib.compression.CompressionLimit.
From ToS Require Import information.ShannonUniqueness.
From ToS Require Import information.LogarithmProcess.
From ToS Require Import information.EntropyUniqueness.
From ToS Require Import stdlib.FiniteSums.
Import ListNotations.
Local Open Scope nat_scope.

(** The sum and the product over a list. *)
Definition nsum {A} (f : A -> nat) (l : list A) : nat := list_sum (map f l).
Definition nprod {A} (f : A -> nat) (l : list A) : nat := prod_list (map f l).

Section Tools.
Context {A : Type}.

Lemma nsum_cons : forall (f : A -> nat) x l, nsum f (x :: l) = f x + nsum f l.
Proof. reflexivity. Qed.
Lemma nprod_cons : forall (f : A -> nat) x l, nprod f (x :: l) = f x * nprod f l.
Proof. reflexivity. Qed.

Lemma nsum_scale : forall k (f : A -> nat) l, nsum (fun x => k * f x) l = k * nsum f l.
Proof. intros k f l. induction l as [| x l IH]; [ cbn; lia | ]. rewrite !nsum_cons, IH. lia. Qed.

Lemma nsum_plus : forall (f g : A -> nat) l, nsum (fun x => f x + g x) l = nsum f l + nsum g l.
Proof. intros f g l. induction l as [| x l IH]; [ reflexivity | ]. rewrite !nsum_cons, IH. lia. Qed.

Lemma nsum_ext : forall (f g : A -> nat) l, (forall x, In x l -> f x = g x) -> nsum f l = nsum g l.
Proof.
  intros f g l H. induction l as [| x l IH]; [ reflexivity | ].
  rewrite !nsum_cons, (H x (or_introl eq_refl)), IH; [ reflexivity | ]. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma nprod_ext : forall (f g : A -> nat) l, (forall x, In x l -> f x = g x) -> nprod f l = nprod g l.
Proof.
  intros f g l H. induction l as [| x l IH]; [ reflexivity | ].
  rewrite !nprod_cons, (H x (or_introl eq_refl)), IH; [ reflexivity | ]. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma nprod_mult : forall (f g : A -> nat) l, nprod (fun x => f x * g x) l = nprod f l * nprod g l.
Proof. intros f g l. induction l as [| x l IH]; [ reflexivity | ]. rewrite !nprod_cons, IH. lia. Qed.

Lemma nprod_pow_const : forall b (c : A -> nat) l, nprod (fun x => b ^ c x) l = b ^ nsum c l.
Proof.
  intros b c l. induction l as [| x l IH]; [ reflexivity | ].
  rewrite nprod_cons, nsum_cons, IH, Nat.pow_add_r. reflexivity.
Qed.

Lemma nprod_pos : forall (f : A -> nat) l, (forall x, In x l -> 0 < f x) -> 0 < nprod f l.
Proof.
  intros f l H. induction l as [| x l IH]; [ cbn; lia | ]. rewrite nprod_cons.
  apply Nat.mul_pos_pos; [ apply H; left; reflexivity | apply IH; intros y Hy; apply H; right; exact Hy ].
Qed.

Lemma nprod_pos_inv : forall (f : A -> nat) l, 0 < nprod f l -> forall x, In x l -> 0 < f x.
Proof.
  intros f l. induction l as [| y l IH]; intros H x Hx; [ destruct Hx | ]. rewrite nprod_cons in H.
  destruct Hx as [<- | Hx]; [ nia | apply IH; [ nia | exact Hx ] ].
Qed.

(** Terms not greater, products equal and positive: the terms are equal. *)
Lemma nprod_rigid : forall (f g : A -> nat) l, (forall x, In x l -> f x <= g x) -> 0 < nprod f l ->
  nprod g l <= nprod f l -> forall x, In x l -> f x = g x.
Proof.
  intros f g l. induction l as [| y l IH]; intros H P E x Hx; [ destruct Hx | ].
  rewrite !nprod_cons in *.
  assert (Hy : f y <= g y) by (apply H; left; reflexivity).
  assert (Hl : forall z, In z l -> f z <= g z) by (intros z Hz; apply H; right; exact Hz).
  assert (Pl : 0 < nprod f l) by nia.
  assert (M : nprod f l <= nprod g l).
  { clear -Hl. induction l as [| z l IH]; [ reflexivity | ]. rewrite !nprod_cons. apply Nat.mul_le_mono.
    - apply Hl. left. reflexivity.
    - apply IH. intros w Hw. apply Hl. right. exact Hw. }
  assert (Ey : f y = g y) by nia.
  destruct Hx as [<- | Hx]; [ exact Ey | ]. apply IH; [ exact Hl | exact Pl | nia | exact Hx ].
Qed.

Lemma nsum_zero : forall (f : A -> nat) l, nsum f l = 0 -> forall x, In x l -> f x = 0.
Proof.
  intros f l. induction l as [| y l IH]; intros H x Hx; [ destruct Hx | ]. rewrite nsum_cons in H.
  destruct Hx as [<- | Hx]; [ lia | apply IH; [ lia | exact Hx ] ].
Qed.

End Tools.

(* ===================================================================== *)
(*  Gibbs' inequality and its equality case                                *)
(* ===================================================================== *)

Section Gibbs.
Context {A : Type}.

(** GIBBS: c — the counts, w — any other weights. *)
Theorem gibbs : forall (c w : A -> nat) l,
  nsum c l ^ nsum c l * nprod (fun x => w x ^ c x) l <= nsum w l ^ nsum c l * nprod (fun x => c x ^ c x) l.
Proof.
  intros c w l. pose proof (gibbs_integer (map (fun x => (c x, w x)) l)) as H. cbv zeta in H.
  rewrite !map_map in H. cbn [fst snd] in H. exact H.
Qed.

(** EQUALITY only for proportional weights. *)
Theorem gibbs_equality : forall (c w : A -> nat) l, 0 < nsum c l -> 0 < nsum w l ->
  nsum c l ^ nsum c l * nprod (fun x => w x ^ c x) l = nsum w l ^ nsum c l * nprod (fun x => c x ^ c x) l ->
  forall x, In x l -> nsum c l * w x = nsum w l * c x.
Proof.
  intros c w l HN HW E. set (N := nsum c l) in *. set (W := nsum w l) in *.
  set (Pc := nprod (fun x => c x ^ c x) l) in *. set (Pw := nprod (fun x => w x ^ c x) l) in *.
  assert (HPc : 0 < Pc) by (apply nprod_pos; intros; apply pow_self_pos).
  assert (HNN : 0 < N ^ N) by apply pow_self_pos.
  assert (HWN : 0 < W ^ N) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  assert (HPw : 0 < Pw) by nia.
  (* the middle between the two *)
  set (m := fun x => W * c x + N * w x).
  assert (Sm : nsum m l = 2 * N * W).
  { unfold m. rewrite (nsum_plus (fun x => W * c x) (fun x => N * w x)), !nsum_scale. fold N W. lia. }
  pose proof (gibbs c m l) as G. rewrite Sm in G. fold N Pc in G. set (Pm := nprod (fun x => m x ^ c x) l) in *.
  (* term by term (4 W N c w)^c <= (m^c)^2 *)
  set (f := fun x => (4 * W * N * (c x * w x)) ^ c x). set (g := fun x => m x ^ c x * m x ^ c x).
  assert (T : forall x, In x l -> f x <= g x).
  { intros x _. unfold f, g. rewrite <- Nat.pow_mul_l. apply Nat.pow_le_mono_l. unfold m.
    pose proof (two_squares (W * c x) (N * w x)). nia. }
  assert (Pf : nprod f l = (4 * W * N) ^ N * (Pc * Pw)).
  { unfold f. rewrite (nprod_ext _ (fun x => (4 * W * N) ^ c x * (c x ^ c x * w x ^ c x)))
      by (intros; rewrite !Nat.pow_mul_l; lia).
    rewrite nprod_mult, nprod_pow_const, nprod_mult. reflexivity. }
  assert (Pg : nprod g l = Pm * Pm) by (unfold g; apply nprod_mult).
  assert (R : nprod g l <= nprod f l).
  { rewrite Pf, Pg.
    apply (Nat.mul_le_mono_pos_l _ _ (N ^ N * N ^ N)); [ nia | ].
    apply Nat.le_trans with ((2 * N * W) ^ N * Pc * ((2 * N * W) ^ N * Pc)).
    - replace (N ^ N * N ^ N * (Pm * Pm)) with ((N ^ N * Pm) * (N ^ N * Pm)) by lia.
      apply Nat.mul_le_mono; exact G.
    - apply Nat.eq_le_incl.
      replace (N ^ N * N ^ N * ((4 * W * N) ^ N * (Pc * Pw)))
        with (N ^ N * ((4 * W * N) ^ N * Pc) * (N ^ N * Pw)) by lia.
      rewrite E.
      replace ((2 * N * W) ^ N * Pc * ((2 * N * W) ^ N * Pc)) with (((2 * N * W) ^ N * (2 * N * W) ^ N) * (Pc * Pc)) by lia.
      replace (N ^ N * ((4 * W * N) ^ N * Pc) * (W ^ N * Pc)) with ((N ^ N * (4 * W * N) ^ N * W ^ N) * (Pc * Pc)) by lia.
      f_equal. rewrite <- !Nat.pow_mul_l. f_equal. lia. }
  assert (Hf : 0 < nprod f l).
  { rewrite Pf. apply Nat.mul_pos_pos; [ apply Nat.neq_0_lt_0, Nat.pow_nonzero; nia | nia ]. }
  pose proof (nprod_rigid f g l T Hf R) as Rig.
  (* where the count is positive the proportion holds *)
  assert (Pos : forall x, In x l -> 0 < c x -> N * w x = W * c x).
  { intros x Hx Hc. specialize (Rig x Hx). unfold f, g in Rig. rewrite <- Nat.pow_mul_l in Rig.
    apply Nat.pow_inj_l in Rig; [ | lia ]. unfold m in Rig.
    destruct (Nat.le_ge_cases (N * w x) (W * c x)) as [Q | Q];
      destruct (Nat.le_exists_sub _ _ Q) as [d [Hd _]].
    - rewrite Hd in *. assert (d * d = 0) by nia. nia.
    - rewrite Hd in *. assert (d * d = 0) by nia. nia. }
  (* where the count is zero the weight is zero, because the sums agree *)
  assert (Le : forall x, In x l -> W * c x <= N * w x).
  { intros x Hx. destruct (Nat.eq_dec (c x) 0) as [Z | Z]; [ rewrite Z; lia | ].
    rewrite (Pos x Hx) by lia. reflexivity. }
  assert (Sd : nsum (fun x => N * w x - W * c x) l = 0).
  { assert (nsum (fun x => (N * w x - W * c x) + W * c x) l = nsum (fun x => N * w x) l).
    { apply nsum_ext. intros x Hx. specialize (Le x Hx). lia. }
    rewrite nsum_plus, !nsum_scale in H. fold N W in H. lia. }
  intros x Hx. pose proof (nsum_zero _ l Sd x Hx) as Z. cbv beta in Z. specialize (Le x Hx). lia.
Qed.

(** THE EVEN DISTRIBUTION IS THE GREATEST: with k outcomes N^N <= k^N * prod c^c. *)
Theorem uniform_is_greatest : forall (c : A -> nat) l,
  nsum c l ^ nsum c l <= length l ^ nsum c l * nprod (fun x => c x ^ c x) l.
Proof.
  intros c l. pose proof (gibbs c (fun _ => 1) l) as H. cbv beta in H.
  assert (E1 : nprod (fun x => 1 ^ c x) l = 1) by (rewrite (nprod_pow_const 1 c l); apply Nat.pow_1_l).
  assert (E2 : nsum (fun _ : A => 1) l = length l) by (apply list_sum_ones).
  rewrite E1, E2 in H. lia.
Qed.

Theorem uniform_is_the_only_greatest : forall (c : A -> nat) l, 0 < nsum c l ->
  nsum c l ^ nsum c l = length l ^ nsum c l * nprod (fun x => c x ^ c x) l ->
  forall x, In x l -> length l * c x = nsum c l.
Proof.
  intros c l HN E x Hx.
  assert (E1 : nprod (fun x => 1 ^ c x) l = 1) by (rewrite (nprod_pow_const 1 c l); apply Nat.pow_1_l).
  assert (E2 : nsum (fun _ : A => 1) l = length l) by (apply list_sum_ones).
  assert (HL : 0 < length l) by (destruct l; [ destruct Hx | cbn; lia ]).
  pose proof (gibbs_equality c (fun _ => 1) l HN) as H. cbv beta in H. rewrite E1, E2 in H.
  specialize (H HL ltac:(lia) x Hx). lia.
Qed.

(** And the even one does attain it. *)
Theorem uniform_attains : forall m (l : list A),
  nsum (fun _ => m) l ^ nsum (fun _ => m) l = length l ^ nsum (fun _ => m) l * nprod (fun _ => m ^ m) l.
Proof.
  intros m l.
  assert (S1 : nsum (fun _ : A => m) l = length l * m).
  { induction l as [| x l IH]; [ reflexivity | ]. rewrite nsum_cons, IH. cbn [length]. lia. }
  rewrite (nprod_pow_const m (fun _ => m)), S1, <- Nat.pow_mul_l. reflexivity.
Qed.

End Gibbs.

(* ===================================================================== *)
(*  Two systems: the mutual information                                    *)
(* ===================================================================== *)

Lemma nsum_prod : forall (A B : Type) (f : A * B -> nat) l m,
  nsum f (list_prod l m) = nsum (fun x => nsum (fun y => f (x, y)) m) l.
Proof.
  intros A B f l m. induction l as [| x l IH]; [ reflexivity | ].
  cbn [list_prod]. unfold nsum in *. rewrite map_app, list_sum_app, IH, map_map. reflexivity.
Qed.

Lemma nprod_prod : forall (A B : Type) (f : A * B -> nat) l m,
  nprod f (list_prod l m) = nprod (fun x => nprod (fun y => f (x, y)) m) l.
Proof.
  intros A B f l m. induction l as [| x l IH]; [ reflexivity | ].
  cbn [list_prod]. unfold nprod in *. rewrite map_app, prod_list_app, IH, map_map. reflexivity.
Qed.

Lemma nsum_swap : forall (A B : Type) (f : A -> B -> nat) l m,
  nsum (fun x => nsum (f x) m) l = nsum (fun y => nsum (fun x => f x y) l) m.
Proof.
  intros A B f l m. induction l as [| x l IH].
  - cbn. induction m as [| y m IHm]; [ reflexivity | ]. rewrite nsum_cons, <- IHm. reflexivity.
  - rewrite nsum_cons, IH. rewrite <- nsum_plus. reflexivity.
Qed.

Lemma nprod_swap : forall (A B : Type) (f : A -> B -> nat) l m,
  nprod (fun x => nprod (f x) m) l = nprod (fun y => nprod (fun x => f x y) l) m.
Proof.
  intros A B f l m. induction l as [| x l IH].
  - cbn. induction m as [| y m IHm]; [ reflexivity | ]. rewrite nprod_cons, <- IHm. reflexivity.
  - rewrite nprod_cons, IH. rewrite <- nprod_mult. reflexivity.
Qed.

Section Pair.

Variables A B : Type.
Variable la : list A.
Variable lb : list B.
Variable c : A -> B -> nat.        (* the counts of the pairs *)

Definition row (x : A) : nat := nsum (c x) lb.
Definition col (y : B) : nat := nsum (fun x => c x y) la.
Definition total : nat := nsum row la.
Definition cells : nat := nprod (fun x => nprod (fun y => c x y ^ c x y) lb) la.

Lemma total_by_columns : total = nsum col lb.
Proof. apply nsum_swap. Qed.

Let cc (p : A * B) : nat := c (fst p) (snd p).
Let ww (p : A * B) : nat := row (fst p) * col (snd p).

Lemma sum_cc : nsum cc (list_prod la lb) = total.
Proof. rewrite nsum_prod. reflexivity. Qed.

Lemma sum_ww : nsum ww (list_prod la lb) = total * total.
Proof.
  rewrite nsum_prod. unfold ww. cbn [fst snd].
  rewrite (nsum_ext _ (fun x => total * row x)).
  - rewrite nsum_scale. reflexivity.
  - intros x _. rewrite nsum_scale, <- total_by_columns. lia.
Qed.

Lemma prod_cc : nprod (fun p => cc p ^ cc p) (list_prod la lb) = cells.
Proof. rewrite nprod_prod. reflexivity. Qed.

(** THE MUTUAL INFORMATION IS NOT NEGATIVE: the product of the sides never exceeds the table. *)
Theorem mutual_information_nonneg :
  nprod (fun x => nprod (fun y => (row x * col y) ^ c x y) lb) la <= total ^ total * cells.
Proof.
  pose proof (gibbs cc ww (list_prod la lb)) as G. rewrite sum_cc, sum_ww, prod_cc, nprod_prod in G.
  rewrite Nat.pow_mul_l, <- Nat.mul_assoc in G.
  apply Nat.mul_le_mono_pos_l in G; [ exact G | apply pow_self_pos ].
Qed.

(** IT IS ZERO exactly when the two systems are independent: N c_xy = r_x s_y. *)
Theorem mutual_information_zero_iff : 0 < total ->
  (nprod (fun x => nprod (fun y => (row x * col y) ^ c x y) lb) la = total ^ total * cells <->
   forall x y, In x la -> In y lb -> total * c x y = row x * col y).
Proof.
  intro HN. split; intro H.
  - intros x y Hx Hy.
    pose proof (gibbs_equality cc ww (list_prod la lb)) as G.
    rewrite sum_cc, sum_ww, prod_cc, nprod_prod in G.
    assert (K : total * ww (x, y) = total * total * cc (x, y)).
    { apply G; [ exact HN | nia | | apply in_prod; assumption ].
      unfold ww, cc. cbn [fst snd]. rewrite H, Nat.pow_mul_l. lia. }
    unfold ww, cc in K. cbn [fst snd] in K. rewrite <- Nat.mul_assoc in K.
    apply Nat.mul_cancel_l in K; [ lia | lia ].
  - rewrite (nprod_ext _ (fun x => total ^ row x * nprod (fun y => c x y ^ c x y) lb)).
    + rewrite nprod_mult, nprod_pow_const. reflexivity.
    + intros x Hx. rewrite (nprod_ext _ (fun y => total ^ c x y * c x y ^ c x y)).
      * rewrite nprod_mult, nprod_pow_const. reflexivity.
      * intros y Hy. rewrite <- (H x y Hx Hy), Nat.pow_mul_l. reflexivity.
Qed.

(** THE PAIR HAS AT MOST THE SUM OF THE TWO UNCERTAINTIES. *)
Theorem joint_at_most_the_sum :
  nprod (fun x => row x ^ row x) la * nprod (fun y => col y ^ col y) lb <= total ^ total * cells.
Proof.
  eapply Nat.le_trans; [ | exact mutual_information_nonneg ]. apply Nat.eq_le_incl. symmetry.
  rewrite (nprod_ext _ (fun x => row x ^ row x * nprod (fun y => col y ^ c x y) lb)).
  - rewrite nprod_mult. f_equal. rewrite nprod_swap. apply nprod_ext. intros y _. rewrite nprod_pow_const. reflexivity.
  - intros x _. rewrite (nprod_ext _ (fun y => row x ^ c x y * col y ^ c x y)) by (intros; apply Nat.pow_mul_l).
    rewrite nprod_mult, nprod_pow_const. reflexivity.
Qed.

End Pair.

(* ===================================================================== *)
(*  The same for the entropy as a process                                  *)
(* ===================================================================== *)

Open Scope Q_scope.

Definition self_powers (ns : list nat) : nat := nprod (fun n => (n ^ n)%nat) ns.

Lemma self_powers_pos : forall ns, (0 < self_powers ns)%nat.
Proof. intro ns. apply nprod_pos. intros. apply pow_self_pos. Qed.

Lemma lg_self_powers : forall ns, (forall n, In n ns -> (0 < n)%nat) ->
  same_limit (lg (self_powers ns)) (fun k => lsum (fun n => qn n * lg n k) ns).
Proof.
  intros ns. induction ns as [| n ns IH]; intro H.
  - apply same_limit_ext. intro k. exact (lg_one k).
  - change (self_powers (n :: ns)) with (n ^ n * self_powers ns)%nat. cbn [lsum].
    eapply same_limit_trans.
    + apply (ms_additive lg lg_is_a_measure); [ apply pow_self_pos | apply self_powers_pos ].
    + apply (same_limit_plus (lg (n ^ n)) (fun k => qn n * lg n k)).
      * apply (measure_of_power lg lg_is_a_measure). apply H. left. reflexivity.
      * apply IH. intros m Hm. apply H. right. exact Hm.
Qed.

(** THE ENTROPY, N TIMES, IS THE COMPARISON OF TWO WHOLE NUMBERS. *)
Theorem entropy_is_one_comparison : forall ns, counts ns ->
  same_limit (fun k => qn (whole ns) * shannon ns k)
             (fun k => lg (whole ns ^ whole ns) k + (- (1)) * lg (self_powers ns) k).
Proof.
  intros ns Hns. pose proof (whole_pos ns Hns) as HN.
  assert (PN : 0 < qn (whole ns)) by (change 0 with (qn 0); apply qn_lt; exact HN).
  apply same_limit_sym. eapply same_limit_trans.
  { apply (same_limit_plus (lg (whole ns ^ whole ns)) (fun k => qn (whole ns) * lg (whole ns) k)
             (fun k => - (1) * lg (self_powers ns) k) (fun k => - (1) * lsum (fun n => qn n * lg n k) ns)).
    - apply (measure_of_power lg lg_is_a_measure). exact HN.
    - apply same_limit_scale. apply lg_self_powers. exact (proj2 Hns). }
  apply same_limit_ext. intro k. unfold shannon, share.
  rewrite (lsum_ext nat (fun n => qn n / qn (whole ns) * lg n k) (fun n => / qn (whole ns) * (qn n * lg n k)))
    by (intros; unfold Qdiv; ring).
  rewrite lsum_scale. field. lra.
Qed.

Theorem entropy_nonneg : forall ns k, counts ns -> 0 <= shannon ns k.
Proof.
  intros ns k Hns. pose proof (whole_pos ns Hns) as HN.
  assert (PN : 0 < qn (whole ns)) by (change 0 with (qn 0); apply qn_lt; exact HN).
  assert (In_le : forall l n, In n l -> (n <= list_sum l)%nat).
  { intros l n. induction l as [| m l IH]; intro H; [ destruct H | ].
    change (list_sum (m :: l)) with (m + list_sum l)%nat. destruct H as [<- | H]; [ lia | specialize (IH H); lia ]. }
  assert (S1 : lsum (fun n => share ns n * lg n k) ns <= lsum (fun n => share ns n * lg (whole ns) k) ns).
  { apply lsum_le. intros n Hn. rewrite !(Qmult_comm (share ns n)). apply Qmult_le_compat_r.
    - apply lg_le. apply In_le. exact Hn.
    - unfold share. apply Qle_shift_div_l; [ exact PN | ]. rewrite Qmult_0_l. change 0 with (qn 0). apply qn_le. lia. }
  rewrite lsum_scale_r, (shares_sum_to_one ns Hns) in S1. unfold shannon. lra.
Qed.

(** ON k OUTCOMES THE ENTROPY IS AT MOST lg k, in the limit. *)
Theorem entropy_at_most_even : forall ns, counts ns ->
  forall eps, 0 < eps -> exists K, forall k, (K <= k)%nat -> shannon ns k <= lg (length ns) k + eps.
Proof.
  intros ns Hns eps He. pose proof (whole_pos ns Hns) as HN.
  assert (PN : 1 <= qn (whole ns)) by (change 1 with (qn 1); apply qn_le; exact HN).
  assert (HL : (0 < length ns)%nat) by (destruct ns; [ destruct Hns; congruence | cbn; lia ]).
  set (d := (1#3) * eps). assert (Hd : 0 < d) by (unfold d; lra).
  destruct (entropy_is_one_comparison ns Hns d Hd) as [K1 H1].
  destruct (measure_of_power lg lg_is_a_measure (length ns) (whole ns) HL d Hd) as [K2 H2].
  destruct (ms_additive lg lg_is_a_measure (length ns ^ whole ns) (self_powers ns)
             ltac:(apply nat_pow_pos; exact HL) (self_powers_pos ns) d Hd) as [K3 H3].
  exists (K1 + K2 + K3)%nat. intros k Hk.
  specialize (H1 k ltac:(lia)). specialize (H2 k ltac:(lia)). specialize (H3 k ltac:(lia)). cbv beta in *.
  apply Qabs_Qlt_condition in H1. apply Qabs_Qlt_condition in H2. apply Qabs_Qlt_condition in H3.
  destruct H1 as [A1 B1], H2 as [A2 B2], H3 as [A3 B3].
  assert (G : lg (whole ns ^ whole ns) k <= lg (length ns ^ whole ns * self_powers ns) k).
  { apply lg_le. pose proof (uniform_is_greatest (fun n : nat => n) ns) as U.
    unfold nsum in U. rewrite map_id in U. exact U. }
  assert (F : qn (whole ns) * shannon ns k < qn (whole ns) * lg (length ns) k + eps) by (unfold d in *; lra).
  assert (F2 : qn (whole ns) * shannon ns k < qn (whole ns) * (lg (length ns) k + eps)) by nra.
  apply Qlt_le_weak. apply (Qmult_lt_l _ _ (qn (whole ns))); [ lra | exact F2 ].
Qed.
