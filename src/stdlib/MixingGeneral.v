(** * MixingGeneral.v — steps of a chain on any finite number of states, and what mixing does to a
      distribution

    WHAT IS PROVED
      ChapmanKolmogorov.v (removed on 2027-01-01), DoublyStochastic.v, MajorizationSchur.v and SecondLaw.v (removed on 2027-01-01) compute samples on two
      states.  Here the same statements are proved for every number of states N:
        chapman_kolmogorov          T^(m+n) = T^m T^n for every matrix
        mixing_lowers_convex_sums   for a step whose rows and columns sum to one and every convex f
                                    sum_j f((pT)_j) <= sum_i f(p_i)
        start_majorizes_the_step    the start majorizes the result: for every threshold c the excess
                                    over c does not grow (the order of Hardy, Littlewood and Polya)
        uniform_is_majorized_by_all every distribution majorizes the uniform one
        purity_does_not_grow        the sum of squares does not grow
        pade_entropy_does_not_fall  the rational measure S2 of the corpus, taken on N states, does not fall
        entropy_along_the_run       so it does not fall at any stage of the run FROM ANY START: no
                                    condition on the start is used
        growth_from_the_uniform_iff the premise cannot be dropped: if the sum of squares does not grow
                                    from the uniform start, the step keeps the uniform
        two_state_distance, two_state_approach   a chain on two states has a rational stationary
                                    distribution b/(a+b), and the distance to it is multiplied by
                                    1 - a - b at every step

    E/R/R
      Rules    the step p -> pT; "rows and columns sum to one"
      Roles    "more mixed than" — the order of majorization on distributions; "equilibrium"
      Elements rational distributions and matrices at each stage
      P4       each stage is computed; the equilibrium is rational; the unending thing is the approach

    STATUS: 31 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates (audit of the tome, Part XVII) | Date: December 2026 *)

From Stdlib Require Import PeanoNat ZArith QArith Qabs Qminmax Lqa Lia List Bool Setoid Morphisms.
From ToS Require Import SeriesConvergence.
From ToS Require Import stdlib.FiniteSums.
From ToS Require foundation.L1_DoublyStochastic.
From ToS Require stdlib.MajorizationSchur.
Import ListNotations.
Open Scope Q_scope.

Definition Mat := nat -> nat -> Q.

(** The sum over the N states. *)
Definition ssum (N : nat) (f : nat -> Q) : Q := lsum f (seq 0 N).

Lemma ssum_ext : forall N f g, (forall i, (i < N)%nat -> f i == g i) -> ssum N f == ssum N g.
Proof. intros N f g H. apply lsum_ext. intros i Hi. apply in_seq in Hi. apply H. lia. Qed.

Lemma ssum_swap : forall N M (f : nat -> nat -> Q),
  ssum N (fun i => ssum M (fun j => f i j)) == ssum M (fun j => ssum N (fun i => f i j)).
Proof. intros N M f. apply lsum_swap. Qed.

Lemma ssum_pick : forall N (f : nat -> Q) i, (i < N)%nat ->
  ssum N (fun k => (if Nat.eqb k i then 1 else 0) * f k) == f i.
Proof.
  intros N f i Hi. rewrite <- (lsum_indicator f (seq 0 N) i); [ | apply seq_NoDup | apply in_seq; lia ].
  apply lsum_ext. intros k _. destruct (Nat.eqb k i); ring.
Qed.

(* ===================================================================== *)
(*  Chapman–Kolmogorov                                                      *)
(* ===================================================================== *)

Section Steps.

Variable N : nat.

Definition mmul (A B : Mat) : Mat := fun i j => ssum N (fun k => A i k * B k j).
Definition unit_mat : Mat := fun i j => if Nat.eqb i j then 1 else 0.
Fixpoint steps (T : Mat) (n : nat) : Mat := match n with O => unit_mat | S m => mmul T (steps T m) end.

Lemma mmul_assoc : forall A B C i j, mmul (mmul A B) C i j == mmul A (mmul B C) i j.
Proof.
  intros A B C i j. unfold mmul.
  rewrite (ssum_ext N _ (fun k => ssum N (fun l => A i l * B l k * C k j)))
    by (intros; symmetry; apply lsum_scale_r).
  rewrite ssum_swap. apply ssum_ext. intros l _. unfold ssum. rewrite <- lsum_scale. apply lsum_ext. intros. ring.
Qed.

Lemma mmul_unit_l : forall A i j, (i < N)%nat -> mmul unit_mat A i j == A i j.
Proof.
  intros A i j Hi. unfold mmul, unit_mat. rewrite <- (ssum_pick N (fun k => A k j) i Hi).
  apply ssum_ext. intros k _. rewrite (Nat.eqb_sym i k). reflexivity.
Qed.

Lemma mmul_ext_r : forall A B C i j, (forall k, (k < N)%nat -> B k j == C k j) -> mmul A B i j == mmul A C i j.
Proof. intros A B C i j H. apply ssum_ext. intros k Hk. rewrite (H k Hk). reflexivity. Qed.

(** THE COMPOSITION OF STEPS for every matrix and every m, n. *)
Theorem chapman_kolmogorov : forall T m n i j, (i < N)%nat ->
  steps T (m + n) i j == ssum N (fun k => steps T m i k * steps T n k j).
Proof.
  intros T m n. induction m as [| m IH]; intros i j Hi.
  - symmetry. exact (mmul_unit_l (steps T n) i j Hi).
  - cbn [Nat.add steps]. fold (mmul (mmul T (steps T m)) (steps T n) i j). rewrite mmul_assoc.
    apply mmul_ext_r. intros k Hk. apply IH. exact Hk.
Qed.

(** The step of a distribution (a row): p -> pT; n steps. *)
Definition move (T : Mat) (p : nat -> Q) (j : nat) : Q := ssum N (fun i => p i * T i j).
Fixpoint run (T : Mat) (p : nat -> Q) (n : nat) : nat -> Q :=
  match n with O => p | S m => move T (run T p m) end.

Definition rows_one (T : Mat) : Prop := forall i, (i < N)%nat -> ssum N (T i) == 1.
Definition columns_one (T : Mat) : Prop := forall j, (j < N)%nat -> ssum N (fun i => T i j) == 1.
Definition nonneg_mat (T : Mat) : Prop := forall i j, (i < N)%nat -> (j < N)%nat -> 0 <= T i j.

(** The definitions of foundation/L1_DoublyStochastic.v say the same. *)
Lemma fold_is_ssum : forall (f : nat -> Q) l a, fold_left (fun acc j => acc + f j) l a == a + lsum f l.
Proof. intros f l. induction l as [| x l IH]; intro a; simpl; [ ring | rewrite IH; ring ]. Qed.

Lemma rows_one_is_row_stochastic : forall T, rows_one T <-> L1_DoublyStochastic.row_stochastic T N.
Proof.
  intro T. unfold rows_one, L1_DoublyStochastic.row_stochastic, L1_DoublyStochastic.row_sum, ssum.
  split; intros H i Hi; specialize (H i Hi); rewrite fold_is_ssum in *; lra.
Qed.

Lemma columns_one_is_col_stochastic : forall T, columns_one T <-> L1_DoublyStochastic.col_stochastic T N.
Proof.
  intro T. unfold columns_one, L1_DoublyStochastic.col_stochastic, L1_DoublyStochastic.col_sum, ssum.
  split; intros H j Hj; specialize (H j Hj);
    [ rewrite (fold_is_ssum (fun i => T i j)) | rewrite (fold_is_ssum (fun i => T i j)) in H ]; lra.
Qed.

(** A step with rows summing to one keeps the whole. *)
Theorem step_keeps_the_whole : forall T p, rows_one T -> ssum N (move T p) == ssum N p.
Proof.
  intros T p H. unfold move. rewrite ssum_swap. apply ssum_ext. intros i Hi.
  unfold ssum. rewrite (lsum_scale nat (p i) (T i)). fold (ssum N (T i)). rewrite (H i Hi). ring.
Qed.

Lemma step_nonneg : forall T p, nonneg_mat T -> (forall i, (i < N)%nat -> 0 <= p i) ->
  forall j, (j < N)%nat -> 0 <= move T p j.
Proof.
  intros T p HT Hp j Hj. apply lsum_nonneg. intros i Hi. apply in_seq in Hi.
  apply Qmult_le_0_compat; [ apply Hp | apply HT ]; lia.
Qed.

End Steps.

(* ===================================================================== *)
(*  Convex functions and Jensen's inequality for a finite list              *)
(* ===================================================================== *)

(** Convex on the non-negative rationals; the function respects equality of rationals. *)
Record convex (f : Q -> Q) : Prop := {
  cv_proper : forall x y, x == y -> f x == f y;
  cv_mean : forall a b t, 0 <= a -> 0 <= b -> 0 <= t -> t <= 1 ->
            f (t * a + (1 - t) * b) <= t * f a + (1 - t) * f b }.

Lemma jensen : forall f, convex f -> forall (A : Type) (t x : A -> Q) l,
  (forall i, In i l -> 0 <= t i) -> (forall i, In i l -> 0 <= x i) -> 0 < lsum t l ->
  f (lsum (fun i => t i * x i) l / lsum t l) <= lsum (fun i => t i * f (x i)) l / lsum t l.
Proof.
  intros f Hf A t x l. induction l as [| i l IH]; intros Ht Hx Hpos; [ simpl in Hpos; lra | ].
  cbn [lsum] in *.
  assert (Hti : 0 <= t i) by (apply Ht; left; reflexivity).
  assert (Hxi : 0 <= x i) by (apply Hx; left; reflexivity).
  assert (Htl : forall k, In k l -> 0 <= t k) by (intros; apply Ht; right; assumption).
  assert (Hxl : forall k, In k l -> 0 <= x k) by (intros; apply Hx; right; assumption).
  pose proof (lsum_nonneg A t l Htl) as Hl.
  destruct (Qlt_le_dec 0 (lsum t l)) as [Hlp | Hl0].
  - specialize (IH Htl Hxl Hlp). set (W := lsum t l) in *. set (M := lsum (fun k => t k * x k) l) in *.
    set (F := lsum (fun k => t k * f (x k)) l) in *. set (s := t i / (t i + W)).
    assert (HM : 0 <= M / W).
    { apply Qle_shift_div_l; [ exact Hlp | ]. rewrite Qmult_0_l. apply lsum_nonneg. intros k Hk.
      apply Qmult_le_0_compat; [ apply Htl | apply Hxl ]; exact Hk. }
    assert (Hs0 : 0 <= s) by (apply Qle_shift_div_l; lra).
    assert (Hs1 : s <= 1) by (apply Qle_shift_div_r; lra).
    rewrite (cv_proper f Hf _ (s * x i + (1 - s) * (M / W))) by (unfold s; field; split; lra).
    apply Qle_trans with (s * f (x i) + (1 - s) * f (M / W)); [ apply (cv_mean f Hf); assumption | ].
    setoid_replace ((t i * f (x i) + F) / (t i + W)) with (s * f (x i) + (1 - s) * (F / W))
      by (unfold s; field; split; lra).
    apply Qplus_le_r. rewrite !(Qmult_comm (1 - s)). apply Qmult_le_compat_r; [ exact IH | lra ].
  - assert (Z : lsum t l == 0) by lra.
    assert (Zt : forall k, In k l -> t k == 0) by (apply lsum_zero_terms; assumption).
    assert (Z1 : lsum (fun k => t k * x k) l == 0).
    { rewrite (lsum_ext A _ (fun _ => 0)); [ apply lsum_zero | ]. intros k Hk. rewrite (Zt k Hk). ring. }
    assert (Z2 : lsum (fun k => t k * f (x k)) l == 0).
    { rewrite (lsum_ext A _ (fun _ => 0)); [ apply lsum_zero | ]. intros k Hk. rewrite (Zt k Hk). ring. }
    rewrite (cv_proper f Hf _ (x i)) by (rewrite Z, Z1; field; lra).
    rewrite Z, Z2. setoid_replace ((t i * f (x i) + 0) / (t i + 0)) with (f (x i)) by (field; lra).
    apply Qle_refl.
Qed.

(* ===================================================================== *)
(*  What a mixing step does                                                *)
(* ===================================================================== *)

Section Mixing.

Variable N : nat.
Variable T : Mat.
Hypothesis T_nonneg : nonneg_mat N T.
Hypothesis T_rows : rows_one N T.
Hypothesis T_cols : columns_one N T.

(** THE GENERAL STATEMENT: for a convex f the sum of f over the states does not grow. *)
Theorem mixing_lowers_convex_sums : forall f, convex f -> forall p, (forall i, (i < N)%nat -> 0 <= p i) ->
  ssum N (fun j => f (move N T p j)) <= ssum N (fun i => f (p i)).
Proof.
  intros f Hf p Hp.
  apply Qle_trans with (ssum N (fun j => ssum N (fun i => T i j * f (p i)))).
  - apply lsum_le. intros j Hj. apply in_seq in Hj.
    assert (C : lsum (fun i => T i j) (seq 0 N) == 1) by (apply T_cols; lia).
    pose proof (jensen f Hf nat (fun i => T i j) p (seq 0 N)) as J.
    rewrite (cv_proper f Hf _ (lsum (fun i => T i j * p i) (seq 0 N) / lsum (fun i => T i j) (seq 0 N))).
    + eapply Qle_trans; [ apply J | ].
      * intros i Hi. apply in_seq in Hi. apply T_nonneg; lia.
      * intros i Hi. apply in_seq in Hi. apply Hp; lia.
      * rewrite C. reflexivity.
      * rewrite C. unfold ssum. apply Qle_shift_div_r; [ reflexivity | lra ].
    + rewrite C. unfold move, ssum.
      rewrite (lsum_ext nat (fun i => p i * T i j) (fun i => T i j * p i)) by (intros; ring). field.
  - rewrite ssum_swap. apply lsum_le. intros i Hi. apply in_seq in Hi.
    assert (E : ssum N (fun j => T i j * f (p i)) == f (p i)).
    { pose proof (T_rows i ltac:(lia)) as R. unfold ssum in *. rewrite (lsum_scale_r nat (f (p i)) (T i)), R. ring. }
    rewrite E. apply Qle_refl.
Qed.

End Mixing.

(** The square, the excess over a threshold, the rational measure S2: the three uses. *)
Lemma convex_square : convex (fun x => x * x).
Proof.
  split; [ intros x y H; rewrite H; reflexivity | ]. intros a b t Ha Hb H0 H1.
  assert (0 <= t * (1 - t) * ((a - b) * (a - b))); [ | lra ].
  apply Qmult_le_0_compat; [ nra | apply Qsq_nonneg_l ].
Qed.

Definition excess (c x : Q) : Q := Qmax (x - c) 0.

Lemma convex_excess : forall c, convex (excess c).
Proof.
  intro c. split.
  - intros x y H. unfold excess. rewrite H. reflexivity.
  - intros a b t Ha Hb H0 H1. unfold excess. apply Q.max_lub.
    + pose proof (Q.le_max_l (a - c) 0). pose proof (Q.le_max_l (b - c) 0). nra.
    + pose proof (Q.le_max_r (a - c) 0). pose proof (Q.le_max_r (b - c) 0). nra.
Qed.

(** p majorizes q: the same whole, and over every threshold q has no more excess than p. *)
Definition majorizes (N : nat) (p q : nat -> Q) : Prop :=
  ssum N p == ssum N q /\ forall c, ssum N (fun i => excess c (q i)) <= ssum N (fun i => excess c (p i)).

Section Uses.

Variable N : nat.
Variable T : Mat.
Hypothesis T_nonneg : nonneg_mat N T.
Hypothesis T_rows : rows_one N T.
Hypothesis T_cols : columns_one N T.

(** THE START MAJORIZES THE RESULT. *)
Theorem start_majorizes_the_step : forall p, (forall i, (i < N)%nat -> 0 <= p i) -> majorizes N p (move N T p).
Proof.
  intros p Hp. split; [ symmetry; apply step_keeps_the_whole; exact T_rows | ].
  intro c. apply mixing_lowers_convex_sums; auto using convex_excess.
Qed.

Theorem purity_does_not_grow : forall p, (forall i, (i < N)%nat -> 0 <= p i) ->
  ssum N (fun j => move N T p j * move N T p j) <= ssum N (fun i => p i * p i).
Proof. intros p Hp. exact (mixing_lowers_convex_sums N T T_nonneg T_rows T_cols _ convex_square p Hp). Qed.

End Uses.

(** Every distribution majorizes the uniform one: the uniform is its image under the full mixing. *)
Theorem uniform_is_majorized_by_all : forall N p, (0 < N)%nat -> (forall i, (i < N)%nat -> 0 <= p i) ->
  ssum N p == 1 -> majorizes N p (fun _ => 1 / inject_Z (Z.of_nat N)).
Proof.
  intros N p HN Hp H1. set (u := 1 / inject_Z (Z.of_nat N)).
  assert (HNq : 0 < inject_Z (Z.of_nat N)) by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Hu : ssum N (fun _ => u) == 1).
  { unfold ssum. rewrite lsum_const, length_seq. unfold u. field. lra. }
  destruct (start_majorizes_the_step N (fun _ _ => u)) with (p := p) as [M1 M2]; auto.
  - intros i j _ _. unfold u. apply Qle_shift_div_l; lra.
  - intros i _. exact Hu.
  - intros j _. exact Hu.
  - assert (E : forall j, move N (fun _ _ => u) p j == u).
    { intro j. unfold move, ssum. rewrite lsum_scale_r. fold (ssum N p). rewrite H1. ring. }
    split.
    + rewrite M1. apply ssum_ext. intros j _. apply E.
    + intro c. eapply Qle_trans; [ | apply (M2 c) ]. apply Qle_lteq. right.
      apply ssum_ext. intros j _. apply (cv_proper _ (convex_excess c)). symmetry. apply E.
Qed.

(** The measure S2 of the corpus, one term for each state: -x * ln_pade(x). *)
Definition pade_term (x : Q) : Q := - (x * MajorizationSchur.ln_pade x).
Definition pade_entropy (N : nat) (p : nat -> Q) : Q := ssum N (fun i => pade_term (p i)).

Lemma pade_entropy_two_states : forall a p, p 0%nat == a -> p 1%nat == 1 - a ->
  pade_entropy 2 p == MajorizationSchur.S2 a.
Proof.
  intros a p H0 H1. unfold pade_entropy, ssum, pade_term, MajorizationSchur.S2, MajorizationSchur.ln_pade.
  cbn [seq lsum]. rewrite H0, H1. ring.
Qed.

Lemma pade_term_proper : forall x y, x == y -> pade_term x == pade_term y.
Proof. intros x y H. unfold pade_term, MajorizationSchur.ln_pade. rewrite H. reflexivity. Qed.

Lemma pade_term_closed : forall x, 0 <= x -> - pade_term (Qmax x 0) == 2 * x - 4 + 4 * (1 / (x + 1)).
Proof.
  intros x Hx. rewrite (pade_term_proper (Qmax x 0) x) by (apply Q.max_l; exact Hx).
  unfold pade_term, MajorizationSchur.ln_pade. field. lra.
Qed.

Lemma convex_pade : convex (fun x => - pade_term (Qmax x 0)).
Proof.
  split.
  - intros x y H. apply Qopp_comp, pade_term_proper. rewrite H. reflexivity.
  - intros a b t Ha Hb H0 H1.
    assert (Hc : 0 <= t * a + (1 - t) * b) by nra.
    rewrite !pade_term_closed by assumption.
    assert (K : 1 / (t * a + (1 - t) * b + 1) <= t * (1 / (a + 1)) + (1 - t) * (1 / (b + 1))); [ | lra ].
    apply Qle_shift_div_r; [ lra | ].
    assert (E : (t * (1 / (a + 1)) + (1 - t) * (1 / (b + 1))) * (t * a + (1 - t) * b + 1) ==
                1 + (t * (1 - t) * ((a - b) * (a - b))) * (1 / ((a + 1) * (b + 1)))) by (field; split; lra).
    rewrite E. assert (0 <= (t * (1 - t) * ((a - b) * (a - b))) * (1 / ((a + 1) * (b + 1)))); [ | lra ].
    apply Qmult_le_0_compat.
    + apply Qmult_le_0_compat; [ nra | apply Qsq_nonneg_l ].
    + apply Qle_shift_div_l; [ nra | lra ].
Qed.

Section Entropy.

Variable N : nat.
Variable T : Mat.
Hypothesis T_nonneg : nonneg_mat N T.
Hypothesis T_rows : rows_one N T.
Hypothesis T_cols : columns_one N T.

(** THE MEASURE S2 ON N STATES DOES NOT FALL under a mixing step. *)
Theorem pade_entropy_does_not_fall : forall p, (forall i, (i < N)%nat -> 0 <= p i) ->
  pade_entropy N p <= pade_entropy N (move N T p).
Proof.
  intros p Hp. pose proof (mixing_lowers_convex_sums N T T_nonneg T_rows T_cols _ convex_pade p Hp) as H.
  assert (E : forall q, (forall i, (i < N)%nat -> 0 <= q i) ->
              ssum N (fun i => - pade_term (Qmax (q i) 0)) == - pade_entropy N q).
  { intros q Hq. unfold pade_entropy. rewrite <- (Qmult_1_l (ssum N (fun i => pade_term (q i)))).
    setoid_replace (- (1 * ssum N (fun i => pade_term (q i)))) with (- (1) * ssum N (fun i => pade_term (q i))) by ring.
    unfold ssum. rewrite <- lsum_scale. apply ssum_ext. intros i Hi.
    rewrite (pade_term_proper (Qmax (q i) 0) (q i)) by (apply Q.max_l; apply Hq; exact Hi). ring. }
  rewrite (E p Hp), (E (move N T p)) in H by (apply step_nonneg; assumption). lra.
Qed.

Lemma run_nonneg : forall p, (forall i, (i < N)%nat -> 0 <= p i) ->
  forall n i, (i < N)%nat -> 0 <= run N T p n i.
Proof.
  intros p Hp n. induction n as [| n IH]; [ exact Hp | ]. apply step_nonneg; assumption.
Qed.

(** FROM ANY START, at every stage: no condition on the start is used. *)
Theorem entropy_along_the_run : forall p, (forall i, (i < N)%nat -> 0 <= p i) ->
  forall m n, (m <= n)%nat -> pade_entropy N (run N T p m) <= pade_entropy N (run N T p n).
Proof.
  intros p Hp m n Hmn. induction Hmn as [| n Hmn IH]; [ apply Qle_refl | ].
  eapply Qle_trans; [ exact IH | ]. apply pade_entropy_does_not_fall. apply run_nonneg. exact Hp.
Qed.

End Entropy.

(** THE PREMISE CANNOT BE DROPPED: when the sum of squares does not grow from the uniform start, the
    step keeps the uniform; for a matrix with rows summing to one this is "the columns sum to one". *)
Theorem growth_from_the_uniform_iff : forall N T, (0 < N)%nat -> rows_one N T ->
  let u := fun _ : nat => 1 / inject_Z (Z.of_nat N) in
  (ssum N (fun j => move N T u j * move N T u j) <= ssum N (fun i => u i * u i)) <-> columns_one N T.
Proof.
  intros N T HN HT u.
  assert (HNq : 0 < inject_Z (Z.of_nat N)) by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Hc : forall j, move N T u j == u j * ssum N (fun i => T i j)).
  { intro j. unfold move, ssum, u. rewrite <- lsum_scale. reflexivity. }
  assert (Hu : ssum N u == 1).
  { unfold ssum, u. rewrite lsum_const, length_seq. field. lra. }
  assert (Huu : ssum N (fun i => u i * u i) == u O).
  { unfold ssum, u. rewrite lsum_const, length_seq. field. lra. }
  split.
  - intros H.
    assert (Hm : ssum N (move N T u) == 1) by (rewrite step_keeps_the_whole; assumption).
    assert (D : ssum N (fun j => (move N T u j - u j) * (move N T u j - u j)) == 0).
    { apply Qle_antisym; [ | apply lsum_nonneg; intros; apply Qsq_nonneg_l ].
      assert (E : ssum N (fun j => (move N T u j - u j) * (move N T u j - u j)) ==
                  ssum N (fun j => move N T u j * move N T u j) - u O).
      { rewrite (ssum_ext N _ (fun j => move N T u j * move N T u j - ((2 * u O) * move N T u j - u j * u j)))
          by (intros; unfold u; ring).
        unfold ssum in *. rewrite !lsum_minus, lsum_scale, Hm, Huu. ring. }
      rewrite E. rewrite Huu in H. lra. }
    intros j Hj.
    pose proof (lsum_squares_zero nat (fun j => move N T u j - u j) (seq 0 N) D j) as K.
    specialize (K ltac:(apply in_seq; lia)). simpl in K. rewrite Hc in K.
    assert (Hup : 0 < u j) by (unfold u; apply Qlt_shift_div_l; lra).
    assert (K' : u j * (ssum N (fun i => T i j) - 1) == 0) by lra.
    apply Qmult_integral in K'. destruct K' as [K' | K']; lra.
  - intros H. apply Qle_lteq. right. apply ssum_ext. intros j Hj. rewrite Hc, (H j Hj). ring.
Qed.

(* ===================================================================== *)
(*  The equilibrium of a chain on two states                               *)
(* ===================================================================== *)

(** The probability of the first state: it leaves with probability a and is entered with probability b. *)
Definition two_step (a b x : Q) : Q := x * (1 - a) + (1 - x) * b.
Fixpoint two_run (a b x : Q) (n : nat) : Q := match n with O => x | S m => two_step a b (two_run a b x m) end.

(** The equilibrium is a rational number, got from one equation. *)
Theorem two_state_equilibrium : forall a b x, ~ a + b == 0 -> (two_step a b x == x <-> x == b / (a + b)).
Proof.
  intros a b x H. unfold two_step. split; intro E.
  - assert (K : x * (a + b) == b) by lra. apply (Qmult_inj_r _ _ (a + b) H). rewrite K. field. exact H.
  - rewrite E. field. exact H.
Qed.

Theorem two_state_distance : forall a b x n, ~ a + b == 0 ->
  two_run a b x n - b / (a + b) == Qpow (1 - a - b) n * (x - b / (a + b)).
Proof.
  intros a b x n H.
  assert (S1 : forall y, two_step a b y - b / (a + b) == (1 - a - b) * (y - b / (a + b)))
    by (intro y; unfold two_step; field; exact H).
  induction n as [| n IH]; [ simpl; ring | ].
  cbn [two_run Qpow]. rewrite S1, IH. ring.
Qed.

Lemma Qabs_Qpow : forall r n, Qabs (Qpow r n) == Qpow (Qabs r) n.
Proof. intros r n. induction n as [| n IH]; [ reflexivity | ]. cbn [Qpow]. rewrite Qabs_Qmult, IH. reflexivity. Qed.

(** THE APPROACH: for 0 < a, b < 1 every start comes as near to the equilibrium as asked. *)
Theorem two_state_approach : forall a b x, 0 < a -> a < 1 -> 0 < b -> b < 1 -> 0 <= x -> x <= 1 ->
  forall eps, 0 < eps -> exists n0, forall n, (n0 <= n)%nat -> Qabs (two_run a b x n - b / (a + b)) < eps.
Proof.
  intros a b x Ha Ha1 Hb Hb1 Hx0 Hx1 eps He.
  assert (Hab : ~ a + b == 0) by lra.
  assert (Hr : Qabs (1 - a - b) < 1) by (apply Qabs_case; intros; lra).
  destruct (Qpow_limit_zero (Qabs (1 - a - b)) (Qabs_nonneg _) Hr eps He) as [n0 Hn0].
  exists n0. intros n Hn. rewrite two_state_distance, Qabs_Qmult, Qabs_Qpow by exact Hab.
  assert (Hd : Qabs (x - b / (a + b)) <= 1).
  { assert (0 <= b / (a + b)) by (apply Qle_shift_div_l; lra).
    assert (b / (a + b) <= 1) by (apply Qle_shift_div_r; lra).
    apply Qabs_case; intros; lra. }
  specialize (Hn0 n Hn). pose proof (Qabs_nonneg (x - b / (a + b))) as H1.
  assert (Hp : 0 <= Qpow (Qabs (1 - a - b)) n).
  { rewrite <- Qabs_Qpow. apply Qabs_nonneg. }
  nra.
Qed.
