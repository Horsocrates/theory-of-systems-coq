(** * DirectionsAtAnEigenvalue.v -- what is discrete and what is a continuum in the spectrum of a
      finite observable.

    Part XX, Chapter 1 reads `spectral_dichotomy` as "the spectrum is discrete or continuous, there is
    nothing between".  The theorem speaks about another object: about the collection of STATES at one
    eigenvalue.  This file puts the two objects apart.

      - The eigenvalues of a diagonal observable are the entries of its list: finitely many, found by a
        search.
      - The collection of states at one eigenvalue is never exhausted by a list, as soon as there is one
        nonzero rational state: its multiples already are not.  The "enumerable" side of the dichotomy
        is then empty.
      - What does separate discrete from continuous is the DIRECTION of a state: an eigenvalue that
        stands in the list once has one direction, an eigenvalue that stands twice has more directions
        than any list holds.  Which of the two holds is decided by the list.

    ============ E/R/R ============
      Rules (L5): the list of entries decides the eigenvalue and its multiplicity.
      Roles (L4): the eigenvalue (a place in the list), the state (a vector), the direction (the state
                  up to a factor).
      Elements  : rational entries; rational coordinates of a state at each step.
    P4: the list is finite; a state is a process in each coordinate.

    KNOWN: eigenvalues of a diagonal matrix; multiplicity; uncountability of a segment.
    NEW in this library: the separation of the three objects for QObservable and QState; the price of
    a code of states, which `spectral_dichotomy` takes as a premise.

    STATUS: 30 Qed, 0 Admitted, 0 axioms (the two theorems on all lists take excluded middle and
    extraction of a witness as premises)
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs List Lia Lqa Arith ZArith.
From ToS Require Import CauchyReal.
From ToS Require Import LinearAlgebra.
From ToS Require Import physics.InnerProductSpace.
From ToS Require Import physics.QState.
From ToS Require Import physics.QObservable.
From ToS Require Import ProcessTypes.
From ToS Require Import physics.SpectralDichotomy.
From ToS Require Import ShrinkingIntervals_ERR.
From ToS Require Import UnitIntervalUncountableGeneral.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import foundation.QuestionsAboutANumber.

Open Scope Q_scope.

(* ===================================================================== *)
(** ** Part I: states on a line                                           *)
(* ===================================================================== *)

Lemma nth_add : forall {n} (u v : QVec n) i, (i < n)%nat -> qv_nth (qv_add u v) i == qv_nth u i + qv_nth v i.
Proof.
  intros n u v i Hi. unfold qv_nth, qv_add. simpl. apply nth_map2_Qeq.
  - rewrite qv_length. exact Hi.
  - rewrite !qv_length. reflexivity.
Qed.

Lemma nth_scale : forall {n} (c : Q) (v : QVec n) i, (i < n)%nat -> qv_nth (qv_scale c v) i == c * qv_nth v i.
Proof.
  intros n c v i Hi. unfold qv_nth, qv_scale. simpl. apply nth_map_Qeq. rewrite qv_length. exact Hi.
Qed.

Lemma is_cauchy_ext : forall a b : nat -> Q, (forall n, a n == b n) -> is_cauchy a -> is_cauchy b.
Proof.
  intros a b H Ha eps Heps. destruct (Ha eps Heps) as [N HN]. exists N. intros m n Hm Hn.
  rewrite <- (H m), <- (H n). exact (HN m n Hm Hn).
Qed.

Lemma line_is_cauchy : forall {dim} (u v : QVec dim) (c : CauchySeq) i, (i < dim)%nat ->
  is_cauchy (fun k => qv_nth (qv_add u (qv_scale (cs_seq c k) v)) i).
Proof.
  intros dim u v c i Hi.
  apply (is_cauchy_ext (fun k => qv_nth u i + cs_seq c k * qv_nth v i)).
  - intros k. rewrite nth_add, nth_scale by exact Hi. reflexivity.
  - intros eps Heps.
    destruct (InnerProductSpace.cauchy_mul_is_cauchy (cs_seq c) (fun _ => qv_nth v i) (cs_cauchy c)
                (cs_cauchy (cauchy_const (qv_nth v i))) eps Heps) as [N HN].
    exists N. intros m n Hm Hn. specialize (HN m n Hm Hn). cbv beta in HN.
    setoid_replace (qv_nth u i + cs_seq c m * qv_nth v i - (qv_nth u i + cs_seq c n * qv_nth v i))
      with (cs_seq c m * qv_nth v i - cs_seq c n * qv_nth v i) by ring. exact HN.
Qed.

(** the state u + c v, for rational u, v and a number c *)
Definition on_line {dim} (u v : QVec dim) (c : CauchySeq) : QState dim :=
  mkQState dim (fun k => qv_add u (qv_scale (cs_seq c k) v)) (line_is_cauchy u v c).

Lemma on_line_coord : forall {dim} (u v : QVec dim) c i k, (i < dim)%nat ->
  qv_nth (state_at (on_line u v c) k) i == qv_nth u i + cs_seq c k * qv_nth v i.
Proof.
  intros dim u v c i k Hi. unfold on_line, state_at. simpl. rewrite nth_add, nth_scale by exact Hi. reflexivity.
Qed.

Lemma action_on_line : forall {dim} (A : QObservable dim) (u v : QVec dim) c i k, (i < dim)%nat ->
  qv_nth (obs_action_at A (on_line u v c) k) i ==
  qv_nth (obs_action_at A (const_state u) k) i + cs_seq c k * qv_nth (obs_action_at A (const_state v) k) i.
Proof.
  intros dim A u v c i k Hi. unfold obs_action_at. rewrite !mat_vec_mul_nth by exact Hi.
  unfold on_line, const_state, state_at. simpl. rewrite dot_product_add_r, dot_product_scale_r. reflexivity.
Qed.

Definition in_unit (c : nat -> Q) : Prop := forall k, 0 <= c k <= 1.

(** Two rational states at one eigenvalue carry the whole line between them. *)
Lemma the_line_stays_at_the_eigenvalue : forall {dim} (A : QObservable dim) (lambda : Q) (u v : QVec dim) c,
  in_unit (cs_seq c) ->
  is_eigenstate A (const_state u) lambda -> is_eigenstate A (const_state v) lambda ->
  is_eigenstate A (on_line u v c) lambda.
Proof.
  intros dim A lambda u v c Hc Hu Hv i Hi eps Heps.
  destruct (Hu i Hi (eps * (1 # 2)) ltac:(lra)) as [N1 H1].
  destruct (Hv i Hi (eps * (1 # 2)) ltac:(lra)) as [N2 H2].
  exists (Nat.max N1 N2). intros k Hk. specialize (H1 k ltac:(lia)). specialize (H2 k ltac:(lia)).
  rewrite action_on_line, on_line_coord by exact Hi.
  unfold const_state in H1, H2. unfold state_at in H1, H2. cbn [qs_seq] in H1, H2.
  fold (const_state u) in H1. fold (const_state v) in H2.
  set (a := qv_nth (obs_action_at A (const_state u) k) i) in *.
  set (b := qv_nth (obs_action_at A (const_state v) k) i) in *.
  set (x := qv_nth u i) in *. set (y := qv_nth v i) in *. clearbody a b x y.
  destruct (Hc k) as [C0 C1]. set (t := cs_seq c k) in *. clearbody t.
  setoid_replace (a + t * b - lambda * (x + t * y)) with ((a - lambda * x) + t * (b - lambda * y)) by ring.
  eapply Qle_lt_trans; [ apply Qabs_triangle | ]. rewrite Qabs_Qmult, (Qabs_pos t C0).
  assert (H3 : t * Qabs (b - lambda * y) <= 1 * Qabs (b - lambda * y))
    by (apply Qmult_le_compat_r; [ exact C1 | apply Qabs_nonneg ]).
  lra.
Qed.

(* ===================================================================== *)
(** ** Part II: no list holds the states of a line                        *)
(* ===================================================================== *)

Definition clamp (x : Q) : Q := if Qlt_le_dec x 0 then 0 else if Qlt_le_dec 1 x then 1 else x.

Lemma clamp_unit : forall x, 0 <= clamp x <= 1.
Proof. intros x. unfold clamp. destruct (Qlt_le_dec x 0); [ lra | destruct (Qlt_le_dec 1 x); lra ]. Qed.

Lemma clamp_near : forall x y, Qabs (clamp x - clamp y) <= Qabs (x - y).
Proof.
  intros x y. apply Qabs_Qle_condition. pose proof (Qle_Qabs (x - y)) as A.
  pose proof (Qle_Qabs (- (x - y))) as B. rewrite Qabs_opp in B.
  unfold clamp. destruct (Qlt_le_dec x 0); destruct (Qlt_le_dec y 0);
    destruct (Qlt_le_dec 1 x); destruct (Qlt_le_dec 1 y); split; lra.
Qed.

Lemma clamp_id : forall x, 0 <= x <= 1 -> clamp x == x.
Proof. intros x H. unfold clamp. destruct (Qlt_le_dec x 0); [ lra | destruct (Qlt_le_dec 1 x); lra ]. Qed.

Lemma zpos_of_nat : forall n, (0 < n)%nat -> Z.pos (Pos.of_nat n) = Z.of_nat n.
Proof. intros n H. rewrite <- positive_nat_Z, Nat2Pos.id by lia. reflexivity. Qed.

Section ALine.

Variable dim : nat.
Variables u v : QVec dim.
Variable i : nat.
Hypothesis Hi : (i < dim)%nat.
Hypothesis Hv : ~ qv_nth v i == 0.

(** the share of a state on the line, read off coordinate i *)
Definition share (s : QState dim) (k : nat) : Q :=
  clamp ((qv_nth (state_at s k) i - qv_nth u i) * / qv_nth v i).

Lemma share_unit : forall s, in_unit (share s).
Proof. intros s k. apply clamp_unit. Qed.

Lemma share_near : forall s a b,
  Qabs (share s a - share s b) <= Qabs (qv_nth (state_at s a) i - qv_nth (state_at s b) i) * Qabs (/ qv_nth v i).
Proof.
  intros s a b. eapply Qle_trans; [ apply clamp_near | ]. rewrite <- Qabs_Qmult. apply Qle_lteq. right.
  apply Qabs_wd. ring.
Qed.

(** a state of the line at share c, listed as s, has share c *)
Lemma on_line_listed : forall (c : CauchySeq) (s : QState dim), in_unit (cs_seq c) ->
  state_equiv (on_line u v c) s -> ~ not_equiv (cs_seq c) (share s).
Proof.
  intros c s Hc Hs [eps [Heps Hfar]].
  assert (Hav : 0 < Qabs (/ qv_nth v i)).
  { assert (H0 : ~ / qv_nth v i == 0).
    { intros E. apply Hv. rewrite <- (Qinv_involutive (qv_nth v i)), E. reflexivity. }
    pose proof (Qabs_nonneg (/ qv_nth v i)) as Hn. apply Qle_lteq in Hn. destruct Hn as [Hn | Hn]; [ exact Hn | ].
    exfalso. apply H0. symmetry in Hn. pose proof (Qle_Qabs (/ qv_nth v i)) as A.
    pose proof (Qle_Qabs (- / qv_nth v i)) as B. rewrite Qabs_opp in B. lra. }
  set (w := Qabs (/ qv_nth v i)) in *.
  destruct (Hs i Hi (eps * / w)) as [N HN].
  { apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; exact Hav ]. }
  destruct (Hfar N) as [m [Hm Hge]]. specialize (HN m ltac:(lia)).
  rewrite on_line_coord in HN by exact Hi.
  assert (H1 : Qabs (cs_seq c m - share s m) <= Qabs (qv_nth u i + cs_seq c m * qv_nth v i - qv_nth (state_at s m) i) * w).
  { unfold share, w. rewrite <- (clamp_id (cs_seq c m) (Hc m)) at 1.
    eapply Qle_trans; [ apply clamp_near | ]. rewrite <- Qabs_Qmult. apply Qle_lteq. right.
    apply Qabs_wd. field. exact Hv. }
  assert (H2 : Qabs (qv_nth u i + cs_seq c m * qv_nth v i - qv_nth (state_at s m) i) * w < eps * / w * w)
    by (apply Qmult_lt_r; [ exact Hav | exact HN ]).
  assert (H3 : eps * / w * w == eps) by (field; intros E; rewrite E in Hav; exact (Qlt_irrefl 0 Hav)).
  rewrite H3 in H2. lra.
Qed.

(** the number M with 1/|v_i| <= M *)
Lemma a_whole_bound : exists M : nat, (0 < M)%nat /\ Qabs (/ qv_nth v i) <= inject_Z (Z.of_nat M).
Proof.
  destruct (Qabs (/ qv_nth v i)) as [p q]. exists (S (Z.to_nat p)). split; [ lia | ].
  unfold Qle, inject_Z. simpl Qnum. simpl Qden. nia.
Qed.

(** A list of states whose coordinate i comes with its rate misses a state of the line. *)
Theorem a_rated_list_misses_the_line : forall (f : nat -> QState dim) (mu : nat -> nat -> nat),
  (forall n, modulus_for (fun k => qv_nth (state_at (f n) k) i) (mu n)) ->
  exists c : CauchySeq, in_unit (cs_seq c) /\ forall n, ~ state_equiv (on_line u v c) (f n).
Proof.
  intros f mu Hmu. destruct a_whole_bound as [M [HM HMv]].
  destruct (unit_interval_uncountable_modulated (fun n => share (f n)) (fun n k => mu n (k * M)%nat)) as [D [HD [HU HN]]].
  - intros n. split; [ | exact (share_unit (f n)) ].
    intros k a b Hk Ha Hb. eapply Qle_trans; [ apply share_near | ].
    pose proof (Hmu n (k * M)%nat a b ltac:(nia) Ha Hb) as H. cbv beta in H.
    apply Qle_trans with ((1 # Pos.of_nat (k * M)) * inject_Z (Z.of_nat M)).
    + apply Qmult_le_compat_nonneg; split; try apply Qabs_nonneg; assumption.
    + unfold Qle, Qmult, inject_Z. cbn [Qnum Qden].
      rewrite Pos.mul_1_r, (zpos_of_nat (k * M)) by nia. rewrite (zpos_of_nat k) by lia.
      rewrite Nat2Z.inj_mul, !Z.mul_1_l, Z.mul_comm. apply Z.le_refl.
  - assert (HD' : is_cauchy D).
    { intros eps Heps. destruct (HD eps Heps) as [N H]. exists (S N). intros m n Hm Hn. apply H; lia. }
    exists (mkCauchy D HD'). split; [ exact HU | ]. intros n Hs.
    exact (on_line_listed (mkCauchy D HD') (f n) HU Hs (HN n)).
Qed.

(** Any list whatever, with excluded middle and definite description taken as premises. *)
Theorem every_list_misses_the_line :
  (forall P : Prop, P \/ ~ P) ->
  (forall (T : Type) (P : T -> Prop), (exists! x, P x) -> {x : T | P x}) ->
  forall f : nat -> QState dim,
  exists c : CauchySeq, in_unit (cs_seq c) /\ forall n, ~ state_equiv (on_line u v c) (f n).
Proof.
  intros EM DD f.
  destruct (unit_interval_uncountable_general_definite EM DD (fun n => share (f n))) as [D [HD [HU HN]]].
  - intros n. split; [ | exact (share_unit (f n)) ].
    intros eps Heps. destruct a_whole_bound as [M [HM HMv]].
    assert (HMq : 0 < inject_Z (Z.of_nat M)) by (unfold Qlt, inject_Z; simpl; lia).
    destruct (qs_cauchy dim (f n) i Hi (eps * / inject_Z (Z.of_nat M))) as [N H].
    { apply Qmult_lt_0_compat; [ exact Heps | apply Qinv_lt_0_compat; exact HMq ]. }
    exists N. intros a b Ha Hb. specialize (H a b ltac:(lia) ltac:(lia)).
    eapply Qle_lt_trans; [ apply share_near | ].
    unfold state_at. set (r := Qabs (qv_nth (qs_seq dim (f n) a) i - qv_nth (qs_seq dim (f n) b) i)) in *.
    assert (Hr : 0 <= r) by apply Qabs_nonneg.
    apply Qle_lt_trans with (r * inject_Z (Z.of_nat M)).
    + rewrite (Qmult_comm r), (Qmult_comm r). apply Qmult_le_compat_r; assumption.
    + apply Qlt_le_trans with (eps * / inject_Z (Z.of_nat M) * inject_Z (Z.of_nat M)).
      * apply Qmult_lt_r; assumption.
      * apply Qle_lteq. right. field. intros E. rewrite E in HMq. exact (Qlt_irrefl 0 HMq).
  - assert (HD' : is_cauchy D).
    { intros eps Heps. destruct (HD eps Heps) as [N H]. exists (S N). intros m n Hm Hn. apply H; lia. }
    exists (mkCauchy D HD'). split; [ exact HU | ]. intros n Hs.
    exact (on_line_listed (mkCauchy D HD') (f n) HU Hs (HN n)).
Qed.

End ALine.

(** `is_eigenstate` holds of the zero state at every lambda: the collection of states at one eigenvalue
    is a collection of vectors, not of directions. *)
Lemma zero_is_an_eigenstate : forall dim (A : QObservable dim) (lambda : Q),
  is_eigenstate A (const_state (qv_zero dim)) lambda.
Proof.
  intros dim A lambda j Hj eps Heps. exists O. intros k _.
  assert (E : qv_nth (obs_action_at A (const_state (qv_zero dim)) k) j
              - lambda * qv_nth (state_at (const_state (qv_zero dim)) k) j == 0).
  { unfold obs_action_at. rewrite mat_vec_mul_nth by exact Hj.
    unfold const_state, state_at. cbn [qs_seq]. rewrite dot_product_zero_right, (qv_zero_nth dim j) by exact Hj. ring. }
  rewrite E. exact Heps.
Qed.

(** The collection of states at one eigenvalue is not a list: the multiples of one nonzero rational
    state already are not. *)
Theorem the_states_at_an_eigenvalue_are_not_a_list :
  forall dim (A : QObservable dim) (lambda : Q) (v : QVec dim) (i : nat),
    (i < dim)%nat -> ~ qv_nth v i == 0 -> is_eigenstate A (const_state v) lambda ->
    forall (f : nat -> QState dim) (mu : nat -> nat -> nat),
      (forall n, modulus_for (fun k => qv_nth (state_at (f n) k) i) (mu n)) ->
      exists s, is_eigenstate A s lambda /\ forall n, ~ state_equiv s (f n).
Proof.
  intros dim A lambda v i Hi Hv He f mu Hmu.
  destruct (a_rated_list_misses_the_line dim (qv_zero dim) v i Hi Hv f mu Hmu) as [c [Hc H]].
  exists (on_line (qv_zero dim) v c). split; [ | exact H ].
  apply the_line_stays_at_the_eigenvalue; [ exact Hc | apply zero_is_an_eigenstate | exact He ].
Qed.

(** `spectral_dichotomy` has two sides, "enumerable" and "with a perfect part".  Under the two logical
    assumptions on which it rests (taken here as premises) the first side is empty at every eigenvalue
    with a nonzero rational state, for every code that tells the states apart. *)
Theorem the_enumerable_side_is_empty :
  (forall P : Prop, P \/ ~ P) ->
  (forall (T : Type) (P : T -> Prop), (exists x, P x) -> {x : T | P x}) ->
  forall dim (code : QState dim -> BinProcess),
    (forall s t, bp_eq (code s) (code t) -> state_equiv s t) ->
  forall (A : QObservable dim) (lambda : Q) (v : QVec dim) (i : nat),
    (i < dim)%nat -> ~ qv_nth v i == 0 -> is_eigenstate A (const_state v) lambda ->
    ~ is_enumerable (eigenspace dim code A lambda).
Proof.
  intros EM W dim code Hinj A lambda v i Hi Hv He [f Hf].
  assert (D : forall P : Prop, {P} + {~ P}).
  { intros P. destruct (W bool (fun b => if b then P else ~ P)) as [b Hb].
    - destruct (EM P) as [H | H]; [ exists true | exists false ]; exact H.
    - destruct b; [ left | right ]; exact Hb. }
  set (listed := fun n => match D (exists s, bp_eq (f n) (code s)) with
                          | left H => proj1_sig (W _ _ H)
                          | right _ => const_state v
                          end).
  destruct (every_list_misses_the_line dim (qv_zero dim) v i Hi Hv EM
              (fun T P H => W T P (match H with ex_intro _ x (conj Hx _) => ex_intro _ x Hx end)) listed)
    as [c [Hc H]].
  assert (Hs : is_eigenstate A (on_line (qv_zero dim) v c) lambda).
  { apply the_line_stays_at_the_eigenvalue; [ exact Hc | apply zero_is_an_eigenstate | exact He ]. }
  destruct (Hf (code (on_line (qv_zero dim) v c))) as [n Hn].
  { exists (on_line (qv_zero dim) v c). split; [ exact Hs | apply bp_eq_refl ]. }
  apply (H n). unfold listed. destruct (D (exists s, bp_eq (f n) (code s))) as [K | K].
  - destruct (W _ _ K) as [t Ht]. simpl. apply Hinj. exact (bp_eq_trans _ _ _ (bp_eq_sym _ _ Hn) Ht).
  - exfalso. apply K. exists (on_line (qv_zero dim) v c). exact Hn.
Qed.

(* ===================================================================== *)
(** ** Part III: the eigenvalues of a diagonal observable are its list    *)
(* ===================================================================== *)

Lemma diag_action : forall {dim} (e : QVec dim) (s : QState dim) i k, (i < dim)%nat ->
  qv_nth (obs_action_at (diag_observable e) s k) i == qv_nth e i * qv_nth (state_at s k) i.
Proof.
  intros dim e s i k Hi. unfold obs_action_at. rewrite mat_vec_mul_nth by exact Hi.
  unfold obs_at, diag_observable. simpl. unfold mat_row, diag_mat. simpl.
  rewrite (nth_indep _ (qv_zero dim) (qv_scale (qv_nth e 0) (basis_vec dim 0)))
    by (rewrite length_map, length_seq; exact Hi).
  rewrite (map_nth (fun j => qv_scale (qv_nth e j) (basis_vec dim j)) (seq 0 dim) 0%nat i), seq_nth by exact Hi.
  simpl. rewrite dot_product_scale_l, dot_basis_extracts by exact Hi. reflexivity.
Qed.

Definition vanishes {dim} (s : QState dim) (i : nat) : Prop :=
  forall eps, 0 < eps -> exists N, forall k, (N <= k)%nat -> Qabs (qv_nth (state_at s k) i) < eps.

Lemma off_the_eigenvalue_vanishes : forall {dim} (e : QVec dim) (s : QState dim) lambda i, (i < dim)%nat ->
  is_eigenstate (diag_observable e) s lambda -> ~ qv_nth e i == lambda -> vanishes s i.
Proof.
  intros dim e s lambda i Hi He Hne eps Heps.
  set (d := qv_nth e i - lambda).
  assert (Hd : ~ d == 0) by (intros E; apply Hne; unfold d in E; lra).
  assert (Had : 0 < Qabs d).
  { pose proof (Qabs_nonneg d) as Hn. apply Qle_lteq in Hn. destruct Hn as [Hn | Hn]; [ exact Hn | ].
    exfalso. apply Hd. pose proof (Qle_Qabs d) as A. pose proof (Qle_Qabs (- d)) as B. rewrite Qabs_opp in B. lra. }
  destruct (He i Hi (eps * Qabs d)) as [N HN]; [ apply Qmult_lt_0_compat; assumption | ].
  exists N. intros k Hk. specialize (HN k Hk). rewrite diag_action in HN by exact Hi.
  setoid_replace (qv_nth e i * qv_nth (state_at s k) i - lambda * qv_nth (state_at s k) i)
    with (qv_nth (state_at s k) i * d) in HN by (unfold d; ring).
  rewrite Qabs_Qmult in HN. apply (Qmult_lt_r _ _ (Qabs d) Had). exact HN.
Qed.

Lemma an_entry_or_none : forall {dim} (e : QVec dim) (lambda : Q),
  {j : nat | (j < dim)%nat /\ qv_nth e j == lambda} + {forall j, (j < dim)%nat -> ~ qv_nth e j == lambda}.
Proof.
  intros dim e lambda.
  assert (H : forall m, (m <= dim)%nat ->
    {j : nat | (j < m)%nat /\ qv_nth e j == lambda} + {forall j, (j < m)%nat -> ~ qv_nth e j == lambda}).
  { induction m as [ | m IH ]; intros Hm.
    - right. intros j Hj. lia.
    - destruct (IH ltac:(lia)) as [[j [Hj E]] | Hno].
      + left. exists j. split; [ lia | exact E ].
      + destruct (Qeq_dec (qv_nth e m) lambda) as [E | E].
        * left. exists m. split; [ lia | exact E ].
        * right. intros j Hj. destruct (Nat.eq_dec j m) as [-> | Hjm]; [ exact E | apply Hno; lia ]. }
  exact (H dim (Nat.le_refl dim)).
Qed.

(** An eigenvalue with a state that does not vanish is an entry of the list, and the list is searched
    to the end. *)
Theorem the_eigenvalues_are_the_list : forall {dim} (e : QVec dim) (lambda : Q),
  (exists s, is_eigenstate (diag_observable e) s lambda /\ ~ (forall i, (i < dim)%nat -> vanishes s i)) <->
  (exists j, (j < dim)%nat /\ qv_nth e j == lambda).
Proof.
  intros dim e lambda. split.
  - intros [s [He Hs]]. destruct (an_entry_or_none e lambda) as [[j Hj] | Hno]; [ exists j; exact Hj | ].
    exfalso. apply Hs. intros i Hi. exact (off_the_eigenvalue_vanishes e s lambda i Hi He (Hno i Hi)).
  - intros [j [Hj E]]. exists (basis_state dim j). split.
    + intros i Hi eps Heps. destruct (diag_eigenstate e j Hj i Hi eps Heps) as [N HN].
      exists N. intros k Hk. specialize (HN k Hk). rewrite <- E. exact HN.
    + intros H. destruct (H j Hj 1 ltac:(lra)) as [N HN]. specialize (HN N (Nat.le_refl N)).
      rewrite basis_state_at, basis_vec_same in HN by exact Hj. exact (Qlt_irrefl 1 HN).
Qed.

(* ===================================================================== *)
(** ** Part IV: one direction or a continuum of directions                *)
(* ===================================================================== *)

(** Whether the entry j stands in the list once is decided. *)
Theorem once_or_again : forall {dim} (e : QVec dim) (j : nat),
  {i : nat | (i < dim)%nat /\ i <> j /\ qv_nth e i == qv_nth e j} +
  {forall i, (i < dim)%nat -> i <> j -> ~ qv_nth e i == qv_nth e j}.
Proof.
  intros dim e j.
  assert (H : forall m, (m <= dim)%nat ->
    {i : nat | (i < m)%nat /\ i <> j /\ qv_nth e i == qv_nth e j} +
    {forall i, (i < m)%nat -> i <> j -> ~ qv_nth e i == qv_nth e j}).
  { induction m as [ | m IH ]; intros Hm.
    - right. intros i Hi. lia.
    - destruct (IH ltac:(lia)) as [[i [Hi [Hij E]]] | Hno].
      + left. exists i. split; [ lia | split; assumption ].
      + destruct (Nat.eq_dec m j) as [Hmj | Hmj].
        * right. intros i Hi Hij. apply Hno; [ lia | exact Hij ].
        * destruct (Qeq_dec (qv_nth e m) (qv_nth e j)) as [E | E].
          -- left. exists m. split; [ lia | split; assumption ].
          -- right. intros i Hi Hij. destruct (Nat.eq_dec i m) as [-> | Him]; [ exact E | apply Hno; [ lia | exact Hij ] ]. }
  exact (H dim (Nat.le_refl dim)).
Qed.

(** An entry that stands once has one direction: every state at it is a multiple of the basis state. *)
Theorem one_direction : forall {dim} (e : QVec dim) (j : nat),
  (forall i, (i < dim)%nat -> i <> j -> ~ qv_nth e i == qv_nth e j) ->
  forall s, is_eigenstate (diag_observable e) s (qv_nth e j) ->
  forall i, (i < dim)%nat -> i <> j -> vanishes s i.
Proof.
  intros dim e j H s Hs i Hi Hij. exact (off_the_eigenvalue_vanishes e s _ i Hi Hs (H i Hi Hij)).
Qed.

(** Two states with coordinate j equal to 1 and one direction are one state: the coordinate j = 1
    chooses one state in each direction. *)
Definition normed_at {dim} (s : QState dim) (j : nat) : Prop := forall k, qv_nth (state_at s k) j == 1.

Lemma normed_direction_is_a_state : forall {dim} (s t : QState dim) j, normed_at s j -> normed_at t j ->
  (forall i, (i < dim)%nat -> forall eps, 0 < eps -> exists N, forall k, (N <= k)%nat ->
     Qabs (qv_nth (state_at s k) i * qv_nth (state_at t k) j - qv_nth (state_at t k) i * qv_nth (state_at s k) j) < eps) ->
  state_equiv s t.
Proof.
  intros dim s t j Hs Ht H i Hi eps Heps. destruct (H i Hi eps Heps) as [N HN]. exists N. intros k Hk.
  specialize (HN k Hk). rewrite (Hs k), (Ht k) in HN.
  setoid_replace (qv_nth (state_at s k) i - qv_nth (state_at t k) i)
    with (qv_nth (state_at s k) i * 1 - qv_nth (state_at t k) i * 1) by ring. exact HN.
Qed.

(** An entry that stands twice has more directions than any list with rates. *)
Theorem more_directions_than_a_list : forall {dim} (e : QVec dim) (i j : nat),
  (i < dim)%nat -> (j < dim)%nat -> i <> j -> qv_nth e i == qv_nth e j ->
  forall (f : nat -> QState dim) (mu : nat -> nat -> nat),
    (forall n, modulus_for (fun k => qv_nth (state_at (f n) k) i) (mu n)) ->
    exists s, is_eigenstate (diag_observable e) s (qv_nth e j) /\ normed_at s j /\
              forall n, ~ state_equiv s (f n).
Proof.
  intros dim e i j Hi Hj Hij E f mu Hmu.
  assert (Hv : ~ qv_nth (basis_vec dim i) i == 0) by (rewrite basis_vec_same by exact Hi; lra).
  destruct (a_rated_list_misses_the_line dim (basis_vec dim j) (basis_vec dim i) i Hi Hv f mu Hmu) as [c [Hc H]].
  exists (on_line (basis_vec dim j) (basis_vec dim i) c). split; [ | split; [ | exact H ] ].
  - apply the_line_stays_at_the_eigenvalue; [ exact Hc | exact (diag_eigenstate e j Hj) | ].
    intros l Hl eps Heps. destruct (diag_eigenstate e i Hi l Hl eps Heps) as [N HN].
    exists N. intros k Hk. specialize (HN k Hk). rewrite <- E. exact HN.
  - intros k. rewrite on_line_coord by exact Hj. rewrite basis_vec_same by exact Hj.
    rewrite (basis_vec_diff dim j i Hj (fun K => Hij (eq_sym K))). ring.
Qed.

(** The dichotomy that the finite list decides. *)
Theorem the_dichotomy_of_directions : forall {dim} (e : QVec dim) (j : nat), (j < dim)%nat ->
  (forall s, is_eigenstate (diag_observable e) s (qv_nth e j) ->
     forall i, (i < dim)%nat -> i <> j -> vanishes s i) \/
  (exists i, (i < dim)%nat /\ i <> j /\
     forall (f : nat -> QState dim) (mu : nat -> nat -> nat),
       (forall n, modulus_for (fun k => qv_nth (state_at (f n) k) i) (mu n)) ->
       exists s, is_eigenstate (diag_observable e) s (qv_nth e j) /\ normed_at s j /\
                 forall n, ~ state_equiv s (f n)).
Proof.
  intros dim e j Hj. destruct (once_or_again e j) as [[i [Hi [Hij E]]] | H].
  - right. exists i. split; [ exact Hi | split; [ exact Hij | ] ].
    intros f mu Hmu. exact (more_directions_than_a_list e i j Hi Hj Hij E f mu Hmu).
  - left. exact (one_direction e j H).
Qed.

(* ===================================================================== *)
(** ** Part V: the price of a code of states                              *)
(* ===================================================================== *)

(** `spectral_dichotomy` takes a code of states by yes/no processes that respects and tells apart the
    states.  Such a code is a question about a number at every place. *)
Theorem a_code_of_states_costs_WLPO : forall dim, (0 < dim)%nat ->
  forall code : QState dim -> nat -> bool,
  (forall s t, state_equiv s t -> forall n, code s n = code t n) ->
  (forall s t, (forall n, code s n = code t n) -> state_equiv s t) ->
  (~ ~ WLPO) /\ (MP -> WLPO).
Proof.
  intros dim Hd code Hext Hinj.
  apply (a_code_of_numbers_costs_WLPO (fun a => code (on_line (qv_zero dim) (basis_vec dim 0) a))).
  - intros a b Hab. apply Hext. intros i Hi eps Heps. destruct (Hab eps Heps) as [N HN]. exists N. intros k Hk.
    specialize (HN k Hk). rewrite !on_line_coord, (qv_zero_nth dim i) by exact Hi.
    destruct (Nat.eq_dec i 0) as [-> | Hne].
    + rewrite basis_vec_same by exact Hd.
      setoid_replace (0 + cs_seq a k * 1 - (0 + cs_seq b k * 1)) with (cs_seq a k - cs_seq b k) by ring. exact HN.
    + rewrite basis_vec_diff by assumption.
      setoid_replace (0 + cs_seq a k * 0 - (0 + cs_seq b k * 0)) with 0 by ring. exact Heps.
  - intros a b H eps Heps. destruct (Hinj _ _ H O Hd eps Heps) as [N HN]. exists N. intros k Hk.
    specialize (HN k Hk). rewrite !on_line_coord, (qv_zero_nth dim 0), basis_vec_same in HN by exact Hd.
    setoid_replace (cs_seq a k - cs_seq b k) with (0 + cs_seq a k * 1 - (0 + cs_seq b k * 1)) by ring. exact HN.
Qed.
