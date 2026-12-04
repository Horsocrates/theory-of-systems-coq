(** * ProcessMeasureWeakKonig.v — Positive Measure of Segments, Self-Similar
      Singular-Cover Amplification, and Constructive/Classical Equivalence with
      Weak König's Lemma (Sub-Package P2.3c: Direction VI-B; Chapters VI.1, VI.2, X.6)

    Theory of Systems — Verified Mathematics Volume (Package 3, Sub-Package P2.3c)

    Elements: rational intervals [a, b] in Q * Q, finite unordered covers,
              countable stage covers (lo, hi : nat -> Q), decidable binary trees
              T : list bool -> bool on 2^(<N), binary streams f : BinProcess,
              and Cauchy point-processes x : RealProcess.
    Roles:    total_len l as finite cover budget; Cantor pairing composition
              compose_lo / compose_hi as self-similar singular-cover amplifier;
              tree_measure T n = |{u in {0,1}^n : T u = true}| / 2^n as surviving
              dyadic mass; Measure_Fan_Neg / WWKL / WKL as reverse-mathematical
              calibrators of positive Lebesgue measure; LeftmostPrefix as
              deterministic L5 branch selector avoiding arbitrary choice.
    Rules:    1. Part I (Unordered Overlapping Finite Cover Subadditivity, 0 axioms):
                 Any finite list l of rational intervals (unordered, overlapping)
                 covering (c, d) cap Q has total_len l >= d - c
                 (finite_cover_length_lower_bound), extending
                 ProcessMeasureIntervals.chain_cover_lower_bound from disjoint
                 sorted chains to arbitrary finite families and yielding an
                 immediate 0-axiom bridge from countable Heine-Borel compactness
                 to ~ null_set (segment_points c d) (hb_open_implies_segment_not_null).
              2. Part II (Self-Similar Cantor Amplification, 0 axioms):
                 If segment_points c d (or coded_segment c d) admits even ONE
                 countable cover of bound r * (d - c) with r < 1, iterating that
                 cover inside itself via Cantor pairing scales total length as
                 r^m -> 0 and collapses the whole segment to null_set
                 (short_cover_amplifies_to_null_segment,
                 segment_not_null_iff_non_singular_cover). Thus outer covering
                 measure on intervals has an exact 0-or-(d-c) dichotomy!
              3. Part III (Binary Tree Measure Conservation & Singular Trees, 0 axioms):
                 On any decidable binary tree T, exact dyadic mass conservation
                 holds at every depth N:
                   dyadic_weight_sum (min_dead_words T N) + tree_measure T N == 1
                 (tree_dead_plus_surviving_eq_1). Hence any singular fat tree T
                 (surviving measure >= delta > 0 with every stream hitting T = false,
                 as in Kleene-Kucera-Zaslavsky recursive counterexamples) induces
                 null_set (coded_segment c d) (singular_tree_yields_null_coded_segment),
                 formally proving why ProcessNullCovers.v line 40 cannot have an
                 unconditional RUSS-valid proof without a fan/compactness principle.
              4. Part IV (Reverse-Mathematical Calibrations & Choice-Free Classical
                 Proof, 0 axioms with explicit logical premises):
                 - Purely constructive biconditional (0 axioms):
                     Measure_Fan_Neg <-> (forall c < d, ~ null_set (coded_segment c d))
                   (measure_fan_iff_coded_segment_not_null),
                 - Constructive chain (0 axioms):
                     WKL -> WWKL -> Measure_Fan_Neg
                         -> (forall c < d, ~ null_set (segment_points c d))
                        <-> NonSingularCoverOn segment_points,
                 - Yu-Simpson / Excluded-Middle equivalences (0 choice!):
                     L3_statement -> (WWKL <-> forall c < d, ~ null_set (coded_segment c d))
                   and under binary representability BinRep:
                     L3_statement -> BinRep ->
                       (WWKL <-> forall c < d, ~ null_set (segment_points c d)),
                 - Choice-free classical proof (EM + UC_bool, 0 L4_witness, 0 DC):
                     L3_statement -> UC_bool -> WKL
                   and hence ~ null_set (segment_points c d) for all c < d
                   (em_uc_bool_segment_not_null, dd_implies_uc_bool), completing
                   the measure-cardinality triad of Chapter VI.2 and linking it
                   to ChoicePriceMap.v in Chapter X.6.
    P4 Ontology: Measure zero and positive measure are rules about stage-by-stage
              covering processes, never functions on a completed powerset P(R).
              Where Vitali / Banach-Tarski require arbitrary choice over
              uncountable equivalence classes (forbidden as a completed graph),
              positive measure of [c, d] needs NO arbitrary choice at all: the
              tree order false < true (L5) uniquely fixes the leftmost infinite
              branch at every finite stage.
    NOT claimed:
              - An unconditional 0-axiom proof of ~ null_set (segment_points 0 1)
                without WKL / WWKL / Measure_Fan_Neg / EM+UC_bool (impossible by
                Part III's singular_tree_yields_null_coded_segment, since RUSS
                models satisfy CIC while admitting Kleene-Kucera singular trees).
              - Caratheodory outer-measure sigma-algebra on arbitrary subsets.

    STATUS: 100 Qed, 0 Defined, 0 Admitted, 0 axioms (Closed under the global context)
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qring Qfield Qabs Setoid Morphisms ZArith PArith.Pnat Lia Lqa List Bool PeanoNat.
Import ListNotations.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessMCT.
From ToS Require Import ProcessTypes.
From ToS Require Import process.ProcessBinReal.
From ToS Require Import process.ProcessSignedBinary.
From ToS Require Import process.ProcessRationalsNull.
From ToS Require Import process.ProcessCantorMeasure.
From ToS Require Import process.ProcessNullCovers.
From ToS Require Import process.ProcessMeasureIntervals.
From ToS Require analysis.LebesgueMeasure.

Open Scope Q_scope.

Module LM := ToS.analysis.LebesgueMeasure.
Ltac qring := first [ lra | nra | ring ].

(* ===================================================================== *)
(*  PART I: UNORDERED OVERLAPPING FINITE COVERS & LENGTH SUBADDITIVITY   *)
(* ===================================================================== *)

Definition valid_segs (l : list (Q * Q)) : Prop :=
  Forall (fun p => fst p <= snd p) l.

Definition covers_open_rationals (l : list (Q * Q)) (c d : Q) : Prop :=
  forall q : Q, c < q -> q < d ->
    exists p : Q * Q, In p l /\ fst p <= q /\ q <= snd p.

Lemma total_len_nonneg : forall l : list (Q * Q),
  valid_segs l -> 0 <= total_len l.
Proof.
  intros l Hl. induction Hl as [| [a b] r Hab Hr IH]; cbn [total_len fold_right fst snd] in *.
  - lra.
  - fold (total_len r). lra.
Qed.

Lemma total_len_app : forall l1 l2 : list (Q * Q),
  total_len (l1 ++ l2) == total_len l1 + total_len l2.
Proof.
  induction l1 as [| p r IH]; intro l2.
  - change ([] ++ l2) with l2. change (total_len []) with 0. qring.
  - change ((p :: r) ++ l2) with (p :: (r ++ l2)).
    change (total_len (p :: (r ++ l2))) with ((snd p - fst p) + total_len (r ++ l2)).
    change (total_len (p :: r)) with ((snd p - fst p) + total_len r).
    rewrite IH. qring.
Qed.

Definition q_min (x y : Q) : Q := if Qlt_le_dec x y then x else y.
Definition q_max (x y : Q) : Q := if Qlt_le_dec x y then y else x.

Lemma qmin_le_compat : forall x y u : Q, x <= y -> q_min x u <= q_min y u.
Proof.
  intros x y u Hxy. unfold q_min.
  destruct (Qlt_le_dec x u); destruct (Qlt_le_dec y u); lra.
Qed.

Lemma qmax_le_compat : forall x y v : Q, x <= y -> q_max x v <= q_max y v.
Proof.
  intros x y v Hxy. unfold q_max.
  destruct (Qlt_le_dec x v); destruct (Qlt_le_dec y v); lra.
Qed.

Lemma clamp_interval_props : forall a b c d : Q,
  a <= b -> c < d ->
  let u := q_max c (q_min d a) in
  let v := q_max c (q_min d b) in
  c <= u /\ u <= v /\ v <= d /\ v - u <= b - a.
Proof.
  intros a b c d Hab Hcd u v. unfold u, v, q_max, q_min.
  destruct (Qlt_le_dec d a); destruct (Qlt_le_dec d b);
  repeat match goal with |- context [if Qlt_le_dec ?x ?y then _ else _] => destruct (Qlt_le_dec x y) end;
  repeat split; lra.
Qed.

Lemma split_piece_len_le : forall x y u v : Q,
  x <= y -> u <= v ->
  (q_min y u - q_min x u) + (q_max y v - q_max x v) <= y - x.
Proof.
  intros x y u v Hxy Huv. unfold q_min, q_max.
  destruct (Qlt_le_dec y u); destruct (Qlt_le_dec x u);
  destruct (Qlt_le_dec y v); destruct (Qlt_le_dec x v); lra.
Qed.

Definition clip_left (u : Q) (l : list (Q * Q)) : list (Q * Q) :=
  map (fun p => (q_min (fst p) u, q_min (snd p) u)) l.

Definition clip_right (v : Q) (l : list (Q * Q)) : list (Q * Q) :=
  map (fun p => (q_max (fst p) v, q_max (snd p) v)) l.

Lemma clip_left_valid : forall u l, valid_segs l -> valid_segs (clip_left u l).
Proof.
  intros u l Hl. induction Hl as [| [x y] r Hxy Hr IH]; constructor; simpl in *.
  - apply qmin_le_compat; exact Hxy.
  - exact IH.
Qed.

Lemma clip_right_valid : forall v l, valid_segs l -> valid_segs (clip_right v l).
Proof.
  intros v l Hl. induction Hl as [| [x y] r Hxy Hr IH]; constructor; simpl in *.
  - apply qmax_le_compat; exact Hxy.
  - exact IH.
Qed.

Lemma clip_left_right_len_sum : forall u v (l : list (Q * Q)),
  u <= v -> valid_segs l ->
  total_len (clip_left u l) + total_len (clip_right v l) <= total_len l.
Proof.
  intros u v l Huv Hl.
  induction Hl as [| [x y] r Hxy Hr IH]; cbn [clip_left clip_right map total_len fold_right fst snd] in *.
  - lra.
  - fold (clip_left u r) (clip_right v r).
    fold (total_len (clip_left u r)) (total_len (clip_right v r)) (total_len r).
    pose proof (split_piece_len_le x y u v Hxy Huv) as Hsp.
    lra.
Qed.

(** ★ GENERAL FINITE COVER LENGTH LOWER BOUND (0 AXIOMS):
    Any finite list of rational segments (unordered, overlapping) covering
    every rational in (c, d) has total length >= d - c. *)
Theorem finite_cover_length_lower_bound : forall (l : list (Q * Q)) (c d : Q),
  valid_segs l ->
  covers_open_rationals l c d ->
  d - c <= total_len l.
Proof.
  intros l0.
  remember (length l0) as n eqn:Hn.
  revert l0 Hn.
  induction n as [| n' IH]; intros l Hlen c d Hval Hcov.
  - destruct l; [| simpl in Hlen; lia].
    cbn [total_len fold_right].
    destruct (Qlt_le_dec c d) as [Hcd | Hdc]; [| lra].
    exfalso.
    destruct (Hcov ((c + d) * (1 # 2)) ltac:(lra) ltac:(lra)) as [p [[] _]].
  - destruct l as [| [a b] r]; [simpl in Hlen; lia |].
    inversion Hval as [| p0 r0 Hab Hr_val]; subst p0 r0; cbn [fst snd] in Hab.
    destruct (Qlt_le_dec c d) as [Hcd | Hdc].
    + pose proof (clamp_interval_props a b c d Hab Hcd) as [Hcu [Huv [Hvd Hvu_ba]]].
      set (u := q_max c (q_min d a)) in *.
      set (v := q_max c (q_min d b)) in *.
      assert (HL_cov : covers_open_rationals (clip_left u r) c u).
      { intros q Hcq Hqu.
        assert (Hqa : q < a).
        { unfold u, q_max, q_min in Hqu.
          repeat match goal with H : context [if Qlt_le_dec ?x ?y then _ else _] |- _ =>
            destruct (Qlt_le_dec x y) end; lra. }
        assert (Hqd : q < d) by lra.
        destruct (Hcov q Hcq Hqd) as [[x y] [[Heq | Hin] [Hxq Hqy]]]; cbn [fst snd] in *.
        - inversion Heq; subst x y; lra.
        - exists (q_min x u, q_min y u). split.
          + unfold clip_left.
            change (q_min x u, q_min y u) with
              ((fun p : Q * Q => (q_min (fst p) u, q_min (snd p) u)) (x, y)).
            apply in_map; exact Hin.
          + cbn [fst snd]; unfold q_min; destruct (Qlt_le_dec x u); destruct (Qlt_le_dec y u); split; lra. }
      assert (HR_cov : covers_open_rationals (clip_right v r) v d).
      { intros q Hvq Hqd.
        assert (Hbq : b < q).
        { unfold v, q_max, q_min in Hvq.
          repeat match goal with H : context [if Qlt_le_dec ?x ?y then _ else _] |- _ =>
            destruct (Qlt_le_dec x y) end; lra. }
        assert (Hcq : c < q) by lra.
        destruct (Hcov q Hcq Hqd) as [[x y] [[Heq | Hin] [Hxq Hqy]]]; cbn [fst snd] in *.
        - inversion Heq; subst x y; lra.
        - exists (q_max x v, q_max y v). split.
          + unfold clip_right.
            change (q_max x v, q_max y v) with
              ((fun p : Q * Q => (q_max (fst p) v, q_max (snd p) v)) (x, y)).
            apply in_map; exact Hin.
          + cbn [fst snd]; unfold q_max; destruct (Qlt_le_dec x v); destruct (Qlt_le_dec y v); split; lra. }
      assert (Hlen_L : length (clip_left u r) = n')
        by (unfold clip_left; rewrite length_map; simpl in Hlen; lia).
      assert (Hlen_R : length (clip_right v r) = n')
        by (unfold clip_right; rewrite length_map; simpl in Hlen; lia).
      pose proof (IH _ (eq_sym Hlen_L) c u (clip_left_valid u r Hr_val) HL_cov) as H1.
      pose proof (IH _ (eq_sym Hlen_R) v d (clip_right_valid v r Hr_val) HR_cov) as H2.
      pose proof (clip_left_right_len_sum u v r Huv Hr_val) as Hsum.
      cbn [total_len fold_right fst snd]. fold (total_len r). lra.
    + pose proof (total_len_nonneg ((a, b) :: r) Hval) as Hnn. lra.
Qed.

Definition seq_intervals (lo hi : nat -> Q) (N : nat) : list (Q * Q) :=
  map (fun k => (lo k, hi k)) (seq 0 N).

Lemma seq_intervals_valid : forall lo hi N,
  (forall k, lo k <= hi k) -> valid_segs (seq_intervals lo hi N).
Proof.
  intros lo hi N Hle. unfold valid_segs, seq_intervals.
  apply Forall_forall. intros p Hp.
  apply in_map_iff in Hp. destruct Hp as [k [<- _]]. simpl. apply Hle.
Qed.

Lemma seq_intervals_total_len : forall lo hi N,
  total_len (seq_intervals lo hi N) == q_sum (fun k => hi k - lo k) N.
Proof.
  intros lo hi N. unfold seq_intervals.
  induction N as [| N' IH].
  - cbn [seq map total_len fold_right q_sum]. reflexivity.
  - rewrite seq_S, Nat.add_0_l, map_app, total_len_app, IH.
    cbn [map total_len fold_right fst snd q_sum]. qring.
Qed.

Corollary prefix_cover_q_sum_lower_bound : forall (lo hi : nat -> Q) (c d : Q) (N : nat),
  (forall k, lo k <= hi k) ->
  covers_open_rationals (seq_intervals lo hi N) c d ->
  d - c <= q_sum (fun k => hi k - lo k) N.
Proof.
  intros lo hi c d N Hle Hcov.
  rewrite <- seq_intervals_total_len.
  apply finite_cover_length_lower_bound; [apply seq_intervals_valid; exact Hle | exact Hcov].
Qed.

(** Cauchy segment points and countable Heine-Borel open-cover principle *)
Definition segment_points (c d : Q) (x : RealProcess) : Prop :=
  is_Cauchy x /\ proc_in_closed x c d.

Definition HB_open : Prop :=
  forall (c d : Q) (olo ohi : nat -> Q),
    c < d ->
    (forall k, olo k < ohi k) ->
    (forall x, segment_points c d x ->
       exists (k : nat) (m : Q), 0 < m /\ proc_in_closed x (olo k + m) (ohi k - m)) ->
    exists N : nat, covers_open_rationals (seq_intervals olo ohi N) c d.

Theorem hb_open_implies_segment_not_null :
  HB_open -> forall c d : Q, c < d -> ~ null_set (segment_points c d).
Proof.
  intros HHB c d Hcd Hnull.
  set (w := d - c).
  assert (Hw : 0 < w) by (unfold w; lra).
  destruct (null_set_eps (segment_points c d) Hnull ((1 # 2) * w) ltac:(lra))
    as [lo [hi [Hle [Hcov Hsum]]]].
  set (rad := fun k : nat => w * cov_radius 1 k).
  set (olo := fun k : nat => lo k - rad k).
  set (ohi := fun k : nat => hi k + rad k).
  assert (Hrad_pos : forall k, 0 < rad k).
  { intro k. unfold rad. apply Qmult_lt_0_compat; [exact Hw | apply cov_radius_pos]. }
  assert (Hopen_lt : forall k, olo k < ohi k).
  { intro k. pose proof (Hle k); pose proof (Hrad_pos k). unfold olo, ohi; lra. }
  assert (Hopen_cov : forall x, segment_points c d x ->
    exists (k : nat) (m : Q), 0 < m /\ proc_in_closed x (olo k + m) (ohi k - m)).
  { intros x Hx. destruct (Hcov x Hx) as [k Hk].
    exists k, ((1 # 2) * rad k).
    pose proof (Hrad_pos k) as Hr.
    split; [lra |].
    apply proc_in_closed_mono with (lo := lo k) (hi := hi k);
      [unfold olo; lra | unfold ohi; lra | exact Hk]. }
  destruct (HHB c d olo ohi Hcd Hopen_lt Hopen_cov) as [N HN].
  assert (Hge : w <= q_sum (fun k => ohi k - olo k) N).
  { unfold w. apply prefix_cover_q_sum_lower_bound; [intro k; pose proof (Hopen_lt k); lra | exact HN]. }
  assert (Hsplit : q_sum (fun k => ohi k - olo k) N ==
                   q_sum (fun k => hi k - lo k) N + w * q_sum (fun k => 2 * cov_radius 1 k) N).
  { clear HN Hge. induction N as [| N' IH]; cbn [q_sum].
    - qring.
    - rewrite IH. unfold ohi, olo, rad. qring. }
  pose proof (Hsum N) as Hs1.
  pose proof (cov_radius_sum 1 N) as Hcr.
  assert (Eh1 : half_pow 1 == 1 # 2) by (vm_compute; reflexivity).
  rewrite Eh1 in Hcr.
  pose proof (half_pow_pos N) as HhpN.
  nra.
Qed.


(* ===================================================================== *)
(*  PART II: SELF-SIMILAR CANTOR AMPLIFICATION & 0-OR-(d-c) DICHOTOMY    *)
(* ===================================================================== *)

(* Bijective diagonal pairing nat * nat <-> nat *)
Fixpoint tri_num (s : nat) : nat :=
  match s with
  | O => O
  | S s' => (tri_num s' + S s')%nat
  end.

Definition nat_pair (ab : nat * nat) : nat :=
  let '(a, b) := ab in (tri_num (a + b) + b)%nat.

Fixpoint unpair_walk (n : nat) : nat * nat :=
  match n with
  | O => (O, O)
  | S n' =>
      let '(a, b) := unpair_walk n' in
      match a with
      | O => (S b, O)
      | S a' => (a', S b)
      end
  end.

Lemma nat_pair_unpair : forall n : nat, nat_pair (unpair_walk n) = n.
Proof.
  induction n as [| n' IH]; [reflexivity |].
  cbn [unpair_walk].
  destruct (unpair_walk n') as [[| a'] b] eqn:Eu; cbn [nat_pair] in *.
  - rewrite !Nat.add_0_r, !Nat.add_0_l in *. cbn [tri_num]. lia.
  - replace (a' + S b)%nat with (S a' + b)%nat by lia. lia.
Qed.

Lemma tri_num_mono_strict : forall s1 s2 : nat,
  (s1 < s2)%nat -> (tri_num s1 + s1 < tri_num s2)%nat.
Proof.
  intros s1 s2 Hlt. induction Hlt as [| s2' Hle IH]; cbn [tri_num]; lia.
Qed.

Lemma nat_pair_inj : forall p1 p2 : nat * nat,
  nat_pair p1 = nat_pair p2 -> p1 = p2.
Proof.
  intros [a1 b1] [a2 b2] Heq. cbn [nat_pair] in Heq.
  destruct (Nat.lt_trichotomy (a1 + b1) (a2 + b2)) as [Hlt | [Hsum | Hgt]].
  - pose proof (tri_num_mono_strict _ _ Hlt). lia.
  - rewrite Hsum in Heq. assert (b1 = b2) by lia. subst b2.
    assert (a1 = a2) by lia. subst a2. reflexivity.
  - pose proof (tri_num_mono_strict _ _ Hgt). lia.
Qed.

Lemma unpair_nat_pair : forall p : nat * nat, unpair_walk (nat_pair p) = p.
Proof.
  intro p. apply nat_pair_inj. apply nat_pair_unpair.
Qed.

Lemma unpair_coords_le : forall j : nat,
  (fst (unpair_walk j) <= j)%nat /\ (snd (unpair_walk j) <= j)%nat.
Proof.
  induction j as [| j' [IH1 IH2]]; [simpl; lia |].
  cbn [unpair_walk]. destruct (unpair_walk j') as [[| a'] b]; cbn [fst snd] in *; lia.
Qed.

(* Finite subset sum of nonneg grid values *)
Fixpoint sum_list_Q (f : nat -> Q) (l : list nat) : Q :=
  match l with
  | [] => 0
  | x :: r => f x + sum_list_Q f r
  end.

Lemma sum_list_Q_seq : forall f N,
  sum_list_Q f (seq 0 N) == q_sum f N.
Proof.
  intros f N. induction N as [| N' IH].
  - reflexivity.
  - rewrite seq_S, Nat.add_0_l.
    assert (Happ : forall l1 l2, sum_list_Q f (l1 ++ l2) == sum_list_Q f l1 + sum_list_Q f l2).
    { clear; induction l1 as [| x r IHr]; intro l2; simpl; [qring | rewrite IHr; qring]. }
    rewrite Happ, IH. cbn [sum_list_Q q_sum]. qring.
Qed.

Fixpoint remove_one_nat (x : nat) (l : list nat) : list nat :=
  match l with
  | [] => []
  | y :: r => if Nat.eq_dec x y then r else y :: remove_one_nat x r
  end.

Lemma remove_one_nat_in_sum : forall f x l,
  In x l ->
  sum_list_Q f l == f x + sum_list_Q f (remove_one_nat x l).
Proof.
  intros f x l Hin. induction l as [| y r IH]; [destruct Hin |].
  cbn [sum_list_Q remove_one_nat].
  destruct (Nat.eq_dec x y) as [-> | Hne]; [qring |].
  destruct Hin as [Heq | Hin']; [ symmetry in Heq; contradiction |].
  cbn [sum_list_Q]. rewrite (IH Hin'). qring.
Qed.

Lemma remove_one_nat_nodup_not_in : forall x z l,
  ~ In x l -> In z (remove_one_nat x l) -> In z l.
Proof.
  intros x z l Hni Hz. induction l as [| y r IH]; [destruct Hz |].
  cbn [remove_one_nat] in Hz.
  destruct (Nat.eq_dec x y) as [-> | Hne].
  - exfalso; apply Hni; left; reflexivity.
  - destruct Hz as [-> | Hz']; [left; reflexivity | right; apply IH; [intro Hc; apply Hni; right; exact Hc | exact Hz']].
Qed.

Lemma remove_one_nat_preserves_other : forall x z l,
  z <> x -> In z l -> In z (remove_one_nat x l).
Proof.
  intros x z l Hne Hz. induction l as [| y r IH]; [destruct Hz |].
  cbn [remove_one_nat].
  destruct (Nat.eq_dec x y) as [-> | Hxy].
  - destruct Hz as [-> | Hz']; [contradiction | exact Hz'].
  - destruct Hz as [-> | Hz']; [left; reflexivity | right; exact (IH Hz')].
Qed.

Lemma sum_list_Q_sublist_nonneg : forall (f : nat -> Q) (l1 l2 : list nat),
  (forall x, In x l2 -> 0 <= f x) ->
  NoDup l1 ->
  (forall x, In x l1 -> In x l2) ->
  sum_list_Q f l1 <= sum_list_Q f l2.
Proof.
  intros f l1. induction l1 as [| x r IH]; intros l2 Hnn Hnd Hsub.
  - cbn [sum_list_Q]. clear Hnd Hsub.
    induction l2 as [| y l2' IH2]; cbn [sum_list_Q]; [lra |].
    pose proof (Hnn y (or_introl eq_refl)).
    assert (0 <= sum_list_Q f l2') by (apply IH2; intros z Hz; apply Hnn; right; exact Hz).
    lra.
  - inversion Hnd as [| x0 r0 Hni Hnd_r]; subst x0 r0.
    pose proof (Hsub x (or_introl eq_refl)) as Hx2.
    rewrite (remove_one_nat_in_sum f x l2 Hx2).
    cbn [sum_list_Q].
    assert (Hle : sum_list_Q f r <= sum_list_Q f (remove_one_nat x l2)).
    { apply IH.
      - intros z Hz. apply Hnn.
        revert Hz; clear; induction l2 as [| y l2' IH2]; intro Hz; [destruct Hz |].
        cbn [remove_one_nat] in Hz. destruct (Nat.eq_dec x y); [right; exact Hz |].
        destruct Hz as [-> | Hz']; [left; reflexivity | right; exact (IH2 Hz')].
      - exact Hnd_r.
      - intros z Hz. apply remove_one_nat_preserves_other.
        + intro Heq; subst z; exact (Hni Hz).
        + apply Hsub; right; exact Hz. }
    lra.
Qed.

Definition box_pairs_codes (M : nat) : list nat :=
  flat_map (fun i => map (fun k => nat_pair (i, k)) (seq 0 M)) (seq 0 M).

Lemma in_box_pairs_codes : forall M j,
  (j < M)%nat -> In j (box_pairs_codes M).
Proof.
  intros M j Hj. unfold box_pairs_codes.
  pose proof (unpair_coords_le j) as [Hi Hk].
  rewrite <- (nat_pair_unpair j).
  destruct (unpair_walk j) as [i k]; cbn [fst snd] in *.
  apply in_flat_map. exists i. split; [apply in_seq; lia |].
  apply in_map_iff. exists k. split; [reflexivity | apply in_seq; lia].
Qed.

Lemma sum_list_Q_app : forall f l1 l2,
  sum_list_Q f (l1 ++ l2) == sum_list_Q f l1 + sum_list_Q f l2.
Proof.
  intros f l1 l2. induction l1 as [| x r IH]; simpl; [qring | rewrite IH; qring].
Qed.

Lemma sum_box_pairs_product : forall (g h : nat -> Q) (M : nat),
  sum_list_Q (fun j => let '(i, k) := unpair_walk j in g i * h k) (box_pairs_codes M) ==
  q_sum g M * q_sum h M.
Proof.
  intros g h M. unfold box_pairs_codes.
  assert (Hinner : forall i n,
    sum_list_Q (fun j => let '(i0, k0) := unpair_walk j in g i0 * h k0)
               (map (fun k => nat_pair (i, k)) (seq 0 n)) ==
    g i * q_sum h n).
  { intros i n. induction n as [| n' IH].
    - cbn [seq map sum_list_Q q_sum]. qring.
    - rewrite seq_S, Nat.add_0_l, map_app, sum_list_Q_app, IH.
      cbn [map sum_list_Q q_sum]. rewrite unpair_nat_pair. qring. }
  assert (Houter : forall m,
    sum_list_Q (fun j => let '(i0, k0) := unpair_walk j in g i0 * h k0)
               (flat_map (fun i => map (fun k => nat_pair (i, k)) (seq 0 M)) (seq 0 m)) ==
    q_sum g m * q_sum h M).
  { intro m. induction m as [| m' IHm].
    - cbn [seq flat_map sum_list_Q q_sum]. qring.
    - rewrite seq_S, Nat.add_0_l, flat_map_app, sum_list_Q_app, IHm.
      cbn [flat_map app]. rewrite app_nil_r, Hinner. cbn [q_sum]. qring. }
  exact (Houter M).
Qed.

(* Affine process scaling helpers *)
Definition affine_proc (a b : Q) (x : RealProcess) : RealProcess :=
  fun n => a + (b - a) * x n.

Definition inv_affine_proc (a b : Q) (x : RealProcess) : RealProcess :=
  fun n => (x n - a) / (b - a).

Lemma affine_proc_Cauchy : forall a b x,
  is_Cauchy x -> is_Cauchy (affine_proc a b x).
Proof.
  intros a b x Hc eps Heps.
  destruct (Qeq_dec a b) as [Hab | Hne].
  - exists 0%nat. intros m n _ _. unfold affine_proc.
    assert (E : (a + (b - a) * x m) - (a + (b - a) * x n) == 0) by nra.
    rewrite (Qabs_wd _ _ E). rewrite Qabs_pos; lra.
  - assert (Hw : 0 < Qabs (b - a)).
    { destruct (Qlt_le_dec a b) as [Hlt | Hle].
      - rewrite Qabs_pos by lra; lra.
      - assert (b < a) by lra. rewrite Qabs_neg by lra; lra. }
    assert (He2 : 0 < eps / Qabs (b - a)) by (apply Qlt_shift_div_l; lra).
    destruct (Hc _ He2) as [N HN].
    exists N. intros m n Hm Hn. unfold affine_proc.
    assert (Ed : (a + (b - a) * x m) - (a + (b - a) * x n) == (b - a) * (x m - x n)) by qring.
    rewrite (Qabs_wd _ _ Ed), Qabs_Qmult.
    pose proof (HN m n Hm Hn) as Hmn.
    apply Qlt_le_trans with (Qabs (b - a) * (eps / Qabs (b - a))).
    + rewrite Qmult_comm, (Qmult_comm (Qabs (b - a)) _).
      apply Qmult_lt_compat_r; assumption.
    + assert (Eq : Qabs (b - a) * (eps / Qabs (b - a)) == eps) by (field; lra).
      lra.
Qed.

Lemma inv_affine_proc_Cauchy : forall a b x,
  a < b -> is_Cauchy x -> is_Cauchy (inv_affine_proc a b x).
Proof.
  intros a b x Hab Hc eps Heps.
  assert (He2 : 0 < eps * (b - a)) by (apply Qmult_lt_0_compat; lra).
  destruct (Hc _ He2) as [N HN].
  exists N. intros m n Hm Hn. unfold inv_affine_proc.
  assert (Ed : (x m - a) / (b - a) - (x n - a) / (b - a) == (x m - x n) * / (b - a))
    by (field; lra).
  rewrite (Qabs_wd _ _ Ed), Qabs_Qmult.
  assert (Hinv : 0 < / (b - a)) by (apply Qinv_lt_0_compat; lra).
  rewrite (Qabs_pos (/ (b - a))) by lra.
  pose proof (HN m n Hm Hn) as Hmn.
  apply Qlt_le_trans with ((eps * (b - a)) * / (b - a)).
  - apply Qmult_lt_compat_r; assumption.
  - assert (Eq : (eps * (b - a)) * / (b - a) == eps) by (field; lra). lra.
Qed.

Lemma affine_proc_in_closed : forall a b lo hi x,
  a <= b -> proc_in_closed x lo hi ->
  proc_in_closed (affine_proc a b x) (a + (b - a) * lo) (a + (b - a) * hi).
Proof.
  intros a b lo hi x Hab Hx eps Heps.
  destruct (Qlt_le_dec a b) as [Hlt | Heq].
  - assert (He2 : 0 < eps / (b - a)) by (apply Qlt_shift_div_l; lra).
    destruct (Hx _ He2) as [M HM].
    exists M. intros m Hm. destruct (HM m Hm) as [H1 H2]. unfold affine_proc.
    assert (E1 : (b - a) * (eps / (b - a)) == eps) by (field; lra).
    assert (L1 : (b - a) * (lo - eps / (b - a)) < (b - a) * x m)
      by (rewrite Qmult_comm, (Qmult_comm (b - a) _); apply Qmult_lt_compat_r; lra).
    assert (L2 : (b - a) * x m < (b - a) * (hi + eps / (b - a)))
      by (rewrite Qmult_comm, (Qmult_comm (b - a) _); apply Qmult_lt_compat_r; lra).
    split; lra.
  - assert (Eab : b - a == 0) by lra.
    exists 0%nat. intros m _. unfold affine_proc. rewrite Eab. split; lra.
Qed.

Lemma inv_affine_proc_in_01 : forall a b x,
  a < b -> proc_in_closed x a b ->
  proc_in_closed (inv_affine_proc a b x) 0 1.
Proof.
  intros a b x Hab Hx eps Heps.
  assert (He2 : 0 < eps * (b - a)) by (apply Qmult_lt_0_compat; lra).
  destruct (Hx _ He2) as [M HM].
  exists M. intros m Hm. destruct (HM m Hm) as [H1 H2]. unfold inv_affine_proc.
  assert (Hinv : 0 < / (b - a)) by (apply Qinv_lt_0_compat; lra).
  assert (L1 : (- (eps * (b - a))) * / (b - a) < (x m - a) * / (b - a))
    by (apply Qmult_lt_compat_r; lra).
  assert (L2 : (x m - a) * / (b - a) < ((b - a) + eps * (b - a)) * / (b - a))
    by (apply Qmult_lt_compat_r; lra).
  assert (E1 : (- (eps * (b - a))) * / (b - a) == - eps) by (field; lra).
  assert (E2 : ((b - a) + eps * (b - a)) * / (b - a) == 1 + eps) by (field; lra).
  unfold Qdiv. split; lra.
Qed.

Lemma proc_in_closed_clamp_01 : forall x lo hi,
  lo <= hi ->
  proc_in_closed x 0 1 ->
  proc_in_closed x lo hi ->
  proc_in_closed x (q_max 0 (q_min 1 lo)) (q_max 0 (q_min 1 hi)).
Proof.
  intros x lo hi Hle H01 Hlh eps Heps.
  destruct (H01 eps Heps) as [M1 HM1].
  destruct (Hlh eps Heps) as [M2 HM2].
  exists (Nat.max M1 M2). intros m Hm.
  destruct (HM1 m ltac:(lia)) as [A1 A2].
  destruct (HM2 m ltac:(lia)) as [B1 B2].
  unfold q_max, q_min.
  destruct (Qlt_le_dec 1 lo); destruct (Qlt_le_dec 1 hi);
  repeat match goal with |- context [if Qlt_le_dec ?u ?v then _ else _] =>
    destruct (Qlt_le_dec u v) end;
  split; lra.
Qed.

(* Self-similar composition of two covers on [0, 1] *)
Definition comp_lo (u_lo u_hi a : nat -> Q) (j : nat) : Q :=
  let '(i, k) := unpair_walk j in u_lo i + (u_hi i - u_lo i) * a k.

Definition comp_hi (u_lo u_hi b : nat -> Q) (j : nat) : Q :=
  let '(i, k) := unpair_walk j in u_lo i + (u_hi i - u_lo i) * b k.

Lemma compose_covers_segment_01 :
  forall (u_lo u_hi a b : nat -> Q) (U r : Q),
    0 <= U -> 0 <= r ->
    (forall k, 0 <= a k /\ a k <= b k /\ b k <= 1) ->
    covers_at (segment_points 0 1) u_lo u_hi U ->
    covers_at (segment_points 0 1) a b r ->
    covers_at (segment_points 0 1) (comp_lo u_lo u_hi a) (comp_hi u_lo u_hi b) (U * r).
Proof.
  intros u_lo u_hi a b U r HU Hr Hab_in [Hu_le [Hu_cov Hu_sum]] [Hab_le [Hab_cov Hab_sum]].
  split; [| split].
  - intro j. unfold comp_lo, comp_hi. destruct (unpair_walk j) as [i k].
    pose proof (Hu_le i). destruct (Hab_in k) as [Ha0 [Habk Hb1]].
    assert ((u_hi i - u_lo i) * a k <= (u_hi i - u_lo i) * b k).
    { rewrite Qmult_comm, (Qmult_comm (u_hi i - u_lo i) _).
      apply Qmult_le_compat_r; lra. }
    lra.
  - intros x Hx. destruct (Hu_cov x Hx) as [i Hi].
    destruct (Qlt_le_dec (u_lo i) (u_hi i)) as [Hlt | Heq].
    + set (y := inv_affine_proc (u_lo i) (u_hi i) x).
      assert (Hy : segment_points 0 1 y).
      { split.
        - apply inv_affine_proc_Cauchy; [exact Hlt | exact (proj1 Hx)].
        - apply inv_affine_proc_in_01; [exact Hlt | exact Hi]. }
      destruct (Hab_cov y Hy) as [k Hk].
      exists (nat_pair (i, k)).
      unfold comp_lo, comp_hi. rewrite unpair_nat_pair.
      apply proc_in_closed_equiv with (x := affine_proc (u_lo i) (u_hi i) y).
      * intros eps Heps. exists 0%nat. intros m _.
        unfold affine_proc, y, inv_affine_proc.
        assert (E : (u_lo i + (u_hi i - u_lo i) * ((x m - u_lo i) / (u_hi i - u_lo i))) - x m == 0)
          by (field; lra).
        rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
      * apply affine_proc_in_closed; [lra | exact Hk].
    + exists (nat_pair (i, 0%nat)).
      unfold comp_lo, comp_hi. rewrite unpair_nat_pair.
      assert (Ed : u_hi i - u_lo i == 0) by (pose proof (Hu_le i); lra).
      apply proc_in_closed_mono with (lo := u_lo i) (hi := u_hi i); [rewrite Ed; lra | rewrite Ed; lra | exact Hi].
  - intro N.
    rewrite <- sum_list_Q_seq.
    set (w := fun j : nat => comp_hi u_lo u_hi b j - comp_lo u_lo u_hi a j).
    assert (Hw_eq : forall j,
      w j == (let '(i, k) := unpair_walk j in (u_hi i - u_lo i) * (b k - a k))).
    { intro j. unfold w, comp_hi, comp_lo. destruct (unpair_walk j); qring. }
    assert (Hw_nn : forall j, 0 <= w j).
    { intro j. rewrite Hw_eq. destruct (unpair_walk j) as [i k].
      pose proof (Hu_le i); pose proof (Hab_le k).
      apply Qmult_le_0_compat; lra. }
    apply Qle_trans with (sum_list_Q w (box_pairs_codes N)).
    + apply sum_list_Q_sublist_nonneg.
      * intros z _; apply Hw_nn.
      * apply seq_NoDup.
      * intros j Hj. apply in_seq in Hj. apply in_box_pairs_codes; lia.
    + assert (Ebox : sum_list_Q w (box_pairs_codes N) ==
                     sum_list_Q (fun j => let '(i, k) := unpair_walk j in
                                  (u_hi i - u_lo i) * (b k - a k)) (box_pairs_codes N)).
      { clear; induction (box_pairs_codes N) as [| z r IHr]; simpl; [reflexivity |].
        rewrite IHr. unfold w, comp_hi, comp_lo. destruct (unpair_walk z); qring. }
      rewrite Ebox, sum_box_pairs_product.
      pose proof (Hu_sum N) as HsU.
      pose proof (Hab_sum N) as Hsr.
      assert (Hnn1 : 0 <= q_sum (fun i => u_hi i - u_lo i) N).
      { clear -Hu_le. induction N as [| N' IH]; cbn [q_sum]; [lra | pose proof (Hu_le N'); lra]. }
      assert (Hnn2 : 0 <= q_sum (fun k => b k - a k) N).
      { clear -Hab_le. induction N as [| N' IH]; cbn [q_sum]; [lra | pose proof (Hab_le N'); lra]. }
      apply Qle_trans with (U * q_sum (fun k => b k - a k) N).
      * apply Qmult_le_compat_r; assumption.
      * rewrite Qmult_comm, (Qmult_comm U r). apply Qmult_le_compat_r; assumption.
Qed.

Fixpoint qpow (r : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S k => r * qpow r k
  end.

Lemma qpow_nonneg : forall r n, 0 <= r -> 0 <= qpow r n.
Proof.
  intros r n Hr. induction n as [| k IH]; simpl; [lra | apply Qmult_le_0_compat; assumption].
Qed.

Lemma bernoulli_pow_pos : forall delta : Q, 0 < delta ->
  forall n : nat, 1 + inject_Z (Z.of_nat n) * delta <= qpow (1 + delta) n.
Proof.
  intros delta Hd. induction n as [| k IH].
  - cbn [qpow]. cbn [Z.of_nat]; change (inject_Z 0) with 0. lra.
  - cbn [qpow].
    assert (H1 : (1 + delta) * (1 + inject_Z (Z.of_nat k) * delta) <= (1 + delta) * qpow (1 + delta) k).
    { rewrite Qmult_comm, (Qmult_comm (1 + delta) _).
      apply Qmult_le_compat_r; lra. }
    assert (H2 : 0 <= inject_Z (Z.of_nat k) * delta * delta).
    { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [| lra] | lra].
      change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia. }
    rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus.
    change (inject_Z 1) with 1. lra.
Qed.

Lemma qpow_tends_to_zero : forall r : Q, 0 <= r -> r < 1 ->
  (fun n => qpow r n) ~~ const_process 0.
Proof.
  intros r Hr0 Hr1 eps Heps.
  destruct (Qlt_le_dec 0 r) as [Hr_pos | Hr_z].
  - set (delta := (1 - r) / r).
    assert (Hd : 0 < delta) by (unfold delta; apply Qlt_shift_div_l; lra).
    assert (Htarget : 0 < 1 / eps) by (unfold Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; exact Heps]).
    destruct (q_archimedean (1 / eps) delta Hd) as [N HN].
    exists N. intros n Hn. unfold const_process.
    assert (Hqn_pos : 0 < qpow r n).
    { clear -Hr_pos. induction n as [| k IH]; simpl; [lra | apply Qmult_lt_0_compat; assumption]. }
    assert (Hprod : qpow r n * qpow (1 + delta) n == 1).
    { clear -Hr_pos. unfold delta.
      induction n as [| k IH]; cbn [qpow]; [qring |].
      assert (E1 : r * (1 + (1 - r) / r) == 1) by (field; lra).
      transitivity ((r * (1 + (1 - r) / r)) * (qpow r k * qpow (1 + (1 - r) / r) k)); [qring |].
      rewrite E1, IH; qring. }
    pose proof (bernoulli_pow_pos delta Hd n) as Hb.
    assert (HgeN : inject_Z (Z.of_nat N) * delta <= inject_Z (Z.of_nat n) * delta).
    { apply Qmult_le_compat_r; [| lra]. rewrite <- Zle_Qle. lia. }
    assert (Hbig : 1 / eps < qpow (1 + delta) n) by lra.
    assert (Eqabs : Qabs (qpow r n - 0) == qpow r n).
    { assert (E0 : qpow r n - 0 == qpow r n) by qring.
      rewrite (Qabs_wd _ _ E0), Qabs_pos; lra. }
    rewrite Eqabs.
    assert (Hlt_prod : qpow r n * (1 / eps) < qpow r n * qpow (1 + delta) n).
    { rewrite Qmult_comm, (Qmult_comm (qpow r n) _).
      apply Qmult_lt_compat_r; assumption. }
    rewrite Hprod in Hlt_prod.
    assert (Hmul_eps : (qpow r n * (1 / eps)) * eps < 1 * eps)
      by (apply Qmult_lt_compat_r; assumption).
    assert (Es : (qpow r n * (1 / eps)) * eps == qpow r n) by (field; lra).
    lra.
  - exists 1%nat. intros n Hn. destruct n as [| k]; [lia |].
    unfold const_process. cbn [qpow].
    assert (Er : r == 0) by lra.
    assert (Ez : r * qpow r k - 0 == 0) by nra.
    rewrite (Qabs_wd _ _ Ez), Qabs_pos; lra.
Qed.

Fixpoint iter_cov_lo (a b : nat -> Q) (m : nat) : nat -> Q :=
  match m with
  | O => fun k => if Nat.eq_dec k O then 0 else 0
  | S m' => comp_lo (iter_cov_lo a b m') (iter_cov_hi a b m') a
  end
with iter_cov_hi (a b : nat -> Q) (m : nat) : nat -> Q :=
  match m with
  | O => fun k => if Nat.eq_dec k O then 1 else 0
  | S m' => comp_hi (iter_cov_lo a b m') (iter_cov_hi a b m') b
  end.

Lemma unit_trivial_cover : covers_at (segment_points 0 1) (iter_cov_lo (fun _ => 0) (fun _ => 0) 0)
                                      (iter_cov_hi (fun _ => 0) (fun _ => 0) 0) 1.
Proof.
  cbn [iter_cov_lo iter_cov_hi]. split; [| split].
  - intro k. destruct (Nat.eq_dec k 0); lra.
  - intros x [_ Hx]. exists 0%nat. simpl; exact Hx.
  - intro N. induction N as [| N' IH]; cbn [q_sum]; [lra |].
    destruct N' as [| N'']; simpl in *; [| lra].
    cbn [q_sum] in IH. lra.
Qed.

(** ★ SELF-SIMILAR CANTOR AMPLIFICATION ON [0, 1] (0 AXIOMS):
    A single cover of segment_points 0 1 of bound r < 1 amplifies by
    self-similar iteration to a covering_process of bound r^m -> 0,
    forcing null_set (segment_points 0 1)! *)
Theorem short_cover_amplifies_to_null_01 :
  forall (lo0 hi0 : nat -> Q) (r : Q),
    r < 1 ->
    covers_at (segment_points 0 1) lo0 hi0 r ->
    null_set (segment_points 0 1).
Proof.
  intros lo0 hi0 r Hr1 [Hle0 [Hcov0 Hsum0]].
  assert (Hr0 : 0 <= r) by (specialize (Hsum0 0%nat); cbn [q_sum] in Hsum0; exact Hsum0).
  set (a := fun k : nat => q_max 0 (q_min 1 (lo0 k))).
  set (b := fun k : nat => q_max 0 (q_min 1 (hi0 k))).
  assert (Hab_in : forall k, 0 <= a k /\ a k <= b k /\ b k <= 1).
  { intro k. pose proof (clamp_interval_props (lo0 k) (hi0 k) 0 1 (Hle0 k) ltac:(lra)) as Hc.
    cbn zeta in Hc. unfold a, b. tauto. }
  assert (Hab_cov : covers_at (segment_points 0 1) a b r).
  { split; [intro k; destruct (Hab_in k); tauto | split].
    - intros x Hx. destruct (Hcov0 x Hx) as [k Hk].
      exists k. unfold a, b.
      apply proc_in_closed_clamp_01; [apply Hle0 | exact (proj2 Hx) | exact Hk].
    - intro N. apply Qle_trans with (q_sum (fun k => hi0 k - lo0 k) N); [| apply Hsum0].
      clear -Hle0 a b. induction N as [| N' IH]; cbn [q_sum]; [lra |].
      pose proof (clamp_interval_props (lo0 N') (hi0 N') 0 1 (Hle0 N') ltac:(lra)) as Hc.
      cbn zeta in Hc. unfold a, b in *. lra. }
  exists (iter_cov_lo a b), (iter_cov_hi a b), (qpow r).
  split.
  - intro m. induction m as [| m' IHm].
    + cbn [iter_cov_lo iter_cov_hi qpow].
      split; [intro k; destruct (Nat.eq_dec k 0); lra | split].
      * intros x [_ Hx]. exists 0%nat. simpl; exact Hx.
      * intro N. induction N as [| N' IHN]; cbn [q_sum]; [lra |].
        destruct N'; simpl in *; [cbn [q_sum] in IHN; lra | lra].
    + cbn [iter_cov_lo iter_cov_hi qpow].
      destruct (compose_covers_segment_01
                  (iter_cov_lo a b m') (iter_cov_hi a b m') a b
                  (qpow r m') r (qpow_nonneg r m' Hr0) Hr0 Hab_in IHm Hab_cov)
        as [C1 [C2 C3]].
      split; [exact C1 | split; [exact C2 | intro N; pose proof (C3 N); nra]].
  - exact (qpow_tends_to_zero r Hr0 Hr1).
Qed.

(* Affine equivalence of null_set (segment_points 0 1) and null_set (segment_points c d) *)
Lemma null_set_segment_affine_iff : forall c d : Q, c < d ->
  (null_set (segment_points 0 1) <-> null_set (segment_points c d)).
Proof.
  intros c d Hcd. split.
  - intros [lo [hi [mu [Hcov Hz]]]].
    exists (fun n k => c + (d - c) * lo n k),
           (fun n k => c + (d - c) * hi n k),
           (fun n => (d - c) * mu n).
    split.
    + intro n. destruct (Hcov n) as [Hle [Hc Hs]]. split; [| split].
      * intro k. pose proof (Hle k).
        assert ((d - c) * lo n k <= (d - c) * hi n k)
          by (rewrite Qmult_comm, (Qmult_comm (d - c) _); apply Qmult_le_compat_r; lra).
        lra.
      * intros x [HxC HxI].
        assert (Hy : segment_points 0 1 (inv_affine_proc c d x)).
        { split; [apply inv_affine_proc_Cauchy; assumption | apply inv_affine_proc_in_01; assumption]. }
        destruct (Hc _ Hy) as [k Hk]. exists k.
        apply proc_in_closed_equiv with (x := affine_proc c d (inv_affine_proc c d x)).
        -- intros eps Heps. exists 0%nat. intros m _. unfold affine_proc, inv_affine_proc.
           assert (E : (c + (d - c) * ((x m - c) / (d - c))) - x m == 0) by (field; lra).
           rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
        -- apply affine_proc_in_closed; [lra | exact Hk].
      * intro N. pose proof (Hs N) as HsN.
        assert (E : q_sum (fun k => (c + (d - c) * hi n k) - (c + (d - c) * lo n k)) N ==
                    (d - c) * q_sum (fun k => hi n k - lo n k) N).
        { clear. induction N as [| N' IH]; cbn [q_sum]; [qring | rewrite IH; qring]. }
        rewrite E, Qmult_comm, (Qmult_comm (d - c) (mu n)).
        apply Qmult_le_compat_r; lra.
    + intros eps Heps.
      assert (He2 : 0 < eps / (d - c)) by (apply Qlt_shift_div_l; lra).
      destruct (Hz _ He2) as [N HN]. exists N. intros n Hn.
      pose proof (HN n Hn) as Hn0. unfold const_process in *.
      assert (Ed : (d - c) * mu n - 0 == (d - c) * (mu n - 0)) by qring.
      rewrite (Qabs_wd _ _ Ed), Qabs_Qmult, (Qabs_pos (d - c)) by lra.
      apply Qlt_le_trans with ((d - c) * (eps / (d - c))).
      * rewrite Qmult_comm, (Qmult_comm (d - c) _). apply Qmult_lt_compat_r; lra.
      * assert (Eq : (d - c) * (eps / (d - c)) == eps) by (field; lra). lra.
  - intros [lo [hi [mu [Hcov Hz]]]].
    exists (fun n k => (lo n k - c) / (d - c)),
           (fun n k => (hi n k - c) / (d - c)),
           (fun n => mu n / (d - c)).
    split.
    + intro n. destruct (Hcov n) as [Hle [Hc Hs]]. split; [| split].
      * intro k. unfold Qdiv. apply Qmult_le_compat_r; [pose proof (Hle k); lra |].
        apply Qlt_le_weak, Qinv_lt_0_compat; lra.
      * intros x [HxC HxI].
        assert (Hy : segment_points c d (affine_proc c d x)).
        { split; [apply affine_proc_Cauchy; exact HxC |].
          apply proc_in_closed_mono with (lo := c + (d - c) * 0) (hi := c + (d - c) * 1);
            [lra | lra | apply affine_proc_in_closed; [lra | exact HxI]]. }
        destruct (Hc _ Hy) as [k Hk]. exists k.
        apply proc_in_closed_equiv with (x := inv_affine_proc c d (affine_proc c d x)).
        -- intros eps Heps. exists 0%nat. intros m _. unfold inv_affine_proc, affine_proc.
           assert (E : ((c + (d - c) * x m - c) / (d - c)) - x m == 0) by (field; lra).
           rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
        -- intros eps Heps.
           assert (He2 : 0 < eps * (d - c)) by (apply Qmult_lt_0_compat; lra).
           destruct (Hk _ He2) as [M HM]. exists M. intros m Hm.
           destruct (HM m Hm) as [L1 L2]. unfold inv_affine_proc.
           assert (Hinv : 0 < / (d - c)) by (apply Qinv_lt_0_compat; lra).
           assert (A1 : (lo n k - eps * (d - c) - c) * / (d - c) < (affine_proc c d x m - c) * / (d - c))
             by (apply Qmult_lt_compat_r; lra).
           assert (A2 : (affine_proc c d x m - c) * / (d - c) < (hi n k + eps * (d - c) - c) * / (d - c))
             by (apply Qmult_lt_compat_r; lra).
           assert (E1 : (lo n k - eps * (d - c) - c) * / (d - c) == (lo n k - c) / (d - c) - eps) by (field; lra).
           assert (E2 : (hi n k + eps * (d - c) - c) * / (d - c) == (hi n k - c) / (d - c) + eps) by (field; lra).
           unfold Qdiv in *; split; lra.
      * intro N. pose proof (Hs N) as HsN.
        assert (E : q_sum (fun k => (hi n k - c) / (d - c) - (lo n k - c) / (d - c)) N ==
                    q_sum (fun k => hi n k - lo n k) N / (d - c)).
        { clear -Hcd. induction N as [| N' IH]; cbn [q_sum]; [unfold Qdiv; nra | rewrite IH; unfold Qdiv; nra]. }
        rewrite E. unfold Qdiv. apply Qmult_le_compat_r; [exact HsN |].
        apply Qlt_le_weak, Qinv_lt_0_compat; lra.
    + intros eps Heps.
      assert (He2 : 0 < eps * (d - c)) by (apply Qmult_lt_0_compat; lra).
      destruct (Hz _ He2) as [N HN]. exists N. intros n Hn.
      pose proof (HN n Hn) as Hn0. unfold const_process in *.
      assert (Ed : mu n / (d - c) - 0 == (mu n - 0) * / (d - c)) by (field; lra).
      rewrite (Qabs_wd _ _ Ed), Qabs_Qmult.
      assert (Hinv : 0 < / (d - c)) by (apply Qinv_lt_0_compat; lra).
      rewrite (Qabs_pos (/ (d - c))) by lra.
      apply Qlt_le_trans with ((eps * (d - c)) * / (d - c)).
      * apply Qmult_lt_compat_r; assumption.
      * assert (Eq : (eps * (d - c)) * / (d - c) == eps) by (field; lra). lra.
Qed.

Definition NonSingularCoverOn (S : Q -> Q -> RealProcess -> Prop) : Prop :=
  forall c d : Q, c < d ->
    forall (lo hi : nat -> Q) (bound : Q),
      covers_at (S c d) lo hi bound -> d - c <= bound.

(** ★ 0-OR-(d-c) OUTER MEASURE DICHOTOMY FOR SEGMENTS (0 AXIOMS):
    ~ null_set (segment_points c d) for all c < d holds if and only if
    EVERY countable cover of segment_points c d has bound >= d - c! *)
Theorem segment_not_null_iff_non_singular_cover :
  (forall c d : Q, c < d -> ~ null_set (segment_points c d)) <->
  NonSingularCoverOn segment_points.
Proof.
  split.
  - intros Hnn c d Hcd lo hi bound [Hle [Hcov Hsum]].
    destruct (Qlt_le_dec bound (d - c)) as [Hlt | Hge]; [| exact Hge].
    exfalso. apply (Hnn 0 1 ltac:(lra)).
    apply (short_cover_amplifies_to_null_01
             (fun k => (lo k - c) / (d - c))
             (fun k => (hi k - c) / (d - c))
             (bound / (d - c))).
    + apply Qlt_shift_div_r; lra.
    + split; [| split].
      * intro k. unfold Qdiv. apply Qmult_le_compat_r; [pose proof (Hle k); lra |].
        apply Qlt_le_weak, Qinv_lt_0_compat; lra.
      * intros x [HxC HxI].
        assert (Hy : segment_points c d (affine_proc c d x)).
        { split; [apply affine_proc_Cauchy; exact HxC |].
          apply proc_in_closed_mono with (lo := c + (d - c) * 0) (hi := c + (d - c) * 1);
            [lra | lra | apply affine_proc_in_closed; [lra | exact HxI]]. }
        destruct (Hcov _ Hy) as [k Hk]. exists k.
        intros eps Heps.
        assert (He2 : 0 < eps * (d - c)) by (apply Qmult_lt_0_compat; lra).
        destruct (Hk _ He2) as [M HM]. exists M. intros m Hm.
        destruct (HM m Hm) as [L1 L2]. unfold affine_proc in L1, L2.
        assert (Hinv : 0 < / (d - c)) by (apply Qinv_lt_0_compat; lra).
        assert (A1 : (lo k - eps * (d - c) - c) * / (d - c) < ((c + (d - c) * x m) - c) * / (d - c))
          by (apply Qmult_lt_compat_r; lra).
        assert (A2 : ((c + (d - c) * x m) - c) * / (d - c) < (hi k + eps * (d - c) - c) * / (d - c))
          by (apply Qmult_lt_compat_r; lra).
        assert (Ex : ((c + (d - c) * x m) - c) * / (d - c) == x m) by (field; lra).
        assert (E1 : (lo k - eps * (d - c) - c) * / (d - c) == (lo k - c) / (d - c) - eps) by (field; lra).
        assert (E2 : (hi k + eps * (d - c) - c) * / (d - c) == (hi k - c) / (d - c) + eps) by (field; lra).
        split; lra.
      * intro N. pose proof (Hsum N) as HsN.
        assert (E : q_sum (fun k => (hi k - c) / (d - c) - (lo k - c) / (d - c)) N ==
                    q_sum (fun k => hi k - lo k) N / (d - c)).
        { clear -Hcd. induction N as [| N' IH]; cbn [q_sum]; [unfold Qdiv; nra | rewrite IH; unfold Qdiv; nra]. }
        rewrite E. unfold Qdiv. apply Qmult_le_compat_r; [exact HsN |].
        apply Qlt_le_weak, Qinv_lt_0_compat; lra.
  - intros Hns c d Hcd Hnull.
    destruct (null_set_eps _ Hnull ((1 # 2) * (d - c)) ltac:(lra)) as [lo [hi [Hle [Hcov Hsum]]]].
    assert (Hge : d - c <= (1 # 2) * (d - c)).
    { apply (Hns c d Hcd lo hi ((1 # 2) * (d - c))).
      split; [exact Hle | split; [exact Hcov | intro N; apply Qlt_le_weak, Hsum]]. }
    lra.
Qed.


(* ===================================================================== *)
(*  PART III: DECIDABLE BINARY TREES, DYADIC CONSERVATION & SINGULAR     *)
(*            TREES (FORMALIZING ProcessNullCovers.v LINE 40)            *)
(* ===================================================================== *)

Definition is_bin_tree (T : list bool -> bool) : Prop :=
  T [] = true /\ forall (u : list bool) (b : bool), T (u ++ [b]) = true -> T u = true.

Fixpoint stream_prefix (f : BinProcess) (n : nat) : list bool :=
  match n with
  | O => []
  | S k => f O :: stream_prefix (fun i => f (S i)) k
  end.

Lemma stream_prefix_length : forall f n, length (stream_prefix f n) = n.
Proof.
  intros f n. revert f. induction n as [| k IH]; intro f; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma stream_prefix_S_app : forall f n,
  stream_prefix f (S n) = stream_prefix f n ++ [f n].
Proof.
  intros f n. revert f. induction n as [| k IH]; intro f; simpl; [reflexivity |].
  f_equal. exact (IH (fun i => f (S i))).
Qed.

Fixpoint all_bitlists (n : nat) : list (list bool) :=
  match n with
  | O => [[]]
  | S k => flat_map (fun u => [u ++ [false]; u ++ [true]]) (all_bitlists k)
  end.

Lemma in_all_bitlists_iff : forall n u,
  In u (all_bitlists n) <-> length u = n.
Proof.
  induction n as [| k IH]; intro u.
  - cbn [all_bitlists]. split.
    + intros [<- | []]; reflexivity.
    + intro Hl; destruct u; [left; reflexivity | discriminate].
  - cbn [all_bitlists]. rewrite in_flat_map. split.
    + intros [v [Hv [<- | [<- | []]]]]; rewrite length_app, (proj1 (IH v) Hv); simpl; lia.
    + intro Hl. destruct (rev u) as [| b r] eqn:Erev.
      * apply (f_equal (@length bool)) in Erev; rewrite length_rev in Erev; simpl in Erev; lia.
      * assert (Eu : u = rev r ++ [b]).
        { rewrite <- (rev_involutive u), Erev. simpl. reflexivity. }
        exists (rev r). split.
        -- apply IH. rewrite Eu, length_app in Hl; simpl in Hl; lia.
        -- destruct b; [right; left | left]; symmetry; exact Eu.
Qed.

Definition tree_surviving (T : list bool -> bool) (n : nat) : list (list bool) :=
  filter T (all_bitlists n).

Definition tree_measure (T : list bool -> bool) (n : nat) : Q :=
  inject_Z (Z.of_nat (length (tree_surviving T n))) * half_pow n.

(* Dyadic interval associated with u : list bool *)
Fixpoint bits_lo (u : list bool) : Q :=
  match u with
  | [] => 0
  | b :: rest => (if b then (1 # 2) else 0) + (1 # 2) * bits_lo rest
  end.

Definition bits_hi (u : list bool) : Q :=
  bits_lo u + half_pow (length u).

Definition sub_lo (c d : Q) (u : list bool) : Q :=
  c + (d - c) * bits_lo u.

Definition sub_hi (c d : Q) (u : list bool) : Q :=
  c + (d - c) * bits_hi u.

Lemma bits_lo_bounds : forall u : list bool,
  0 <= bits_lo u /\ bits_hi u <= 1.
Proof.
  induction u as [| b rest [IH0 IH1]]; unfold bits_hi in *; cbn [bits_lo length half_pow] in *.
  - lra.
  - destruct b; split; lra.
Qed.

Lemma bits_lo_app : forall u v : list bool,
  bits_lo (u ++ v) == bits_lo u + half_pow (length u) * bits_lo v.
Proof.
  induction u as [| b rest IH]; intro v; cbn [app bits_lo length half_pow].
  - qring.
  - rewrite IH. destruct b; qring.
Qed.

Lemma two_pow_inv_eq_half_pow : forall n : nat,
  1 / two_pow n == half_pow n.
Proof.
  induction n as [| k IH]; cbn [half_pow].
  - vm_compute; reflexivity.
  - rewrite two_pow_succ, <- IH.
    pose proof (two_pow_pos k). field; lra.
Qed.

Lemma bin_partial_shift : forall (f : BinProcess) (k : nat),
  bin_partial f (S k) ==
  (if f O then (1 # 2) else 0) + (1 # 2) * bin_partial (fun i => f (S i)) k.
Proof.
  intros f k. induction k as [| k' IH].
  - cbn [bin_partial bit_val]. destruct (f O); vm_compute; reflexivity.
  - change (bin_partial f (S (S k')))
      with (bin_partial f (S k') + bit_val (f (S k')) / two_pow (S (S k'))).
    change (bin_partial (fun i => f (S i)) (S k'))
      with (bin_partial (fun i => f (S i)) k' + bit_val (f (S k')) / two_pow (S k')).
    rewrite IH, (two_pow_succ (S k')).
    pose proof (two_pow_pos (S k')). field; lra.
Qed.

Lemma bits_lo_stream_prefix : forall (f : BinProcess) (n : nat),
  bits_lo (stream_prefix f n) == bin_partial f n.
Proof.
  intros f n. revert f. induction n as [| k IH]; intro f.
  - reflexivity.
  - cbn [stream_prefix bits_lo]. rewrite IH, bin_partial_shift. reflexivity.
Qed.

Lemma bin_to_real_in_subcell : forall (c d : Q) (f : BinProcess) (n : nat),
  c <= d ->
  proc_in_closed (affine_proc c d (bin_to_real f))
                 (sub_lo c d (stream_prefix f n))
                 (sub_hi c d (stream_prefix f n)).
Proof.
  intros c d f n Hcd eps Heps.
  exists n. intros m Hm.
  unfold affine_proc, bin_to_real, sub_lo, sub_hi, bits_hi.
  rewrite stream_prefix_length, bits_lo_stream_prefix.
  destruct (bin_tail_bound f n m Hm) as [H0 Hhi].
  pose proof (inv_two_pow_pos m) as Hpm.
  rewrite two_pow_inv_eq_half_pow in Hhi.
  assert (Hle_hi : bin_partial f m <= bin_partial f n + half_pow n) by lra.
  assert (L1 : (d - c) * bin_partial f n <= (d - c) * bin_partial f m)
    by (rewrite Qmult_comm, (Qmult_comm (d - c) _); apply Qmult_le_compat_r; lra).
  assert (L2 : (d - c) * bin_partial f m <= (d - c) * (bin_partial f n + half_pow n))
    by (rewrite Qmult_comm, (Qmult_comm (d - c) _); apply Qmult_le_compat_r; lra).
  split; lra.
Qed.

Lemma dyadic_cells_cover_rationals : forall (c d : Q) (n : nat) (q : Q),
  c <= q -> q <= d ->
  exists u : list bool, In u (all_bitlists n) /\ sub_lo c d u <= q /\ q <= sub_hi c d u.
Proof.
  intros c d n. induction n as [| k IH]; intros q Hcq Hqd.
  - exists []. unfold sub_lo, sub_hi, bits_hi; cbn [all_bitlists bits_lo length half_pow].
    split; [left; reflexivity | split; nra].
  - destruct (IH q Hcq Hqd) as [v [Hv [Hlo Hhi]]].
    pose proof (proj1 (in_all_bitlists_iff k v) Hv) as Hlv.
    set (mid := sub_lo c d v + (1 # 2) * (d - c) * half_pow k).
    destruct (Qlt_le_dec q mid) as [Hlt | Hge].
    + exists (v ++ [false]). split.
      * cbn [all_bitlists]. apply in_flat_map. exists v. split; [exact Hv | left; reflexivity].
      * unfold mid in Hlt. unfold sub_lo, sub_hi, bits_hi in *.
        rewrite !bits_lo_app, !length_app. rewrite Hlv in *. cbn [bits_lo length].
        replace (k + 1)%nat with (S k) by lia. cbn [half_pow].
        split; nra.
    + exists (v ++ [true]). split.
      * cbn [all_bitlists]. apply in_flat_map. exists v. split; [exact Hv | right; left; reflexivity].
      * unfold mid in Hge. unfold sub_lo, sub_hi, bits_hi in *.
        rewrite !bits_lo_app, !length_app. rewrite Hlv in *. cbn [bits_lo length].
        replace (k + 1)%nat with (S k) by lia. cbn [half_pow].
        split; nra.
Qed.

(* Decidable single-interval containment test for dyadic cells *)
Definition Qle_b (x y : Q) : bool :=
  if Qlt_le_dec y x then false else true.

Lemma Qle_b_iff : forall x y : Q, Qle_b x y = true <-> x <= y.
Proof.
  intros x y. unfold Qle_b. destruct (Qlt_le_dec y x); split; intro H; try discriminate; try reflexivity; lra.
Qed.

Definition cell_in_single (c d : Q) (olo ohi : nat -> Q) (u : list bool) (k : nat) : bool :=
  Qle_b (olo k) (sub_lo c d u) && Qle_b (sub_hi c d u) (ohi k).

Definition avoid_cover_tree (c d : Q) (olo ohi : nat -> Q) (u : list bool) : bool :=
  forallb (fun k => negb (cell_in_single c d olo ohi u k)) (seq 0 (length u)).

Lemma avoid_cover_tree_is_bin_tree : forall c d olo ohi,
  c <= d -> is_bin_tree (avoid_cover_tree c d olo ohi).
Proof.
  intros c d olo ohi Hcd. split; [reflexivity |].
  intros u b Hub. unfold avoid_cover_tree in *.
  rewrite forallb_forall in *.
  intros k Hk. apply in_seq in Hk.
  assert (Hk' : In k (seq 0 (length (u ++ [b])))) by (rewrite length_app; apply in_seq; simpl; lia).
  pose proof (Hub k Hk') as Hnb.
  destruct (cell_in_single c d olo ohi u k) eqn:Ein; [| reflexivity].
  exfalso. unfold cell_in_single in Ein. apply andb_true_iff in Ein.
  destruct Ein as [E1 E2]. apply Qle_b_iff in E1; apply Qle_b_iff in E2.
  assert (Hsub : sub_lo c d u <= sub_lo c d (u ++ [b]) /\ sub_hi c d (u ++ [b]) <= sub_hi c d u).
  { unfold sub_lo, sub_hi, bits_hi. rewrite bits_lo_app, length_app.
    replace (length u + length [b])%nat with (S (length u)) by (simpl; lia).
    cbn [bits_lo half_pow]. pose proof (half_pow_pos (length u)).
    destruct b.
    - pose proof (half_pow_pos (length u)); split; nra.
    - pose proof (half_pow_pos (length u)); split; nra. }
  assert (Ec' : cell_in_single c d olo ohi (u ++ [b]) k = true).
  { unfold cell_in_single. apply andb_true_iff. split; apply Qle_b_iff; lra. }
  rewrite Ec' in Hnb; discriminate.
Qed.

Lemma surviving_cells_total_len : forall c d T n,
  total_len (map (fun u => (sub_lo c d u, sub_hi c d u)) (tree_surviving T n)) ==
  (d - c) * tree_measure T n.
Proof.
  intros c d T n. unfold tree_surviving, tree_measure.
  assert (Hlen : forall l : list (list bool),
    (forall u, In u l -> length u = n) ->
    total_len (map (fun u => (sub_lo c d u, sub_hi c d u)) l) ==
    (d - c) * (inject_Z (Z.of_nat (length l)) * half_pow n)).
  { intro l. induction l as [| u r IH]; intro Hl.
    - cbn [map total_len fold_right length]. cbn [Z.of_nat]; change (inject_Z 0) with 0. qring.
    - cbn [map total_len fold_right fst snd length].
      fold (total_len (map (fun u0 => (sub_lo c d u0, sub_hi c d u0)) r)).
      rewrite IH by (intros v Hv; apply Hl; right; exact Hv).
      unfold sub_hi, sub_lo, bits_hi. rewrite (Hl u (or_introl eq_refl)).
      rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus.
      change (inject_Z 1) with 1. qring. }
  apply Hlen. intros u Hu. apply filter_In in Hu.
  apply (proj1 (in_all_bitlists_iff n u)), (proj1 Hu).
Qed.

(** ★ SURVIVING DYADIC MEASURE LOWER BOUND FOR SHORT COVERS (0 AXIOMS):
    If (olo, ohi) has partial sums <= B on [c, d], then at EVERY depth n
    the surviving measure of avoid_cover_tree is >= ((d - c) - B) / (d - c)! *)
Theorem avoid_cover_tree_measure_lower_bound :
  forall (c d B : Q) (olo ohi : nat -> Q) (n : nat),
    c < d ->
    (forall k, olo k <= ohi k) ->
    q_sum (fun k => ohi k - olo k) n <= B ->
    ((d - c) - B) / (d - c) <= tree_measure (avoid_cover_tree c d olo ohi) n.
Proof.
  intros c d B olo ohi n Hcd Hle Hsum.
  set (T := avoid_cover_tree c d olo ohi).
  set (L_surv := map (fun u => (sub_lo c d u, sub_hi c d u)) (tree_surviving T n)).
  set (L_aug := seq_intervals olo ohi n ++ L_surv).
  assert (Hval : valid_segs L_aug).
  { unfold L_aug, valid_segs. apply Forall_app. split.
    - apply seq_intervals_valid; exact Hle.
    - apply Forall_forall. intros p Hp. apply in_map_iff in Hp.
      destruct Hp as [u [<- _]]. cbn [fst snd]. unfold sub_lo, sub_hi, bits_hi.
      pose proof (half_pow_pos (length u)).
      assert (0 <= (d - c) * half_pow (length u)) by (apply Qmult_le_0_compat; lra). lra. }
  assert (Hcov : covers_open_rationals L_aug c d).
  { intros q Hcq Hqd.
    destruct (dyadic_cells_cover_rationals c d n q ltac:(lra) ltac:(lra)) as [u [Hu [Hulo Huhi]]].
    pose proof (proj1 (in_all_bitlists_iff n u) Hu) as Hlu.
    destruct (T u) eqn:ETu.
    - exists (sub_lo c d u, sub_hi c d u). split.
      + unfold L_aug. apply in_or_app. right. unfold L_surv, tree_surviving.
        apply in_map_iff. exists u. split; [reflexivity | apply filter_In; split; assumption].
      + cbn [fst snd]; split; assumption.
    - unfold T, avoid_cover_tree in ETu. rewrite Hlu in ETu.
      assert (Hex : exists k, In k (seq 0 n) /\ cell_in_single c d olo ohi u k = true).
      { clear -ETu. induction (seq 0 n) as [| k r IH]; simpl in ETu; [discriminate |].
        destruct (cell_in_single c d olo ohi u k) eqn:Ek; simpl in ETu.
        - exists k; split; [left; reflexivity | exact Ek].
        - destruct (IH ETu) as [k' [Hk' Ek']]; exists k'; split; [right; exact Hk' | exact Ek']. }
      destruct Hex as [k [Hk Ek]].
      unfold cell_in_single in Ek; apply andb_true_iff in Ek.
      destruct Ek as [E1 E2]; apply Qle_b_iff in E1; apply Qle_b_iff in E2.
      exists (olo k, ohi k). split.
      + unfold L_aug, seq_intervals. apply in_or_app; left.
        change (olo k, ohi k) with ((fun i : nat => (olo i, ohi i)) k).
        apply in_map; exact Hk.
      + cbn [fst snd]; split; lra. }
  pose proof (finite_cover_length_lower_bound L_aug c d Hval Hcov) as Hlb.
  unfold L_aug, L_surv in Hlb.
  rewrite total_len_app, seq_intervals_total_len, surviving_cells_total_len in Hlb.
  assert (Hge : (d - c) - B <= (d - c) * tree_measure T n) by lra.
  assert (Hinv : 0 < / (d - c)) by (apply Qinv_lt_0_compat; lra).
  assert (Hmul : ((d - c) - B) * / (d - c) <= ((d - c) * tree_measure T n) * / (d - c))
    by (apply Qmult_le_compat_r; lra).
  assert (Erhs : ((d - c) * tree_measure T n) * / (d - c) == tree_measure T n) by (field; lra).
  unfold Qdiv. fold T. lra.
Qed.

(* Exact dyadic mass conservation on binary trees *)
Definition layer_dead (T : list bool -> bool) (n : nat) : list (list bool) :=
  filter (fun u => negb (T u))
         (flat_map (fun v => [v ++ [false]; v ++ [true]]) (tree_surviving T n)).

Fixpoint min_dead_words (T : list bool -> bool) (N : nat) : list (list bool) :=
  match N with
  | O => []
  | S n => min_dead_words T n ++ layer_dead T n
  end.

Fixpoint dyadic_weight_sum (l : list (list bool)) : Q :=
  match l with
  | [] => 0
  | u :: r => half_pow (length u) + dyadic_weight_sum r
  end.

Lemma dyadic_weight_sum_app : forall l1 l2,
  dyadic_weight_sum (l1 ++ l2) == dyadic_weight_sum l1 + dyadic_weight_sum l2.
Proof.
  induction l1 as [| u r IH]; intro l2; simpl; [qring | rewrite IH; qring].
Qed.

Lemma tree_surviving_S : forall T n,
  is_bin_tree T ->
  tree_surviving T (S n) =
  filter T (flat_map (fun v => [v ++ [false]; v ++ [true]]) (tree_surviving T n)).
Proof.
  intros T n [_ Hpref]. unfold tree_surviving. cbn [all_bitlists].
  induction (all_bitlists n) as [| v r IH]; simpl; [reflexivity |].
  destruct (T v) eqn:Ev; simpl.
  - destruct (T (v ++ [false])) eqn:E0; destruct (T (v ++ [true])) eqn:E1; simpl; congruence.
  - assert (E0 : T (v ++ [false]) = false)
      by (destruct (T (v ++ [false])) eqn:H0; [rewrite (Hpref v false H0) in Ev; discriminate | reflexivity]).
    assert (E1 : T (v ++ [true]) = false)
      by (destruct (T (v ++ [true])) eqn:H1; [rewrite (Hpref v true H1) in Ev; discriminate | reflexivity]).
    rewrite E0, E1. exact IH.
Qed.

Lemma partition_children_weight : forall (T : list bool -> bool) (n : nat) (l : list (list bool)),
  (forall v, In v l -> length v = n) ->
  dyadic_weight_sum (filter (fun u => negb (T u)) (flat_map (fun v => [v ++ [false]; v ++ [true]]) l)) +
  inject_Z (Z.of_nat (length (filter T (flat_map (fun v => [v ++ [false]; v ++ [true]]) l)))) * half_pow (S n) ==
  inject_Z (Z.of_nat (length l)) * half_pow n.
Proof.
  intros T n l. induction l as [| v r IH]; intro Hlen.
  - cbn [flat_map filter dyadic_weight_sum length]. cbn [Z.of_nat]; change (inject_Z 0) with 0. qring.
  - cbn [flat_map app filter negb length].
    assert (Hlv : length v = n) by (apply Hlen; left; reflexivity).
    assert (Hr : forall w, In w r -> length w = n) by (intros w Hw; apply Hlen; right; exact Hw).
    pose proof (IH Hr) as IHr.
    rewrite Nat2Z.inj_succ; unfold Z.succ; rewrite inject_Z_plus; change (inject_Z 1) with 1.
    destruct (T (v ++ [false])) eqn:E0; destruct (T (v ++ [true])) eqn:E1;
    cbn [negb dyadic_weight_sum length];
    repeat rewrite ?Nat2Z.inj_succ; unfold Z.succ; repeat rewrite ?inject_Z_plus;
    change (inject_Z 1) with 1;
    repeat rewrite ?length_app, ?Hlv;
    cbn [length];
    repeat replace (n + 1)%nat with (S n) by lia;
    cbn [half_pow] in *; nra.
Qed.

(** ★ EXACT DYADIC MASS CONSERVATION ON BINARY TREES (0 AXIOMS):
    At every depth N, the sum of weights 2^(-|u|) of minimal dead words of
    length <= N plus the surviving measure at depth N equals 1! *)
Theorem tree_dead_plus_surviving_eq_1 : forall (T : list bool -> bool) (N : nat),
  is_bin_tree T ->
  dyadic_weight_sum (min_dead_words T N) + tree_measure T N == 1.
Proof.
  intros T N HT. induction N as [| n IH].
  - cbn [min_dead_words dyadic_weight_sum]. unfold tree_measure, tree_surviving.
    cbn [all_bitlists filter]. rewrite (proj1 HT). cbn [length half_pow].
    change (inject_Z (Z.of_nat 1)) with 1. qring.
  - cbn [min_dead_words]. rewrite dyadic_weight_sum_app.
    unfold tree_measure. rewrite (tree_surviving_S T n HT).
    unfold layer_dead.
    assert (Hstep :
      dyadic_weight_sum
        (filter (fun u => negb (T u))
                (flat_map (fun v => [v ++ [false]; v ++ [true]]) (tree_surviving T n))) +
      inject_Z (Z.of_nat (length (filter T (flat_map (fun v => [v ++ [false]; v ++ [true]]) (tree_surviving T n))))) *
      half_pow (S n) == tree_measure T n).
    { unfold tree_measure. apply partition_children_weight.
      intros v Hv. unfold tree_surviving in Hv. apply filter_In in Hv.
      apply (proj1 (in_all_bitlists_iff n v)), (proj1 Hv). }
    lra.
Qed.

(* Bijection between list bool and nat for enumerating minimal dead words *)
Fixpoint pos_to_bits (p : positive) : list bool :=
  match p with
  | xH => []
  | xO p' => false :: pos_to_bits p'
  | xI p' => true :: pos_to_bits p'
  end.

Fixpoint bits_to_pos (u : list bool) : positive :=
  match u with
  | [] => xH
  | false :: rest => xO (bits_to_pos rest)
  | true :: rest => xI (bits_to_pos rest)
  end.

Lemma pos_to_bits_inv : forall u, pos_to_bits (bits_to_pos u) = u.
Proof. induction u as [| [|] rest IH]; simpl; congruence. Qed.

Lemma bits_to_pos_inv : forall p, bits_to_pos (pos_to_bits p) = p.
Proof. induction p as [p IH | p IH |]; simpl; congruence. Qed.

Lemma pos_to_bits_len_le : forall p : positive,
  (length (pos_to_bits p) <= Pos.to_nat p)%nat.
Proof.
  induction p as [p IH | p IH |]; simpl.
  - rewrite Pos2Nat.inj_xI. pose proof (Pos2Nat.is_pos p); lia.
  - rewrite Pos2Nat.inj_xO. pose proof (Pos2Nat.is_pos p); lia.
  - lia.
Qed.

Definition decode_bits (k : nat) : list bool :=
  pos_to_bits (Pos.of_nat (S k)).

Definition encode_bits (u : list bool) : nat :=
  pred (Pos.to_nat (bits_to_pos u)).

Lemma decode_encode_bits : forall u : list bool,
  decode_bits (encode_bits u) = u.
Proof.
  intro u. unfold decode_bits, encode_bits.
  pose proof (Pos2Nat.is_pos (bits_to_pos u)) as Hp.
  replace (S (pred (Pos.to_nat (bits_to_pos u)))) with (Pos.to_nat (bits_to_pos u)) by lia.
  rewrite Pos2Nat.id. apply pos_to_bits_inv.
Qed.

Lemma encode_decode_bits : forall k : nat,
  encode_bits (decode_bits k) = k.
Proof.
  intro k. unfold encode_bits, decode_bits.
  rewrite bits_to_pos_inv, (Nat2Pos.id (S k)) by lia. reflexivity.
Qed.

Lemma decode_bits_len_le : forall k : nat,
  (length (decode_bits k) <= S k)%nat.
Proof.
  intro k. unfold decode_bits.
  eapply Nat.le_trans; [apply pos_to_bits_len_le |].
  rewrite (Nat2Pos.id (S k)) by lia. lia.
Qed.

(* Decidable predicate for minimal dead words *)
Definition is_min_dead_b (T : list bool -> bool) (u : list bool) : bool :=
  match rev u with
  | [] => false
  | _ :: r => T (rev r) && negb (T u)
  end.

Lemma is_min_dead_in_words : forall T u N,
  is_min_dead_b T u = true ->
  (length u <= N)%nat ->
  In u (min_dead_words T N).
Proof.
  intros T u N Hmd Hlen.
  unfold is_min_dead_b in Hmd.
  destruct (rev u) as [| b r] eqn:Erev; [discriminate |].
  apply andb_true_iff in Hmd. destruct Hmd as [Htr Hnu].
  assert (Eu : u = rev r ++ [b]) by (rewrite <- (rev_involutive u), Erev; reflexivity).
  set (m := length (rev r)).
  assert (Hlu : length u = S m) by (rewrite Eu, length_app; unfold m; simpl; lia).
  assert (HmN : (S m <= N)%nat) by lia.
  assert (Hin_layer : In u (layer_dead T m)).
  { unfold layer_dead. apply filter_In. split; [| exact Hnu].
    apply in_flat_map. exists (rev r). split.
    - unfold tree_surviving. apply filter_In. split; [| exact Htr].
      apply in_all_bitlists_iff. reflexivity.
    - rewrite Eu. destruct b; [right; left | left]; reflexivity. }
  clear -Hin_layer HmN.
  induction HmN as [| N' Hle IH]; cbn [min_dead_words].
  - apply in_or_app; right; exact Hin_layer.
  - apply in_or_app; left; exact IH.
Qed.

Fixpoint first_dead_len (T : list bool -> bool) (f : BinProcess) (n : nat) : nat :=
  match n with
  | O => O
  | S k =>
      if T (stream_prefix f k) then
        if T (stream_prefix f (S k)) then O else S k
      else first_dead_len T f k
  end.

Lemma first_dead_len_spec : forall T f n,
  T [] = true ->
  T (stream_prefix f n) = false ->
  let m := first_dead_len T f n in
  (1 <= m <= n)%nat /\ is_min_dead_b T (stream_prefix f m) = true.
Proof.
  intros T f n H0. induction n as [| k IH]; intro Hfn; cbv zeta.
  - cbn [stream_prefix] in Hfn. congruence.
  - cbn [first_dead_len].
    destruct (T (stream_prefix f k)) eqn:Ek.
    + rewrite Hfn. split; [lia |].
      unfold is_min_dead_b.
      rewrite stream_prefix_S_app, rev_unit.
      rewrite rev_involutive, Ek, <- stream_prefix_S_app, Hfn. reflexivity.
    + destruct (IH eq_refl) as [Hm Hmd]. split; [lia | exact Hmd].
Qed.

(* Coded segment and singular-tree null cover *)
Definition coded_segment (c d : Q) (x : RealProcess) : Prop :=
  exists f : BinProcess, x ~~ affine_proc c d (bin_to_real f).

Lemma coded_segment_in_segment : forall c d x,
  c <= d -> coded_segment c d x -> segment_points c d x.
Proof.
  intros c d x Hcd [f Hf]. split.
  - apply (equiv_cauchy_l (affine_proc c d (bin_to_real f))).
    + apply process_equiv_sym; exact Hf.
    + apply affine_proc_Cauchy, bin_to_real_is_Cauchy_0ax.
  - apply proc_in_closed_equiv with (x := affine_proc c d (bin_to_real f)).
    + apply process_equiv_sym; exact Hf.
    + pose proof (bin_to_real_in_subcell c d f 0%nat Hcd) as H0.
      cbn [stream_prefix sub_lo sub_hi bits_hi bits_lo length half_pow] in H0.
      apply proc_in_closed_mono with (lo := c + (d - c) * 0) (hi := c + (d - c) * (0 + 1));
        [lra | lra | exact H0].
Qed.

Lemma null_set_coded_affine_iff : forall c d : Q, c < d ->
  (null_set (coded_segment 0 1) <-> null_set (coded_segment c d)).
Proof.
  intros c d Hcd. split.
  - intros [lo [hi [mu [Hcov Hz]]]].
    exists (fun n k => c + (d - c) * lo n k),
           (fun n k => c + (d - c) * hi n k),
           (fun n => (d - c) * mu n).
    split.
    + intro n. destruct (Hcov n) as [Hle [Hc Hs]]. split; [| split].
      * intro k. pose proof (Hle k).
        assert ((d - c) * lo n k <= (d - c) * hi n k)
          by (rewrite Qmult_comm, (Qmult_comm (d - c) _); apply Qmult_le_compat_r; lra).
        lra.
      * intros x [f Hf].
        assert (Hf01 : coded_segment 0 1 (bin_to_real f)).
        { exists f. intros eps Heps; exists 0%nat; intros m _.
          unfold affine_proc. assert (E : bin_to_real f m - (0 + (1 - 0) * bin_to_real f m) == 0) by qring.
          rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
        destruct (Hc _ Hf01) as [k Hk]. exists k.
        apply proc_in_closed_equiv with (x := affine_proc c d (bin_to_real f)).
        -- apply process_equiv_sym; exact Hf.
        -- apply affine_proc_in_closed; [lra | exact Hk].
      * intro N. pose proof (Hs N).
        assert (E : q_sum (fun k => (c + (d - c) * hi n k) - (c + (d - c) * lo n k)) N ==
                    (d - c) * q_sum (fun k => hi n k - lo n k) N).
        { clear; induction N as [| N' IH]; cbn [q_sum]; [qring | rewrite IH; qring]. }
        rewrite E, Qmult_comm, (Qmult_comm (d - c) (mu n)).
        apply Qmult_le_compat_r; lra.
    + intros eps Heps.
      assert (He2 : 0 < eps / (d - c)) by (apply Qlt_shift_div_l; lra).
      destruct (Hz _ He2) as [N HN]. exists N. intros n Hn.
      pose proof (HN n Hn). unfold const_process in *.
      assert (Ed : (d - c) * mu n - 0 == (d - c) * (mu n - 0)) by qring.
      rewrite (Qabs_wd _ _ Ed), Qabs_Qmult, (Qabs_pos (d - c)) by lra.
      apply Qlt_le_trans with ((d - c) * (eps / (d - c))).
      * rewrite Qmult_comm, (Qmult_comm (d - c) _). apply Qmult_lt_compat_r; lra.
      * assert (Eq : (d - c) * (eps / (d - c)) == eps) by (field; lra). lra.
  - intros [lo [hi [mu [Hcov Hz]]]].
    exists (fun n k => (lo n k - c) / (d - c)),
           (fun n k => (hi n k - c) / (d - c)),
           (fun n => mu n / (d - c)).
    split.
    + intro n. destruct (Hcov n) as [Hle [Hc Hs]]. split; [| split].
      * intro k. unfold Qdiv. apply Qmult_le_compat_r; [pose proof (Hle k); lra |].
        apply Qlt_le_weak, Qinv_lt_0_compat; lra.
      * intros x [f Hf].
        assert (Hfcd : coded_segment c d (affine_proc c d (bin_to_real f)))
          by (exists f; apply process_equiv_refl).
        destruct (Hc _ Hfcd) as [k Hk]. exists k.
        apply proc_in_closed_equiv with (x := affine_proc 0 1 (bin_to_real f));
          [| apply proc_in_closed_equiv with (x := inv_affine_proc c d (affine_proc c d (bin_to_real f)))].
        -- apply process_equiv_sym; exact Hf.
        -- intros eps Heps; exists 0%nat; intros m _.
           unfold inv_affine_proc, affine_proc.
           assert (E : ((c + (d - c) * bin_to_real f m - c) / (d - c)) - (0 + (1 - 0) * bin_to_real f m) == 0)
             by (field; lra).
           rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
        -- intros eps Heps.
           assert (He2 : 0 < eps * (d - c)) by (apply Qmult_lt_0_compat; lra).
           destruct (Hk _ He2) as [M HM]. exists M. intros m Hm.
           destruct (HM m Hm) as [L1 L2]. unfold inv_affine_proc.
           assert (Hinv : 0 < / (d - c)) by (apply Qinv_lt_0_compat; lra).
           assert (A1 : (lo n k - eps * (d - c) - c) * / (d - c) < (affine_proc c d (bin_to_real f) m - c) * / (d - c))
             by (apply Qmult_lt_compat_r; lra).
           assert (A2 : (affine_proc c d (bin_to_real f) m - c) * / (d - c) < (hi n k + eps * (d - c) - c) * / (d - c))
             by (apply Qmult_lt_compat_r; lra).
           assert (E1 : (lo n k - eps * (d - c) - c) * / (d - c) == (lo n k - c) / (d - c) - eps) by (field; lra).
           assert (E2 : (hi n k + eps * (d - c) - c) * / (d - c) == (hi n k - c) / (d - c) + eps) by (field; lra).
           unfold Qdiv in *; split; lra.
      * intro N. pose proof (Hs N).
        assert (E : q_sum (fun k => (hi n k - c) / (d - c) - (lo n k - c) / (d - c)) N ==
                    q_sum (fun k => hi n k - lo n k) N / (d - c)).
        { clear -Hcd. induction N as [| N' IH]; cbn [q_sum]; [unfold Qdiv; nra | rewrite IH; unfold Qdiv; nra]. }
        rewrite E. unfold Qdiv. apply Qmult_le_compat_r; [assumption |].
        apply Qlt_le_weak, Qinv_lt_0_compat; lra.
    + intros eps Heps.
      assert (He2 : 0 < eps * (d - c)) by (apply Qmult_lt_0_compat; lra).
      destruct (Hz _ He2) as [N HN]. exists N. intros n Hn.
      pose proof (HN n Hn). unfold const_process in *.
      assert (Ed : mu n / (d - c) - 0 == (mu n - 0) * / (d - c)) by (field; lra).
      rewrite (Qabs_wd _ _ Ed), Qabs_Qmult.
      assert (Hinv : 0 < / (d - c)) by (apply Qinv_lt_0_compat; lra).
      rewrite (Qabs_pos (/ (d - c))) by lra.
      apply Qlt_le_trans with ((eps * (d - c)) * / (d - c)).
      * apply Qmult_lt_compat_r; assumption.
      * assert (Eq : (eps * (d - c)) * / (d - c) == eps) by (field; lra). lra.
Qed.

(* Multi-block concatenation of minimal dead words for self-similar coded cover *)
Fixpoint is_dead_chain_b (T : list bool -> bool) (m : nat) (w : list bool) : bool :=
  match m with
  | O => match w with [] => true | _ => false end
  | S m' =>
      existsb (fun k =>
        let u1 := firstn k w in
        let u2 := skipn k w in
        is_min_dead_b T u1 && is_dead_chain_b T m' u2) (seq 1 (length w))
  end.

Definition dead_chain_lo (T : list bool -> bool) (m k : nat) : Q :=
  let w := decode_bits k in
  if is_dead_chain_b T m w then bits_lo w else 0.

Definition dead_chain_hi (T : list bool -> bool) (m k : nat) : Q :=
  let w := decode_bits k in
  if is_dead_chain_b T m w then bits_hi w else 0.

Fixpoint dead_chains_upto (T : list bool -> bool) (N m : nat) : list (list bool) :=
  match m with
  | O => [[]]
  | S m' =>
      flat_map (fun u => map (fun v => u ++ v) (dead_chains_upto T N m'))
               (min_dead_words T N)
  end.

Lemma dead_chains_upto_weight : forall T N m,
  dyadic_weight_sum (dead_chains_upto T N m) ==
  qpow (dyadic_weight_sum (min_dead_words T N)) m.
Proof.
  intros T N m. induction m as [| m' IH].
  - cbn [dead_chains_upto dyadic_weight_sum length half_pow qpow]. qring.
  - cbn [dead_chains_upto qpow].
    assert (Hmap : forall u (l : list (list bool)),
      dyadic_weight_sum (map (fun v => u ++ v) l) ==
      half_pow (length u) * dyadic_weight_sum l).
    { intros u l. induction l as [| v r IHr]; cbn [map dyadic_weight_sum]; [qring |].
      rewrite IHr, length_app.
      assert (Hp : forall a b, half_pow (a + b) == half_pow a * half_pow b).
      { clear; induction a as [| a' IHa]; intro b; cbn [Nat.add half_pow]; [qring | rewrite IHa; qring]. }
      rewrite Hp; qring. }
    assert (Hfm : forall l : list (list bool),
      dyadic_weight_sum (flat_map (fun u => map (fun v => u ++ v) (dead_chains_upto T N m')) l) ==
      dyadic_weight_sum l * dyadic_weight_sum (dead_chains_upto T N m')).
    { intro l. induction l as [| u r IHr]; cbn [flat_map dyadic_weight_sum]; [qring |].
      rewrite dyadic_weight_sum_app, Hmap, IHr; qring. }
    rewrite Hfm, IH. reflexivity.
Qed.

Lemma is_dead_chain_in_upto : forall T m w N,
  (length w <= N)%nat ->
  is_dead_chain_b T m w = true ->
  In w (dead_chains_upto T N m).
Proof.
  intros T m. induction m as [| m' IH]; intros w N Hlen Hdc.
  - cbn [is_dead_chain_b] in Hdc. destruct w; [left; reflexivity | discriminate].
  - cbn [is_dead_chain_b] in Hdc. apply existsb_exists in Hdc.
    destruct Hdc as [k [Hk Hconj]].
    apply in_seq in Hk. apply andb_true_iff in Hconj.
    destruct Hconj as [Hu1 Hu2].
    set (u1 := firstn k w) in *; set (u2 := skipn k w) in *.
    assert (Ew : w = u1 ++ u2) by (symmetry; apply firstn_skipn).
    assert (Hlu1 : (length u1 <= N)%nat) by (rewrite Ew, length_app in Hlen; lia).
    assert (Hlu2 : (length u2 <= N)%nat) by (rewrite Ew, length_app in Hlen; lia).
    cbn [dead_chains_upto]. apply in_flat_map.
    exists u1. split.
    + apply is_min_dead_in_words; assumption.
    + rewrite Ew. apply in_map_iff. exists u2. split; [reflexivity | apply IH; assumption].
Qed.

Lemma is_dead_chain_concat : forall T m u1 u2,
  (1 <= length u1)%nat ->
  is_min_dead_b T u1 = true ->
  is_dead_chain_b T m u2 = true ->
  is_dead_chain_b T (S m) (u1 ++ u2) = true.
Proof.
  intros T m u1 u2 Hlen1 Hu1 Hu2. cbn [is_dead_chain_b].
  apply existsb_exists. exists (length u1). split.
  - rewrite length_app. apply in_seq. lia.
  - rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
    rewrite skipn_app, Nat.sub_diag, skipn_O, skipn_all, app_nil_l.
    rewrite Hu1, Hu2. reflexivity.
Qed.

Lemma stream_prefix_add : forall (f : BinProcess) (a b : nat),
  stream_prefix f (a + b) = stream_prefix f a ++ stream_prefix (fun i => f (a + i)%nat) b.
Proof.
  intros f a. revert f. induction a as [| a' IH]; intros f b; simpl.
  - reflexivity.
  - f_equal. exact (IH (fun i => f (S i)) b).
Qed.

Lemma stream_hit_dead_chain : forall T f m,
  T [] = true ->
  (forall g : BinProcess, exists n : nat, T (stream_prefix g n) = false) ->
  exists L : nat, is_dead_chain_b T m (stream_prefix f L) = true.
Proof.
  intros T f m H0 Hbar. revert f.
  induction m as [| m' IH]; intro f.
  - exists 0%nat. reflexivity.
  - destruct (Hbar f) as [n1 Hn1].
    pose proof (first_dead_len_spec T f n1 H0 Hn1) as [[Hm1_lo Hm1_hi] Hmd1].
    set (L1 := first_dead_len T f n1) in *.
    destruct (IH (fun i => f (L1 + i)%nat)) as [L2 HL2].
    exists (L1 + L2)%nat. rewrite stream_prefix_add.
    apply is_dead_chain_concat; [rewrite stream_prefix_length; lia | exact Hmd1 | exact HL2].
Qed.

Fixpoint remove_one_word (u : list bool) (l : list (list bool)) : list (list bool) :=
  match l with
  | [] => []
  | v :: r => if list_eq_dec bool_dec u v then r else v :: remove_one_word u r
  end.

Lemma remove_one_word_sum : forall u l,
  In u l ->
  dyadic_weight_sum l == half_pow (length u) + dyadic_weight_sum (remove_one_word u l).
Proof.
  intros u l Hin. induction l as [| v r IH]; [destruct Hin |].
  cbn [dyadic_weight_sum remove_one_word].
  destruct (list_eq_dec bool_dec u v) as [-> | Hne]; [qring |].
  destruct Hin as [Heq | Hin']; [symmetry in Heq; contradiction |].
  cbn [dyadic_weight_sum]. rewrite (IH Hin'). qring.
Qed.

Lemma dyadic_weight_sum_nonneg : forall l, 0 <= dyadic_weight_sum l.
Proof.
  induction l as [| u r IH]; cbn [dyadic_weight_sum]; [lra | pose proof (half_pow_pos (length u)); lra].
Qed.

Lemma dyadic_weight_sublist_le : forall (ws : list (list bool)) (pool : list (list bool)),
  NoDup ws ->
  (forall w, In w ws -> In w pool) ->
  dyadic_weight_sum ws <= dyadic_weight_sum pool.
Proof.
  intros ws. induction ws as [| u r IH]; intros pool Hnd Hsub.
  - cbn [dyadic_weight_sum]. apply dyadic_weight_sum_nonneg.
  - inversion Hnd as [| u0 r0 Hni Hnd_r]; subst u0 r0.
    pose proof (Hsub u (or_introl eq_refl)) as Hu_in.
    rewrite (remove_one_word_sum u pool Hu_in).
    cbn [dyadic_weight_sum].
    assert (Hle : dyadic_weight_sum r <= dyadic_weight_sum (remove_one_word u pool)).
    { apply IH; [exact Hnd_r |].
      intros z Hz. assert (Hz_ne : z <> u) by (intro Heq; subst z; exact (Hni Hz)).
      pose proof (Hsub z (or_intror Hz)) as Hzp.
      clear -Hz_ne Hzp. induction pool as [| v pr IHp]; [destruct Hzp |].
      cbn [remove_one_word]. destruct (list_eq_dec bool_dec u v) as [-> | Huv].
      - destruct Hzp as [-> | Hzp']; [contradiction | exact Hzp'].
      - destruct Hzp as [-> | Hzp']; [left; reflexivity | right; exact (IHp Hzp')]. }
    lra.
Qed.

(** ★ SINGULAR TREE -> NULL CODED CONTINUUM (0 AXIOMS, FORMALIZING ProcessNullCovers.v LINE 40):
    If a decidable binary tree T has surviving measure >= delta > 0 at all
    depths while every bitstream eventually exits T (as Kleene-Kucera trees
    do in RUSS), then coded_segment c d is a null_set for EVERY [c, d]! *)
Theorem singular_tree_yields_null_coded_segment :
  forall (T : list bool -> bool) (delta : Q),
    is_bin_tree T ->
    0 < delta ->
    (forall n : nat, delta <= tree_measure T n) ->
    (forall f : BinProcess, exists n : nat, T (stream_prefix f n) = false) ->
    forall c d : Q, c <= d -> null_set (coded_segment c d).
Proof.
  intros T delta HT Hdelta Hfat Hbar c d Hcd.
  destruct (Qlt_le_dec c d) as [Hlt | Heq].
  - apply (proj1 (null_set_coded_affine_iff c d Hlt)).
    assert (Hd1 : delta <= 1).
    { pose proof (Hfat 0%nat) as H0. unfold tree_measure, tree_surviving in H0.
      cbn [all_bitlists filter] in H0. rewrite (proj1 HT) in H0.
      cbn [length half_pow] in H0. change (inject_Z (Z.of_nat 1)) with 1 in H0. lra. }
    set (r := 1 - delta).
    assert (Hr0 : 0 <= r) by (unfold r; lra).
    assert (Hr1 : r < 1) by (unfold r; lra).
    exists (dead_chain_lo T), (dead_chain_hi T), (qpow r).
    split.
    + intro m. split; [| split].
      * intro k. unfold dead_chain_lo, dead_chain_hi.
        destruct (is_dead_chain_b T m (decode_bits k)); [| lra].
        unfold bits_hi. pose proof (half_pow_pos (length (decode_bits k))); lra.
      * intros x [f Hf].
        destruct (stream_hit_dead_chain T f m (proj1 HT) Hbar) as [L HL].
        set (w := stream_prefix f L) in *.
        exists (encode_bits w).
        unfold dead_chain_lo, dead_chain_hi. rewrite !decode_encode_bits, !HL.
        apply proc_in_closed_equiv with (x := affine_proc 0 1 (bin_to_real f)).
        -- apply process_equiv_sym; exact Hf.
        -- pose proof (bin_to_real_in_subcell 0 1 f L ltac:(lra)) as Hsub.
           unfold sub_lo, sub_hi in Hsub; fold w in Hsub.
           apply proc_in_closed_mono with
             (lo := 0 + (1 - 0) * bits_lo w) (hi := 0 + (1 - 0) * bits_hi w);
             [lra | lra | exact Hsub].
      * intro K.
        set (ws := filter (is_dead_chain_b T m) (map decode_bits (seq 0 K))).
        assert (Hqsum : q_sum (fun k => dead_chain_hi T m k - dead_chain_lo T m k) K ==
                        dyadic_weight_sum ws).
        { unfold ws; clear. induction K as [| K' IH].
          - cbn [seq map filter dyadic_weight_sum q_sum]; qring.
          - cbn [q_sum]; rewrite seq_S, Nat.add_0_l, map_app, filter_app, dyadic_weight_sum_app, <- IH.
            cbn [map filter]; unfold dead_chain_hi, dead_chain_lo; cbv zeta.
            destruct (is_dead_chain_b T m (decode_bits K')); cbn [dyadic_weight_sum]; unfold bits_hi; qring. }
        rewrite Hqsum.
        assert (Hnd : NoDup ws).
        { unfold ws. apply NoDup_filter.
          assert (Hmap_nd : forall l : list nat, NoDup l -> NoDup (map decode_bits l)).
          { clear; induction l as [| x rl IHl]; intro Hnd0; inversion Hnd0 as [| x0 rl0 Hni Hndr]; subst.
            - constructor.
            - constructor; [| exact (IHl Hndr)].
              intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Heq Hy]].
              assert (x = y) by (rewrite <- (encode_decode_bits x), <- (encode_decode_bits y), Heq; reflexivity).
              subst y; exact (Hni Hy). }
          apply Hmap_nd, seq_NoDup. }
        assert (Hsub : forall w, In w ws -> In w (dead_chains_upto T K m)).
        { intros w Hw. unfold ws in Hw. apply filter_In in Hw.
          destruct Hw as [Hin Hdc]. apply in_map_iff in Hin.
          destruct Hin as [k [<- Hk]]. apply in_seq in Hk.
          apply is_dead_chain_in_upto; [| exact Hdc].
          pose proof (decode_bits_len_le k); lia. }
        apply Qle_trans with (dyadic_weight_sum (dead_chains_upto T K m)).
        -- apply dyadic_weight_sublist_le; assumption.
        -- rewrite dead_chains_upto_weight.
           pose proof (tree_dead_plus_surviving_eq_1 T K HT) as Hcons.
           pose proof (Hfat K) as HfK.
           assert (Hle_r : dyadic_weight_sum (min_dead_words T K) <= r) by (unfold r; lra).
           assert (Hnn_d : 0 <= dyadic_weight_sum (min_dead_words T K)) by apply dyadic_weight_sum_nonneg.
           clear -Hnn_d Hle_r Hr0.
           induction m as [| m' IHm]; cbn [qpow]; [lra |].
           apply Qle_trans with (dyadic_weight_sum (min_dead_words T K) * qpow r m').
           ++ rewrite Qmult_comm, (Qmult_comm (dyadic_weight_sum (min_dead_words T K)) _).
              apply Qmult_le_compat_r; assumption.
           ++ apply Qmult_le_compat_r; [exact Hle_r | apply qpow_nonneg; exact Hr0].
    + exact (qpow_tends_to_zero r Hr0 Hr1).
  - assert (Ecd : d == c) by lra.
    apply null_set_subset with (B := fun x => x ~~ const_process c); [| apply point_null].
    intros x [f Hf] eps Heps.
    destruct (Hf eps Heps) as [N HN]. exists N. intros m Hm.
    pose proof (HN m Hm) as Hm0. unfold affine_proc, const_process in *.
    assert (Ed : x m - c == x m - (c + (d - c) * bin_to_real f m)) by nra.
    rewrite (Qabs_wd _ _ Ed). exact Hm0.
Qed.


(* ===================================================================== *)
(*  PART IV: REVERSE-MATHEMATICAL EQUIVALENCES (WKL, WWKL, MEASURE FAN)  *)
(*           AND CHOICE-FREE CLASSICAL PROOF (0 AXIOMS)                  *)
(* ===================================================================== *)

Definition inf_bin_tree (T : list bool -> bool) : Prop :=
  forall n : nat, exists u : list bool, length u = n /\ T u = true.

Definition WKL : Prop :=
  forall T : list bool -> bool,
    is_bin_tree T ->
    inf_bin_tree T ->
    exists f : BinProcess, forall n : nat, T (stream_prefix f n) = true.

Definition WWKL : Prop :=
  forall (T : list bool -> bool) (delta : Q),
    is_bin_tree T ->
    0 < delta ->
    (forall n : nat, delta <= tree_measure T n) ->
    exists f : BinProcess, forall n : nat, T (stream_prefix f n) = true.

Definition WWKL_contrapos : Prop :=
  forall (T : list bool -> bool) (delta : Q),
    is_bin_tree T ->
    0 < delta ->
    (~ exists f : BinProcess, forall n : nat, T (stream_prefix f n) = true) ->
    ~ (forall n : nat, delta <= tree_measure T n).

Definition Measure_Fan_Neg : Prop :=
  forall (T : list bool -> bool) (delta : Q),
    is_bin_tree T ->
    0 < delta ->
    (forall f : BinProcess, exists n : nat, T (stream_prefix f n) = false) ->
    ~ (forall n : nat, delta <= tree_measure T n).

Theorem wkl_implies_wwkl : WKL -> WWKL.
Proof.
  intros HWKL T delta HT Hdelta Hfat.
  apply HWKL; [exact HT |].
  intro n. pose proof (Hfat n) as Hn.
  unfold tree_measure in Hn.
  destruct (tree_surviving T n) as [| u rest] eqn:Esurv.
  - cbn [length Z.of_nat] in Hn. change (inject_Z 0) with 0 in Hn.
    assert (Ez : 0 * half_pow n == 0) by qring. lra.
  - exists u. assert (Hu : In u (tree_surviving T n)) by (rewrite Esurv; left; reflexivity).
    unfold tree_surviving in Hu. apply filter_In in Hu.
    destruct Hu as [Hall HTu].
    split; [apply (proj1 (in_all_bitlists_iff n u)); exact Hall | exact HTu].
Qed.

Theorem wwkl_implies_contrapos : WWKL -> WWKL_contrapos.
Proof.
  intros HWWKL T delta HT Hdelta Hno Hfat.
  apply Hno. exact (HWWKL T delta HT Hdelta Hfat).
Qed.

Theorem contrapos_implies_measure_fan_neg : WWKL_contrapos -> Measure_Fan_Neg.
Proof.
  intros Hcp T delta HT Hdelta Hbar Hfat.
  apply (Hcp T delta HT Hdelta); [| exact Hfat].
  intros [f Hf]. destruct (Hbar f) as [n Hn].
  pose proof (Hf n) as Hfn. congruence.
Qed.

Lemma half_pow_k5_cov_radius2 : forall k : nat,
  half_pow (k + 5) == (1 # 2) * cov_radius 2 k.
Proof.
  induction k as [| k' IH].
  - vm_compute. reflexivity.
  - replace (S k' + 5)%nat with (S (k' + 5)) by lia.
    unfold cov_radius in *. cbn [half_pow] in *. lra.
Qed.

(** Key extraction: any null_set cover of coded_segment c d (c < d) yields a
    decidable binary tree with surviving measure >= 1/4 at EVERY depth where
    EVERY bitstream exits the tree! *)
Lemma null_coded_segment_gives_singular_tree : forall c d : Q,
  c < d ->
  null_set (coded_segment c d) ->
  exists T : list bool -> bool,
    is_bin_tree T /\
    (forall n : nat, (1 # 4) <= tree_measure T n) /\
    (forall f : BinProcess, exists n : nat, T (stream_prefix f n) = false).
Proof.
  intros c d Hcd Hnull.
  set (w := d - c).
  assert (Hw : 0 < w) by (unfold w; lra).
  destruct (null_set_eps (coded_segment c d) Hnull ((1 # 2) * w) ltac:(lra))
    as [lo [hi [Hle [Hcov Hsum]]]].
  set (rad := fun k : nat => w * cov_radius 2 k).
  set (olo := fun k : nat => lo k - rad k).
  set (ohi := fun k : nat => hi k + rad k).
  assert (Hrad_pos : forall k, 0 < rad k).
  { intro k. unfold rad. apply Qmult_lt_0_compat; [exact Hw | apply cov_radius_pos]. }
  assert (Holo_le : forall k, olo k <= ohi k).
  { intro k. pose proof (Hle k); pose proof (Hrad_pos k); unfold olo, ohi; lra. }
  assert (Hsum_34 : forall n : nat, q_sum (fun k => ohi k - olo k) n <= (3 # 4) * w).
  { intro n.
    assert (Hsplit : q_sum (fun k => ohi k - olo k) n ==
                     q_sum (fun k => hi k - lo k) n + w * q_sum (fun k => 2 * cov_radius 2 k) n).
    { clear; induction n as [| n' IH]; cbn [q_sum]; [qring | rewrite IH; unfold ohi, olo, rad; qring]. }
    pose proof (Hsum n) as Hs1.
    pose proof (cov_radius_sum 2 n) as Hcr.
    assert (Eh2 : half_pow 2 == 1 # 4) by (vm_compute; reflexivity).
    rewrite Eh2 in Hcr.
    pose proof (half_pow_pos n) as Hhpn.
    nra. }
  exists (avoid_cover_tree c d olo ohi).
  split; [apply avoid_cover_tree_is_bin_tree; lra | split].
  - intro n.
    pose proof (avoid_cover_tree_measure_lower_bound c d ((3 # 4) * w) olo ohi n Hcd Holo_le (Hsum_34 n)) as Hlb.
    assert (E14 : ((d - c) - (3 # 4) * w) / (d - c) == 1 # 4) by (unfold w; field; lra).
    lra.
  - intro f.
    set (xf := affine_proc c d (bin_to_real f)).
    assert (Hxf : coded_segment c d xf) by (exists f; apply process_equiv_refl).
    destruct (Hcov xf Hxf) as [k Hk].
    exists (k + 5)%nat.
    set (u0 := stream_prefix f (k + 5)).
    pose proof (Hrad_pos k) as Hrk.
    destruct (Hk ((1 # 4) * rad k) ltac:(lra)) as [M1 HM1].
    pose proof (bin_to_real_in_subcell c d f (k + 5) ltac:(lra) ((1 # 8) * rad k) ltac:(lra)) as [M2 HM2].
    fold xf u0 in HM2.
    destruct (HM1 (Nat.max M1 M2) ltac:(lia)) as [A1 A2].
    destruct (HM2 (Nat.max M1 M2) ltac:(lia)) as [B1 B2].
    assert (Hwid : sub_hi c d u0 - sub_lo c d u0 == (1 # 2) * rad k).
    { unfold sub_hi, sub_lo, bits_hi, u0.
      rewrite stream_prefix_length, half_pow_k5_cov_radius2.
      unfold rad, w; qring. }
    assert (Hcell : cell_in_single c d olo ohi u0 k = true).
    { unfold cell_in_single. apply andb_true_iff.
      split; apply Qle_b_iff; unfold olo, ohi; lra. }
    unfold avoid_cover_tree; fold u0.
    assert (Hin_k : In k (seq 0 (length u0)))
      by (unfold u0; rewrite stream_prefix_length; apply in_seq; lia).
    destruct (forallb (fun i => negb (cell_in_single c d olo ohi u0 i)) (seq 0 (length u0))) eqn:Efa;
      [| reflexivity].
    rewrite forallb_forall in Efa.
    pose proof (Efa k Hin_k) as Hneg. rewrite Hcell in Hneg; discriminate.
Qed.

(** ★★★ PURE CONSTRUCTIVE REVERSE-MATHEMATICS BICONDITIONAL (0 AXIOMS):
    Measure_Fan_Neg holds if and only if no nondegenerate coded segment [c, d]
    has measure zero! *)
Theorem measure_fan_iff_coded_segment_not_null :
  Measure_Fan_Neg <-> (forall c d : Q, c < d -> ~ null_set (coded_segment c d)).
Proof.
  split.
  - intros HMF c d Hcd Hnull.
    destruct (null_coded_segment_gives_singular_tree c d Hcd Hnull) as [T [HT [Hfat Hbar]]].
    exact (HMF T (1 # 4) HT ltac:(lra) Hbar Hfat).
  - intros Hnn T delta HT Hdelta Hbar Hfat.
    apply (Hnn 0 1 ltac:(lra)).
    exact (singular_tree_yields_null_coded_segment T delta HT Hdelta Hfat Hbar 0 1 ltac:(lra)).
Qed.

Theorem coded_not_null_implies_segment_not_null :
  (forall c d : Q, c < d -> ~ null_set (coded_segment c d)) ->
  (forall c d : Q, c < d -> ~ null_set (segment_points c d)).
Proof.
  intros Hcod c d Hcd Hnull.
  apply (Hcod c d Hcd).
  apply null_set_subset with (B := segment_points c d); [| exact Hnull].
  intro x; apply coded_segment_in_segment; lra.
Qed.

Corollary wwkl_implies_segment_not_null :
  WWKL -> forall c d : Q, c < d -> ~ null_set (segment_points c d).
Proof.
  intro HWWKL.
  apply coded_not_null_implies_segment_not_null.
  apply (proj1 measure_fan_iff_coded_segment_not_null).
  apply contrapos_implies_measure_fan_neg, wwkl_implies_contrapos, HWWKL.
Qed.

Corollary wkl_implies_segment_not_null :
  WKL -> forall c d : Q, c < d -> ~ null_set (segment_points c d).
Proof.
  intro HWKL. apply wwkl_implies_segment_not_null, wkl_implies_wwkl, HWKL.
Qed.

Corollary wwkl_implies_closed_not_null :
  WWKL -> forall c d : Q, c < d -> ~ null_set (fun x => proc_in_closed x c d).
Proof.
  intros HWWKL c d Hcd Hnull.
  apply (wwkl_implies_segment_not_null HWWKL c d Hcd).
  apply null_set_subset with (B := fun x => proc_in_closed x c d); [| exact Hnull].
  intros x [_ Hx]; exact Hx.
Qed.

(* ---- Classical & Definite-Description Bridges (0 global axioms) ---- *)

Definition L3_statement : Prop := forall P : Prop, P \/ ~ P.

Definition UC_bool : Prop :=
  forall R : nat -> bool -> Prop,
    (forall n : nat, exists! b : bool, R n b) ->
    exists f : BinProcess, forall n : nat, R n (f n).

Definition DD_statement : Type :=
  forall (A : Type) (P : A -> Prop), (exists! x : A, P x) -> {x : A | P x}.

Definition BinRep : Prop :=
  forall x : RealProcess, segment_points 0 1 x -> coded_segment 0 1 x.

Lemma dd_implies_uc_bool : DD_statement -> UC_bool.
Proof.
  intros DD R HR.
  exists (fun n => proj1_sig (DD bool (R n) (HR n))).
  intro n. exact (proj2_sig (DD bool (R n) (HR n))).
Qed.

(** Under Excluded Middle ALONE (0 choice!), WWKL <-> ~ null_set (coded_segment c d)! *)
Theorem em_wwkl_iff_coded_segment_not_null :
  L3_statement ->
  (WWKL <-> (forall c d : Q, c < d -> ~ null_set (coded_segment c d))).
Proof.
  intro EM. split.
  - intro HWWKL.
    apply (proj1 measure_fan_iff_coded_segment_not_null).
    apply contrapos_implies_measure_fan_neg, wwkl_implies_contrapos, HWWKL.
  - intros Hnn T delta HT Hdelta Hfat.
    destruct (EM (exists f : BinProcess, forall n : nat, T (stream_prefix f n) = true))
      as [Hex | Hno]; [exact Hex |].
    exfalso.
    assert (Hbar : forall f : BinProcess, exists n : nat, T (stream_prefix f n) = false).
    { intro f.
      destruct (EM (exists n : nat, T (stream_prefix f n) = false)) as [Hb | Hnb]; [exact Hb |].
      exfalso. apply Hno. exists f. intro n.
      destruct (T (stream_prefix f n)) eqn:En; [reflexivity |].
      exfalso. apply Hnb. exists n; exact En. }
    exact ((proj2 measure_fan_iff_coded_segment_not_null Hnn) T delta HT Hdelta Hbar Hfat).
Qed.

(** Binary representability closes the equivalence on segment_points [c, d] *)
Theorem bin_rep_segment_iff_measure_fan :
  BinRep ->
  ((forall c d : Q, c < d -> ~ null_set (segment_points c d)) <-> Measure_Fan_Neg).
Proof.
  intro HBR. split.
  - intros Hseg. apply (proj2 measure_fan_iff_coded_segment_not_null).
    intros c d Hcd Hnull_cod.
    apply (Hseg 0 1 ltac:(lra)).
    assert (Hnull01 : null_set (coded_segment 0 1))
      by (apply (proj2 (null_set_coded_affine_iff c d Hcd)); exact Hnull_cod).
    apply null_set_subset with (B := coded_segment 0 1); [exact HBR | exact Hnull01].
  - intro HMF. apply coded_not_null_implies_segment_not_null.
    exact (proj1 measure_fan_iff_coded_segment_not_null HMF).
Qed.

(** ★ YU-SIMPSON EQUIVALENCE IN ToS (0 AXIOMS WITH EXPLICIT PREMISES):
    Under Excluded Middle + binary representability, WWKL is equivalent to
    positive measure ~ null_set (segment_points c d) of all segments c < d! *)
Corollary em_bin_rep_wwkl_iff_segment_not_null :
  L3_statement -> BinRep ->
  (WWKL <-> (forall c d : Q, c < d -> ~ null_set (segment_points c d))).
Proof.
  intros EM HBR.
  pose proof (em_wwkl_iff_coded_segment_not_null EM) as H1.
  pose proof (bin_rep_segment_iff_measure_fan HBR) as H2.
  pose proof measure_fan_iff_coded_segment_not_null as H3.
  tauto.
Qed.

(* Choice-free proof of WKL from EM + UC_bool via LeftmostPrefix *)
Definition inf_subtree (T : list bool -> bool) (u : list bool) : Prop :=
  forall m : nat, exists v : list bool, length v = m /\ T (u ++ v) = true.

Lemma tree_prefix_multi : forall T u v,
  is_bin_tree T -> T (u ++ v) = true -> T u = true.
Proof.
  intros T u v [_ Hpref]. revert u.
  induction v as [| b r IH]; intros u Huv.
  - rewrite app_nil_r in Huv; exact Huv.
  - replace (u ++ b :: r) with ((u ++ [b]) ++ r) in Huv by (rewrite <- app_assoc; reflexivity).
    apply (Hpref u b). exact (IH (u ++ [b]) Huv).
Qed.

Lemma inf_subtree_pigeonhole : forall T u,
  L3_statement ->
  is_bin_tree T ->
  inf_subtree T u ->
  inf_subtree T (u ++ [false]) \/ inf_subtree T (u ++ [true]).
Proof.
  intros T u EM HT Hinf.
  destruct (EM (inf_subtree T (u ++ [false]))) as [HL | HnL]; [left; exact HL |].
  destruct (EM (inf_subtree T (u ++ [true]))) as [HR | HnR]; [right; exact HR |].
  exfalso.
  assert (Hex0 : exists m0 : nat, ~ (exists v, length v = m0 /\ T ((u ++ [false]) ++ v) = true)).
  { destruct (EM (exists m0 : nat, ~ (exists v, length v = m0 /\ T ((u ++ [false]) ++ v) = true)))
      as [H0 | Hn0]; [exact H0 |].
    exfalso; apply HnL; intro m.
    destruct (EM (exists v, length v = m /\ T ((u ++ [false]) ++ v) = true)) as [Hv | Hnv]; [exact Hv |].
    exfalso; apply Hn0; exists m; exact Hnv. }
  assert (Hex1 : exists m1 : nat, ~ (exists v, length v = m1 /\ T ((u ++ [true]) ++ v) = true)).
  { destruct (EM (exists m1 : nat, ~ (exists v, length v = m1 /\ T ((u ++ [true]) ++ v) = true)))
      as [H1 | Hn1]; [exact H1 |].
    exfalso; apply HnR; intro m.
    destruct (EM (exists v, length v = m /\ T ((u ++ [true]) ++ v) = true)) as [Hv | Hnv]; [exact Hv |].
    exfalso; apply Hn1; exists m; exact Hnv. }
  destruct Hex0 as [m0 Hm0]; destruct Hex1 as [m1 Hm1].
  destruct (Hinf (S (Nat.max m0 m1))) as [v [Hlv HTv]].
  destruct v as [| b w]; [simpl in Hlv; lia |].
  replace (u ++ b :: w) with ((u ++ [b]) ++ w) in HTv by (rewrite <- app_assoc; reflexivity).
  simpl in Hlv.
  destruct b.
  - apply Hm1. exists (firstn m1 w). split.
    + apply firstn_length_le; lia.
    + rewrite <- (firstn_skipn m1 w) in HTv.
      rewrite app_assoc in HTv.
      exact (tree_prefix_multi T ((u ++ [true]) ++ firstn m1 w) (skipn m1 w) HT HTv).
  - apply Hm0. exists (firstn m0 w). split.
    + apply firstn_length_le; lia.
    + rewrite <- (firstn_skipn m0 w) in HTv.
      rewrite app_assoc in HTv.
      exact (tree_prefix_multi T ((u ++ [false]) ++ firstn m0 w) (skipn m0 w) HT HTv).
Qed.

Inductive LeftmostPrefix (T : list bool -> bool) : nat -> list bool -> Prop :=
  | LP_nil : LeftmostPrefix T O []
  | LP_step : forall (n : nat) (u : list bool) (b : bool),
      LeftmostPrefix T n u ->
      ((b = false /\ inf_subtree T (u ++ [false])) \/
       (b = true /\ ~ inf_subtree T (u ++ [false]) /\ inf_subtree T (u ++ [true]))) ->
      LeftmostPrefix T (S n) (u ++ [b]).

Lemma lp_length : forall T n u, LeftmostPrefix T n u -> length u = n.
Proof.
  intros T n u H. induction H as [| n u b Hlp IH _].
  - reflexivity.
  - rewrite length_app, IH; simpl; lia.
Qed.

Lemma lp_unique : forall T n u1 u2,
  LeftmostPrefix T n u1 -> LeftmostPrefix T n u2 -> u1 = u2.
Proof.
  intros T n. induction n as [| k IH]; intros u1 u2 H1 H2.
  - inversion H1; inversion H2; reflexivity.
  - inversion H1 as [| n1 v1 b1 Hlp1 Hc1]; subst.
    inversion H2 as [| n2 v2 b2 Hlp2 Hc2]; subst.
    pose proof (IH v1 v2 Hlp1 Hlp2) as ->.
    destruct Hc1 as [[-> Hf1] | [-> [Hnf1 _]]];
    destruct Hc2 as [[-> Hf2] | [-> [Hnf2 _]]];
    try reflexivity; contradiction.
Qed.

Lemma lp_exists : forall T,
  L3_statement ->
  is_bin_tree T ->
  inf_bin_tree T ->
  forall n : nat,
    exists u : list bool, LeftmostPrefix T n u /\ T u = true /\ inf_subtree T u.
Proof.
  intros T EM HT Hinf.
  induction n as [| k IH].
  - exists []. split; [constructor | split; [exact (proj1 HT) |]].
    intro m. destruct (Hinf m) as [v [Hlv HTv]]. exists v; split; assumption.
  - destruct IH as [u [Hlp [HTu Hinf_u]]].
    pose proof (inf_subtree_pigeonhole T u EM HT Hinf_u) as Hpig.
    destruct (EM (inf_subtree T (u ++ [false]))) as [HL | HnL].
    + exists (u ++ [false]). split.
      * apply LP_step; [exact Hlp | left; split; [reflexivity | exact HL]].
      * split; [| exact HL].
        destruct (HL 0%nat) as [v [Hlv HTv]].
        destruct v; [rewrite app_nil_r in HTv; exact HTv | simpl in Hlv; lia].
    + assert (HR : inf_subtree T (u ++ [true]))
        by (destruct Hpig as [HL | HR]; [contradiction | exact HR]).
      exists (u ++ [true]). split.
      * apply LP_step; [exact Hlp | right; split; [reflexivity | split; [exact HnL | exact HR]]].
      * split; [| exact HR].
        destruct (HR 0%nat) as [v [Hlv HTv]].
        destruct v; [rewrite app_nil_r in HTv; exact HTv | simpl in Hlv; lia].
Qed.

(** ★★★ CHOICE-FREE PROOF OF WKL FROM EM + UC_bool (0 L4_witness, 0 DC):
    Because the tree order false < true (L5) uniquely fixes the leftmost
    infinite child at every step, NO arbitrary choice is ever used! *)
Theorem em_uc_bool_proves_wkl :
  L3_statement -> UC_bool -> WKL.
Proof.
  intros EM UC T HT Hinf.
  set (R := fun (n : nat) (b : bool) =>
              exists u : list bool, LeftmostPrefix T (S n) (u ++ [b])).
  assert (HR_uniq : forall n : nat, exists! b : bool, R n b).
  { intro n.
    destruct (lp_exists T EM HT Hinf (S n)) as [w [Hlp_w _]].
    inversion Hlp_w as [| n0 u b0 Hlp_u Hc]; subst.
    exists b0. split.
    - exists u. exact Hlp_w.
    - intros b' [u' Hlp'].
      pose proof (lp_unique T (S n) (u ++ [b0]) (u' ++ [b']) Hlp_w Hlp') as Heq.
      apply (f_equal (@rev bool)) in Heq.
      rewrite !rev_unit in Heq. inversion Heq; reflexivity. }
  destruct (UC R HR_uniq) as [f Hf].
  exists f.
  assert (Hpref_lp : forall n : nat, LeftmostPrefix T n (stream_prefix f n)).
  { induction n as [| k IH].
    - cbn [stream_prefix]; constructor.
    - destruct (Hf k) as [u Hu].
      assert (Hlp_u : LeftmostPrefix T k u).
      { remember (S k) as sk eqn:Esk.
        remember (u ++ [f k]) as w eqn:Ew.
        destruct Hu as [| k0 u0 b0 Hlp_u0 _]; [discriminate Esk |].
        inversion Esk; subst k0.
        apply app_inj_tail in Ew. destruct Ew as [-> _]. exact Hlp_u0. }
      pose proof (lp_unique T k u (stream_prefix f k) Hlp_u IH) as ->.
      rewrite stream_prefix_S_app. exact Hu. }
  intro n.
  destruct (lp_exists T EM HT Hinf n) as [u [Hlp_u [HTu _]]].
  pose proof (lp_unique T n (stream_prefix f n) u (Hpref_lp n) Hlp_u) as ->.
  exact HTu.
Qed.

Corollary em_uc_bool_segment_not_null :
  L3_statement -> UC_bool ->
  forall c d : Q, c < d -> ~ null_set (segment_points c d).
Proof.
  intros EM UC. apply wkl_implies_segment_not_null, (em_uc_bool_proves_wkl EM UC).
Qed.

Corollary em_dd_segment_not_null :
  L3_statement -> DD_statement ->
  forall c d : Q, c < d -> ~ null_set (segment_points c d).
Proof.
  intros EM DD. apply (em_uc_bool_segment_not_null EM (dd_implies_uc_bool DD)).
Qed.


(* ===================================================================== *)
(*  PART V: GRAND MEASURE-CARDINALITY TRIAD OF CHAPTER VI.2 & PART X     *)
(* ===================================================================== *)

(** ★★★ MASTER SYNTHESIS (CHAPTERS VI.1, VI.2, AND X.6):
    Unifies:
    (1) Segment rationals Q cap [c, d]: enumerable, null_set, distinguishable,
        NOT finitely (Jordan) distinguishable;
    (2) Cantor ternary set: code-unenumerable, null_set, distinguishable;
    (3) Whole segment [c, d] (c < d): Jordan content d - c, unenumerable by
        any rational sequence, and positive measure calibrated at 0 axioms by:
        - finite unordered cover subadditivity (total_len >= d - c),
        - self-similar 0-or-(d-c) dichotomy (~ null_set <-> NonSingularCoverOn),
        - pure constructive biconditional Measure_Fan_Neg <-> ~ null_set coded,
        - singular-tree nullity explaining ProcessNullCovers.v line 40,
        - Yu-Simpson equivalence WWKL <-> ~ null_set under EM + BinRep,
        - choice-free classical proof EM + UC_bool -> WKL -> ~ null_set! *)
Theorem continuum_measure_triad_and_wkl_synthesis :
  (* 1. Rational points of [c, d]: null, distinguishable, not Jordan-measurable *)
  (forall c d : Q, c < d ->
     null_set (segment_rational_point c d) /\
     distinguishable (segment_rational_point c d) /\
     ~ finitely_distinguishable (segment_rational_point c d)) /\
  (* 2. Cantor set: unenumerable by codes, yet null and distinguishable *)
  (~ (exists f : nat -> (nat -> bool),
        forall dg : nat -> bool,
        exists n : nat, cantor_point (f n) ~~ cantor_point dg) /\
   null_set in_cantor /\
   distinguishable in_cantor) /\
  (* 3. Finite unordered cover lower bound & 0-or-(d-c) dichotomy *)
  (forall (l : list (Q * Q)) (c d : Q),
     valid_segs l -> covers_open_rationals l c d -> d - c <= total_len l) /\
  ((forall c d : Q, c < d -> ~ null_set (segment_points c d)) <->
   NonSingularCoverOn segment_points) /\
  (* 4. Constructive reverse-mathematics biconditional & implication chain *)
  (Measure_Fan_Neg <-> (forall c d : Q, c < d -> ~ null_set (coded_segment c d))) /\
  (WKL -> WWKL) /\
  (WWKL -> forall c d : Q, c < d -> ~ null_set (segment_points c d)) /\
  (* 5. Choice-free classical proofs (0 L4_witness, 0 DC) *)
  (L3_statement -> (WWKL <-> forall c d : Q, c < d -> ~ null_set (coded_segment c d))) /\
  (L3_statement -> BinRep -> (WWKL <-> forall c d : Q, c < d -> ~ null_set (segment_points c d))) /\
  (L3_statement -> UC_bool -> WKL /\ (forall c d : Q, c < d -> ~ null_set (segment_points c d))).
Proof.
  split; [exact rationals_distinguishable_not_finitely |].
  split.
  - split; [exact cantor_points_not_enumerable | split; [exact cantor_null | exact cantor_distinguishable]].
  - split; [exact finite_cover_length_lower_bound |].
    split; [exact segment_not_null_iff_non_singular_cover |].
    split; [exact measure_fan_iff_coded_segment_not_null |].
    split; [exact wkl_implies_wwkl |].
    split; [exact wwkl_implies_segment_not_null |].
    split; [exact em_wwkl_iff_coded_segment_not_null |].
    split; [exact em_bin_rep_wwkl_iff_segment_not_null |].
    intros EM UC. split; [exact (em_uc_bool_proves_wkl EM UC) | exact (em_uc_bool_segment_not_null EM UC)].
Qed.
