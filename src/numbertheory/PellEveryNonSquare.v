(** * PellEveryNonSquare.v -- the equation x^2 - D y^2 = 1 has solutions with y beyond every
      bound for EVERY D > 0 that is not a square (Lagrange).

    Part XX.  Chapter 2 says of every such D that the process of approximations to the root of D
    beats every fixed floor 1/Q^2, and that the integer gap |q^2 D - p^2| equals 1 at arbitrarily
    large q.  `FinitizationVerdict.tos_beats_granular` proves this for D = 2 only.  Here it is
    proved for every D, and so the statement becomes a criterion: the root of D is a rational
    number exactly when the equation has no solution except the trivial one.

    ============ E/R/R ============
      Rules (L5): two approximations with one gap k and one pair of remainders modulo k compose
                  into a solution with gap 1; a solution with gap 1, repeated, grows.
      Roles (L4): the gap p^2 - D q^2 -- what is held; the remainder -- what tells two steps apart;
                  the bound -- the resolution that the process leaves behind.
      Elements  : integers p, q on each step.
    P4: each step is a finite pair; no step closes the gap, and no bound holds the steps.

    KNOWN: the theorem is Lagrange's (1768); the proof by remainders is the textbook one (Dirichlet);
    it has been formalized in Mathlib and in Isabelle.
    NEW in this library: the theorem itself, over Z, without real numbers and without axioms; the
    criterion "the process ends exactly when the equation has only the trivial solution"; the whole
    triangles with legs that differ by one, beyond every bound.

    STATUS: 27 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Lia QArith Qabs Znumtheory List.
From ToS Require Import stdlib.GeneralSqrt.
From ToS Require Import stdlib.GranularFloor.

Open Scope Z_scope.

(* ===================================================================== *)
(** ** Part I: comparing sums under one square root                       *)
(* ===================================================================== *)

Lemma product_below : forall S A B u v, 0 <= S -> 0 <= A -> 0 <= B -> 0 <= u -> 0 <= v ->
  A * A <= S * (u * u) -> B * B <= S * (v * v) -> A * B <= S * (u * v).
Proof.
  intros S A B u v HS HA HB Hu Hv H1 H2.
  destruct (Z.le_gt_cases (A * B) (S * (u * v))) as [H | H]; [ exact H | exfalso ].
  assert (P0 : 0 <= S * (u * v)) by (apply Z.mul_nonneg_nonneg; [ lia | apply Z.mul_nonneg_nonneg; lia ]).
  assert (P1 : (S * (u * v)) * (S * (u * v)) < (A * B) * (A * B))
    by (apply Z.mul_lt_mono_nonneg; lia).
  assert (P2 : (A * A) * (B * B) <= (S * (u * u)) * (S * (v * v)))
    by (apply Z.mul_le_mono_nonneg; nia).
  nia.
Qed.

Lemma product_above : forall S A B u v, 0 <= S -> 0 <= A -> 0 <= B -> 0 <= u -> 0 <= v ->
  S * (u * u) <= A * A -> S * (v * v) <= B * B -> S * (u * v) <= A * B.
Proof.
  intros S A B u v HS HA HB Hu Hv H1 H2.
  destruct (Z.le_gt_cases (S * (u * v)) (A * B)) as [H | H]; [ exact H | exfalso ].
  assert (P0 : 0 <= A * B) by (apply Z.mul_nonneg_nonneg; lia).
  assert (P1 : (A * B) * (A * B) < (S * (u * v)) * (S * (u * v)))
    by (apply Z.mul_lt_mono_nonneg; lia).
  assert (P2 : (S * (u * u)) * (S * (v * v)) <= (A * A) * (B * B))
    by (apply Z.mul_le_mono_nonneg; nia).
  nia.
Qed.

Lemma sum_below : forall S A B u v, 0 <= S -> 0 <= A -> 0 <= B -> 0 <= u -> 0 <= v ->
  A * A <= S * (u * u) -> B * B <= S * (v * v) ->
  (A + B) * (A + B) <= S * ((u + v) * (u + v)).
Proof.
  intros S A B u v HS HA HB Hu Hv H1 H2.
  pose proof (product_below S A B u v HS HA HB Hu Hv H1 H2).
  replace ((A + B) * (A + B)) with (A * A + 2 * (A * B) + B * B) by ring.
  replace (S * ((u + v) * (u + v))) with (S * (u * u) + 2 * (S * (u * v)) + S * (v * v)) by ring.
  lia.
Qed.

Lemma sum_above : forall S A B u v, 0 <= S -> 0 <= A -> 0 <= B -> 0 <= u -> 0 <= v ->
  S * (u * u) <= A * A -> S * (v * v) < B * B ->
  S * ((u + v) * (u + v)) < (A + B) * (A + B).
Proof.
  intros S A B u v HS HA HB Hu Hv H1 H2.
  assert (H2' : S * (v * v) <= B * B) by lia.
  pose proof (product_above S A B u v HS HA HB Hu Hv H1 H2').
  replace ((A + B) * (A + B)) with (A * A + 2 * (A * B) + B * B) by ring.
  replace (S * ((u + v) * (u + v))) with (S * (u * u) + 2 * (S * (u * v)) + S * (v * v)) by ring.
  lia.
Qed.

(* ===================================================================== *)
(** ** Part II: a finite table with more places than values               *)
(* ===================================================================== *)

(** Among n+1 places with values below n two places carry one value.  The places are found, not
    postulated: the search is finite. *)
Lemma two_places_one_value : forall (n : nat) (h : nat -> nat),
  (forall i, (i <= n)%nat -> (h i < n)%nat) ->
  exists i j, (i < j)%nat /\ (j <= n)%nat /\ h i = h j.
Proof.
  induction n as [ | n IH ]; intros h Hh.
  - specialize (Hh 0%nat (Nat.le_refl 0)). lia.
  - assert (Hsearch : forall m, (m <= S n)%nat ->
      (exists i, (i < m)%nat /\ h i = h (S n)) \/ (forall i, (i < m)%nat -> h i <> h (S n))).
    { induction m as [ | m IHm ]; intros Hm.
      - right. intros i Hi. lia.
      - destruct (IHm ltac:(lia)) as [ [i [Hi He]] | Hno ].
        + left. exists i. split; [ lia | exact He ].
        + destruct (Nat.eq_dec (h m) (h (S n))) as [He | Hne].
          * left. exists m. split; [ lia | exact He ].
          * right. intros i Hi. destruct (Nat.eq_dec i m) as [-> | Him]; [ exact Hne | apply Hno; lia ]. }
    destruct (Hsearch (S n) (Nat.le_refl _)) as [ [i [Hi He]] | Hno ].
    + exists i, (S n). split; [ exact Hi | split; [ lia | exact He ] ].
    + set (g := fun i => if Nat.ltb (h (S n)) (h i) then Nat.pred (h i) else h i).
      destruct (IH g) as [i [j [Hij [Hj He]]]].
      { intros i Hi. unfold g.
        pose proof (Hh i ltac:(lia)) as H1. pose proof (Hno i ltac:(lia)) as H2.
        pose proof (Hh (S n) ltac:(lia)) as H3.
        destruct (Nat.ltb_spec (h (S n)) (h i)); lia. }
      exists i, j. split; [ exact Hij | split; [ lia | ] ].
      unfold g in He.
      pose proof (Hno i ltac:(lia)) as H1. pose proof (Hno j ltac:(lia)) as H2.
      destruct (Nat.ltb_spec (h (S n)) (h i)); destruct (Nat.ltb_spec (h (S n)) (h j)); lia.
Qed.

(* ===================================================================== *)
(** ** Part III: good approximations, by a finite search                  *)
(* ===================================================================== *)

Section OneNumber.

Variable D : Z.
Hypothesis Dpos : 0 < D.
Hypothesis Dns : forall m : Z, m * m <> D.

(** [low s] is the whole part of s times the root of D. *)
Definition low (s : Z) : Z := Z.sqrt (D * (s * s)).

Lemma low_spec : forall s, 0 <= s ->
  0 <= low s /\ low s * low s <= D * (s * s) /\ D * (s * s) < (low s + 1) * (low s + 1).
Proof.
  intros s Hs. unfold low.
  assert (H0 : 0 <= D * (s * s)) by nia.
  pose proof (Z.sqrt_spec _ H0) as [H1 H2]. pose proof (Z.sqrt_nonneg (D * (s * s))) as H3.
  rewrite <- Z.add_1_r in H2. split; [ exact H3 | split; [ exact H1 | exact H2 ] ].
Qed.

Lemma low_unique : forall s a, 0 <= s -> 0 <= a ->
  a * a <= D * (s * s) -> D * (s * s) < (a + 1) * (a + 1) -> low s = a.
Proof.
  intros s a Hs Ha H1 H2. unfold low. apply Z.sqrt_unique. rewrite <- Z.add_1_r. lia.
Qed.

(** the part of N q root(D) that stands above N times the whole part of q root(D) *)
Definition bin (N q : Z) : Z := low (N * q) - N * low q.

Lemma bin_range : forall N q, 1 <= N -> 0 <= q -> 0 <= bin N q < N.
Proof.
  intros N q HN Hq. unfold bin.
  destruct (low_spec q Hq) as [A0 [A1 A2]].
  destruct (low_spec (N * q) ltac:(nia)) as [B0 [B1 B2]].
  set (a := low q) in *. set (b := low (N * q)) in *. clearbody a b.
  replace (D * (N * q * (N * q))) with (N * N * (D * (q * q))) in B1, B2 by ring.
  split.
  - destruct (Z.le_gt_cases (N * a) b) as [H | H]; [ lia | exfalso ].
    assert (H1 : (b + 1) * (b + 1) <= (N * a) * (N * a)) by (apply Z.mul_le_mono_nonneg; lia).
    assert (H2 : N * N * (a * a) <= N * N * (D * (q * q))) by (apply Z.mul_le_mono_nonneg_l; nia).
    nia.
  - destruct (Z.lt_ge_cases b (N * a + N)) as [H | H]; [ lia | exfalso ].
    assert (H1 : (N * (a + 1)) * (N * (a + 1)) <= b * b) by (apply Z.mul_le_mono_nonneg; nia).
    assert (H2 : N * N * (D * (q * q)) < N * N * ((a + 1) * (a + 1))) by (apply Z.mul_lt_mono_pos_l; nia).
    nia.
Qed.

Lemma mul_pos_one : forall a b, 1 <= a -> 1 <= b -> 1 <= a * b.
Proof. intros a b Ha Hb. nia. Qed.

Lemma close_pair_arith : forall d N p q, 0 < d -> 1 <= N -> 1 <= q -> 0 <= p ->
  d * (N * N) * (q * q) < (N * p + 1) * (N * p + 1) ->
  (1 <= N * p -> (N * p - 1) * (N * p - 1) < d * (N * N) * (q * q)) ->
  p <= d * q /\ N * Z.abs (p * p - d * (q * q)) <= 2 * p.
Proof.
  intros d N p q Hd HN Hq Hp Up Lo.
  assert (Hp1 : 1 <= p).
  { destruct (Z.eq_dec p 0) as [Z0 | NZ]; [ exfalso | lia ].
    rewrite Z0, Z.mul_0_r in Up.
    pose proof (mul_pos_one _ _ (mul_pos_one d (N * N) ltac:(lia) (mul_pos_one N N HN HN)) (mul_pos_one q q Hq Hq)).
    lia. }
  specialize (Lo (mul_pos_one N p HN Hp1)).
  split.
  - destruct (Z.le_gt_cases p (d * q)) as [H | H]; [ exact H | exfalso ].
    assert (H0 : 1 <= d * q) by (apply mul_pos_one; lia).
    assert (H1 : N * (d * q) <= N * p - 1).
    { assert (N * (d * q + 1) <= N * p) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
    assert (H1' : 0 <= N * (d * q)) by (apply Z.mul_nonneg_nonneg; lia).
    assert (H2 : (N * (d * q)) * (N * (d * q)) <= (N * p - 1) * (N * p - 1))
      by (apply Z.mul_le_mono_nonneg; lia).
    assert (H3 : 1 * (d * (N * N) * (q * q)) <= d * (d * (N * N) * (q * q))).
    { apply Z.mul_le_mono_nonneg_r; [ | lia ].
      apply Z.mul_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg; [ lia | apply Z.square_nonneg ] | apply Z.square_nonneg ]. }
    replace (d * (d * (N * N) * (q * q))) with ((N * (d * q)) * (N * (d * q))) in H3 by ring.
    lia.
  - set (k := p * p - d * (q * q)).
    assert (E : N * (N * k) = (N * p) * (N * p) - d * (N * N) * (q * q)) by (unfold k; ring).
    replace ((N * p + 1) * (N * p + 1)) with ((N * p) * (N * p) + 2 * (N * p) + 1) in Up by ring.
    replace ((N * p - 1) * (N * p - 1)) with ((N * p) * (N * p) - 2 * (N * p) + 1) in Lo by ring.
    assert (H3 : N * (N * k) <= N * (2 * p)) by lia.
    assert (H4 : N * (- (2 * p)) <= N * (N * k)) by lia.
    apply Z.mul_le_mono_pos_l in H3; [ | lia ]. apply Z.mul_le_mono_pos_l in H4; [ | lia ].
    destruct (Z.abs_spec k) as [[_ ->] | [_ ->]]; lia.
Qed.

(** One search gives a pair with a small gap: N |p^2 - D q^2| <= 2 p. *)
Lemma a_close_pair : forall N, 1 <= N ->
  exists p q, 1 <= q <= N /\ 0 <= p /\ p <= D * q /\ N * Z.abs (p * p - D * (q * q)) <= 2 * p.
Proof.
  intros N HN.
  destruct (two_places_one_value (Z.to_nat N) (fun i => Z.to_nat (bin N (Z.of_nat i)))) as [i [j [Hij [Hj He]]]].
  { intros i Hi. pose proof (bin_range N (Z.of_nat i) HN ltac:(lia)). lia. }
  pose proof (bin_range N (Z.of_nat i) HN ltac:(lia)) as Ri.
  pose proof (bin_range N (Z.of_nat j) HN ltac:(lia)) as Rj.
  apply Z2Nat.inj in He; [ | lia | lia ].
  set (u := Z.of_nat i) in *. set (v := Z.of_nat j) in *.
  assert (Huv : 0 <= u < v /\ v <= N) by (unfold u, v; lia). clearbody u v. clear i j Hij Hj.
  destruct (low_spec u ltac:(lia)) as [A0 [A1 A2]].
  destruct (low_spec v ltac:(lia)) as [B0 [B1 B2]].
  destruct (low_spec (N * u) ltac:(nia)) as [E0 [E1 E2]].
  destruct (low_spec (N * v) ltac:(nia)) as [F0 [F1 F2]].
  unfold bin in He.
  set (a := low u) in *. set (b := low v) in *. set (e := low (N * u)) in *. set (f := low (N * v)) in *.
  assert (Hab : a <= b).
  { destruct (Z.le_gt_cases a b) as [H | H]; [ exact H | exfalso ].
    assert ((b + 1) * (b + 1) <= a * a) by (apply Z.mul_le_mono_nonneg; lia).
    assert (D * (u * u) <= D * (v * v)) by (apply Z.mul_le_mono_nonneg_l; nia). lia. }
  clearbody a b e f.
  set (q := v - u). set (p := b - a).
  assert (Hq : 1 <= q) by (unfold q; lia). assert (Hp : 0 <= p) by (unfold p; lia).
  assert (Hf : f = e + N * p) by (unfold p; lia).
  set (S := D * (N * N)).
  assert (HS : 0 <= S) by (unfold S; nia).
  assert (E1' : e * e <= S * (u * u)) by (unfold S; lia).
  assert (E2' : S * (u * u) < (e + 1) * (e + 1)) by (unfold S; lia).
  assert (F1' : f * f <= S * (v * v)) by (unfold S; lia).
  assert (F2' : S * (v * v) < (f + 1) * (f + 1)) by (unfold S; lia).
  assert (Hv : v = u + q) by (unfold q; lia).
  assert (HNp : 0 <= N * p) by nia.
  (* above: S q^2 < (N p + 1)^2 *)
  assert (Up : S * (q * q) < (N * p + 1) * (N * p + 1)).
  { destruct (Z.lt_ge_cases (S * (q * q)) ((N * p + 1) * (N * p + 1))) as [H | H]; [ exact H | exfalso ].
    pose proof (sum_below S e (N * p + 1) u q HS E0 ltac:(lia) ltac:(lia) ltac:(lia) E1' H) as H1.
    rewrite <- Hv in H1. replace (e + (N * p + 1)) with (f + 1) in H1 by lia. lia. }
  (* below: (N p - 1)^2 < S q^2 as soon as N p >= 1 *)
  assert (Lo : 1 <= N * p -> (N * p - 1) * (N * p - 1) < S * (q * q)).
  { intros Hge.
    destruct (Z.lt_ge_cases ((N * p - 1) * (N * p - 1)) (S * (q * q))) as [H | H]; [ exact H | exfalso ].
    pose proof (sum_above S (N * p - 1) (e + 1) q u HS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H E2') as H1.
    replace (q + u) with v in H1 by lia. replace (N * p - 1 + (e + 1)) with f in H1 by lia. lia. }
  destruct (close_pair_arith D N p q Dpos HN Hq Hp Up Lo) as [R1 R2].
  exists p, q. split; [ unfold q; lia | split; [ exact Hp | split; [ exact R1 | exact R2 ] ] ].
Qed.

(** [good p q]: a nonzero gap not above 2 D. *)
Definition good (x : Z * Z) : Prop :=
  0 <= fst x /\ 0 < snd x /\ fst x * fst x - D * (snd x * snd x) <> 0 /\
  Z.abs (fst x * fst x - D * (snd x * snd x)) <= 2 * D.

Lemma good_beyond_every_bound : forall B, exists x, good x /\ B < snd x.
Proof.
  intros B. set (M := Z.max 0 B + 1). assert (HM : 1 <= M /\ B < M) by (unfold M; lia). clearbody M.
  destruct (a_close_pair (2 * D * M) ltac:(nia)) as [p [q [Hq [Hp [Hpq Hgap]]]]].
  assert (Hne : p * p - D * (q * q) <> 0).
  { pose proof (nonsquare_gap_nonzero D p q Dns ltac:(lia)). lia. }
  assert (Habs : 1 <= Z.abs (p * p - D * (q * q))) by lia.
  exists (p, q). unfold good. simpl. split.
  - split; [ exact Hp | split; [ lia | split; [ exact Hne | ] ] ].
    set (g := Z.abs (p * p - D * (q * q))) in *. clearbody g.
    assert (H0 : 0 < 2 * D * M) by (apply Z.mul_pos_pos; lia).
    assert (H1 : (2 * D) * q <= (2 * D) * (2 * D * M)) by (apply Z.mul_le_mono_nonneg_l; lia).
    apply (Z.mul_le_mono_pos_l g (2 * D) (2 * D * M) H0). lia.
  - set (g := Z.abs (p * p - D * (q * q))) in *. clearbody g.
    assert (H1 : 2 * D * M * 1 <= 2 * D * M * g) 
      by (apply Z.mul_le_mono_nonneg_l; [ apply Z.mul_nonneg_nonneg; lia | lia ]).
    assert (H2 : (2 * D) * M <= (2 * D) * q) by lia.
    apply (Z.mul_le_mono_pos_l M q (2 * D)) in H2; lia.
Qed.

(** a list of good pairs of any length, with growing q *)
Lemma a_growing_table : forall n : nat, exists t : nat -> Z * Z,
  (forall i, (i < n)%nat -> good (t i)) /\
  (forall i j, (i < j)%nat -> (j < n)%nat -> snd (t i) < snd (t j)).
Proof.
  induction n as [ | n [t [H1 H2]]].
  - exists (fun _ => (0, 0)). split; intros; lia.
  - destruct (good_beyond_every_bound (match n with O => 0 | S m => snd (t m) end)) as [x [Hx Hb]].
    exists (fun i => if Nat.eqb i n then x else t i). split.
    + intros i Hi. destruct (Nat.eqb_spec i n) as [-> | Hne]; [ exact Hx | apply H1; lia ].
    + intros i j Hij Hj.
      destruct (Nat.eqb_spec i n) as [-> | Hi]; [ lia | ].
      destruct (Nat.eqb_spec j n) as [-> | Hjn]; [ | apply H2; lia ].
      destruct n as [ | m ]; [ lia | ].
      destruct (Nat.eq_dec i m) as [-> | Him]; [ exact Hb | ].
      pose proof (H2 i m ltac:(lia) ltac:(lia)). lia.
Qed.

(** the class of a pair: its gap and the two remainders modulo the gap *)
Definition gap (x : Z * Z) : Z := fst x * fst x - D * (snd x * snd x).
Definition W : Z := 4 * D + 1.
Definition code (x : Z * Z) : Z :=
  (gap x + 2 * D) * (W * W) + (fst x mod Z.abs (gap x)) * W + snd x mod Z.abs (gap x).

Lemma code_parts : forall x, good x ->
  0 <= gap x + 2 * D < W /\ 0 <= fst x mod Z.abs (gap x) < W /\ 0 <= snd x mod Z.abs (gap x) < W.
Proof.
  intros x [H0 [H1 [H2 H3]]]. fold (gap x) in H2, H3. unfold W.
  pose proof (Z.mod_pos_bound (fst x) (Z.abs (gap x)) ltac:(lia)).
  pose proof (Z.mod_pos_bound (snd x) (Z.abs (gap x)) ltac:(lia)). lia.
Qed.

Lemma code_range : forall x, good x -> 0 <= code x < W * W * W.
Proof.
  intros x Hx. destruct (code_parts x Hx) as [A [B C]]. unfold code.
  set (a := gap x + 2 * D) in *. set (b := fst x mod Z.abs (gap x)) in *.
  set (c := snd x mod Z.abs (gap x)) in *. clearbody a b c.
  assert (0 < W) by (unfold W; lia). generalize dependent W. intros w. intros.
  assert (b * w + c < w * w) by nia. assert (0 <= b * w + c) by nia.
  assert (a * (w * w) <= (w - 1) * (w * w)) by nia. nia.
Qed.

Lemma base_digits : forall w a b a' b', 0 <= b < w -> 0 <= b' < w ->
  a * w + b = a' * w + b' -> a = a' /\ b = b'.
Proof. intros w a b a' b' H1 H2 H. assert (a = a') by nia. subst. lia. Qed.

Lemma code_tells : forall x y, good x -> good y -> code x = code y ->
  gap x = gap y /\ fst x mod Z.abs (gap x) = fst y mod Z.abs (gap x) /\
  snd x mod Z.abs (gap x) = snd y mod Z.abs (gap x).
Proof.
  intros x y Hx Hy H. destruct (code_parts x Hx) as [A [B C]]. destruct (code_parts y Hy) as [A' [B' C']].
  unfold code in H.
  set (w := W) in *. clearbody w.
  replace ((gap x + 2 * D) * (w * w) + fst x mod Z.abs (gap x) * w)
    with (((gap x + 2 * D) * w + fst x mod Z.abs (gap x)) * w) in H by ring.
  replace ((gap y + 2 * D) * (w * w) + fst y mod Z.abs (gap y) * w)
    with (((gap y + 2 * D) * w + fst y mod Z.abs (gap y)) * w) in H by ring.
  apply base_digits in H; [ | exact C | exact C' ]. destruct H as [H Hc].
  apply base_digits in H; [ | exact B | exact B' ]. destruct H as [Ha Hb].
  assert (Hg : gap x = gap y) by lia. rewrite Hg in *. split; [ reflexivity | split; [ exact Hb | exact Hc ] ].
Qed.

(* ===================================================================== *)
(** ** Part IV: a nontrivial solution                                     *)
(* ===================================================================== *)

Lemma divides_by_remainders : forall m a b, m <> 0 -> a mod Z.abs m = b mod Z.abs m -> (m | a - b).
Proof.
  intros m a b Hm H. apply Z.divide_abs_l.
  exists (a / Z.abs m - b / Z.abs m).
  pose proof (Z.div_mod a (Z.abs m) ltac:(lia)). pose proof (Z.div_mod b (Z.abs m) ltac:(lia)). lia.
Qed.

(** Two pairs with one gap k, equal modulo k, compose into a pair with gap 1. *)
Lemma two_pairs_compose : forall d p q r s k c e, 0 < d -> 0 < q -> q < s -> k <> 0 ->
  p * p - d * (q * q) = k -> r * r - d * (s * s) = k -> p - r = c * k -> q - s = e * k ->
  exists x y, 0 < x /\ 0 < y /\ x * x - d * (y * y) = 1.
Proof.
  intros d p q r s k c e Hd Hq Hqs Kne K1 K2 Hc He.
  set (X := 1 - c * p + d * (e * q)). set (Y := c * q - e * p).
  assert (HX : p * r - d * (q * s) = k * X).
  { replace r with (p - c * k) by lia. replace s with (q - e * k) by lia. unfold X.
    transitivity ((p * p - d * (q * q)) - k * (c * p) + k * (d * (e * q))); [ ring | rewrite K1; ring ]. }
  assert (HY : p * s - r * q = k * Y).
  { replace r with (p - c * k) by lia. replace s with (q - e * k) by lia. unfold Y. ring. }
  assert (Hprod : (k * X) * (k * X) - d * ((k * Y) * (k * Y)) = k * k).
  { rewrite <- HX, <- HY.
    transitivity ((p * p - d * (q * q)) * (r * r - d * (s * s))); [ ring | rewrite K1, K2; reflexivity ]. }
  clearbody X Y.
  assert (Kkk : k * k <> 0) by (intros H; apply Z.mul_eq_0 in H; destruct H; contradiction).
  assert (H1 : X * X - d * (Y * Y) = 1).
  { assert (H : k * k * (X * X - d * (Y * Y)) = k * k * 1)
      by (transitivity ((k * X) * (k * X) - d * ((k * Y) * (k * Y))); [ ring | lia ]).
    apply Z.mul_reg_l in H; [ exact H | exact Kkk ]. }
  assert (HYne : Y <> 0).
  { intros Y0. rewrite Y0 in HY. assert (Hc1 : p * s = r * q) by lia.
    assert (Hc2 : k * (s * s) = k * (q * q)).
    { transitivity ((p * s) * (p * s) - d * (q * q) * (s * s)); [ rewrite <- K1; ring | ].
      rewrite Hc1, <- K2. ring. }
    apply Z.mul_reg_l in Hc2; [ | exact Kne ].
    assert (q * q < s * s) by (apply Z.mul_lt_mono_nonneg; lia). lia. }
  clear - H1 HYne Hd.
  assert (HXne : X <> 0).
  { intros X0. rewrite X0 in H1. pose proof (Z.square_nonneg Y).
    assert (0 <= d * (Y * Y)) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  exists (Z.abs X), (Z.abs Y).
  split; [ lia | split; [ lia | ] ].
  rewrite <- !Z.abs_mul, (Z.abs_eq (X * X)), (Z.abs_eq (Y * Y)) by apply Z.square_nonneg.
  exact H1.
Qed.

Theorem a_nontrivial_solution : exists x y, 0 < x /\ 0 < y /\ x * x - D * (y * y) = 1.
Proof.
  set (n := Z.to_nat (W * W * W)).
  destruct (a_growing_table (S n)) as [t [Hgood Hgrow]].
  destruct (two_places_one_value n (fun i => Z.to_nat (code (t i)))) as [i [j [Hij [Hj He]]]].
  { intros i Hi. pose proof (code_range (t i) (Hgood i ltac:(lia))). unfold n. lia. }
  pose proof (Hgood i ltac:(lia)) as Gi. pose proof (Hgood j ltac:(lia)) as Gj.
  pose proof (code_range _ Gi) as Ri. pose proof (code_range _ Gj) as Rj.
  apply Z2Nat.inj in He; [ | lia | lia ].
  destruct (code_tells _ _ Gi Gj He) as [Hk [Hp Hq]].
  pose proof (Hgrow i j Hij ltac:(lia)) as Hlt.
  destruct Gi as [P0 [Q0 [Kne _]]]. destruct Gj as [P1 [Q1 [_ _]]].
  destruct (t i) as [p q]. destruct (t j) as [r s]. unfold gap in *. simpl in *.
  set (k := p * p - D * (q * q)) in *.
  assert (Hk' : r * r - D * (s * s) = k) by lia.
  pose proof (divides_by_remainders k p r Kne Hp) as [c Hc].
  pose proof (divides_by_remainders k q s Kne Hq) as [d Hd].
  exact (two_pairs_compose D p q r s k c d Dpos Q0 Hlt Kne eq_refl Hk' Hc Hd).
Qed.

(* ===================================================================== *)
(** ** Part V: solutions beyond every bound; every floor is beaten        *)
(* ===================================================================== *)

Theorem solutions_beyond_every_bound : forall Q : Z,
  exists x y, 0 < x /\ 0 < y /\ Q < y /\ x * x - D * (y * y) = 1.
Proof.
  destruct a_nontrivial_solution as [u [v [Hu [Hv H1]]]].
  assert (Hgrow : forall n : nat, exists x y, 0 < x /\ Z.of_nat n < y /\ x * x - D * (y * y) = 1).
  { induction n as [ | n [x [y [Hx [Hy E]]]]].
    - exists u, v. split; [ exact Hu | split; [ lia | exact H1 ] ].
    - exists (u * x + D * (v * y)), (u * y + v * x). split; [ | split ].
      + assert (0 < u * x) by nia. assert (0 <= D * (v * y)) by nia. lia.
      + assert (1 * y <= u * y) by nia. assert (1 <= v * x) by nia. lia.
      + transitivity ((u * u - D * (v * v)) * (x * x - D * (y * y))); [ ring | rewrite H1, E; reflexivity ]. }
  intros Q. destruct (Hgrow (Z.to_nat (Z.max 0 Q))) as [x [y [Hx [Hy E]]]].
  exists x, y. split; [ exact Hx | split; [ lia | split; [ lia | exact E ] ] ].
Qed.

(** The floor of Chapter XX.2 is reached exactly at arbitrarily large q. *)
Theorem every_floor_is_beaten : forall Q : Z,
  exists p q, 0 < q /\ Q < q /\ Z.abs (q * q * D - p * p) = 1.
Proof.
  intros Q. destruct (solutions_beyond_every_bound Q) as [p [q [Hp [Hq [HQ E]]]]].
  exists p, q. split; [ exact Hq | split; [ exact HQ | ] ].
  replace (q * q * D - p * p) with (-(1)) by lia. reflexivity.
Qed.

End OneNumber.

(* ===================================================================== *)
(** ** Part VI: the same over Q, and the criterion                        *)
(* ===================================================================== *)

Lemma gap_over_Q : forall D p q : Z, 0 < q ->
  (Qabs (inject_Z D - (inject_Z p / inject_Z q) * (inject_Z p / inject_Z q))
   == inject_Z (Z.abs (q * q * D - p * p)) / (inject_Z q * inject_Z q))%Q.
Proof.
  intros D p q Hq.
  assert (Hq0 : (0 < inject_Z q)%Q) by (unfold Qlt; simpl; lia).
  assert (Hqq : (0 < inject_Z q * inject_Z q)%Q) by (apply Qmult_lt_0_compat; exact Hq0).
  assert (Hne : ~ (inject_Z q == 0)%Q) by (intros H; rewrite H in Hq0; discriminate Hq0).
  assert (E : (inject_Z D - (inject_Z p / inject_Z q) * (inject_Z p / inject_Z q)
               == inject_Z (q * q * D - p * p) / (inject_Z q * inject_Z q))%Q).
  { unfold Z.sub. rewrite inject_Z_plus, inject_Z_opp, !inject_Z_mult. field. exact Hne. }
  rewrite E. unfold Qdiv. rewrite Qabs_Qmult.
  rewrite (Qabs_pos (/ (inject_Z q * inject_Z q))) by (apply Qlt_le_weak, Qinv_lt_0_compat; exact Hqq).
  apply Qmult_comp; [ | reflexivity ].
  unfold Qabs, inject_Z, Qeq. simpl. reflexivity.
Qed.

(** For every non-square D > 0 and every resolution Q the process leaves the floor 1/Q^2 behind. *)
Theorem the_process_leaves_every_floor : forall D : Z, 0 < D -> (forall m, m * m <> D) ->
  forall Q : Z, 0 < Q -> exists p q : Z, 0 < q /\ Q < q /\
    (Qabs (inject_Z D - (inject_Z p / inject_Z q) * (inject_Z p / inject_Z q))
     == 1 / (inject_Z q * inject_Z q))%Q /\
    (Qabs (inject_Z D - (inject_Z p / inject_Z q) * (inject_Z p / inject_Z q))
     < 1 / (inject_Z Q * inject_Z Q))%Q.
Proof.
  intros D HD Hns Q HQ. destruct (every_floor_is_beaten D HD Hns Q) as [p [q [Hq [Hlt E]]]].
  pose proof (gap_over_Q D p q Hq) as G. rewrite E in G.
  exists p, q. split; [ exact Hq | split; [ exact Hlt | split; [ exact G | ] ] ].
  rewrite G. rewrite <- !inject_Z_mult.
  assert (H1 : (0 < inject_Z (Q * Q))%Q) by (unfold Qlt; simpl; nia).
  assert (H2 : (0 < inject_Z (q * q))%Q) by (unfold Qlt; simpl; nia).
  apply Qlt_shift_div_l; [ exact H1 | ].
  assert (H3 : (inject_Z 1 / inject_Z (q * q) * inject_Z (Q * Q) == inject_Z (Q * Q) / inject_Z (q * q))%Q)
    by (field; intros H; rewrite H in H2; discriminate H2).
  rewrite H3. apply Qlt_shift_div_r; [ exact H2 | ].
  rewrite Qmult_1_l. rewrite <- Zlt_Qlt. nia.
Qed.

(** The criterion: for D > 0 the root of D is a rational number exactly when the equation has only
    the trivial solution. *)
Theorem the_process_ends_iff_the_equation_is_trivial : forall D : Z, 0 < D ->
  ((exists r : Q, (r * r == inject_Z D)%Q) <-> (forall x y : Z, x * x - D * (y * y) = 1 -> y = 0)).
Proof.
  intros D HD. split.
  - intros [r Hr]. destruct (rational_square_is_perfect r D Hr) as [m Hm].
    intros x y H. subst D.
    assert (Hf : (x - m * y) * (x + m * y) = 1) by lia.
    assert (Hm0 : m <> 0) by (intros ->; lia).
    apply Z.mul_eq_1 in Hf. assert (m * y = 0) by (destruct Hf; nia).
    apply Z.mul_eq_0 in H0. destruct H0; [ contradiction | assumption ].
  - intros H.
    assert (Hdec : {m : Z | m * m = D} + {forall m : Z, m * m <> D}).
    { destruct (Z.eq_dec (Z.sqrt D * Z.sqrt D) D) as [E | E].
      - left. exists (Z.sqrt D). exact E.
      - right. intros m Hm. apply E. rewrite <- Hm.
        replace (m * m) with (Z.abs m * Z.abs m) by (rewrite <- Z.abs_mul; apply Z.abs_eq; nia).
        rewrite Z.sqrt_square by lia. reflexivity. }
    destruct Hdec as [[m Hm] | Hns].
    + exists (inject_Z m). rewrite <- inject_Z_mult, Hm. reflexivity.
    + destruct (a_nontrivial_solution D HD Hns) as [x [y [_ [Hy E]]]].
      specialize (H x y E). lia.
Qed.

(** Two statements about one number, side by side: the floor of a bounded resolution and the process
    that leaves it. *)
Theorem bounded_resolution_and_the_process : forall D : Z, 0 < D -> (forall m, m * m <> D) ->
  (forall p q Q : Z, 0 < q -> q <= Q -> q * q <= Q * Q * Z.abs (q * q * D - p * p)) /\
  (forall Q : Z, exists p q : Z, 0 < q /\ Q < q /\ Z.abs (q * q * D - p * p) = 1) /\
  ~ (exists r : Q, (r * r == inject_Z D)%Q).
Proof.
  intros D HD Hns. split; [ | split ].
  - intros p q Q Hq HqQ. pose proof (granular_floor D p q Hns Hq). assert (q * q <= Q * Q) by nia. nia.
  - exact (every_floor_is_beaten D HD Hns).
  - exact (not_perfect_square_irrational D Hns).
Qed.

(* ===================================================================== *)
(** ** Part VII: the two legs that differ by one                          *)
(* ===================================================================== *)

(** Right triangles with whole sides whose legs differ by 1 have hypotenuses beyond every bound: these
    are the rational points of the circle that go to the angle of 45 degrees (Chapter XX.1). *)
Theorem legs_that_differ_by_one : forall N : Z,
  exists a c : Z, 0 < a /\ N < c /\ a * a + (a + 1) * (a + 1) = c * c.
Proof.
  intros N.
  destruct (solutions_beyond_every_bound 2 ltac:(lia)) with (Q := Z.max 1 N) as [x [y [Hx [Hy [HN E]]]]].
  { intros m Hm. assert (H : m = 0 \/ m = 1 \/ m = -1 \/ 2 <= Z.abs m) by lia.
    destruct H as [-> | [-> | [-> | H]]]; [ lia | lia | lia | nia ]. }
  (* (1 + root 2)(x + y root 2) has the gap -1 *)
  set (p := x + 2 * y). set (q := x + y).
  assert (Hpq : p * p - 2 * (q * q) = -1) by (unfold p, q; lia).
  destruct (Z.Even_or_Odd p) as [[a Ha] | [a Ha]].
  - exfalso. rewrite Ha in Hpq. lia.
  - exists a, q. split; [ unfold p in Ha; lia | split; [ unfold q; lia | ] ].
    rewrite Ha in Hpq. lia.
Qed.
