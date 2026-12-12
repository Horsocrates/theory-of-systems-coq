(** * IntegerHaarLossless.v — Reversible integer Haar transform (S-transform) as ToS System
    Elements: lists of integers of length 2^k; a pair of neighbours (a, b);
              a pair of coefficients (s, d)
    Roles:    s = floor((a + b) / 2) carries the coarse level (the average),
              d = a - b carries the detail (the difference)
    Rules:    one level replaces every pair (a, b) by s_fwd a b; the averages
              go up to the next level, the differences stay; after k levels
              the record is [top average; coarsest differences; ...; finest
              differences]; the inverse rebuilds a = s + floor((d + 1) / 2),
              b = a - d, level by level, from the top down
    Status:   step S2 (С2) of Книги/PLAN-Сжатие-и-квантование-с-гарантией.md,
              п. 2.2 — the integer Haar part; the Walsh part is not here
    STATUS: 22 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    WHAT IS AND IS NOT CLAIMED
    Known from the literature (not new here):
    - the S-transform ("sequential transform"): s = floor((a+b)/2), d = a-b,
      inverted by a = s + floor((d+1)/2), b = a - d; an integer-to-integer
      version of the Haar step used for lossless image coding
      (A. Said, W. A. Pearlman, IEEE Trans. Image Processing 5 (1996)
      1303-1310);
    - its reading as a lifting scheme and the general fact that lifting
      gives integer-to-integer wavelet transforms (W. Sweldens 1996;
      A. R. Calderbank, I. Daubechies, W. Sweldens, B.-L. Yeo, Appl. Comput.
      Harmon. Anal. 5 (1998) 332-369).
    Proved here, for ALL inputs, with 0 axioms (Print Assumptions: closed):
    - one step is a bijection of Z x Z: [s_inv_fwd] and [s_fwd_inv];
    - range of one step: |s| <= M and |d| <= 2M when |a|, |b| <= M
      [s_fwd_range];
    - the k-level transform on lists of length 2^k keeps the length
      [haar_encode_length], is inverted by the decoder [haar_roundtrip],
      the decoder is inverted by the encoder [haar_encode_decode] (so the
      transform is a bijection of the lists of length 2^k), and is injective
      [haar_encode_injective];
    - a constant list goes to (that constant, then zeros) [haar_constant];
    - every coefficient obeys |c| <= 2M when every input obeys |x| <= M
      [haar_range] — the coefficients need at most one more bit than the data.
    Not claimed: any compression ratio; any statement about real-valued
    (orthonormal) Haar; the Walsh transform with deferred normalisation
    (the second half of step S2 in the plan) — not formalised here.
    Rounding is Z.div, i.e. floor (toward minus infinity).
*)

From Stdlib Require Import ZArith List Lia PeanoNat Bool.
Import ListNotations.

Local Open Scope Z_scope.

(* ================================================================ *)
(*  1. ONE STEP: THE S-TRANSFORM OF A PAIR                          *)
(* ================================================================ *)

Definition s_fwd (a b : Z) : Z * Z := ((a + b) / 2, a - b).
Definition s_inv (s d : Z) : Z * Z := let a := s + (d + 1) / 2 in (a, a - d).

(** The inverse step undoes the forward step. *)
Theorem s_inv_fwd : forall a b : Z, s_inv (fst (s_fwd a b)) (snd (s_fwd a b)) = (a, b).
Proof.
  intros a b. unfold s_fwd, s_inv. cbn [fst snd].
  assert (H : (a + b) / 2 + (a - b + 1) / 2 = a).
  { Z.to_euclidean_division_equations; lia. }
  rewrite H. f_equal. lia.
Qed.

(** The forward step undoes the inverse step: every pair (s, d) is hit. *)
Theorem s_fwd_inv : forall s d : Z, s_fwd (fst (s_inv s d)) (snd (s_inv s d)) = (s, d).
Proof.
  intros s d. unfold s_fwd, s_inv. cbn [fst snd].
  f_equal.
  - Z.to_euclidean_division_equations; lia.
  - lia.
Qed.

(** Range of one step: the average stays in [-M, M], the difference in [-2M, 2M]. *)
Theorem s_fwd_range : forall a b M : Z, Z.abs a <= M -> Z.abs b <= M ->
  Z.abs (fst (s_fwd a b)) <= M /\ Z.abs (snd (s_fwd a b)) <= 2 * M.
Proof.
  intros a b M Ha Hb. unfold s_fwd. cbn [fst snd]. split.
  - Z.to_euclidean_division_equations; lia.
  - lia.
Qed.

(* ================================================================ *)
(*  2. ONE LEVEL: AVERAGES AND DIFFERENCES OF NEIGHBOUR PAIRS       *)
(* ================================================================ *)

(** Averages of the pairs (x0,x1), (x2,x3), ... *)
Fixpoint avgs (x : list Z) : list Z :=
  match x with
  | a :: b :: t => fst (s_fwd a b) :: avgs t
  | _ => nil
  end.

(** Differences of the pairs (x0,x1), (x2,x3), ... *)
Fixpoint diffs (x : list Z) : list Z :=
  match x with
  | a :: b :: t => snd (s_fwd a b) :: diffs t
  | _ => nil
  end.

(** Inverse of one level: rebuild every pair from (average, difference). *)
Fixpoint merge_inv (s d : list Z) : list Z :=
  match s, d with
  | s0 :: s', d0 :: d' => fst (s_inv s0 d0) :: snd (s_inv s0 d0) :: merge_inv s' d'
  | _, _ => nil
  end.

Lemma avgs_length : forall (n : nat) (x : list Z),
  length x = (2 * n)%nat -> length (avgs x) = n.
Proof.
  induction n as [|n IH]; intros x Hx.
  - destruct x as [|a t]; [reflexivity | simpl in Hx; lia].
  - destruct x as [|a [|b t]]; simpl in Hx; try lia.
    cbn [avgs length]. f_equal. apply IH. lia.
Qed.

Lemma diffs_length : forall (n : nat) (x : list Z),
  length x = (2 * n)%nat -> length (diffs x) = n.
Proof.
  induction n as [|n IH]; intros x Hx.
  - destruct x as [|a t]; [reflexivity | simpl in Hx; lia].
  - destruct x as [|a [|b t]]; simpl in Hx; try lia.
    cbn [diffs length]. f_equal. apply IH. lia.
Qed.

Lemma merge_inv_length : forall s d : list Z,
  length s = length d -> length (merge_inv s d) = (2 * length s)%nat.
Proof.
  induction s as [|s0 s IH]; intros d Hd.
  - reflexivity.
  - destruct d as [|d0 d]; simpl in Hd; [lia|].
    cbn [merge_inv length]. rewrite IH by lia. lia.
Qed.

(** Merging the averages and the differences of an even-length list gives it back. *)
Lemma merge_inv_avgs_diffs : forall (n : nat) (x : list Z),
  length x = (2 * n)%nat -> merge_inv (avgs x) (diffs x) = x.
Proof.
  induction n as [|n IH]; intros x Hx.
  - destruct x as [|a t]; [reflexivity | simpl in Hx; lia].
  - destruct x as [|a [|b t]]; simpl in Hx; try lia.
    cbn [avgs diffs merge_inv].
    rewrite s_inv_fwd. cbn [fst snd].
    rewrite IH by lia. reflexivity.
Qed.

(** Splitting a merged list gives back the averages and the differences. *)
Lemma avgs_diffs_merge_inv : forall s d : list Z,
  length s = length d -> avgs (merge_inv s d) = s /\ diffs (merge_inv s d) = d.
Proof.
  induction s as [|s0 s IH]; intros d Hd.
  - destruct d as [|d0 d]; [split; reflexivity | simpl in Hd; lia].
  - destruct d as [|d0 d]; simpl in Hd; [lia|].
    cbn [merge_inv avgs diffs].
    rewrite s_fwd_inv. cbn [fst snd].
    destruct (IH d ltac:(lia)) as [H1 H2].
    rewrite H1, H2. split; reflexivity.
Qed.

(** Range of one level (strong induction through a length bound). *)
Lemma avgs_diffs_range : forall (M : Z) (n : nat) (x : list Z),
  (length x <= n)%nat -> (forall z, In z x -> Z.abs z <= M) ->
  (forall z, In z (avgs x) -> Z.abs z <= M) /\
  (forall z, In z (diffs x) -> Z.abs z <= 2 * M).
Proof.
  intros M n. induction n as [|n IH]; intros x Hlen Hx.
  - destruct x as [|a t]; [ | simpl in Hlen; lia].
    split; intros z Hz; destruct Hz.
  - destruct x as [|a [|b t]].
    + split; intros z Hz; destruct Hz.
    + split; intros z Hz; destruct Hz.
    + assert (Ha : Z.abs a <= M) by (apply Hx; simpl; auto).
      assert (Hb : Z.abs b <= M) by (apply Hx; simpl; auto).
      assert (Ht : forall z, In z t -> Z.abs z <= M)
        by (intros z Hz; apply Hx; simpl; auto).
      simpl in Hlen.
      destruct (IH t ltac:(lia) Ht) as [IH1 IH2].
      destruct (s_fwd_range a b M Ha Hb) as [R1 R2].
      split; intros z Hz; cbn [avgs diffs In] in Hz;
        destruct Hz as [Hz | Hz]; [subst z; exact R1 | auto | subst z; exact R2 | auto].
Qed.

(* ================================================================ *)
(*  3. k LEVELS: THE TRANSFORM AND ITS INVERSE                      *)
(* ================================================================ *)

(** [haar_encode k x], for x of length 2^k: the averages go up a level, the
    differences of this level are appended after the record of the level
    above.  Result: [top average; coarsest differences; ...; finest]. *)
Fixpoint haar_encode (k : nat) (x : list Z) : list Z :=
  match k with
  | O => x
  | S k' => haar_encode k' (avgs x) ++ diffs x
  end.

(** [haar_decode k c]: the first 2^(k-1) entries are the record of the level
    above; decode them, then merge with the 2^(k-1) differences that follow. *)
Fixpoint haar_decode (k : nat) (c : list Z) : list Z :=
  match k with
  | O => c
  | S k' => merge_inv (haar_decode k' (firstn (2 ^ k')%nat c)) (skipn (2 ^ k')%nat c)
  end.

Lemma firstn_app_exact : forall (l1 l2 : list Z) (n : nat),
  length l1 = n -> firstn n (l1 ++ l2) = l1.
Proof.
  intros l1 l2 n Hn. subst n.
  induction l1 as [|a l1 IH]; [reflexivity|]. simpl. rewrite IH. reflexivity.
Qed.

Lemma skipn_app_exact : forall (l1 l2 : list Z) (n : nat),
  length l1 = n -> skipn n (l1 ++ l2) = l2.
Proof.
  intros l1 l2 n Hn. subst n.
  induction l1 as [|a l1 IH]; [reflexivity|]. simpl. exact IH.
Qed.

Theorem haar_encode_length : forall (k : nat) (x : list Z),
  length x = (2 ^ k)%nat -> length (haar_encode k x) = (2 ^ k)%nat.
Proof.
  induction k as [|k IH]; intros x Hx.
  - exact Hx.
  - rewrite Nat.pow_succ_r' in Hx |- *.
    cbn [haar_encode]. rewrite length_app.
    rewrite (IH (avgs x) (avgs_length _ x Hx)).
    rewrite (diffs_length _ x Hx). lia.
Qed.

Lemma haar_decode_length : forall (k : nat) (c : list Z),
  length c = (2 ^ k)%nat -> length (haar_decode k c) = (2 ^ k)%nat.
Proof.
  induction k as [|k IH]; intros c Hc.
  - exact Hc.
  - rewrite Nat.pow_succ_r' in Hc |- *.
    cbn [haar_decode].
    assert (H1 : length (firstn (2 ^ k)%nat c) = (2 ^ k)%nat)
      by (rewrite length_firstn; lia).
    assert (H2 : length (skipn (2 ^ k)%nat c) = (2 ^ k)%nat)
      by (rewrite length_skipn; lia).
    rewrite merge_inv_length; rewrite (IH _ H1); lia.
Qed.

(** Lossless: decoding the transform gives the input back, for every input. *)
Theorem haar_roundtrip : forall (k : nat) (x : list Z),
  length x = (2 ^ k)%nat -> haar_decode k (haar_encode k x) = x.
Proof.
  induction k as [|k IH]; intros x Hx.
  - reflexivity.
  - rewrite Nat.pow_succ_r' in Hx.
    cbn [haar_encode haar_decode].
    assert (Ha : length (avgs x) = (2 ^ k)%nat) by exact (avgs_length _ x Hx).
    assert (He : length (haar_encode k (avgs x)) = (2 ^ k)%nat)
      by exact (haar_encode_length k (avgs x) Ha).
    rewrite (firstn_app_exact _ _ _ He), (skipn_app_exact _ _ _ He).
    rewrite (IH (avgs x) Ha).
    exact (merge_inv_avgs_diffs _ x Hx).
Qed.

(** The other direction: every list of 2^k coefficients is the transform of
    its decoding — the transform is onto, hence a bijection. *)
Theorem haar_encode_decode : forall (k : nat) (c : list Z),
  length c = (2 ^ k)%nat -> haar_encode k (haar_decode k c) = c.
Proof.
  induction k as [|k IH]; intros c Hc.
  - reflexivity.
  - rewrite Nat.pow_succ_r' in Hc.
    cbn [haar_encode haar_decode].
    assert (H1 : length (firstn (2 ^ k)%nat c) = (2 ^ k)%nat)
      by (rewrite length_firstn; lia).
    assert (H2 : length (skipn (2 ^ k)%nat c) = (2 ^ k)%nat)
      by (rewrite length_skipn; lia).
    assert (H3 : length (haar_decode k (firstn (2 ^ k)%nat c)) = (2 ^ k)%nat)
      by exact (haar_decode_length k _ H1).
    destruct (avgs_diffs_merge_inv (haar_decode k (firstn (2 ^ k)%nat c))
                (skipn (2 ^ k)%nat c) ltac:(lia)) as [E1 E2].
    rewrite E1, E2, (IH _ H1).
    apply firstn_skipn.
Qed.

Theorem haar_encode_injective : forall (k : nat) (x y : list Z),
  length x = (2 ^ k)%nat -> length y = (2 ^ k)%nat -> haar_encode k x = haar_encode k y -> x = y.
Proof.
  intros k x y Hx Hy H.
  rewrite <- (haar_roundtrip k x Hx), <- (haar_roundtrip k y Hy), H.
  reflexivity.
Qed.

(* ================================================================ *)
(*  4. CONSTANT INPUT AND RANGE OF THE COEFFICIENTS                 *)
(* ================================================================ *)

Lemma avgs_repeat : forall (c : Z) (n : nat), avgs (repeat c (2 * n)%nat) = repeat c n.
Proof.
  intros c n. induction n as [|n IH]; [reflexivity|].
  replace (2 * S n)%nat with (S (S (2 * n))) by lia.
  cbn [repeat avgs]. rewrite IH. f_equal.
  unfold s_fwd. cbn [fst].
  replace (c + c) with (c * 2) by ring. apply Z.div_mul. discriminate.
Qed.

Lemma diffs_repeat : forall (c : Z) (n : nat), diffs (repeat c (2 * n)%nat) = repeat 0 n.
Proof.
  intros c n. induction n as [|n IH]; [reflexivity|].
  replace (2 * S n)%nat with (S (S (2 * n))) by lia.
  cbn [repeat diffs]. rewrite IH. f_equal.
  unfold s_fwd. cbn [snd]. ring.
Qed.

(** A constant signal: everything goes into the top average, all details are 0. *)
Theorem haar_constant : forall (k : nat) (c : Z),
  haar_encode k (repeat c (2 ^ k)%nat) = c :: repeat 0%Z (2 ^ k - 1)%nat.
Proof.
  induction k as [|k IH]; intros c.
  - reflexivity.
  - cbn [haar_encode]. rewrite Nat.pow_succ_r'.
    rewrite avgs_repeat, diffs_repeat, IH.
    assert (Hp : (2 ^ k)%nat <> 0%nat) by (apply Nat.pow_nonzero; lia).
    cbn [app]. rewrite <- repeat_app.
    f_equal. f_equal. lia.
Qed.

(** Every coefficient is bounded by twice the bound of the data. *)
Theorem haar_range : forall (k : nat) (x : list Z) (M : Z),
  length x = (2 ^ k)%nat -> (forall z, In z x -> Z.abs z <= M) ->
  forall z, In z (haar_encode k x) -> Z.abs z <= 2 * M.
Proof.
  induction k as [|k IH]; intros x M Hlen Hx z Hz.
  - cbn [haar_encode] in Hz.
    pose proof (Hx z Hz). pose proof (Z.abs_nonneg z). lia.
  - rewrite Nat.pow_succ_r' in Hlen.
    destruct (avgs_diffs_range M (length x) x (Nat.le_refl _) Hx) as [Ra Rd].
    cbn [haar_encode] in Hz. apply in_app_or in Hz. destruct Hz as [Hz | Hz].
    + exact (IH (avgs x) M (avgs_length _ x Hlen) Ra z Hz).
    + exact (Rd z Hz).
Qed.

(* ================================================================ *)
(*  5. EXECUTABLE EXAMPLE                                           *)
(* ================================================================ *)

(** Eight integers, among them a pair with a negative odd sum (-5, 2),
    where floor rounding matters: floor(-3/2) = -2.
      level 1: averages [4; -2; 0; 3],  differences [2; -7; 0; 14]
      level 2: averages [1; 1],         differences [6; -3]
      level 3: average  [1],            difference  [0]
    haar_encode 3 [5; 3; -5; 2; 0; 0; 10; -4] = [1; 0; 6; -3; 2; -7; 0; 14] *)
Example haar_example_8_coeffs :
  haar_encode 3 [5; 3; -5; 2; 0; 0; 10; -4] = [1; 0; 6; -3; 2; -7; 0; 14].
Proof. vm_compute. reflexivity. Qed.

Example haar_example_8 :
  haar_decode 3 (haar_encode 3 [5; 3; -5; 2; 0; 0; 10; -4]) = [5; 3; -5; 2; 0; 0; 10; -4].
Proof. vm_compute. reflexivity. Qed.
