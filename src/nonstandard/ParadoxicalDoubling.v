(** * ParadoxicalDoubling.v — the doubling, where it is given and where the choice enters

    Elements: words in two letters and their inverses without cancellations; points of the unit sphere with
              rational coordinates; decidable sets of words
    Roles:    a piece; a moved piece; a finitely additive measure that the motions do not change
    Rules:    a part of the pieces, moved, gives the whole; the other part, moved, gives the whole once more;
              a measure that the motions do not change is then zero on the whole
    P4:       the doubling itself is finitely given: four decidable pieces, two motions, no choice.  It is
              carried by two rational rotations of the sphere: the orbit of the point (0, 1, 0) is doubled.
              What is not formed is a finitely additive measure with the whole equal to 1 that all these
              motions keep.  Choice is needed one step later — to take one point in every orbit of the whole
              sphere at once; that step is not taken here.

    STATUS: 33 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Lqa ZArith Lia Arith Bool List.
Import ListNotations.
Open Scope Q_scope.

(* ================================================================== *)
(** ** 1. Two copies of the whole: the measure is zero                  *)
(* ================================================================== *)

Section Doubling.
  Variable X : Type.
  Variable D : X -> Prop.                       (* the points under consideration *)
  Definition set := X -> bool.
  Variable moves : set -> set -> Prop.          (* "the second is the first, moved" *)
  Variable mu : set -> Q.

  Definition weight (c : bool) : nat := if c then 1 else 0.
  Definition join (P T : set) : set := fun x => P x || T x.
  Definition minus (P T : set) : set := fun x => P x && negb (T x).
  Definition none : set := fun _ => false.

  Definition measure_kept_by_motions : Prop :=
    (forall P, 0 <= mu P) /\
    (forall P T, (forall x, D x -> P x = T x) -> mu P == mu T) /\
    (forall P T, (forall x, D x -> P x && T x = false) -> mu (join P T) == mu P + mu T) /\
    (forall P T, moves P T -> mu T == mu P).

  Hypothesis M : measure_kept_by_motions.

  Fixpoint count (L : list set) (x : X) : nat := match L with [] => 0%nat | P :: L => (weight (P x) + count L x)%nat end.
  Fixpoint total (L : list set) : Q := match L with [] => 0 | P :: L => mu P + total L end.

  (** The pieces do not overlap and lie in P; they fill P. *)
  Definition inside (L : list set) (P : set) : Prop := forall x, D x -> (count L x <= weight (P x))%nat.
  Definition fill (L : list set) (P : set) : Prop := forall x, D x -> count L x = weight (P x).

  Lemma mu_none : mu none == 0.
  Proof.
    destruct M as [_ [E [A _]]]. assert (H : mu (join none none) == mu none + mu none) by (apply A; reflexivity).
    rewrite (E (join none none) none ltac:(reflexivity)) in H. lra.
  Qed.

  Lemma inside_le : forall L P, inside L P -> total L <= mu P.
  Proof.
    destruct M as [Pos [E [A _]]]. induction L as [ | T L IH ]; intros P H; cbn [total]; [ apply Pos | ].
    assert (K : mu P == mu T + mu (minus P T)).
    { rewrite <- A.
      - apply E. intros x Dx. specialize (H x Dx). cbn [count] in H. unfold join, minus.
        destruct (P x), (T x); cbn in *; try reflexivity; lia.
      - intros x Dx. unfold minus. destruct (P x), (T x); reflexivity. }
    rewrite K. assert (total L <= mu (minus P T)); [ | lra ]. apply IH. intros x Dx. specialize (H x Dx).
    cbn [count] in H. unfold minus. destruct (P x), (T x); cbn in *; lia.
  Qed.

  Lemma fill_eq : forall L P, fill L P -> total L == mu P.
  Proof.
    destruct M as [_ [E [A _]]]. induction L as [ | T L IH ]; intros P H; cbn [total].
    - rewrite <- mu_none. apply E. intros x Dx. specialize (H x Dx). cbn in H. destruct (P x); [ discriminate | reflexivity ].
    - assert (K : mu P == mu T + mu (minus P T)).
      { rewrite <- A.
        - apply E. intros x Dx. specialize (H x Dx). cbn [count] in H. unfold join, minus.
          destruct (P x), (T x); cbn in *; try reflexivity; lia.
        - intros x Dx. unfold minus. destruct (P x), (T x); reflexivity. }
      rewrite K, (IH (minus P T)); [ reflexivity | ]. intros x Dx. specialize (H x Dx). cbn [count] in H.
      unfold minus. destruct (P x), (T x); cbn in *; lia.
  Qed.

  Lemma moved_total : forall L L', Forall2 moves L L' -> total L' == total L.
  Proof.
    destruct M as [_ [_ [_ I]]]. intros L L' H. induction H as [ | P T L L' K H IH ]; cbn [total]; [ reflexivity | ].
    rewrite IH, (I P T K). reflexivity.
  Qed.

  Lemma total_app : forall L L', total (L ++ L') == total L + total L'.
  Proof. induction L as [ | P L IH ]; intro L'; cbn [total app]; [ ring | rewrite IH; ring ]. Qed.

  (** ★ If pieces of P, without overlaps, can be moved so that a part of them fills P and the others fill P
      once more, every measure kept by the motions is zero on P. *)
  Theorem a_doubled_set_has_measure_zero : forall P L1 L2 R1 R2,
    inside (L1 ++ L2) P -> Forall2 moves L1 R1 -> Forall2 moves L2 R2 -> fill R1 P -> fill R2 P -> mu P == 0.
  Proof.
    intros P L1 L2 R1 R2 I H1 H2 F1 F2. pose proof (inside_le _ _ I) as A. rewrite total_app in A.
    rewrite <- (moved_total _ _ H1), <- (moved_total _ _ H2), (fill_eq _ _ F1), (fill_eq _ _ F2) in A.
    pose proof (proj1 M P). lra.
  Qed.
End Doubling.

(* ================================================================== *)
(** ** 2. Words without cancellations                                   *)
(* ================================================================== *)

(** Two letters and their inverses. *)
Inductive letter := a | a' | b | b'.

Definition inv (s : letter) : letter := match s with a => a' | a' => a | b => b' | b' => b end.

Definition same (s t : letter) : bool :=
  match s, t with a, a | a', a' | b, b | b', b' => true | _, _ => false end.

Definition word := list letter.

Fixpoint reduced (w : word) : bool :=
  match w with
  | [] => true
  | s :: u => match u with [] => true | t :: _ => negb (same t (inv s)) && reduced u end
  end.

(** Multiplication by a letter from the left, with the cancellation. *)
Definition mul (s : letter) (w : word) : word :=
  match w with [] => [s] | t :: u => if same t (inv s) then u else s :: w end.

Lemma reduced_tail : forall s u, reduced (s :: u) = true -> reduced u = true.
Proof. intros s [ | t u ] H; [ reflexivity | ]. cbn in H |- *. apply andb_true_iff in H. exact (proj2 H). Qed.

Lemma mul_reduced : forall s w, reduced w = true -> reduced (mul s w) = true.
Proof.
  intros s [ | t u ] H; [ reflexivity | ]. unfold mul. destruct (same t (inv s)) eqn:E.
  - exact (reduced_tail _ _ H).
  - change (negb (same t (inv s)) && reduced (t :: u) = true). rewrite E, H. reflexivity.
Qed.

(** The inverse letter undoes the multiplication: these are motions of the set of words. *)
Theorem mul_inverse : forall s w, reduced w = true -> mul (inv s) (mul s w) = w.
Proof.
  intros s [ | t u ] H; [ destruct s; reflexivity | ]. unfold mul at 2. destruct (same t (inv s)) eqn:E.
  - destruct u as [ | r u ]; [ destruct s, t; try discriminate; reflexivity | ].
    cbn in H. apply andb_true_iff in H. destruct H as [H _]. unfold mul.
    destruct s, t, r; try discriminate; reflexivity.
  - destruct s; reflexivity.
Qed.

Definition piece (s : letter) : set word := fun w => match w with [] => false | t :: _ => same t s end.

(** The set S multiplied by s: w lies in it when w with s taken away lies in S. *)
Definition moved (s : letter) (S : set word) : set word := fun w => S (mul (inv s) w).

Definition by_a_letter (S T : set word) : Prop := T = S \/ exists s, T = moved s S.

Definition whole : set word := fun _ => true.

Lemma moved_piece : forall s w, reduced w = true -> moved s (piece (inv s)) w = negb (piece s w).
Proof.
  intros s [ | t u ] H; [ destruct s; reflexivity | ]. unfold moved, mul, piece.
  destruct s, t; cbn [inv same negb]; try reflexivity;
    (destruct u as [ | r u ]; [ reflexivity | ]; cbn in H; destruct r; try discriminate; reflexivity).
Qed.

(** ★ The doubling of the set of words: four pieces that do not overlap; two of them, one being multiplied by
    a letter, fill the whole; the other two fill the whole once more.  Every piece is decidable. *)
Theorem the_words_are_doubled :
  let D := fun w => reduced w = true in
  inside word D ([piece a; piece a'] ++ [piece b; piece b']) whole /\
  fill word D [piece a; moved a (piece a')] whole /\
  fill word D [piece b; moved b (piece b')] whole.
Proof.
  intro D. split; [ | split ].
  - intros w _. destruct w as [ | s w ]; [ cbn; lia | destruct s; cbn; lia ].
  - intros w H. cbn [count]. change (piece a') with (piece (inv a)). rewrite (moved_piece a w H).
    destruct (piece a w); reflexivity.
  - intros w H. cbn [count]. change (piece b') with (piece (inv b)). rewrite (moved_piece b w H).
    destruct (piece b w); reflexivity.
Qed.

(** ★ No finitely additive measure with the whole equal to 1 is kept by the multiplications by letters. *)
Theorem no_measure_is_kept_by_the_letters :
  ~ exists mu : set word -> Q, measure_kept_by_motions word (fun w => reduced w = true) by_a_letter mu /\ mu whole == 1.
Proof.
  intros [mu [M E]]. destruct the_words_are_doubled as [I [F1 F2]].
  assert (Z : mu whole == 0).
  { assert (H : forall s, Forall2 by_a_letter [piece s; piece (inv s)] [piece s; moved s (piece (inv s))]).
    { intro s. constructor; [ left; reflexivity | constructor; [ right; exists s; reflexivity | constructor ] ]. }
    exact (a_doubled_set_has_measure_zero word _ by_a_letter mu M whole _ _ _ _ I (H a) (H b) F1 F2). }
  rewrite Z in E. discriminate.
Qed.

(* ================================================================== *)
(** ** 3. Two rational rotations                                        *)
(* ================================================================== *)

Definition point := (Q * Q * Q)%type.

Definition peq (p q : point) : Prop :=
  let '(x, y, z) := p in let '(x', y', z') := q in x == x' /\ y == y' /\ z == z'.

Definition dot (p q : point) : Q := let '(x, y, z) := p in let '(x', y', z') := q in x * x' + y * y' + z * z'.

(** a — the rotation about the third axis with cosine 3/5 and sine 4/5, b — the same about the first axis. *)
Definition turn (s : letter) (p : point) : point :=
  let '(x, y, z) := p in
  match s with
  | a => ((3 # 5) * x - (4 # 5) * y, (4 # 5) * x + (3 # 5) * y, z)
  | a' => ((3 # 5) * x + (4 # 5) * y, (3 # 5) * y - (4 # 5) * x, z)
  | b => (x, (3 # 5) * y - (4 # 5) * z, (4 # 5) * y + (3 # 5) * z)
  | b' => (x, (3 # 5) * y + (4 # 5) * z, (3 # 5) * z - (4 # 5) * y)
  end.

Theorem turns_are_motions_of_the_sphere : forall s p q,
  dot (turn s p) (turn s q) == dot p q /\ peq (turn (inv s) (turn s p)) p.
Proof.
  intros s [[x y] z] [[x' y'] z']. split; destruct s; unfold dot, turn, inv, peq; try ring; repeat split; ring.
Qed.

Definition start : point := (0, 1, 0).

(** The point to which the word carries the starting one: the last letter acts first. *)
Fixpoint place (w : word) : point := match w with [] => start | s :: u => turn s (place u) end.

Lemma turn_proper : forall s p q, peq p q -> peq (turn s p) (turn s q).
Proof.
  intros s [[x y] z] [[x' y'] z'] [A [B C]]. destruct s; unfold turn, peq; rewrite ?A, ?B, ?C; repeat split; reflexivity.
Qed.

Lemma peq_refl : forall p, peq p p.
Proof. intros [[x y] z]. repeat split; reflexivity. Qed.

Lemma peq_sym : forall p q, peq p q -> peq q p.
Proof. intros [[x y] z] [[x' y'] z'] [A [B C]]. repeat split; symmetry; assumption. Qed.

Lemma peq_trans : forall p q r, peq p q -> peq q r -> peq p r.
Proof.
  intros [[x y] z] [[x' y'] z'] [[x'' y''] z''] [A [B C]] [A' [B' C']].
  repeat split; [ rewrite A | rewrite B | rewrite C ]; assumption.
Qed.

(** Multiplication of a word is the rotation of its point. *)
Theorem the_word_moves_the_point : forall s w, peq (place (mul s w)) (turn s (place w)).
Proof.
  intros s [ | t u ]; [ apply peq_refl | ]. unfold mul. destruct (same t (inv s)) eqn:E; [ | apply peq_refl ].
  cbn [place]. apply peq_sym. assert (K : t = inv s) by (destruct s, t; try discriminate; reflexivity). subst t.
  replace s with (inv (inv s)) at 1 by (destruct s; reflexivity).
  exact (proj2 (turns_are_motions_of_the_sphere (inv s) (place u) (place u))).
Qed.

Theorem places_lie_on_the_sphere : forall w, dot (place w) (place w) == 1.
Proof.
  induction w as [ | s w IH ]; [ reflexivity | ]. cbn [place].
  rewrite (proj1 (turns_are_motions_of_the_sphere s (place w) (place w))). exact IH.
Qed.

(* ================================================================== *)
(** ** 4. Different words give different points                         *)
(* ================================================================== *)

(** The same rotations multiplied by 5: whole numbers. *)
Definition zpoint := (Z * Z * Z)%type.

Definition zturn (s : letter) (p : zpoint) : zpoint :=
  let '(x, y, z) := p in
  match s with
  | a => (3 * x - 4 * y, 4 * x + 3 * y, 5 * z)%Z
  | a' => (3 * x + 4 * y, 3 * y - 4 * x, 5 * z)%Z
  | b => (5 * x, 3 * y - 4 * z, 4 * y + 3 * z)%Z
  | b' => (5 * x, 3 * y + 4 * z, 3 * z - 4 * y)%Z
  end.

Fixpoint zplace (w : word) : zpoint := match w with [] => (0, 1, 0)%Z | s :: u => zturn s (zplace u) end.

Fixpoint five (n : nat) : Z := match n with O => 1%Z | S n => (5 * five n)%Z end.

Lemma five_pos : forall n, (0 < five n)%Z.
Proof. induction n as [ | n IH ]; cbn [five]; lia. Qed.

Definition scaled (k : Z) (p : point) (v : zpoint) : Prop :=
  let '(x, y, z) := p in let '(x', y', z') := v in
  inject_Z k * x == inject_Z x' /\ inject_Z k * y == inject_Z y' /\ inject_Z k * z == inject_Z z'.

Lemma place_scaled : forall w, scaled (five (length w)) (place w) (zplace w).
Proof.
  induction w as [ | s w IH ]; [ repeat split; reflexivity | ].
  cbn [place zplace length five]. destruct (place w) as [[x y] z]. destruct (zplace w) as [[x' y'] z'].
  destruct IH as [A [B C]]. destruct s; unfold turn, zturn, scaled;
    unfold Z.sub; rewrite ?inject_Z_plus, ?inject_Z_opp, ?inject_Z_mult, <- ?A, <- ?B, <- ?C;
    change (inject_Z 5) with 5; change (inject_Z 4) with 4; change (inject_Z 3) with 3; repeat split; field.
Qed.

Local Open Scope Z_scope.

(** The trace of the first letter in the remainders modulo 5: four directions, no two alike. *)
Definition trace (s : letter) (v : zpoint) : Prop :=
  let '(x, y, z) := v in
  match s with
  | a => x mod 5 <> 0 /\ (y - 3 * x) mod 5 = 0 /\ z mod 5 = 0
  | a' => x mod 5 <> 0 /\ (y - 2 * x) mod 5 = 0 /\ z mod 5 = 0
  | b => y mod 5 <> 0 /\ (z - 3 * y) mod 5 = 0 /\ x mod 5 = 0
  | b' => y mod 5 <> 0 /\ (z - 2 * y) mod 5 = 0 /\ x mod 5 = 0
  end.

Ltac mod_lia := Z.div_mod_to_equations; lia.

Lemma trace_step : forall s t v, trace t v -> t <> inv s -> trace s (zturn s v).
Proof.
  intros s t [[x y] z] H N. destruct s, t; try (exfalso; apply N; reflexivity); unfold trace, zturn in *;
    destruct H as [H1 [H2 H3]]; repeat split; mod_lia.
Qed.

Lemma trace_first : forall s, trace s (zturn s (0, 1, 0)).
Proof. destruct s; repeat split; cbn; discriminate || reflexivity. Qed.

Lemma trace_of_word : forall s w, reduced (s :: w) = true -> trace s (zplace (s :: w)).
Proof.
  intros s w. revert s. induction w as [ | t w IH ]; intros s H; [ apply trace_first | ].
  cbn [zplace]. apply (trace_step s t).
  - apply IH. exact (reduced_tail _ _ H).
  - intro E. subst t. cbn in H. destruct s; discriminate.
Qed.

Lemma trace_unique : forall s t v, trace s v -> trace t v -> s = t.
Proof.
  intros s t [[x y] z] H K. destruct s, t; try reflexivity; exfalso; unfold trace in *;
    destruct H as [H1 [H2 H3]]; destruct K as [K1 [K2 K3]]; mod_lia.
Qed.

Definition divisible (v : zpoint) : Prop := let '(x, y, z) := v in x mod 5 = 0 /\ y mod 5 = 0 /\ z mod 5 = 0.

Lemma zplace_not_divisible : forall w, reduced w = true -> ~ divisible (zplace w).
Proof.
  intros [ | s w ] H D; [ destruct D as [_ [D _]]; discriminate | ].
  pose proof (trace_of_word s w H) as T. destruct (zplace (s :: w)) as [[x y] z]. destruct D as [A [B C]].
  destruct s; destruct T as [T _]; contradiction.
Qed.

Lemma zturn_injective : forall s v v', zturn s v = zturn s v' -> v = v'.
Proof.
  intros s [[x y] z] [[x' y'] z'] H.
  assert (E : x = x' /\ y = y' /\ z = z').
  { destruct s; unfold zturn in H; apply pair_equal_spec in H; destruct H as [H C];
      apply pair_equal_spec in H; destruct H as [A B]; lia. }
  destruct E as [-> [-> ->]]. reflexivity.
Qed.

Lemma five_divides : forall m n, (m < n)%nat -> exists k, five n = 5 * k * five m.
Proof.
  intros m n H. induction H as [ | n H [k IH] ].
  - exists 1. cbn [five]. lia.
  - exists (5 * k). cbn [five]. rewrite IH. lia.
Qed.

Local Close Scope Z_scope.

Lemma scaled_equal : forall k k' p p' v v', peq p p' -> scaled k p v -> scaled k' p' v' ->
  let '(x, y, z) := v in let '(x', y', z') := v' in (k' * x = k * x' /\ k' * y = k * y' /\ k' * z = k * z')%Z.
Proof.
  intros k k' [[p1 p2] p3] [[q1 q2] q3] [[x y] z] [[x' y'] z'] [E1 [E2 E3]] [A [B C]] [A' [B' C']].
  repeat split; apply inject_Z_injective; rewrite !inject_Z_mult;
    [ rewrite <- A, <- A', E1 | rewrite <- B, <- B', E2 | rewrite <- C, <- C', E3 ]; ring.
Qed.

Lemma equal_points_equal_lengths : forall w u, reduced w = true -> reduced u = true ->
  peq (place w) (place u) -> (length w <= length u)%nat.
Proof.
  intros w u Hw Hu E. destruct (Nat.le_gt_cases (length w) (length u)) as [L | L]; [ exact L | exfalso ].
  pose proof (scaled_equal _ _ _ _ _ _ E (place_scaled w) (place_scaled u)) as K.
  destruct (five_divides _ _ L) as [k F]. pose proof (five_pos (length u)) as P.
  apply (zplace_not_divisible w Hw). destruct (zplace w) as [[x y] z]. destruct (zplace u) as [[x' y'] z'].
  rewrite F in K. destruct K as [A [B C]]. unfold divisible.
  assert (G : forall t t', (five (length u) * t = 5 * k * five (length u) * t' -> t mod 5 = 0)%Z).
  { intros t t' H. assert (H' : (t = 5 * (k * t'))%Z) by (apply (Z.mul_reg_l _ _ (five (length u))); lia).
    rewrite H', Z.mul_comm. apply Z.mod_mul. lia. }
  split; [ exact (G _ _ A) | split; [ exact (G _ _ B) | exact (G _ _ C) ] ].
Qed.

(** ★ Different words without cancellations carry the point (0, 1, 0) to different points. *)
Theorem different_words_give_different_points : forall w u, reduced w = true -> reduced u = true ->
  peq (place w) (place u) -> w = u.
Proof.
  intros w u Hw Hu E.
  assert (L : length w = length u).
  { apply Nat.le_antisymm; [ | apply peq_sym in E ]; apply equal_points_equal_lengths; assumption. }
  assert (V : zplace w = zplace u).
  { pose proof (scaled_equal _ _ _ _ _ _ E (place_scaled w) (place_scaled u)) as K. rewrite L in K.
    pose proof (five_pos (length u)) as P. destruct (zplace w) as [[x y] z]. destruct (zplace u) as [[x' y'] z'].
    destruct K as [A [B C]]. apply Z.mul_reg_l in A; [ | lia ]. apply Z.mul_reg_l in B; [ | lia ].
    apply Z.mul_reg_l in C; [ | lia ]. congruence. }
  clear E. revert u Hu L V. induction w as [ | s w IH ]; intros [ | t u ] Hu L V; try discriminate; [ reflexivity | ].
  assert (s = t).
  { apply (trace_unique s t (zplace (s :: w))); [ exact (trace_of_word s w Hw) | rewrite V; exact (trace_of_word t u Hu) ]. }
  subst t. f_equal. cbn [zplace] in V. apply zturn_injective in V.
  apply IH; [ exact (reduced_tail _ _ Hw) | exact (reduced_tail _ _ Hu) | cbn in L; lia | exact V ].
Qed.

(** No word without cancellations, except the empty one, leaves the starting point where it was: the two
    rotations generate a free group. *)
Corollary no_word_returns : forall w, reduced w = true -> w <> [] -> ~ peq (place w) start.
Proof. intros w H N E. apply N. exact (different_words_give_different_points w [] H eq_refl E). Qed.

(** ★ CAPSTONE: a set of rational points of the sphere is doubled by two rational rotations, without choice. *)
Theorem the_doubling_without_choice :
  (forall w, dot (place w) (place w) == 1) /\
  (forall w u, reduced w = true -> reduced u = true -> peq (place w) (place u) -> w = u) /\
  (forall s w, peq (place (mul s w)) (turn s (place w))) /\
  (let D := fun w => reduced w = true in
   inside word D ([piece a; piece a'] ++ [piece b; piece b']) whole /\
   fill word D [piece a; moved a (piece a')] whole /\ fill word D [piece b; moved b (piece b')] whole) /\
  ~ (exists mu : set word -> Q, measure_kept_by_motions word (fun w => reduced w = true) by_a_letter mu /\ mu whole == 1).
Proof.
  split; [ exact places_lie_on_the_sphere | split; [ exact different_words_give_different_points
    | split; [ exact the_word_moves_the_point | split; [ exact the_words_are_doubled | exact no_measure_is_kept_by_the_letters ] ] ] ].
Qed.
