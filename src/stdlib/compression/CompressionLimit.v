(** * CompressionLimit.v — The limit of a symbol code in whole numbers as ToS System
    Elements: a finite series of symbols; the number of occurrences n_a of every symbol;
              the lengths of the codewords; the whole numbers n ^ n, 2 ^ L and the product
              of n_a ^ n_a.
    Roles:    the number of occurrences is the weight of a symbol; L — the length of the
              record — is the price; the entropy as a real number is a role-limit: the
              bound is stated on the whole numbers themselves, without logarithms.
    Rules:    arithmetic and geometric means (am_gm_nat) => the integer Gibbs inequality
              (gibbs_integer) => with Kraft's inequality, n ^ n <= 2 ^ L * product of
              n_a ^ n_a (kraft_code_limit, symbol_code_limit); the least such L is
              limit_bits (limit_bits_spec); the Rice code of the proved codec and the whole
              record of compress are not shorter (rice_payload_limit, compress_limit).
    Status:   Door D2 of the audit of resources of the compression line (file 32 of the
              audit folder).  This is the bound for codes that write symbol after symbol
              with one codeword per symbol.  A code that uses the order of the symbols or
              another transform of the series is outside the statement.  That some code
              comes within one bit per symbol of the bound is not formalised here.
    STATUS: 33 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith List Lia PeanoNat Bool.
From Stdlib Require Import Arith.
From ToS Require Import stdlib.compression.IntegerHaarLossless.
From ToS Require Import stdlib.compression.PrefixCodeRoundtrip.
From ToS Require Import stdlib.compression.LosslessCodec.
From ToS Require Import stdlib.compression.KraftInequality.
Import ListNotations.
Local Open Scope nat_scope.

Definition prod_list (l : list nat) : nat := fold_right Nat.mul 1 l.

(* ========================================================================= *)
(* 1. Arithmetic and geometric means in whole numbers                        *)
(* ========================================================================= *)

Lemma prod_list_cons : forall (x : nat) (l : list nat), prod_list (x :: l) = x * prod_list l.
Proof. reflexivity. Qed.

Lemma prod_list_app : forall l1 l2 : list nat, prod_list (l1 ++ l2) = prod_list l1 * prod_list l2.
Proof.
  intros l1 l2. induction l1 as [|x l1 IH]; cbn [app]; [cbn; lia |].
  rewrite !prod_list_cons, IH. lia.
Qed.

Lemma prod_list_repeat : forall k m : nat, prod_list (repeat k m) = k ^ m.
Proof.
  intros k m. induction m as [|m IH]; [reflexivity |].
  cbn [repeat]. rewrite prod_list_cons, IH, Nat.pow_succ_r'. reflexivity.
Qed.

Lemma list_sum_repeat : forall k m : nat, list_sum (repeat k m) = m * k.
Proof.
  intros k m. induction m as [|m IH]; [reflexivity |].
  cbn [repeat list_sum fold_right]. change (list_sum (repeat k m)) with (fold_right Nat.add 0 (repeat k m)) in IH.
  rewrite IH. lia.
Qed.

Lemma pow_self_pos : forall n : nat, 0 < n ^ n.
Proof.
  intros [|n]; [cbn; lia |]. apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia.
Qed.

Lemma two_squares : forall c d : nat, 2 * c * d <= c * c + d * d.
Proof.
  intros c d. destruct (Nat.le_ge_cases c d) as [H | H].
  - destruct (Nat.le_exists_sub c d H) as [k [Hk _]]. subst d. nia.
  - destruct (Nat.le_exists_sub d c H) as [k [Hk _]]. subst c. nia.
Qed.

(** Two values: (n+1) c d^n <= c^(n+1) + n d^(n+1). *)
Lemma am_gm_two : forall n c d : nat, S n * c * d ^ n <= c ^ S n + n * d ^ S n.
Proof.
  induction n as [|n IH]; intros c d.
  - cbn. lia.
  - specialize (IH c d).
    rewrite !Nat.pow_succ_r' in IH. rewrite !Nat.pow_succ_r'.
    set (A := c ^ n) in *. set (B := d ^ n) in *.
    pose proof (Nat.mul_le_mono_l _ _ c IH) as H1.
    pose proof (Nat.mul_le_mono_l _ _ (S n * B) (two_squares c d)) as H2.
    nia.
Qed.

(** One new value x after n values of sum s:
    (n+1)^(n+1) x s^n <= n^n (s+x)^(n+1). *)
Lemma am_gm_step : forall n s x : nat, S n ^ S n * x * s ^ n <= n ^ n * (s + x) ^ S n.
Proof.
  intros n s x. destruct (Nat.eq_dec n 0) as [Hn | Hn].
  - subst n. cbn. lia.
  - pose proof (am_gm_two n (n * (s + x)) (S n * s)) as H.
    rewrite !Nat.pow_mul_l in H.
    rewrite (Nat.pow_succ_r' (S n) n) in H |- *.
    rewrite (Nat.pow_succ_r' n n) in H.
    rewrite (Nat.pow_succ_r' s n) in H.
    set (P := S n ^ n) in *. set (Q := n ^ n) in *. set (T := s ^ n) in *.
    set (U := (s + x) ^ S n) in *.
    assert (H2 : n * (S n * P * x * T) <= n * (Q * U)) by nia.
    apply (Nat.mul_le_mono_pos_l _ _ n); [lia |].
    replace (n * (S n * P * x * T)) with (n * (S n * P * x * T)) by reflexivity.
    exact H2.
Qed.

Theorem am_gm_nat : forall xs : list nat,
  length xs ^ length xs * prod_list xs <= list_sum xs ^ length xs.
Proof.
  induction xs as [|x xs IH].
  - cbn. lia.
  - cbn [length list_sum fold_right]. rewrite prod_list_cons.
    change (fold_right Nat.add 0 xs) with (list_sum xs).
    set (n := length xs) in *. set (s := list_sum xs) in *. set (P0 := prod_list xs) in *.
    pose proof (am_gm_step n s x) as Hs.
    pose proof (pow_self_pos n) as HQ.
    set (Q := n ^ n) in *. set (K := S n ^ S n) in *.
    assert (H1 : K * x * (Q * P0) <= K * x * s ^ n) by (apply Nat.mul_le_mono_l; exact IH).
    assert (H2 : Q * (K * (x * P0)) <= Q * (x + s) ^ S n).
    { replace (Q * (K * (x * P0))) with (K * x * (Q * P0)) by ring.
      replace (x + s) with (s + x) by lia.
      eapply Nat.le_trans; [exact H1 | exact Hs]. }
    apply (Nat.mul_le_mono_pos_l _ _ Q); [exact HQ | exact H2].
Qed.

(* ========================================================================= *)
(* 2. The integer Gibbs inequality                                           *)
(* ========================================================================= *)

(** Two weights: (a+b)^(a+b) u^a v^b <= (u+v)^(a+b) a^a b^b. *)
Lemma gibbs_two : forall a b u v : nat,
  (a + b) ^ (a + b) * u ^ a * v ^ b <= (u + v) ^ (a + b) * a ^ a * b ^ b.
Proof.
  intros a b u v.
  destruct (Nat.eq_dec a 0) as [Ha | Ha].
  - subst a. cbn [Nat.add]. rewrite !Nat.pow_0_r.
    pose proof (Nat.pow_le_mono_l v (u + v) b ltac:(lia)). nia.
  - destruct (Nat.eq_dec b 0) as [Hb | Hb].
    + subst b. rewrite !Nat.add_0_r, !Nat.pow_0_r.
      pose proof (Nat.pow_le_mono_l u (u + v) a ltac:(lia)). nia.
    + pose proof (am_gm_nat (repeat (u * b) a ++ repeat (v * a) b)) as H.
      rewrite length_app, !repeat_length, list_sum_app, !list_sum_repeat, prod_list_app,
        !prod_list_repeat in H.
      replace (a * (u * b) + b * (v * a)) with (a * b * (u + v)) in H by ring.
      rewrite !Nat.pow_mul_l, !Nat.pow_add_r in H. rewrite !Nat.pow_add_r.
      assert (Hab : 0 < a ^ b * b ^ a).
      { apply Nat.mul_pos_pos; apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia. }
      apply (Nat.mul_le_mono_pos_l _ _ (a ^ b * b ^ a)); [exact Hab |].
      set (K := (a + b) ^ a * (a + b) ^ b) in *.
      set (W := (u + v) ^ a * (u + v) ^ b) in *.
      replace (a ^ b * b ^ a * (K * u ^ a * v ^ b))
        with (K * (u ^ a * b ^ a * (v ^ b * a ^ b))) by ring.
      replace (a ^ b * b ^ a * (W * a ^ a * b ^ b))
        with (a ^ a * a ^ b * (b ^ a * b ^ b) * W) by ring.
      exact H.
Qed.

Theorem gibbs_integer : forall p : list (nat * nat),
  let n := list_sum (map fst p) in
  n ^ n * prod_list (map (fun cw : nat * nat => snd cw ^ fst cw) p)
  <= list_sum (map snd p) ^ n * prod_list (map (fun cw : nat * nat => fst cw ^ fst cw) p).
Proof.
  intros p. cbv zeta.
  induction p as [|[c w] p IH].
  - cbn. lia.
  - cbn [map list_sum fold_right fst snd]. rewrite !prod_list_cons.
    change (fold_right Nat.add 0 (map fst p)) with (list_sum (map fst p)) in *.
    change (fold_right Nat.add 0 (map snd p)) with (list_sum (map snd p)) in *.
    set (n := list_sum (map fst p)) in *. set (W := list_sum (map snd p)) in *.
    set (G := prod_list (map (fun cw : nat * nat => snd cw ^ fst cw) p)) in *.
    set (C := prod_list (map (fun cw : nat * nat => fst cw ^ fst cw) p)) in *.
    pose proof (gibbs_two c n w W) as H2.
    pose proof (pow_self_pos n) as HQ.
    set (K := (c + n) ^ (c + n)) in *. set (R := (w + W) ^ (c + n)) in *.
    set (Q := n ^ n) in *.
    assert (H3 : Q * (K * (w ^ c * G)) <= Q * (R * (c ^ c * C))).
    { replace (Q * (K * (w ^ c * G))) with (K * w ^ c * (Q * G)) by ring.
      eapply Nat.le_trans; [apply Nat.mul_le_mono_l; exact IH |].
      replace (K * w ^ c * (W ^ n * C)) with (K * w ^ c * W ^ n * C) by ring.
      eapply Nat.le_trans; [apply Nat.mul_le_mono_r; exact H2 |].
      replace (R * c ^ c * Q * C) with (Q * (R * (c ^ c * C))) by ring.
      apply Nat.le_refl. }
    apply (Nat.mul_le_mono_pos_l _ _ Q); [exact HQ | exact H3].
Qed.

(* ========================================================================= *)
(* 3. The limit of a prefix code                                             *)
(* ========================================================================= *)

Lemma prod_pow2 : forall (N : nat) (p : list (nat * nat)),
  prod_list (map (fun cw : nat * nat => snd cw ^ fst cw)
                 (map (fun cl : nat * nat => (fst cl, 2 ^ (N - snd cl))) p))
  = 2 ^ list_sum (map (fun cl : nat * nat => fst cl * (N - snd cl)) p).
Proof.
  intros N p. induction p as [|[c l] p IH]; [reflexivity |].
  cbn [map fst snd list_sum fold_right]. rewrite prod_list_cons, IH.
  change (fold_right Nat.add 0 (map (fun cl : nat * nat => fst cl * (N - snd cl)) p))
    with (list_sum (map (fun cl : nat * nat => fst cl * (N - snd cl)) p)).
  rewrite Nat.pow_add_r, <- Nat.pow_mul_r, (Nat.mul_comm (N - l) c). reflexivity.
Qed.

Lemma sum_split_lengths : forall (N : nat) (p : list (nat * nat)),
  (forall c l : nat, In (c, l) p -> l <= N) ->
  list_sum (map (fun cl : nat * nat => fst cl * (N - snd cl)) p)
  + list_sum (map (fun cl : nat * nat => fst cl * snd cl) p) = N * list_sum (map fst p).
Proof.
  intros N p. induction p as [|[c l] p IH]; intros Hl; [cbn; lia |].
  cbn [map fst snd list_sum fold_right].
  fold (list_sum (map (fun cl : nat * nat => fst cl * (N - snd cl)) p)).
  fold (list_sum (map (fun cl : nat * nat => fst cl * snd cl) p)).
  fold (list_sum (map fst p)).
  assert (Hcl : l <= N) by (apply (Hl c l); left; reflexivity).
  assert (IH' := IH (fun c' l' H => Hl c' l' (or_intror H))).
  assert (E : c * (N - l) + c * l = N * c).
  { rewrite <- Nat.mul_add_distr_l, Nat.sub_add by exact Hcl. ring. }
  nia.
Qed.

Theorem kraft_code_limit : forall (N : nat) (p : list (nat * nat)),
  (forall c l : nat, In (c, l) p -> l <= N) ->
  list_sum (map (fun cl : nat * nat => 2 ^ (N - snd cl)) p) <= 2 ^ N ->
  let n := list_sum (map fst p) in
  n ^ n <= 2 ^ list_sum (map (fun cl : nat * nat => fst cl * snd cl) p)
           * prod_list (map (fun cl : nat * nat => fst cl ^ fst cl) p).
Proof.
  intros N p Hl Hk. cbv zeta.
  pose proof (gibbs_integer (map (fun cl : nat * nat => (fst cl, 2 ^ (N - snd cl))) p)) as G.
  cbv zeta in G.
  rewrite !map_map in G. cbn [fst snd] in G.
  rewrite <- map_map with (f := fun cl : nat * nat => (fst cl, 2 ^ (N - snd cl)))
                          (g := fun cw : nat * nat => snd cw ^ fst cw) in G.
  rewrite prod_pow2 in G.
  set (n := list_sum (map fst p)) in *.
  set (L := list_sum (map (fun cl : nat * nat => fst cl * snd cl) p)) in *.
  set (M := list_sum (map (fun cl : nat * nat => fst cl * (N - snd cl)) p)) in *.
  set (C := prod_list (map (fun cl : nat * nat => fst cl ^ fst cl) p)) in *.
  set (S := list_sum (map (fun cl : nat * nat => 2 ^ (N - snd cl)) p)) in *.
  assert (HML : M + L = N * n) by (apply sum_split_lengths; exact Hl).
  assert (HS : S ^ n <= (2 ^ N) ^ n) by (apply Nat.pow_le_mono_l; exact Hk).
  rewrite <- Nat.pow_mul_r in HS.
  assert (HM : 0 < 2 ^ M) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  apply (Nat.mul_le_mono_pos_l _ _ (2 ^ M)); [exact HM |].
  replace (2 ^ M * (2 ^ L * C)) with (2 ^ (N * n) * C)
    by (rewrite <- HML, Nat.pow_add_r; ring).
  rewrite Nat.mul_comm.
  eapply Nat.le_trans; [exact G |].
  apply Nat.mul_le_mono_r. exact HS.
Qed.

Theorem limit_attained_dyadic : forall (n : nat) (p : list (nat * nat)),
  list_sum (map fst p) = n -> (forall c l : nat, In (c, l) p -> c * 2 ^ l = n) ->
  n ^ n = 2 ^ list_sum (map (fun cl : nat * nat => fst cl * snd cl) p)
          * prod_list (map (fun cl : nat * nat => fst cl ^ fst cl) p).
Proof.
  intros n p Hsum Hcl.
  assert (H : forall q : list (nat * nat), (forall c l : nat, In (c, l) q -> c * 2 ^ l = n) ->
            2 ^ list_sum (map (fun cl : nat * nat => fst cl * snd cl) q)
            * prod_list (map (fun cl : nat * nat => fst cl ^ fst cl) q) = n ^ list_sum (map fst q)).
  { induction q as [|[c l] q IH]; intros Hq; [reflexivity |].
    cbn [map fst snd list_sum fold_right]. rewrite prod_list_cons.
    fold (list_sum (map (fun cl : nat * nat => fst cl * snd cl) q)).
    fold (list_sum (map fst q)).
    rewrite (Nat.pow_add_r n c (list_sum (map fst q))).
    rewrite <- (IH (fun c' l' H => Hq c' l' (or_intror H))).
    rewrite <- (Hq c l (or_introl eq_refl)).
    rewrite Nat.pow_add_r, Nat.pow_mul_l, <- Nat.pow_mul_r, (Nat.mul_comm l c).
    ring. }
  rewrite (H p Hcl), Hsum. reflexivity.
Qed.

(* ========================================================================= *)
(* 4. Counting the symbols of a series                                       *)
(* ========================================================================= *)

Lemma list_sum_map_add : forall (A : Type) (g h : A -> nat) (u : list A),
  list_sum (map (fun a => g a + h a) u) = list_sum (map g u) + list_sum (map h u).
Proof.
  intros A g h u. induction u as [|a u IH]; [reflexivity |].
  cbn [map list_sum fold_right]. fold (list_sum (map (fun a0 => g a0 + h a0) u)).
  fold (list_sum (map g u)). fold (list_sum (map h u)). lia.
Qed.

Lemma list_sum_map_zero : forall (A : Type) (g : A -> nat) (u : list A),
  (forall a, In a u -> g a = 0) -> list_sum (map g u) = 0.
Proof.
  intros A g u. induction u as [|a u IH]; intros H; [reflexivity |].
  cbn [map list_sum fold_right]. fold (list_sum (map g u)).
  rewrite (H a (or_introl eq_refl)), IH; [reflexivity |].
  intros b Hb. apply H. right. exact Hb.
Qed.

Lemma sum_indicator : forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
  (f : A -> nat) (u : list A) (x : A),
  NoDup u -> In x u -> list_sum (map (fun a => if eq_dec x a then f a else 0) u) = f x.
Proof.
  intros A eq_dec f u x Hnd. induction Hnd as [|y u Hy Hnd IH]; intros Hx; [destruct Hx |].
  cbn [map list_sum fold_right]. fold (list_sum (map (fun a => if eq_dec x a then f a else 0) u)).
  destruct (eq_dec x y) as [E | E].
  - subst y. rewrite list_sum_map_zero; [lia |].
    intros a Ha. destruct (eq_dec x a) as [E' | E']; [subst a; contradiction | reflexivity].
  - destruct Hx as [Hx | Hx]; [symmetry in Hx; contradiction |]. rewrite IH by exact Hx. lia.
Qed.

Lemma sum_count_occ : forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
  (f : A -> nat) (l u : list A),
  NoDup u -> incl l u ->
  list_sum (map (fun a => count_occ eq_dec l a * f a) u) = list_sum (map f l).
Proof.
  intros A eq_dec f l u Hnd. induction l as [|x l IH]; intros Hincl.
  - cbn [count_occ]. apply list_sum_map_zero. intros a _. reflexivity.
  - rewrite (map_ext (fun a => count_occ eq_dec (x :: l) a * f a)
                     (fun a => (if eq_dec x a then f a else 0) + count_occ eq_dec l a * f a)).
    + rewrite list_sum_map_add, sum_indicator by (try exact Hnd; apply Hincl; left; reflexivity).
      rewrite IH by (intros a Ha; apply Hincl; right; exact Ha).
      reflexivity.
    + intros a. cbn [count_occ]. destruct (eq_dec x a); lia.
Qed.

Lemma length_flat_map_sum : forall (A : Type) (enc : A -> list bool) (l : list A),
  length (flat_map enc l) = list_sum (map (fun a => length (enc a)) l).
Proof.
  intros A enc l. induction l as [|a l IH]; [reflexivity |].
  cbn [flat_map map list_sum fold_right]. rewrite length_app, IH. reflexivity.
Qed.

Lemma length_enc_le : forall (A : Type) (enc : A -> list bool) (l : list A) (a : A),
  In a l -> length (enc a) <= length (flat_map enc l).
Proof.
  intros A enc l a. induction l as [|b l IH]; intros H; [destruct H |].
  cbn [flat_map]. rewrite length_app. destruct H as [H | H]; [subst b; lia |].
  specialize (IH H). lia.
Qed.

Lemma list_sum_ones : forall (A : Type) (l : list A), list_sum (map (fun _ : A => 1) l) = length l.
Proof.
  intros A l. induction l as [|a l IH]; [reflexivity |].
  cbn [map list_sum fold_right length]. fold (list_sum (map (fun _ : A => 1) l)). lia.
Qed.

Section SymbolCode.
  Variable A : Type.
  Variable eq_dec : forall x y : A, {x = y} + {x <> y}.

  Definition type_weight (l : list A) : nat :=
    prod_list (map (fun a : A => count_occ eq_dec l a ^ count_occ eq_dec l a) (nodup eq_dec l)).

  Variable enc : A -> list bool.
  Variable dec1 : list bool -> option (A * list bool).
  Hypothesis dec1_enc : forall (a : A) (rest : list bool), dec1 (enc a ++ rest) = Some (a, rest).

  Theorem symbol_code_limit : forall l : list A,
    length l ^ length l <= 2 ^ length (flat_map enc l) * type_weight l.
  Proof.
    intros l.
    set (u := nodup eq_dec l).
    set (N := length (flat_map enc l)).
    set (p := map (fun a : A => (count_occ eq_dec l a, length (enc a))) u).
    assert (Hnd : NoDup u) by apply NoDup_nodup.
    assert (Hincl : incl l u) by (intros a Ha; apply nodup_In; exact Ha).
    assert (Hl : forall c k : nat, In (c, k) p -> k <= N).
    { intros c k Hin. unfold p in Hin. apply in_map_iff in Hin.
      destruct Hin as [a [Ha Hin]]. injection Ha as _ Hk. subst k.
      apply nodup_In in Hin. apply length_enc_le. exact Hin. }
    assert (Hk : list_sum (map (fun cl : nat * nat => 2 ^ (N - snd cl)) p) <= 2 ^ N).
    { pose proof (kraft_decodable A enc dec1 dec1_enc N u Hnd
                    (fun x Hx => length_enc_le A enc l x (proj1 (nodup_In eq_dec l x) Hx))) as HK.
      unfold kraft_sum in HK. rewrite map_map in HK.
      unfold p. rewrite map_map. exact HK. }
    pose proof (kraft_code_limit N p Hl Hk) as H. cbv zeta in H.
    assert (E1 : list_sum (map fst p) = length l).
    { unfold p. rewrite map_map. cbn [fst].
      rewrite <- (list_sum_ones A l), <- (sum_count_occ A eq_dec (fun _ => 1) l u Hnd Hincl).
      f_equal. apply map_ext. intros a. lia. }
    assert (E2 : list_sum (map (fun cl : nat * nat => fst cl * snd cl) p) = N).
    { unfold p, N. rewrite map_map. cbn [fst snd].
      rewrite length_flat_map_sum.
      exact (sum_count_occ A eq_dec (fun a => length (enc a)) l u Hnd Hincl). }
    assert (E3 : prod_list (map (fun cl : nat * nat => fst cl ^ fst cl) p) = type_weight l).
    { unfold p, type_weight. rewrite map_map. reflexivity. }
    rewrite E1, E2, E3 in H. exact H.
  Qed.
End SymbolCode.

(* ========================================================================= *)
(* 5. The limit in binary integers: limit_bits                               *)
(* ========================================================================= *)

Definition type_weight_Z (l : list Z) : Z :=
  fold_right Z.mul 1%Z
    (map (fun a : Z => let c := Z.of_nat (count_occ Z.eq_dec l a) in (c ^ c)%Z) (nodup Z.eq_dec l)).

Definition limit_bits (l : list Z) : Z :=
  let n := Z.of_nat (length l) in
  let w := type_weight_Z l in
  Z.log2_up ((n ^ n + w - 1) / w).

Theorem type_weight_Z_spec : forall l : list Z, type_weight_Z l = Z.of_nat (type_weight Z Z.eq_dec l).
Proof.
  intros l. unfold type_weight_Z, type_weight.
  induction (nodup Z.eq_dec l) as [|a u IH]; [reflexivity |].
  cbn [map fold_right]. rewrite prod_list_cons, Nat2Z.inj_mul, Nat2Z.inj_pow, IH. reflexivity.
Qed.

Lemma type_weight_Z_pos : forall l : list Z, (0 < type_weight_Z l)%Z.
Proof.
  intros l. rewrite type_weight_Z_spec. unfold type_weight.
  assert (H : forall u : list Z, 0 < prod_list (map (fun a : Z => count_occ Z.eq_dec l a ^ count_occ Z.eq_dec l a) u)).
  { induction u as [|a u IH]; [cbn; lia |].
    cbn [map]. rewrite prod_list_cons. pose proof (pow_self_pos (count_occ Z.eq_dec l a)). nia. }
  specialize (H (nodup Z.eq_dec l)). lia.
Qed.

Lemma pow_self_pos_Z : forall k : nat, (0 < Z.of_nat k ^ Z.of_nat k)%Z.
Proof.
  intros k. rewrite <- Nat2Z.inj_pow. pose proof (pow_self_pos k). lia.
Qed.

Theorem limit_bits_spec : forall (l : list Z) (L : Z), (0 <= L)%Z ->
  ((limit_bits l <= L)%Z <->
   (Z.of_nat (length l) ^ Z.of_nat (length l) <= 2 ^ L * type_weight_Z l)%Z).
Proof.
  intros l L HL. unfold limit_bits. cbv zeta.
  pose proof (type_weight_Z_pos l) as Hw.
  pose proof (pow_self_pos_Z (length l)) as Ha.
  set (w := type_weight_Z l) in *.
  set (a := (Z.of_nat (length l) ^ Z.of_nat (length l))%Z) in *.
  assert (Hq : (1 <= (a + w - 1) / w)%Z).
  { apply Z.div_le_lower_bound; lia. }
  rewrite <- Z.log2_up_le_pow2 by lia.
  assert (H2 : (0 < 2 ^ L)%Z) by (apply Z.pow_pos_nonneg; lia).
  split; intros H.
  - destruct (Z_le_gt_dec a (2 ^ L * w)) as [Hle | Hgt]; [exact Hle | exfalso].
    assert (Hlow : (2 ^ L + 1 <= (a + w - 1) / w)%Z).
    { apply Z.div_le_lower_bound; [lia |]. nia. }
    lia.
  - assert (Hup : ((a + w - 1) / w < 2 ^ L + 1)%Z).
    { apply Z.div_lt_upper_bound; [lia |]. nia. }
    lia.
Qed.

Theorem symbol_code_limit_bits :
  forall (enc : Z -> list bool) (dec1 : list bool -> option (Z * list bool)),
  (forall (a : Z) (rest : list bool), dec1 (enc a ++ rest) = Some (a, rest)) ->
  forall l : list Z, (limit_bits l <= Z.of_nat (length (flat_map enc l)))%Z.
Proof.
  intros enc dec1 Hdec l.
  apply limit_bits_spec; [lia |].
  pose proof (symbol_code_limit Z Z.eq_dec enc dec1 Hdec l) as H.
  rewrite type_weight_Z_spec.
  apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_mul, !Nat2Z.inj_pow in H. exact H.
Qed.

Theorem rice_payload_limit : forall (p : nat) (l : list Z),
  (limit_bits l <= Z.of_nat (length (encode_list Z (enc_z p) l)))%Z.
Proof.
  intros p l. unfold encode_list.
  exact (symbol_code_limit_bits (enc_z p) (dec_z p) (dec_z_enc_z p) l).
Qed.

Theorem compress_limit : forall (p : nat) (d : list Z),
  (limit_bits (haar_encode (levels (length d)) (pad d)) <= Z.of_nat (length (compress p d)))%Z.
Proof.
  intros p d.
  eapply Z.le_trans; [apply (rice_payload_limit p) |].
  apply Nat2Z.inj_le. unfold compress, encode_stream. rewrite !length_app. lia.
Qed.

(* ========================================================================= *)
(* 6. Small examples                                                         *)
(* ========================================================================= *)

Example limit_bits_small : limit_bits [0; 0; 0; 0; 1; 1; -1; 2]%Z = 14%Z.
Proof. vm_compute. reflexivity. Qed.

Example limit_bits_const : limit_bits [5; 5; 5; 5]%Z = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Example limit_bits_empty : limit_bits [] = 0%Z.
Proof. vm_compute. reflexivity. Qed.
