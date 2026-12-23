(** * LosslessCodec.v — End-to-end lossless codec for integer series as ToS System
    Elements: finite lists of integers (the data d); bit strings (the record).
    Roles:    compress p — writes the record: the code parameter p (unary), the
              length of the data (length code), then the stream of integer Haar
              coefficients of the data padded with zeros to the nearest power of two;
              decompress — reads the record back with no knowledge from outside:
              the parameter, the length and the number of levels are all read off
              the record itself.
    Rules:    decompress (compress p d) = Some d for EVERY list of integers d and
              every p (decompress_compress); different data never give the same
              record, whatever the parameters (compress_injective); the length of
              the record is an explicit formula (compress_length) with an explicit
              worst-case bound in terms of the magnitude of the data
              (compress_length_le); a constant series of 2^k values costs about
              one bit per value (compress_constant_length).
    Status:   Step C4, lossless half, of the plan "compression with a
              machine-checked guarantee"
              (Книги/PLAN-Сжатие-и-квантование-с-гарантией.md, 2.2).  Built on
              the two accepted files of steps C2 and C3: IntegerHaarLossless.v
              and PrefixCodeRoundtrip.v.

    E/R/R reading.  The Element is the finite list: data, coefficients and record
    are all finite and present in full.  The Roles are the two directions of one
    correspondence, writing and reading.  The Rule is the round trip: reading
    undoes writing exactly.  P4: no limit and no role-limit enters — the
    guarantee is an equality of finite lists, proved for all of them at once.

    What is forced and what is chosen.  Forced by the two accepted files: the
    round trip of the transform (haar_roundtrip) and of the stream
    (stream_roundtrip).  Chosen here, and replaceable without touching the
    statement of the main theorem: padding with zeros (any padding of the right
    length works), one code parameter p for all coefficients, the order of the
    three parts of the record.

    What the file does not say.  Nothing about speed.  Nothing about the degree
    of compression on real data beyond the exact length formula and its
    worst-case bound: padding to a power of two costs at least 1 + p bits per added
    place, and one parameter for all levels is crude.  The mode with an error
    bound (the second half of step C4) is a separate file.

    STATUS: 17 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith List Lia PeanoNat Bool.
From ToS Require Import stdlib.compression.IntegerHaarLossless.
From ToS Require Import stdlib.compression.PrefixCodeRoundtrip.
Import ListNotations.

Local Open Scope nat_scope.

(* ================================================================ *)
(*  1. PADDING TO A POWER OF TWO                                     *)
(* ================================================================ *)

(** Number of Haar levels for data of length n: the least k with n <= 2^k. *)
Definition levels (n : nat) : nat := Nat.log2_up n.

Lemma le_pow2_levels : forall n : nat, n <= 2 ^ levels n.
Proof.
  intros [|n]; unfold levels.
  - apply Nat.le_0_l.
  - destruct (Nat.log2_log2_up_spec (S n) ltac:(lia)) as [_ H]. exact H.
Qed.

Lemma levels_pow2 : forall k : nat, levels (2 ^ k) = k.
Proof.
  intros k. unfold levels. apply Nat.log2_up_pow2, Nat.le_0_l.
Qed.

(** The data followed by zeros up to length 2 ^ levels (length d). *)
Definition pad (d : list Z) : list Z :=
  d ++ repeat 0%Z (2 ^ levels (length d) - length d).

Lemma pad_length : forall d : list Z, length (pad d) = 2 ^ levels (length d).
Proof.
  intros d. unfold pad. rewrite length_app, repeat_length.
  pose proof (le_pow2_levels (length d)). lia.
Qed.

Lemma firstn_pad : forall d : list Z, firstn (length d) (pad d) = d.
Proof.
  intros d. unfold pad. apply firstn_app_exact. reflexivity.
Qed.

(** Data whose length is already a power of two are left as they are. *)
Lemma pad_pow2 : forall (k : nat) (x : list Z), length x = 2 ^ k -> pad x = x.
Proof.
  intros k x H. unfold pad. rewrite H, levels_pow2, Nat.sub_diag. simpl.
  apply app_nil_r.
Qed.

(* ================================================================ *)
(*  2. THE CODEC                                                     *)
(* ================================================================ *)

(** The record: parameter p in unary; the length of the data; the stream of
    Haar coefficients of the padded data, each written by the Rice code with
    parameter p after the zigzag map. *)
Definition compress (p : nat) (d : list Z) : list bool :=
  unary p ++ len_code (length d)
          ++ encode_stream p (haar_encode (levels (length d)) (pad d)).

(** Reading: parameter, length, coefficients; the number of levels is the
    binary logarithm of the number of coefficients; the padding is cut off. *)
Definition decompress (s : list bool) : option (list Z) :=
  match dec_unary s with
  | None => None
  | Some (p, s1) =>
      match dec_len s1 with
      | None => None
      | Some (n, s2) =>
          match decode_stream p s2 with
          | None => None
          | Some c => Some (firstn n (haar_decode (Nat.log2 (length c)) c))
          end
      end
  end.

(* ================================================================ *)
(*  3. THE PROMISE OF THE LOSSLESS MODE                              *)
(* ================================================================ *)

(** For every list of integers and every parameter: reading the record
    returns exactly the data.  No premise on the length of the data. *)
Theorem decompress_compress : forall (p : nat) (d : list Z),
  decompress (compress p d) = Some d.
Proof.
  intros p d. unfold decompress, compress.
  rewrite dec_unary_unary. cbv beta iota.
  rewrite dec_len_len_code. cbv beta iota.
  rewrite stream_roundtrip. cbv beta iota.
  rewrite haar_encode_length by apply pad_length.
  rewrite Nat.log2_pow2 by apply Nat.le_0_l.
  rewrite haar_roundtrip by apply pad_length.
  f_equal. apply firstn_pad.
Qed.

(** Different data never give the same record — even under different
    parameters: the reader takes no parameter. *)
Theorem compress_injective : forall (p1 p2 : nat) (d1 d2 : list Z),
  compress p1 d1 = compress p2 d2 -> d1 = d2.
Proof.
  intros p1 p2 d1 d2 H.
  pose proof (decompress_compress p1 d1) as H1.
  pose proof (decompress_compress p2 d2) as H2.
  rewrite H in H1. congruence.
Qed.

(** For a length that is a power of two the record carries no padding. *)
Theorem compress_pow2 : forall (p k : nat) (x : list Z), length x = 2 ^ k ->
  compress p x = unary p ++ len_code (2 ^ k) ++ encode_stream p (haar_encode k x).
Proof.
  intros p k x H. unfold compress.
  rewrite (pad_pow2 k x H), H, levels_pow2. reflexivity.
Qed.

(* ================================================================ *)
(*  4. THE LENGTH OF THE RECORD                                      *)
(* ================================================================ *)

(** Exact length, in bits: the parameter, two headers, and
    zig c / 2^p + 1 + p bits for every Haar coefficient c. *)
Theorem compress_length : forall (p : nat) (d : list Z),
  length (compress p d) =
    S p + header_length (length d) + header_length (2 ^ levels (length d))
    + list_sum (map (fun z => zig z / 2 ^ p + 1 + p)
                    (haar_encode (levels (length d)) (pad d))).
Proof.
  intros p d. unfold compress.
  rewrite !length_app, unary_length, len_code_length, stream_length.
  rewrite haar_encode_length by apply pad_length. lia.
Qed.

Lemma list_sum_map_cons : forall (f : Z -> nat) (a : Z) (l : list Z),
  list_sum (map f (a :: l)) = f a + list_sum (map f l).
Proof. reflexivity. Qed.

Lemma list_sum_map_repeat : forall (f : Z -> nat) (a : Z) (n : nat),
  list_sum (map f (repeat a n)) = n * f a.
Proof.
  intros f a n. induction n as [|n IH].
  - reflexivity.
  - simpl repeat. rewrite list_sum_map_cons, IH. lia.
Qed.

Lemma list_sum_map_le : forall (f : Z -> nat) (B : nat) (l : list Z),
  (forall z, In z l -> f z <= B) -> list_sum (map f l) <= length l * B.
Proof.
  intros f B l. induction l as [|a l IH]; intros H.
  - simpl. lia.
  - rewrite list_sum_map_cons. simpl length. rewrite Nat.mul_succ_l.
    pose proof (H a (or_introl eq_refl)).
    pose proof (IH (fun z Hz => H z (or_intror Hz))). lia.
Qed.

(** Worst case: if every value lies within M, every coefficient costs at most
    4 * M / 2^p + 1 + p bits (haar_range and zig_le_twice_abs). *)
Theorem compress_length_le : forall (p : nat) (d : list Z) (M : Z),
  (0 <= M)%Z -> (forall z, In z d -> (Z.abs z <= M)%Z) ->
  length (compress p d) <=
    S p + header_length (length d) + header_length (2 ^ levels (length d))
    + 2 ^ levels (length d) * (4 * Z.to_nat M / 2 ^ p + 1 + p).
Proof.
  intros p d M HM Hd. rewrite compress_length.
  assert (Hpad : length (pad d) = 2 ^ levels (length d)) by apply pad_length.
  assert (Hin : forall z, In z (pad d) -> (Z.abs z <= M)%Z).
  { intros z Hz. unfold pad in Hz. apply in_app_or in Hz. destruct Hz as [Hz|Hz].
    - apply Hd, Hz.
    - apply repeat_spec in Hz. subst z. simpl. exact HM. }
  assert (Hsum : list_sum (map (fun z => zig z / 2 ^ p + 1 + p)
                               (haar_encode (levels (length d)) (pad d)))
                 <= length (haar_encode (levels (length d)) (pad d))
                    * (4 * Z.to_nat M / 2 ^ p + 1 + p)).
  { apply list_sum_map_le. intros z Hz.
    pose proof (haar_range (levels (length d)) (pad d) M Hpad Hin z Hz) as Hr.
    pose proof (zig_le_twice_abs z) as Hzg.
    assert (Hle : zig z <= 4 * Z.to_nat M) by lia.
    pose proof (Nat.Div0.div_le_mono _ _ (2 ^ p) Hle). lia. }
  rewrite haar_encode_length in Hsum by exact Hpad.
  apply Nat.add_le_mono_l. exact Hsum.
Qed.

(** The transform does compress: a constant series of 2^k values takes, with
    p = 0, one bit per value besides the headers and the value itself. *)
Theorem compress_constant_length : forall (k : nat) (c : Z),
  length (compress 0 (repeat c (2 ^ k))) =
    2 * header_length (2 ^ k) + zig c + 2 ^ k + 1.
Proof.
  intros k c.
  assert (HL : length (repeat c (2 ^ k)) = 2 ^ k) by apply repeat_length.
  rewrite compress_length, (pad_pow2 k _ HL), HL, levels_pow2, haar_constant.
  rewrite list_sum_map_cons, list_sum_map_repeat. cbv beta.
  assert (Hz : zig 0%Z = 0) by reflexivity.
  rewrite Hz, Nat.pow_0_r, !Nat.div_1_r.
  pose proof (Nat.pow_nonzero 2 k ltac:(lia)). lia.
Qed.

(* ================================================================ *)
(*  5. EXECUTABLE EXAMPLES                                           *)
(* ================================================================ *)

(** Seven values (not a power of two), negative numbers included. *)
Example lossless_example :
  decompress (compress 1 [5; 3; -5; 2; 0; 0; 10]%Z) = Some [5; 3; -5; 2; 0; 0; 10]%Z.
Proof. vm_compute. reflexivity. Qed.

(** The empty series. *)
Example lossless_example_empty : decompress (compress 3 []) = Some [].
Proof. vm_compute. reflexivity. Qed.

(** 1024 equal values are written in 1083 bits. *)
Example lossless_example_constant : length (compress 0 (repeat 7%Z 1024)) = 1083.
Proof. vm_compute. reflexivity. Qed.
