(** * PrefixCodeRoundtrip.v — Prefix codes with a proved round trip as ToS System
    Elements: symbols (any type A; then nat and Z); bit strings (list bool)
    Roles:    enc writes one symbol; dec1 reads one symbol off the front of a
              string and returns the unread rest; the header carries the
              number of symbols
    Rules:    dec1 (enc a ++ rest) = Some (a, rest) — the one law of the
              layer; everything else (decoding a whole concatenation, prefix
              freeness, injectivity) is derived from it; concrete codes:
              unary, fixed-width binary, Golomb-Rice, zigzag for signed
              integers, a length header, a stream of integers
    Status:   step S3 (С3) of Книги/PLAN-Сжатие-и-квантование-с-гарантией.md,
              п. 2.2 — the simple codes for residuals; the general canonical
              (Huffman) code is not here
    STATUS: 27 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    WHAT IS AND IS NOT CLAIMED
    Known from the literature (not new here):
    - a code whose decoder can read one codeword off the front of any
      string is prefix-free and uniquely decodable (standard; e.g. Cover &
      Thomas, Elements of Information Theory, ch. 5);
    - unary code; Golomb codes (S. W. Golomb, IEEE Trans. Inf. Theory 12
      (1966) 399-401) and their power-of-two case, Rice codes (R. F. Rice,
      JPL Publication 79-22, 1979): quotient in unary, remainder in k bits;
    - the zigzag map z >= 0 -> 2z, z < 0 -> -2z-1 of signed residuals to
      naturals (the residual mapping of LOCO-I / JPEG-LS, Weinberger,
      Seroussi, Sapiro, IEEE Trans. Image Processing 9 (2000); "ZigZag" in
      Protocol Buffers);
    - the length header here (bit count in unary, then the number in that
      many bits) is a variant of the Elias gamma code (P. Elias, IEEE Trans.
      Inf. Theory 21 (1975) 194-203), one bit longer than gamma because the
      leading 1 is not dropped.
    Proved here, for ALL inputs, with 0 axioms (Print Assumptions: closed;
    for the section theorems the law dec1_enc becomes an explicit premise):
    - the generic layer: [decode_n_encode_list], [enc_prefix_free],
      [encode_list_injective];
    - round trip and exact length of unary, k-bit binary (for n < 2^k) and
      Rice codes: [dec_unary_unary], [unary_length], [dec_bin_bin],
      [bin_length], [dec_rice_rice], [rice_length];
    - zigzag is a bijection Z <-> nat with zig z <= 2|z|: [unzig_zig],
      [zig_unzig], [zig_le_twice_abs];
    - a list of integers written as (length header, then rice k (zig z) for
      every z) is read back exactly, the writing is injective, and its
      length is the explicit sum header_length (length l) +
      sum (zig z / 2^k + 1 + k): [stream_roundtrip], [stream_injective],
      [stream_length].
    Not claimed: optimality of any code; choice of the Rice parameter k;
    Kraft inequality (see VerifiedHuffman.v, not imported); the canonical
    Huffman code of step S3 (second half) — not formalised here.
    The stream decoder is strict: it accepts a bit string only if the whole
    string is consumed (trailing bits give None).
*)

From Stdlib Require Import ZArith List Lia PeanoNat Bool.
Import ListNotations.

(* nat_scope is the default scope of this file; integers are marked %Z. *)
Local Open Scope nat_scope.

(* ================================================================ *)
(*  1. THE GENERIC LAYER: ONE LAW, THREE CONSEQUENCES               *)
(* ================================================================ *)

Section PrefixCode.
  Variable A : Type.
  Variable enc : A -> list bool.
  Variable dec1 : list bool -> option (A * list bool).
  Hypothesis dec1_enc : forall (a : A) (rest : list bool), dec1 (enc a ++ rest) = Some (a, rest).

  Definition encode_list (l : list A) : list bool := flat_map enc l.

  Fixpoint decode_n (n : nat) (s : list bool) : option (list A * list bool) :=
    match n with
    | O => Some (nil, s)
    | S n' => match dec1 s with
              | None => None
              | Some (a, s') => match decode_n n' s' with
                                | None => None
                                | Some (l, r) => Some (a :: l, r)
                                end
              end
    end.

  (** Decoding a concatenation of codewords gives back the list and the rest. *)
  Theorem decode_n_encode_list : forall (l : list A) (rest : list bool),
    decode_n (length l) (encode_list l ++ rest) = Some (l, rest).
  Proof.
    unfold encode_list.
    induction l as [|a l IH]; intros rest.
    - reflexivity.
    - cbn [flat_map length decode_n].
      rewrite <- app_assoc, dec1_enc.
      cbv beta iota.
      rewrite IH. reflexivity.
  Qed.

  (** No codeword extends another codeword of a different symbol. *)
  Theorem enc_prefix_free : forall (a b : A) (t : list bool), enc b = enc a ++ t -> a = b.
  Proof.
    intros a b t H.
    pose proof (dec1_enc b nil) as Hb.
    rewrite H, <- app_assoc, dec1_enc in Hb.
    injection Hb as Hab _. exact Hab.
  Qed.

  (** Two lists of the same length with the same record are equal. *)
  Theorem encode_list_injective : forall l1 l2 : list A,
    length l1 = length l2 -> encode_list l1 = encode_list l2 -> l1 = l2.
  Proof.
    intros l1 l2 Hlen Henc.
    pose proof (decode_n_encode_list l1 nil) as H1.
    pose proof (decode_n_encode_list l2 nil) as H2.
    rewrite Hlen, Henc, H2 in H1.
    injection H1 as H. symmetry. exact H.
  Qed.
End PrefixCode.

(* ================================================================ *)
(*  2. UNARY CODE                                                   *)
(* ================================================================ *)

Definition unary (n : nat) : list bool := repeat true n ++ false :: nil.

(** Count the [true]s up to the first [false]. *)
Fixpoint dec_unary (s : list bool) : option (nat * list bool) :=
  match s with
  | nil => None
  | false :: r => Some (O, r)
  | true :: r => match dec_unary r with
                 | None => None
                 | Some (n, r') => Some (S n, r')
                 end
  end.

Theorem dec_unary_unary : forall (n : nat) (rest : list bool), dec_unary (unary n ++ rest) = Some (n, rest).
Proof.
  unfold unary.
  induction n as [|n IH]; intros rest.
  - reflexivity.
  - cbn [repeat app dec_unary]. rewrite IH. reflexivity.
Qed.

Theorem unary_length : forall n : nat, length (unary n) = S n.
Proof.
  intros n. unfold unary. rewrite length_app, repeat_length. simpl. lia.
Qed.

(* ================================================================ *)
(*  3. FIXED-WIDTH BINARY (k bits, most significant bit first)      *)
(* ================================================================ *)

(** [bin k n]: the k lowest binary digits of n, most significant first. *)
Fixpoint bin (k n : nat) : list bool :=
  match k with
  | O => nil
  | S k' => bin k' (n / 2) ++ Nat.eqb (n mod 2) 1 :: nil
  end.

(** Read k bits, most significant first. *)
Fixpoint dec_bin (k : nat) (s : list bool) : option (nat * list bool) :=
  match k with
  | O => Some (O, s)
  | S k' => match dec_bin k' s with
            | None => None
            | Some (m, r) => match r with
                             | nil => None
                             | b :: r' => Some (2 * m + (if b then 1 else 0), r')
                             end
            end
  end.

Theorem dec_bin_bin : forall (k n : nat) (rest : list bool),
  n < 2 ^ k -> dec_bin k (bin k n ++ rest) = Some (n, rest).
Proof.
  induction k as [|k IH]; intros n rest Hn.
  - simpl in Hn. replace n with 0 by lia. reflexivity.
  - rewrite Nat.pow_succ_r' in Hn.
    cbn [bin dec_bin].
    rewrite <- app_assoc.
    rewrite IH by (apply Nat.Div0.div_lt_upper_bound; lia).
    cbn [app]. cbv beta iota.
    f_equal. f_equal.
    pose proof (Nat.div_mod_eq n 2) as Hdm.
    pose proof (Nat.mod_upper_bound n 2 ltac:(lia)) as Hlt.
    destruct (Nat.eqb (n mod 2) 1) eqn:E.
    + apply Nat.eqb_eq in E. lia.
    + apply Nat.eqb_neq in E. lia.
Qed.

Theorem bin_length : forall k n : nat, length (bin k n) = k.
Proof.
  induction k as [|k IH]; intros n.
  - reflexivity.
  - cbn [bin]. rewrite length_app, IH. simpl. lia.
Qed.

(* ================================================================ *)
(*  4. GOLOMB-RICE CODE: quotient in unary, remainder in k bits     *)
(* ================================================================ *)

Definition rice (k n : nat) : list bool := unary (n / 2 ^ k) ++ bin k (n mod 2 ^ k).

Definition dec_rice (k : nat) (s : list bool) : option (nat * list bool) :=
  match dec_unary s with
  | None => None
  | Some (q, r) => match dec_bin k r with
                   | None => None
                   | Some (m, r') => Some (q * 2 ^ k + m, r')
                   end
  end.

Theorem dec_rice_rice : forall (k n : nat) (rest : list bool), dec_rice k (rice k n ++ rest) = Some (n, rest).
Proof.
  intros k n rest. unfold rice, dec_rice.
  assert (Hp : 2 ^ k <> 0) by (apply Nat.pow_nonzero; lia).
  rewrite <- app_assoc, dec_unary_unary. cbv beta iota.
  rewrite dec_bin_bin by (apply Nat.mod_upper_bound; exact Hp).
  cbv beta iota.
  f_equal. f_equal.
  rewrite Nat.mul_comm. symmetry. apply Nat.div_mod_eq.
Qed.

Theorem rice_length : forall k n : nat, length (rice k n) = n / 2 ^ k + 1 + k.
Proof.
  intros k n. unfold rice.
  rewrite length_app, unary_length, bin_length. lia.
Qed.

(* ================================================================ *)
(*  5. ZIGZAG: SIGNED INTEGERS <-> NATURALS                         *)
(* ================================================================ *)

(** z >= 0 goes to 2z, z < 0 goes to -2z - 1:  0,-1,1,-2,2,... -> 0,1,2,3,4,... *)
Definition zig (z : Z) : nat :=
  if (0 <=? z)%Z then Z.to_nat (2 * z)%Z else Z.to_nat (- 2 * z - 1)%Z.

(** Even n goes to n/2, odd n goes to -(n/2) - 1. *)
Definition unzig (n : nat) : Z :=
  if Nat.even n then Z.of_nat (n / 2) else (- Z.of_nat (n / 2) - 1)%Z.

Lemma half_double : forall m : nat, (2 * m) / 2 = m.
Proof.
  intros m. rewrite Nat.mul_comm. apply Nat.div_mul. lia.
Qed.

Lemma half_double_plus_one : forall m : nat, (2 * m + 1) / 2 = m.
Proof.
  intros m. rewrite Nat.add_comm, Nat.mul_comm, Nat.div_add by lia. reflexivity.
Qed.

Lemma even_double : forall m : nat, Nat.even (2 * m) = true.
Proof.
  intros m. apply Nat.even_spec. exists m. reflexivity.
Qed.

Lemma even_double_plus_one : forall m : nat, Nat.even (2 * m + 1) = false.
Proof.
  intros m. destruct (Nat.even (2 * m + 1)) eqn:E; [|reflexivity].
  apply Nat.even_spec in E. destruct E as [j Hj]. lia.
Qed.

Theorem unzig_zig : forall z : Z, unzig (zig z) = z.
Proof.
  intros z. unfold zig, unzig.
  destruct (Z.leb_spec 0 z) as [Hz | Hz].
  - replace (Z.to_nat (2 * z)) with (2 * Z.to_nat z) by lia.
    rewrite even_double, half_double. lia.
  - replace (Z.to_nat (- 2 * z - 1)) with (2 * Z.to_nat (- z - 1) + 1) by lia.
    rewrite even_double_plus_one, half_double_plus_one. lia.
Qed.

Theorem zig_unzig : forall n : nat, zig (unzig n) = n.
Proof.
  intros n. unfold zig, unzig.
  destruct (Nat.even n) eqn:E.
  - apply Nat.even_spec in E. destruct E as [m Hm]. subst n.
    rewrite half_double.
    destruct (Z.leb_spec 0 (Z.of_nat m)) as [H | H]; lia.
  - assert (Hodd : exists m, n = 2 * m + 1).
    { destruct (Nat.Even_or_Odd n) as [[m Hm] | [m Hm]].
      - subst n. rewrite even_double in E. discriminate.
      - exists m. exact Hm. }
    destruct Hodd as [m Hm]. subst n.
    rewrite half_double_plus_one.
    destruct (Z.leb_spec 0 (- Z.of_nat m - 1)) as [H | H]; lia.
Qed.

Theorem zig_le_twice_abs : forall z : Z, zig z <= 2 * Z.abs_nat z.
Proof.
  intros z. unfold zig.
  destruct (Z.leb_spec 0 z); lia.
Qed.

(* ================================================================ *)
(*  6. LENGTH HEADER (Elias-gamma variant)                          *)
(* ================================================================ *)

(** Write floor(log2 n) in unary, then n in floor(log2 n) + 1 bits. *)
Definition len_code (n : nat) : list bool := unary (Nat.log2 n) ++ bin (S (Nat.log2 n)) n.

Definition dec_len (s : list bool) : option (nat * list bool) :=
  match dec_unary s with
  | None => None
  | Some (q, r) => dec_bin (S q) r
  end.

(** Length of the header, explicitly. *)
Definition header_length (n : nat) : nat := 2 * Nat.log2 n + 2.

Lemma lt_pow2_succ_log2 : forall n : nat, n < 2 ^ S (Nat.log2 n).
Proof.
  intros [|n].
  - simpl. lia.
  - destruct (Nat.log2_spec (S n) ltac:(lia)) as [_ H]. exact H.
Qed.

Lemma dec_len_len_code : forall (n : nat) (rest : list bool),
  dec_len (len_code n ++ rest) = Some (n, rest).
Proof.
  intros n rest. unfold len_code, dec_len.
  rewrite <- app_assoc, dec_unary_unary. cbv beta iota.
  apply dec_bin_bin, lt_pow2_succ_log2.
Qed.

Lemma len_code_length : forall n : nat, length (len_code n) = header_length n.
Proof.
  intros n. unfold len_code, header_length.
  rewrite length_app, unary_length, bin_length. lia.
Qed.

(* ================================================================ *)
(*  7. A STREAM OF INTEGERS: header, then rice k (zig z) per entry   *)
(* ================================================================ *)

Definition enc_z (k : nat) (z : Z) : list bool := rice k (zig z).

Definition dec_z (k : nat) (s : list bool) : option (Z * list bool) :=
  match dec_rice k s with
  | None => None
  | Some (n, r) => Some (unzig n, r)
  end.

Lemma dec_z_enc_z : forall (k : nat) (z : Z) (rest : list bool),
  dec_z k (enc_z k z ++ rest) = Some (z, rest).
Proof.
  intros k z rest. unfold dec_z, enc_z.
  rewrite dec_rice_rice. cbv beta iota.
  rewrite unzig_zig. reflexivity.
Qed.

Definition encode_stream (k : nat) (l : list Z) : list bool :=
  len_code (length l) ++ encode_list Z (enc_z k) l.

Definition decode_stream (k : nat) (s : list bool) : option (list Z) :=
  match dec_len s with
  | None => None
  | Some (n, r) => match decode_n Z (dec_z k) n r with
                   | Some (l, nil) => Some l
                   | _ => None
                   end
  end.

Theorem stream_roundtrip : forall (k : nat) (l : list Z), decode_stream k (encode_stream k l) = Some l.
Proof.
  intros k l. unfold decode_stream, encode_stream.
  rewrite dec_len_len_code. cbv beta iota.
  pose proof (decode_n_encode_list Z (enc_z k) (dec_z k) (dec_z_enc_z k) l nil) as H.
  rewrite app_nil_r in H. rewrite H. reflexivity.
Qed.

Theorem stream_injective : forall (k : nat) (l1 l2 : list Z), encode_stream k l1 = encode_stream k l2 -> l1 = l2.
Proof.
  intros k l1 l2 H.
  pose proof (stream_roundtrip k l1) as H1.
  rewrite H, stream_roundtrip in H1.
  injection H1 as E. symmetry. exact E.
Qed.

Lemma encode_list_enc_z_length : forall (k : nat) (l : list Z),
  length (encode_list Z (enc_z k) l) = list_sum (map (fun z => zig z / 2 ^ k + 1 + k) l).
Proof.
  intros k l. unfold encode_list.
  induction l as [|z l IH].
  - reflexivity.
  - cbn [flat_map map]. rewrite length_app, IH.
    unfold enc_z. rewrite rice_length. reflexivity.
Qed.

Theorem stream_length : forall (k : nat) (l : list Z),
  length (encode_stream k l) = header_length (length l) + list_sum (map (fun z => zig z / 2 ^ k + 1 + k) l).
Proof.
  intros k l. unfold encode_stream.
  rewrite length_app, len_code_length, encode_list_enc_z_length. reflexivity.
Qed.

(* ================================================================ *)
(*  8. EXECUTABLE EXAMPLE                                           *)
(* ================================================================ *)

(** Seven residuals with k = 1.  zig: 0,-1,3,-7,12,2,-2 -> 0,1,6,13,24,4,3.
    Header for length 7: unary 2 ++ bin 3 7 = 110 111 (6 bits = 2*2+2).
    Entries (rice 1, 1 = true, 0 = false):
      00 01 11100 11111101 11111111111100 1100 101
    (2 + 2 + 5 + 8 + 14 + 4 + 3 = 38 bits).
    Total 6 + 38 = 44 bits, as stream_length predicts. *)
Example stream_example_bits :
  encode_stream 1 [0; -1; 3; -7; 12; 2; -2]%Z =
    [true; true; false; true; true; true]
    ++ [false; false] ++ [false; true] ++ [true; true; true; false; false]
    ++ [true; true; true; true; true; true; false; true]
    ++ [true; true; true; true; true; true; true; true; true; true; true; true; false; false]
    ++ [true; true; false; false] ++ [true; false; true].
Proof. vm_compute. reflexivity. Qed.

Example stream_example_length :
  length (encode_stream 1 [0; -1; 3; -7; 12; 2; -2]%Z) = 44.
Proof. vm_compute. reflexivity. Qed.

Example stream_example :
  decode_stream 1 (encode_stream 1 [0; -1; 3; -7; 12; 2; -2]%Z) = Some [0; -1; 3; -7; 12; 2; -2]%Z.
Proof. vm_compute. reflexivity. Qed.
