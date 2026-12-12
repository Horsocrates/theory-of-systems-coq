(** * FileContainer.v — A file of bytes around the proved codecs as ToS System
    Elements: lists of bits; bytes (natural numbers below 256); files (lists of bytes);
              four kinds of content: a file of bytes read as 8-bit or as 16-bit samples, a
              series of integers, a series of rationals with a tolerance.
    Roles:    to_bytes / of_bytes — bits and bytes; frame / unframe — the length of the
              record and the padding to whole bytes; encode_bytes8, encode_bytes16,
              encode_ints, encode_rationals — the writers; decode — the one reader.
    Rules:    the reader returns the file byte for byte (decode_bytes8, decode_bytes16),
              the integers exactly (decode_ints), the rationals within the tolerance
              (decode_rationals); every written value is a byte (to_file_bytes).
    Status:   Step C5 of the plan "compression with a machine-checked guarantee"
              (Книги/PLAN-Сжатие-и-квантование-с-гарантией.md, 2.2): the formal core of the
              executable program.  Reading and writing of files, conversion of characters
              and the choice of the code parameter are outside the proofs.
    STATUS: 26 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia PeanoNat ZArith List Bool.
From ToS Require Import stdlib.compression.PrefixCodeRoundtrip.
From ToS Require Import stdlib.compression.LosslessCodec.
From ToS Require Import stdlib.compression.WeightPerturbationBound.
From ToS Require Import stdlib.compression.BoundedErrorCodec.
Import ListNotations.
Open Scope nat_scope.

(* ========================================================================= *)
(* DEFINITIONS (fixed by the audit, verbatim)                                *)
(* ========================================================================= *)

Definition bit (b : bool) : nat := if b then 1 else 0.

Definition byte_of_bits (b7 b6 b5 b4 b3 b2 b1 b0 : bool) : nat :=
  128 * bit b7 + 64 * bit b6 + 32 * bit b5 + 16 * bit b4 + 8 * bit b3 + 4 * bit b2 + 2 * bit b1 + bit b0.

Fixpoint to_bytes (s : list bool) : list nat :=
  match s with
  | b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest => byte_of_bits b7 b6 b5 b4 b3 b2 b1 b0 :: to_bytes rest
  | _ => nil
  end.

Definition bits_of_byte (n : nat) : list bool :=
  [Nat.testbit n 7; Nat.testbit n 6; Nat.testbit n 5; Nat.testbit n 4;
   Nat.testbit n 3; Nat.testbit n 2; Nat.testbit n 1; Nat.testbit n 0].

Definition of_bytes (c : list nat) : list bool := flat_map bits_of_byte c.

Definition pad8 (s : list bool) : list bool := s ++ repeat false ((8 - length s mod 8) mod 8).

Definition frame (s : list bool) : list bool := pad8 (len_code (length s) ++ s).

Definition unframe (t : list bool) : option (list bool) :=
  match dec_len t with
  | Some (n, rest) => if n <=? length rest then Some (firstn n rest) else None
  | None => None
  end.

Definition to_file (s : list bool) : list nat := to_bytes (frame s).

Definition from_file (c : list nat) : option (list bool) := unframe (of_bytes c).

Definition sample16 (lo hi : nat) : Z :=
  let u := (Z.of_nat lo + 256 * Z.of_nat hi)%Z in if (u <? 32768)%Z then u else (u - 65536)%Z.

Fixpoint samples16 (b : list nat) : list Z :=
  match b with
  | lo :: hi :: rest => sample16 lo hi :: samples16 rest
  | _ => nil
  end.

Definition bytes16 (v : Z) : list nat :=
  let u := (v mod 65536)%Z in [Z.to_nat (u mod 256); Z.to_nat (u / 256)].

Definition unsamples16 (d : list Z) : list nat := flat_map bytes16 d.

Inductive Content : Type :=
  | CBytes (b : list nat)
  | CInts (d : list Z)
  | CRationals (d : list Q).

Definition encode_bytes8 (p : nat) (b : list nat) : list nat :=
  to_file (false :: false :: compress p (map Z.of_nat b)).

Definition encode_bytes16 (p : nat) (b : list nat) : list nat :=
  to_file (false :: true :: compress p (samples16 b)).

Definition encode_ints (p : nat) (d : list Z) : list nat :=
  to_file (true :: false :: compress p d).

Definition encode_rationals (p : nat) (eps : Q) (d : list Q) : list nat :=
  to_file (true :: true :: compress_eps p eps d).

Definition decode (c : list nat) : option Content :=
  match from_file c with
  | Some (false :: false :: s) => option_map (fun d => CBytes (map Z.to_nat d)) (decompress s)
  | Some (false :: true :: s) => option_map (fun d => CBytes (unsamples16 d)) (decompress s)
  | Some (true :: false :: s) => option_map CInts (decompress s)
  | Some (true :: true :: s) => option_map CRationals (decompress_eps s)
  | _ => None
  end.

Definition is_byte (x : nat) : Prop := x < 256.

(* ========================================================================= *)
(* 1. Bits and bytes                                                         *)
(* ========================================================================= *)

Lemma bit_le_one : forall b : bool, bit b <= 1.
Proof. intros [|]; cbn; lia. Qed.

Lemma byte_of_bits_lt : forall b7 b6 b5 b4 b3 b2 b1 b0 : bool, byte_of_bits b7 b6 b5 b4 b3 b2 b1 b0 < 256.
Proof.
  intros b7 b6 b5 b4 b3 b2 b1 b0. unfold byte_of_bits.
  pose proof (bit_le_one b7). pose proof (bit_le_one b6). pose proof (bit_le_one b5).
  pose proof (bit_le_one b4). pose proof (bit_le_one b3). pose proof (bit_le_one b2).
  pose proof (bit_le_one b1). pose proof (bit_le_one b0).
  lia.
Qed.

(** Reading the eight bits of a byte written from eight bits gives them back. *)
Lemma bits_of_byte_of_bits : forall b7 b6 b5 b4 b3 b2 b1 b0 : bool,
  bits_of_byte (byte_of_bits b7 b6 b5 b4 b3 b2 b1 b0) = [b7; b6; b5; b4; b3; b2; b1; b0].
Proof.
  intros b7 b6 b5 b4 b3 b2 b1 b0.
  destruct b7, b6, b5, b4, b3, b2, b1, b0; reflexivity.
Qed.

(** Induction on lists of bits, eight at a time. *)
Lemma list8_ind : forall P : list bool -> Prop,
  (forall s, length s < 8 -> P s) ->
  (forall (b7 b6 b5 b4 b3 b2 b1 b0 : bool) (rest : list bool),
     P rest -> P (b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest)) ->
  forall s, P s.
Proof.
  intros P Hbase Hstep.
  assert (H : forall n s, length s <= n -> P s).
  { induction n as [|n IH]; intros s Hs.
    - apply Hbase. lia.
    - destruct s as [|b7 [|b6 [|b5 [|b4 [|b3 [|b2 [|b1 [|b0 rest]]]]]]]];
        try (apply Hbase; cbn [length]; lia).
      apply Hstep. apply IH. cbn [length] in Hs. lia. }
  intros s. exact (H (length s) s (Nat.le_refl _)).
Qed.

Lemma to_bytes_short : forall s : list bool, length s < 8 -> to_bytes s = [].
Proof.
  intros s Hs.
  destruct s as [|b7 [|b6 [|b5 [|b4 [|b3 [|b2 [|b1 [|b0 rest]]]]]]]]; try reflexivity.
  cbn [length] in Hs. lia.
Qed.

Lemma to_bytes_bytes : forall s : list bool, Forall is_byte (to_bytes s).
Proof.
  intros s. induction s as [s Hs | b7 b6 b5 b4 b3 b2 b1 b0 rest IH] using list8_ind.
  - rewrite (to_bytes_short s Hs). constructor.
  - cbn [to_bytes].
    constructor; [unfold is_byte; apply byte_of_bits_lt | exact IH].
Qed.

Theorem of_bytes_to_bytes : forall s : list bool, length s mod 8 = 0 -> of_bytes (to_bytes s) = s.
Proof.
  intros s. induction s as [s Hs | b7 b6 b5 b4 b3 b2 b1 b0 rest IH] using list8_ind.
  - intros Hm.
    rewrite Nat.mod_small in Hm by exact Hs.
    destruct s; [reflexivity | discriminate].
  - intros Hm.
    assert (Hr : length rest mod 8 = 0) by (rewrite <- (Nat.Div0.mod_add (length rest) 1 8); replace (length rest + 1 * 8) with (length (b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest)) by (cbn [length]; lia); exact Hm).
    cbn [to_bytes]. unfold of_bytes. cbn [flat_map].
    fold (of_bytes (to_bytes rest)).
    rewrite bits_of_byte_of_bits, (IH Hr). reflexivity.
Qed.

Lemma to_bytes_length : forall s : list bool, length s mod 8 = 0 -> 8 * length (to_bytes s) = length s.
Proof.
  intros s. induction s as [s Hs | b7 b6 b5 b4 b3 b2 b1 b0 rest IH] using list8_ind.
  - intros Hm.
    rewrite Nat.mod_small in Hm by exact Hs.
    destruct s; [reflexivity | discriminate].
  - intros Hm.
    assert (Hr : length rest mod 8 = 0) by (rewrite <- (Nat.Div0.mod_add (length rest) 1 8); replace (length rest + 1 * 8) with (length (b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest)) by (cbn [length]; lia); exact Hm).
    cbn [to_bytes length]. specialize (IH Hr). lia.
Qed.

(* ========================================================================= *)
(* 2. The frame: the length of the record and the padding                    *)
(* ========================================================================= *)

Lemma pad8_length : forall s : list bool, length (pad8 s) mod 8 = 0.
Proof.
  intros s. unfold pad8. rewrite length_app, repeat_length.
  set (L := length s).
  pose proof (Nat.mod_upper_bound L 8 ltac:(lia)) as Hlt.
  pose proof (Nat.div_mod_eq L 8) as Hdm.
  destruct (Nat.eq_dec (L mod 8) 0) as [H0 | H0].
  - rewrite H0. change ((8 - 0) mod 8) with 0. rewrite Nat.add_0_r. exact H0.
  - rewrite (Nat.mod_small (8 - L mod 8) 8) by lia.
    replace (L + (8 - L mod 8)) with ((L / 8 + 1) * 8) by lia.
    apply Nat.Div0.mod_mul.
Qed.

Lemma pad8_extra_le : forall s : list bool, (8 - length s mod 8) mod 8 <= 7.
Proof.
  intros s. pose proof (Nat.mod_upper_bound (8 - length s mod 8) 8 ltac:(lia)). lia.
Qed.

Theorem unframe_frame : forall s : list bool, unframe (frame s) = Some s.
Proof.
  intros s. unfold unframe, frame, pad8.
  rewrite <- app_assoc, dec_len_len_code. cbv beta iota.
  assert (Hle : (length s <=? length (s ++ repeat false ((8 - length (len_code (length s) ++ s) mod 8) mod 8))) = true).
  { apply Nat.leb_le. rewrite length_app. lia. }
  rewrite Hle.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

Theorem from_file_to_file : forall s : list bool, from_file (to_file s) = Some s.
Proof.
  intros s. unfold from_file, to_file.
  rewrite of_bytes_to_bytes by (unfold frame; apply pad8_length).
  apply unframe_frame.
Qed.

Theorem to_file_bytes : forall s : list bool, Forall is_byte (to_file s).
Proof.
  intros s. unfold to_file. apply to_bytes_bytes.
Qed.

Theorem to_file_length : forall s : list bool, 8 * length (to_file s) <= length s + header_length (length s) + 7.
Proof.
  intros s. unfold to_file.
  rewrite to_bytes_length by (unfold frame; apply pad8_length).
  unfold frame, pad8.
  set (k := (8 - length (len_code (length s) ++ s) mod 8) mod 8).
  assert (Hk : k <= 7) by (unfold k; apply pad8_extra_le).
  rewrite !length_app, repeat_length, len_code_length.
  lia.
Qed.

(* ========================================================================= *)
(* 3. 16-bit samples                                                         *)
(* ========================================================================= *)

Lemma bytes16_sample16 : forall lo hi : nat, lo < 256 -> hi < 256 -> bytes16 (sample16 lo hi) = [lo; hi].
Proof.
  intros lo hi Hlo Hhi. unfold bytes16, sample16.
  set (u := (Z.of_nat lo + 256 * Z.of_nat hi)%Z).
  assert (Hu : (0 <= u < 65536)%Z) by (unfold u; lia).
  assert (Hm : ((if (u <? 32768)%Z then u else (u - 65536)%Z) mod 65536 = u)%Z).
  { destruct (Z.ltb_spec u 32768) as [H | H].
    - apply Z.mod_small. exact Hu.
    - symmetry. apply (Z.mod_unique (u - 65536) 65536 (-1) u); lia. }
  rewrite Hm.
  assert (Hq : (u / 256 = Z.of_nat hi)%Z).
  { symmetry. apply (Z.div_unique u 256 (Z.of_nat hi) (Z.of_nat lo)); unfold u; lia. }
  assert (Hr : (u mod 256 = Z.of_nat lo)%Z).
  { symmetry. apply (Z.mod_unique u 256 (Z.of_nat hi) (Z.of_nat lo)); unfold u; lia. }
  rewrite Hq, Hr, !Nat2Z.id. reflexivity.
Qed.

Theorem unsamples16_samples16 : forall b : list nat, Forall is_byte b -> Nat.even (length b) = true -> unsamples16 (samples16 b) = b.
Proof.
  assert (H : forall n (b : list nat), length b <= n -> Forall is_byte b -> Nat.even (length b) = true ->
                unsamples16 (samples16 b) = b).
  { induction n as [|n IH]; intros b Hn Hb He.
    - destruct b; [reflexivity | cbn [length] in Hn; lia].
    - destruct b as [|lo [|hi rest]].
      + reflexivity.
      + discriminate He.
      + inversion Hb as [|lo0 l0 Hlo Hb1]; subst.
        inversion Hb1 as [|hi0 l1 Hhi Hrest]; subst.
        cbn [samples16]. unfold unsamples16. cbn [flat_map].
        fold (unsamples16 (samples16 rest)).
        rewrite (bytes16_sample16 lo hi Hlo Hhi).
        rewrite (IH rest); [reflexivity | cbn [length] in Hn; lia | exact Hrest |].
        cbn [length Nat.even] in He. exact He. }
  intros b Hb He. exact (H (length b) b (Nat.le_refl _) Hb He).
Qed.

(* ========================================================================= *)
(* 4. The reader returns what the writers wrote                              *)
(* ========================================================================= *)

Lemma map_to_nat_of_nat : forall b : list nat, map Z.to_nat (map Z.of_nat b) = b.
Proof.
  intros b. rewrite map_map.
  rewrite (map_ext (fun x => Z.to_nat (Z.of_nat x)) (fun x => x) Nat2Z.id).
  apply map_id.
Qed.

Theorem decode_bytes8 : forall (p : nat) (b : list nat), decode (encode_bytes8 p b) = Some (CBytes b).
Proof.
  intros p b. unfold decode, encode_bytes8.
  rewrite from_file_to_file. cbv beta iota.
  rewrite decompress_compress. cbn [option_map].
  rewrite map_to_nat_of_nat. reflexivity.
Qed.

Theorem decode_bytes16 : forall (p : nat) (b : list nat), Forall is_byte b -> Nat.even (length b) = true -> decode (encode_bytes16 p b) = Some (CBytes b).
Proof.
  intros p b Hb He. unfold decode, encode_bytes16.
  rewrite from_file_to_file. cbv beta iota.
  rewrite decompress_compress. cbn [option_map].
  rewrite unsamples16_samples16 by assumption. reflexivity.
Qed.

Theorem decode_ints : forall (p : nat) (d : list Z), decode (encode_ints p d) = Some (CInts d).
Proof.
  intros p d. unfold decode, encode_ints.
  rewrite from_file_to_file. cbv beta iota.
  rewrite decompress_compress. reflexivity.
Qed.

Theorem decode_rationals : forall (p : nat) (eps : Q) (d : list Q), (0 < eps)%Q -> exists d' : list Q, decode (encode_rationals p eps d) = Some (CRationals d') /\ close_vec eps d d'.
Proof.
  intros p eps d He.
  destruct (bounded_error_roundtrip p eps d He) as [d' [H1 H2]].
  exists d'. split; [| exact H2].
  unfold decode, encode_rationals.
  rewrite from_file_to_file. cbv beta iota.
  rewrite H1. reflexivity.
Qed.

Theorem encode_ints_injective : forall (p1 p2 : nat) (d1 d2 : list Z), encode_ints p1 d1 = encode_ints p2 d2 -> d1 = d2.
Proof.
  intros p1 p2 d1 d2 H.
  pose proof (decode_ints p1 d1) as H1.
  pose proof (decode_ints p2 d2) as H2.
  rewrite H in H1. rewrite H1 in H2. congruence.
Qed.

(* ========================================================================= *)
(* 5. Examples                                                               *)
(* ========================================================================= *)

Example container_example_bytes : decode (encode_bytes8 2 [72; 101; 108; 108; 111]) = Some (CBytes [72; 101; 108; 108; 111]).
Proof. vm_compute. reflexivity. Qed.

Example container_example_16 : decode (encode_bytes16 3 [255; 255; 0; 128; 1; 0; 255; 127]) = Some (CBytes [255; 255; 0; 128; 1; 0; 255; 127]).
Proof. vm_compute. reflexivity. Qed.

Example container_example_rationals : decode (encode_rationals 1 (1 # 20) [1 # 3; 22 # 7; -5 # 2]%Q) = Some (CRationals [6 # 20; 62 # 20; -50 # 20]%Q).
Proof. vm_compute. reflexivity. Qed.

Example container_rejects_noise : decode [1; 2; 3] = None.
Proof. vm_compute. reflexivity. Qed.
