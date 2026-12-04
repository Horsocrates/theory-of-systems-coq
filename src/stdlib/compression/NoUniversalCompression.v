(** * NoUniversalCompression.v — No record shortens every input as ToS System
    Elements: finite lists of bits; a finite list of different inputs; a record f that gives
              every input a list of bits.
    Roles:    f is a writer that can be read back (different inputs — different records);
              k is a length; all_strings n is the list of all inputs of n bits.
    Rules:    there are fewer than 2 ^ k lists of bits shorter than k, so fewer than 2 ^ k
              of the inputs get a record shorter than k (short_codes_are_few); among 2 ^ k
              different inputs one is written in at least k bits (some_code_is_long); every
              reversible record of bit strings leaves some string of every length unshortened
              (no_universal_compressor); the same holds for the proved codec
              (compress_some_series_long).
    Status:   Door D3 of the audit of resources of the compression line (file 32 of the
              audit folder).  The existence statements are obtained by a finite search, without
              the law of excluded middle.
    STATUS: 15 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith List Lia PeanoNat Bool.
From ToS Require Import stdlib.compression.IntegerHaarLossless.
From ToS Require Import stdlib.compression.PrefixCodeRoundtrip.
From ToS Require Import stdlib.compression.LosslessCodec.
Import ListNotations.
Local Open Scope nat_scope.

(* ========================================================================= *)
(* 1. All lists of bits of a given length                                    *)
(* ========================================================================= *)

Fixpoint all_strings (n : nat) : list (list bool) :=
  match n with
  | O => [nil]
  | S n' => map (cons false) (all_strings n') ++ map (cons true) (all_strings n')
  end.

Theorem all_strings_length : forall n : nat, length (all_strings n) = 2 ^ n.
Proof.
  induction n as [|n IH]; [reflexivity |].
  cbn [all_strings]. rewrite length_app, !length_map, IH, Nat.pow_succ_r'. lia.
Qed.

Theorem all_strings_spec : forall (n : nat) (s : list bool), In s (all_strings n) <-> length s = n.
Proof.
  induction n as [|n IH]; intros s.
  - cbn [all_strings In]. split.
    + intros [H | H]; [subst s; reflexivity | destruct H].
    + intros H. destruct s; [left; reflexivity | discriminate H].
  - cbn [all_strings]. rewrite in_app_iff, !in_map_iff. split.
    + intros [[t [Ht Hin]] | [t [Ht Hin]]]; subst s; cbn [length]; rewrite (proj1 (IH t) Hin); reflexivity.
    + intros H. destruct s as [|b t]; [discriminate H |].
      cbn [length] in H. injection H as H.
      destruct b; [right | left]; exists t; split; try reflexivity; apply IH; exact H.
Qed.

Lemma NoDup_map_cons : forall (b : bool) (l : list (list bool)), NoDup l -> NoDup (map (cons b) l).
Proof.
  intros b l Hnd. induction Hnd as [|x l Hx Hnd IH]; cbn [map]; constructor; [| exact IH].
  intros H. apply in_map_iff in H. destruct H as [y [Hy Hin]]. injection Hy as Hy. subst y. contradiction.
Qed.

Lemma NoDup_app_disjoint : forall (A : Type) (l1 l2 : list A),
  NoDup l1 -> NoDup l2 -> (forall a, In a l1 -> ~ In a l2) -> NoDup (l1 ++ l2).
Proof.
  intros A l1 l2 H1. induction H1 as [|x l1 Hx H1 IH]; intros H2 Hdis; [exact H2 |].
  cbn [app]. constructor.
  - intros H. apply in_app_iff in H. destruct H as [H | H]; [contradiction |].
    exact (Hdis x (or_introl eq_refl) H).
  - apply IH; [exact H2 |]. intros a Ha. apply Hdis. right. exact Ha.
Qed.

Theorem all_strings_NoDup : forall n : nat, NoDup (all_strings n).
Proof.
  induction n as [|n IH].
  - constructor; [intros [] | constructor].
  - cbn [all_strings]. apply NoDup_app_disjoint; try (apply NoDup_map_cons; exact IH).
    intros a Ha Hb. apply in_map_iff in Ha, Hb.
    destruct Ha as [x [Hx _]]. destruct Hb as [y [Hy _]]. subst a. discriminate Hy.
Qed.

(* ========================================================================= *)
(* 2. Short records are few                                                  *)
(* ========================================================================= *)

(** All lists of bits shorter than k. *)
Definition shorter_than (k : nat) : list (list bool) := flat_map all_strings (seq 0 k).

Lemma shorter_than_spec : forall (k : nat) (s : list bool), In s (shorter_than k) <-> length s < k.
Proof.
  intros k s. unfold shorter_than. rewrite in_flat_map. split.
  - intros [m [Hm Hs]]. apply in_seq in Hm. apply all_strings_spec in Hs. lia.
  - intros H. exists (length s). split; [apply in_seq; lia | apply all_strings_spec; reflexivity].
Qed.

Lemma shorter_than_length : forall k : nat, S (length (shorter_than k)) = 2 ^ k.
Proof.
  induction k as [|k IH]; [reflexivity |].
  unfold shorter_than in *. rewrite seq_S, flat_map_app, length_app. cbn [flat_map].
  rewrite app_nil_r, all_strings_length, Nat.pow_succ_r'. cbn [Nat.add]. lia.
Qed.

Lemma NoDup_map_inj_on : forall (A B : Type) (f : A -> B) (l : list A),
  NoDup l -> (forall x y : A, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  intros A B f l Hnd. induction Hnd as [|x l Hx Hnd IH]; intros Hinj; cbn [map]; [constructor |].
  constructor.
  - intros H. apply in_map_iff in H. destruct H as [y [Hy Hin]].
    assert (E : y = x) by (apply Hinj; [right; exact Hin | left; reflexivity | exact Hy]).
    subst y. contradiction.
  - apply IH. intros a b Ha Hb. apply Hinj; right; assumption.
Qed.

Theorem short_codes_are_few : forall (A : Type) (f : A -> list bool) (xs : list A) (k : nat),
  NoDup xs -> (forall x y : A, In x xs -> In y xs -> f x = f y -> x = y) ->
  length (filter (fun x : A => length (f x) <? k) xs) < 2 ^ k.
Proof.
  intros A f xs k Hnd Hinj.
  set (ys := filter (fun x : A => length (f x) <? k) xs).
  assert (Hnd' : NoDup (map f ys)).
  { apply NoDup_map_inj_on.
    - apply NoDup_filter. exact Hnd.
    - intros x y Hx Hy. apply filter_In in Hx, Hy. apply Hinj; [apply Hx | apply Hy]. }
  assert (Hincl : incl (map f ys) (shorter_than k)).
  { intros s Hs. apply in_map_iff in Hs. destruct Hs as [x [Hx Hin]]. subst s.
    apply filter_In in Hin. destruct Hin as [_ Hlt]. apply Nat.ltb_lt in Hlt.
    apply shorter_than_spec. exact Hlt. }
  pose proof (NoDup_incl_length Hnd' Hincl) as H.
  rewrite length_map in H. pose proof (shorter_than_length k). lia.
Qed.

(* ========================================================================= *)
(* 3. Some record is long                                                    *)
(* ========================================================================= *)

Lemma filter_all : forall (A : Type) (P : A -> bool) (l : list A),
  (forall x, In x l -> P x = true) -> filter P l = l.
Proof.
  intros A P l. induction l as [|x l IH]; intros H; [reflexivity |].
  cbn [filter]. rewrite (H x (or_introl eq_refl)), IH; [reflexivity |].
  intros y Hy. apply H. right. exact Hy.
Qed.

Theorem some_code_is_long : forall (A : Type) (f : A -> list bool) (xs : list A) (k : nat),
  NoDup xs -> (forall x y : A, In x xs -> In y xs -> f x = f y -> x = y) ->
  2 ^ k <= length xs -> exists x : A, In x xs /\ k <= length (f x).
Proof.
  intros A f xs k Hnd Hinj Hlen.
  destruct (existsb (fun x : A => k <=? length (f x)) xs) eqn:E.
  - apply existsb_exists in E. destruct E as [x [Hin Hk]].
    exists x. split; [exact Hin | apply Nat.leb_le; exact Hk].
  - exfalso.
    assert (Hall : forall x, In x xs -> (length (f x) <? k) = true).
    { intros x Hx. apply Nat.ltb_lt.
      destruct (Nat.leb_spec k (length (f x))) as [Hle | Hgt]; [| exact Hgt].
      exfalso. assert (Hex : existsb (fun x : A => k <=? length (f x)) xs = true).
      { apply existsb_exists. exists x. split; [exact Hx | apply Nat.leb_le; exact Hle]. }
      rewrite Hex in E. discriminate E. }
    pose proof (short_codes_are_few A f xs k Hnd Hinj) as H.
    rewrite filter_all in H by exact Hall. lia.
Qed.

Theorem no_universal_compressor : forall f : list bool -> list bool,
  (forall x y : list bool, f x = f y -> x = y) ->
  forall n : nat, exists x : list bool, length x = n /\ n <= length (f x).
Proof.
  intros f Hinj n.
  destruct (some_code_is_long (list bool) f (all_strings n) n (all_strings_NoDup n)
              (fun x y _ _ H => Hinj x y H) (Nat.eq_le_incl _ _ (eq_sym (all_strings_length n))))
    as [x [Hin Hx]].
  exists x. split; [apply all_strings_spec; exact Hin | exact Hx].
Qed.

Theorem few_inputs_shrink : forall f : list bool -> list bool,
  (forall x y : list bool, f x = f y -> x = y) ->
  forall n k : nat,
  length (filter (fun x : list bool => length (f x) + k <=? n) (all_strings n)) < 2 ^ (S n - k).
Proof.
  intros f Hinj n k.
  rewrite (filter_ext (fun x : list bool => length (f x) + k <=? n)
                      (fun x : list bool => length (f x) <? S n - k)).
  - apply short_codes_are_few; [apply all_strings_NoDup |].
    intros x y _ _ H. exact (Hinj x y H).
  - intros x. destruct (Nat.leb_spec (length (f x) + k) n) as [H | H];
      destruct (Nat.ltb_spec (length (f x)) (S n - k)) as [H' | H']; lia.
Qed.

(* ========================================================================= *)
(* 4. The proved codec does not shorten every series                         *)
(* ========================================================================= *)

Definition bits_as_series (s : list bool) : list Z := map (fun b : bool => if b then 1%Z else 0%Z) s.

Lemma bits_as_series_injective : forall s t : list bool, bits_as_series s = bits_as_series t -> s = t.
Proof.
  induction s as [|a s IH]; intros [|b t] H; cbn [bits_as_series map] in H; try discriminate H.
  - reflexivity.
  - injection H as Hab Hst. f_equal.
    + destruct a, b; try reflexivity; discriminate Hab.
    + apply IH. exact Hst.
Qed.

Theorem compress_some_series_long : forall p n : nat, exists s : list bool,
  length s = n /\ n <= length (compress p (bits_as_series s)).
Proof.
  intros p n.
  apply (no_universal_compressor (fun s => compress p (bits_as_series s))).
  intros x y H.
  pose proof (decompress_compress p (bits_as_series x)) as Hx.
  pose proof (decompress_compress p (bits_as_series y)) as Hy.
  cbv beta in H. rewrite H, Hy in Hx. injection Hx as Hxy.
  apply bits_as_series_injective. symmetry. exact Hxy.
Qed.
