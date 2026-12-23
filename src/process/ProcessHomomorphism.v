(** * ProcessHomomorphism.v — Maps Between Process Groups
    Elements: level-wise group maps, kernel/image elements
    Roles:    process homomorphism, kernel process, image process
    Rules:    compatibility, level preservation, level-count bounds
    Status:   complete
    STATUS: 16 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

(* ========================================================================= *)
(*        PROCESS HOMOMORPHISM — Maps Between Process Groups                   *)
(*                                                                           *)
(*  Here: maps f : Z → Z with a bound on the level of the value.            *)
(*  Preservation of addition is a separate condition, is_additive.         *)
(*  Kernel and image are processes: finite at each level.                   *)
(*                                                                           *)
(*  STATUS: 16 Qed, 0 Admitted                                              *)
(*  AXIOMS: none                                                             *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import Classical.

Open Scope Q_scope.
Open Scope Z_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessGroup.

(* ================================================================== *)
(*  Part I: Process Homomorphism  (~8 lemmas)                         *)
(* ================================================================== *)

(** A process homomorphism: f maps level-n elements to some level *)
Definition maps_into_some_level (f : Z -> Z) : Prop :=
  forall n z, Z_level n z -> exists m, Z_level m (f z).

(** Level-bounded homomorphism: f maps level n to level (g n) *)
Definition level_bounded_map (f : Z -> Z) (g : nat -> nat) : Prop :=
  forall n z, Z_level n z -> Z_level (g n) (f z).

(** Identity is a bounded homomorphism *)
Lemma id_bounded_hom : level_bounded_map (fun z => z) (fun n => n).
Proof.
  intros n z Hz. exact Hz.
Qed.

(** Negation is a bounded homomorphism *)
Lemma neg_bounded_hom : level_bounded_map Z.opp (fun n => n).
Proof.
  intros n z Hz. apply Z_inv_level. exact Hz.
Qed.

(** Doubling (z ↦ 2z) is a bounded homomorphism *)
Lemma double_bounded_hom : level_bounded_map (fun z => 2 * z)%Z (fun n => 2 * n)%nat.
Proof.
  intros n z Hz. unfold Z_level in *.
  assert (Z.abs (2 * z) = 2 * Z.abs z)%Z.
  { rewrite Z.abs_mul. simpl. lia. }
  lia.
Qed.

(** Composition of bounded homomorphisms *)
Lemma compose_bounded_hom : forall f1 f2 g1 g2,
  level_bounded_map f1 g1 -> level_bounded_map f2 g2 ->
  level_bounded_map (fun z => f2 (f1 z)) (fun n => g2 (g1 n)).
Proof.
  intros f1 f2 g1 g2 H1 H2 n z Hz.
  apply H2. apply H1. exact Hz.
Qed.

(** Bounded hom is a process hom *)
Lemma bounded_is_process_hom : forall f g,
  level_bounded_map f g -> maps_into_some_level f.
Proof.
  intros f g Hbnd n z Hz.
  exists (g n). apply Hbnd. exact Hz.
Qed.

(** Hom preserves identity *)
Definition preserves_id (f : Z -> Z) : Prop :=
  f 0 = 0.

(** Additive homomorphism *)
Definition is_additive (f : Z -> Z) : Prop :=
  forall a b, f (a + b) = (f a + f b)%Z.

(** Additive hom preserves identity *)
Lemma additive_preserves_id : forall f,
  is_additive f -> preserves_id f.
Proof.
  intros f Hadd. unfold preserves_id.
  assert (H := Hadd 0%Z 0%Z).
  replace (0 + 0)%Z with 0%Z in H by lia.
  lia.
Qed.

(* ================================================================== *)
(*  Part II: Kernel and Image as Processes  (~6 lemmas)               *)
(* ================================================================== *)

(** Kernel at level n: elements at level n that map to 0 *)
Definition kernel_at_level (f : Z -> Z) (n : nat) (z : Z) : Prop :=
  Z_level n z /\ f z = 0.

(** Kernel is increasing *)
Lemma kernel_increasing : forall f n z,
  kernel_at_level f n z -> kernel_at_level f (S n) z.
Proof.
  intros f n z [Hz Hf]. split.
  - apply Z_level_increasing. exact Hz.
  - exact Hf.
Qed.

(** Zero is always in the kernel (for additive homs) *)
Lemma kernel_has_zero : forall f n,
  is_additive f -> kernel_at_level f n 0.
Proof.
  intros f n Hadd. split.
  - apply Z_id_level.
  - apply additive_preserves_id. exact Hadd.
Qed.

(** Image at level n: values f(z) for z at level n *)
Definition image_at_level (f : Z -> Z) (n : nat) (w : Z) : Prop :=
  exists z, Z_level n z /\ f z = w.

(** Image is increasing *)
Lemma image_increasing : forall f n w,
  image_at_level f n w -> image_at_level f (S n) w.
Proof.
  intros f n w [z [Hz Hf]]. exists z. split.
  - apply Z_level_increasing. exact Hz.
  - exact Hf.
Qed.

(** Zero is always in the image (for additive homs) *)
Lemma image_has_zero : forall f n,
  is_additive f -> image_at_level f n 0.
Proof.
  intros f n Hadd. exists 0. split.
  - apply Z_id_level.
  - apply additive_preserves_id. exact Hadd.
Qed.

(* ================================================================== *)
(*  Part III: Cayley's Theorem (Process)  (~3 lemmas)                 *)
(* ================================================================== *)

(** Not proved here: Cayley (every group embeds into a permutation group) *)
(** and the count of Z_level n; the number 2n+1 is given by a definition *)
(** Proved below: inequalities between numbers of the form 2n+1 *)

(** Number of elements at level n *)
Definition Z_level_count (n : nat) : nat := 2 * n + 1.

(** Level count is increasing *)
Lemma Z_level_count_increasing : forall n,
  (Z_level_count n <= Z_level_count (S n))%nat.
Proof. intros n. unfold Z_level_count. lia. Qed.

(** The number 2n+1 at level n is at most the number at level 2n *)
(** Motivation: a sum of two numbers of level n *)
(** has level 2n; a map into permutations *)
(** is not constructed here *)
Lemma level_count_le_double : forall n,
  (Z_level_count n <= Z_level_count (2 * n))%nat.
Proof. intros n. unfold Z_level_count. lia. Qed.

(** For every n there is m >= n whose number 2m+1 is at least 2n+1 *)
Theorem level_count_has_upper : forall n,
  exists m, (Z_level_count n <= Z_level_count m)%nat /\ (n <= m)%nat.
Proof.
  intros n. exists n. split; [lia | lia].
Qed.

(* ================================================================== *)
(*  Part IV: Quotient as Process  (~3 lemmas)                         *)
(* ================================================================== *)

(** Quotient Z/mZ: at level n, map {-n,...,n} → {0,...,m-1} *)
(** This is the mod-m map restricted to Z_level n *)

(** Quotient map: z ↦ z mod m *)
Definition quotient_map (m : positive) (z : Z) : Z :=
  Z.modulo z (Zpos m).

(** Quotient map is bounded: result in {0,...,m-1} *)
Lemma quotient_bounded : forall m z,
  (0 <= quotient_map m z < Zpos m)%Z.
Proof.
  intros m z. unfold quotient_map.
  apply Z.mod_pos_bound. lia.
Qed.

(** Quotient at level n: image has at most m classes *)
Lemma quotient_classes_bounded : forall m n z,
  Z_level n z -> Z_level (Z.to_nat (Zpos m)) (quotient_map m z).
Proof.
  intros m n z _. unfold Z_level, quotient_map.
  assert (H := Z.mod_pos_bound z (Zpos m) ltac:(lia)).
  rewrite Z2Nat.id; lia.
Qed.

(** Under P4: quotient group Z/mZ IS the process *)
(** At each level n: quotient of Z_level n by mod-m equivalence *)
(** Always finitely many classes (≤ m) *)
Theorem quotient_is_process : forall m,
  exists B, forall n z,
    Z_level n z ->
    Z_level B (quotient_map m z).
Proof.
  intros m.
  exists (Z.to_nat (Zpos m)).
  intros n z Hz. exact (quotient_classes_bounded m n z Hz).
Qed.

(* ================================================================== *)
(*  Checks                                                              *)
(* ================================================================== *)

Check maps_into_some_level. Check level_bounded_map.
Check id_bounded_hom. Check neg_bounded_hom. Check double_bounded_hom.
Check compose_bounded_hom. Check bounded_is_process_hom.
Check is_additive. Check additive_preserves_id.
Check kernel_at_level. Check kernel_increasing. Check kernel_has_zero.
Check image_at_level. Check image_increasing. Check image_has_zero.
Check level_count_has_upper. Check quotient_is_process.
