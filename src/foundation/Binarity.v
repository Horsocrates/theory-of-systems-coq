(* Binarity.v *)
(* E: Side (Marked/Unmarked), two_pow, microstates *)
(* R: the two constructors differ (L2_exclusive), there is no third (L3_exhaustive); two_pow doubles *)
(* R: Thesis: binary = derived from distinction. Here: Side is declared with two constructors. *)
(* STATUS: 20 Qed, 0 Admitted, 0 axioms *)

From Stdlib Require Import QArith Lia ZArith List Bool.
From Stdlib Require Import Lqa.
Import ListNotations.
Open Scope Q_scope.

Inductive Side := Marked | Unmarked.

Lemma L2_exclusive : Marked <> Unmarked.
Proof. discriminate. Qed.

Lemma L3_exhaustive : forall s : Side, s = Marked \/ s = Unmarked.
Proof. destruct s; [left|right]; reflexivity. Qed.

Lemma exactly_two_sides : forall s : Side, s = Marked \/ s = Unmarked.
Proof. exact L3_exhaustive. Qed.

(* 2^K *)
Fixpoint two_pow (K : nat) : nat :=
  match K with
  | O => 1%nat
  | S K' => (2 * two_pow K')%nat
  end.

Lemma pow_0 : two_pow 0 = 1%nat.
Proof. reflexivity. Qed.

Lemma pow_1 : two_pow 1 = 2%nat.
Proof. reflexivity. Qed.

Lemma pow_2 : two_pow 2 = 4%nat.
Proof. reflexivity. Qed.

Lemma pow_3 : two_pow 3 = 8%nat.
Proof. reflexivity. Qed.

Lemma pow_4 : two_pow 4 = 16%nat.
Proof. reflexivity. Qed.

Lemma pow_5 : two_pow 5 = 32%nat.
Proof. reflexivity. Qed.

Lemma pow_monotone : forall K, (two_pow K <= two_pow (S K))%nat.
Proof. induction K; simpl; lia. Qed.

Lemma pow_positive : forall K, (0 < two_pow K)%nat.
Proof. induction K; simpl; lia. Qed.

Definition microstates (n : nat) : nat := two_pow n.

Lemma more_dist_more_states : forall K, (microstates K <= microstates (S K))%nat.
Proof. intro K. unfold microstates. apply pow_monotone. Qed.

Lemma new_dist_doubles : forall K, microstates (S K) = (2 * microstates K)%nat.
Proof. intro K. unfold microstates. simpl. reflexivity. Qed.

(* Reading, no formula in this file: Landauer -- erasing = violating L5; cost k T ln(2) per bit. *)
(* Thesis: binary code derived from L2+L3; Shannon bit = 1 distinction. What stands: closing note. *)

Lemma pow_10 : two_pow 10 = 1024%nat.
Proof. reflexivity. Qed.

(* The defining equation of two_pow once more (the same as new_dist_doubles) *)
Lemma pow_double : forall K, two_pow (S K) = (2 * two_pow K)%nat.
Proof. intro. simpl. reflexivity. Qed.

(* Number of bits = number of distinctions: proved as record_keeps_count in BitStringCount.v *)
(* Reading, no formula in this file: distinction count = entropy (up to k ln2) *)

Lemma pow_strict_monotone : forall K, (two_pow K < two_pow (S (S K)))%nat.
Proof.
  induction K.
  - simpl. lia.
  - simpl. simpl in IHK. lia.
Qed.

Lemma pow_6 : two_pow 6 = 64%nat.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(*  The function two_pow: what stands beyond the defining equation           *)
(*  (audit, 08.12.2026)                                                      *)
(* ------------------------------------------------------------------------- *)

(* Neighbouring values differ strictly (pow_strict_monotone above compares K with K+2). *)
Lemma pow_strict_step : forall K, (two_pow K < two_pow (S K))%nat.
Proof. intro K. pose proof (pow_positive K). simpl. lia. Qed.

(* Strict monotonicity proper: a smaller argument gives a smaller value. *)
Lemma pow_strict_mono : forall K M, (K < M)%nat -> (two_pow K < two_pow M)%nat.
Proof.
  intros K M H. induction H as [| M H IH].
  - apply pow_strict_step.
  - pose proof (pow_strict_step M). lia.
Qed.

(* The value determines the argument: different K give different two_pow K. *)
Lemma pow_injective : forall K M, two_pow K = two_pow M -> K = M.
Proof.
  intros K M H.
  destruct (Nat.lt_trichotomy K M) as [Hlt | [Heq | Hgt]].
  - pose proof (pow_strict_mono K M Hlt). lia.
  - exact Heq.
  - pose proof (pow_strict_mono M K Hgt). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD (audit, 08.12.2026)    *)
(*                                                                           *)
(*  1. The two sides. Side is declared with two constructors. L2_exclusive   *)
(*     says the constructors differ; L3_exhaustive says there is no third.   *)
(*     Both read the declaration: in this file binarity is put in by the     *)
(*     declaration of the type. exactly_two_sides repeats L3_exhaustive (no  *)
(*     third); exactly two is the two lemmas together. That a completed act  *)
(*     of distinction places exactly one of these sides is                   *)
(*     exactly_one_side_holds (DistinctionSideRole.v); that the sides count  *)
(*     to two as a number is side_count_exactly_two (BitStringCount.v).      *)
(*  2. The function two_pow. microstates n is two_pow n by definition;       *)
(*     new_dist_doubles and pow_double are its defining equation;            *)
(*     more_dist_more_states is pow_monotone. States are not enumerated in   *)
(*     this file. That the records of K sides are exactly two_pow K under    *)
(*     any enumeration, and that one more side doubles them, is proved in    *)
(*     BitStringCount.v (bitstrings_of_length_count,                         *)
(*     bitstrings_count_is_forced, one_more_bit_doubles_records).            *)
(*  3. Strict growth. pow_strict_monotone compares K with K+2. Neighbours    *)
(*     and the general case: pow_strict_step, pow_strict_mono. The value     *)
(*     determines the argument: pow_injective.                               *)
(*  4. In the prose, no formula in this file: Landauer, entropy, the law     *)
(*     L5.                                                                   *)
(*                                                                           *)
(*  PRICE: all 20 statements are closed (no axioms).                         *)
(* ------------------------------------------------------------------------- *)
