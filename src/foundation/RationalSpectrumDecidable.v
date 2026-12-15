(** * RationalSpectrumDecidable.v — Rational eigenvalues of an integer matrix of any size are decidable

    Elements: integer matrices; the integers between -|d| and |d|
    Roles:    eigenvalue; candidate
    Rules:    det (a I - b A) = 0; a rational eigenvalue is an integer (DeterminantModB) and divides det (0 I - A)

    rational_spectrum_element_drawn: one terminating procedure for all sizes.  In size 2 the same answer
    is given by the discriminant (cs/BoundaryDichotomy.v).

    STATUS: 6 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import ZArith Znumtheory List Bool Lia.
From ToS Require Import foundation.DeterminantModB cs.BoundaryDecidability.
Import ListNotations.
Open Scope Z_scope.

(* a square integer matrix of any size: the size and the entries *)
Definition ZMatrix : Type := (nat * (nat -> nat -> Z))%type.

(* the fraction a/b in lowest terms is an eigenvalue: det (a I - b A) = 0 *)
Definition rational_eigenvalue (M : ZMatrix) : Prop :=
  exists a b : Z, b > 0 /\ rel_prime a b /\ detf (fst M) (charmat a b (snd M)) = 0.

Definition integer_eigenvalue (M : ZMatrix) (x : Z) : Prop :=
  detf (fst M) (charmat x 1 (snd M)) = 0.

Lemma rational_iff_integer : forall M,
  rational_eigenvalue M <-> exists x, integer_eigenvalue M x.
Proof.
  intros [n A]. unfold rational_eigenvalue, integer_eigenvalue. simpl. split.
  - intros [a [b [Hb [Hab H]]]].
    rewrite (rational_eigenvalue_nxn_is_integer n A a b Hab Hb H) in H. exists a. exact H.
  - intros [x H]. exists x, 1. split; [lia |]. split; [apply rel_prime_1_r || apply rel_prime_sym, rel_prime_1 | exact H].
Qed.

(* modulo x the matrix x I - A is - A: an integer eigenvalue divides det (0 I - A) *)
Lemma eigenvalue_divides_det : forall M x, integer_eigenvalue M x ->
  (x | detf (fst M) (charmat 0 1 (snd M))).
Proof.
  intros [n A] x H. unfold integer_eigenvalue in H. simpl in *.
  assert (D : (x | detf n (charmat 0 1 A) - detf n (charmat x 1 A))).
  { apply det_congr_mod_b. intros i j _ _. unfold charmat, scalar.
    destruct (Nat.eqb i j); [exists (-1) | exists 0]; ring. }
  rewrite H, Z.sub_0_r in D. exact D.
Qed.

(* the terminating search: the integers between -|d| and |d| *)
Definition span (d : Z) : list Z :=
  map (fun k => Z.of_nat k - Z.abs d) (seq 0 (Z.to_nat (2 * Z.abs d + 1))).

Lemma in_span : forall d x, Z.abs x <= Z.abs d -> In x (span d).
Proof.
  intros d x H. apply in_map_iff. exists (Z.to_nat (x + Z.abs d)). split.
  - rewrite Z2Nat.id by lia. lia.
  - apply in_seq. rewrite Nat.add_0_l. split; [apply Nat.le_0_l |]. apply Z2Nat.inj_lt; lia.
Qed.

Definition spectrum_dec (M : ZMatrix) : bool :=
  let d := detf (fst M) (charmat 0 1 (snd M)) in
  (d =? 0) || existsb (fun x => detf (fst M) (charmat x 1 (snd M)) =? 0) (span d).

(* AT EVERY SIZE: whether an integer matrix has a rational eigenvalue is decided by a
   terminating computation. *)
Theorem rational_spectrum_element_drawn : ElementDrawn rational_eigenvalue.
Proof.
  exists spectrum_dec. intro M. rewrite rational_iff_integer. unfold spectrum_dec. cbv zeta.
  set (d := detf (fst M) (charmat 0 1 (snd M))). rewrite orb_true_iff. split.
  - intros [H | H].
    + exists 0. apply Z.eqb_eq. exact H.
    + apply existsb_exists in H. destruct H as [x [_ H]]. exists x. apply Z.eqb_eq. exact H.
  - intros [x H]. destruct (Z.eq_dec d 0) as [E | E]; [left; apply Z.eqb_eq; exact E | right].
    apply existsb_exists. exists x. split; [| apply Z.eqb_eq; exact H]. apply in_span.
    apply Z.divide_pos_le; [lia |]. apply Z.divide_abs_l, Z.divide_abs_r.
    exact (eigenvalue_divides_det M x H).
Qed.

(* the same procedure on 3 x 3 matrices: yes for the first, no for the second (x^3 = 2) *)
Definition of_rows (rows : list (list Z)) : nat -> nat -> Z :=
  fun i j => nth j (nth i rows []) 0.
Example upper_yes : spectrum_dec (3%nat, of_rows [[2;1;0];[0;3;1];[0;0;5]]) = true.
Proof. vm_compute. reflexivity. Qed.
Example cube_root_of_two_no : spectrum_dec (3%nat, of_rows [[0;0;2];[1;0;0];[0;1;0]]) = false.
Proof. vm_compute. reflexivity. Qed.
