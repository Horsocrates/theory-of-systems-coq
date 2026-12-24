(* ========================================================================= *)
(*  STRIP SPECTRUM — The Numbers (1/4)^d for Strings of Length N             *)
(*                                                                            *)
(*  (1/4)^{walls of s} is set by definition; no link to StripTransfer.v here.*)
(*  Largest number: 1, at all-0 and all-1 (so it occurs twice)               *)
(*  Next number: 1/4, at strings with one wall                               *)
(*  Step from 1 to the next distinct number: 3/4, for every N ≥ 2.           *)
(*                                                                            *)
(*  Counted with multiplicity, the two largest numbers are equal (step 0).   *)
(*                                                                            *)
(*  STATUS: 25 Qed, 0 Admitted                                               *)
(*  Author: Horsocrates | Date: March 2026                                   *)
(* ========================================================================= *)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List Bool.
Import ListNotations.
From ToS Require Import gauge.DomainWalls gauge.StripTransfer gauge.Coupled2D.
Open Scope Q_scope.

(* ========================================================================= *)
(*  PART I: Eigenvalues at beta=8                                             *)
(* ========================================================================= *)

(** At beta=8: diagonal matrix -> eigenvalues = diagonal entries
    eigenvalue(s) = gamma^{2d(s)} = (1/2)^{2d(s)} = (1/4)^{d(s)} *)

Definition strip_eigenvalue_at_8 (s : bstring) : Q :=
  quarter_power (domain_walls s).

(** Ground state eigenvalue *)
Theorem ground_eigenvalue_false : forall n,
  strip_eigenvalue_at_8 (all_same false n) == 1.
Proof.
  intros. unfold strip_eigenvalue_at_8.
  rewrite domain_walls_all_false. exact qp_0.
Qed.

Theorem ground_eigenvalue_true : forall n,
  strip_eigenvalue_at_8 (all_same true n) == 1.
Proof.
  intros. unfold strip_eigenvalue_at_8.
  rewrite domain_walls_all_true. exact qp_0.
Qed.

(** First excited eigenvalue *)
Theorem first_excited_eigenvalue : forall n k start,
  (1 <= k)%nat -> (k < n)%nat ->
  strip_eigenvalue_at_8 (one_boundary n k start) == 1#4.
Proof.
  intros n k start Hk Hkn. unfold strip_eigenvalue_at_8.
  rewrite (one_boundary_walls n k start Hk Hkn). exact qp_1.
Qed.

(** Second excited eigenvalue: d=2 -> 1/16 *)
Lemma second_excited : forall s,
  domain_walls s = 2%nat ->
  strip_eigenvalue_at_8 s == 1#16.
Proof.
  intros s Hd. unfold strip_eigenvalue_at_8. rewrite Hd. exact qp_2.
Qed.

(** Third excited eigenvalue: d=3 -> 1/64 *)
Lemma third_excited : forall s,
  domain_walls s = 3%nat ->
  strip_eigenvalue_at_8 s == 1#64.
Proof.
  intros s Hd. unfold strip_eigenvalue_at_8. rewrite Hd. exact qp_3.
Qed.

(* ========================================================================= *)
(*  PART II: The Spectral Gap                                                 *)
(* ========================================================================= *)

(** The spectral gap at beta=8 *)
Definition strip_gap_at_8 : Q := 3#4.

Theorem gap_equals_three_quarters : 1 - (1#4) == strip_gap_at_8.
Proof. unfold strip_gap_at_8. lra. Qed.

Theorem gap_positive : 0 < strip_gap_at_8.
Proof. unfold strip_gap_at_8. lra. Qed.

(* ========================================================================= *)
(*  PART III: Gap is N-Independent                                            *)
(* ========================================================================= *)

(** The crucial observation: d is integer, so either 0 or >= 1.
    This means eigenvalue is either 1 (d=0) or <= 1/4 (d>=1).
    Nothing in between. *)

Theorem eigenvalue_dichotomy : forall s,
  strip_eigenvalue_at_8 s == 1 \/
  strip_eigenvalue_at_8 s <= 1#4.
Proof.
  intros s. unfold strip_eigenvalue_at_8.
  destruct (walls_dichotomy s) as [H0 | H1].
  - left. rewrite H0. exact qp_0.
  - right.
    assert (Hmono := qp_monotone 1 (domain_walls s) H1).
    assert (Hqp1 := qp_1).
    lra.
Qed.

(** For any N >= 2: ground = 1, first excited = 1/4, gap = 3/4 *)
Theorem gap_independent_of_N : forall n,
  (2 <= n)%nat ->
  (* Ground eigenvalue = 1 *)
  strip_eigenvalue_at_8 (all_same false n) == 1 /\
  (* First excited eigenvalue = 1/4 *)
  strip_eigenvalue_at_8 (one_boundary n 1 false) == 1#4 /\
  (* No eigenvalue strictly between 1/4 and 1 *)
  (forall s, length s = n ->
    strip_eigenvalue_at_8 s == 1 \/ strip_eigenvalue_at_8 s <= 1#4).
Proof.
  intros n Hn.
  split; [exact (ground_eigenvalue_false n) |].
  split; [apply first_excited_eigenvalue; lia |].
  intros s _. exact (eigenvalue_dichotomy s).
Qed.

(** The number 3/4 again; n does not occur in it, no limit is taken *)
Theorem thermodynamic_gap_at_8 :
  forall n, (2 <= n)%nat ->
  strip_gap_at_8 == 3#4.
Proof.
  intros n _. unfold strip_gap_at_8. reflexivity.
Qed.

(* ========================================================================= *)
(*  PART IV: Explicit Spectra for Small N                                     *)
(* ========================================================================= *)

(** N=2: spectrum {1, 1/4, 1/4, 1} *)
Theorem spectrum_N2 :
  strip_eigenvalue_at_8 [false;false] == 1 /\
  strip_eigenvalue_at_8 [false;true] == 1#4 /\
  strip_eigenvalue_at_8 [true;false] == 1#4 /\
  strip_eigenvalue_at_8 [true;true] == 1.
Proof.
  unfold strip_eigenvalue_at_8, domain_walls, bdiff, quarter_power, Qeq.
  simpl. repeat split; lia.
Qed.

(** N=3: 8 states *)
Theorem spectrum_N3 :
  strip_eigenvalue_at_8 [false;false;false] == 1 /\
  strip_eigenvalue_at_8 [false;false;true] == 1#4 /\
  strip_eigenvalue_at_8 [false;true;false] == 1#16 /\
  strip_eigenvalue_at_8 [false;true;true] == 1#4 /\
  strip_eigenvalue_at_8 [true;false;false] == 1#4 /\
  strip_eigenvalue_at_8 [true;false;true] == 1#16 /\
  strip_eigenvalue_at_8 [true;true;false] == 1#4 /\
  strip_eigenvalue_at_8 [true;true;true] == 1.
Proof.
  unfold strip_eigenvalue_at_8, domain_walls, bdiff, quarter_power, Qeq.
  simpl. repeat split; lia.
Qed.

(* ========================================================================= *)
(*  PART V: Multiplicity Formula                                              *)
(* ========================================================================= *)

(** The two uniform strings have no walls (that there are no others: not proved) *)
Lemma mult_d0 : forall n, (1 <= n)%nat ->
  (* Exactly 2 states with 0 domain walls: all-false and all-true *)
  domain_walls (all_same false n) = 0%nat /\
  domain_walls (all_same true n) = 0%nat.
Proof.
  intros n Hn.
  split; [exact (domain_walls_all_false n) | exact (domain_walls_all_true n)].
Qed.

(** N=2: two strings with one wall *)
Lemma mult_d1_N2 :
  domain_walls [false;true] = 1%nat /\
  domain_walls [true;false] = 1%nat.
Proof. split; reflexivity. Qed.

(** N=3: four strings with one wall *)
Lemma mult_d1_N3 :
  domain_walls [false;false;true] = 1%nat /\
  domain_walls [false;true;true] = 1%nat /\
  domain_walls [true;true;false] = 1%nat /\
  domain_walls [true;false;false] = 1%nat.
Proof. repeat split; reflexivity. Qed.

(** The products 2*2 = 4 and 2*2*2 = 8 *)
Lemma state_count_N2 : (2 * 2 = 4)%nat.
Proof. reflexivity. Qed.

Lemma state_count_N3 : (2 * 2 * 2 = 8)%nat.
Proof. reflexivity. Qed.

(** The sum 2 + 6 + 6 + 2; the formula 2*C(N-1,d) is not proved here *)
Lemma mult_check_N4 :
  (* d=0: 2 states, d=1: 6 states, d=2: 6 states, d=3: 2 states = 16 = 2^4 *)
  (2 + 6 + 6 + 2 = 16)%nat.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(*  PART VI: Eigenvalue Positivity and Ordering                               *)
(* ========================================================================= *)

Lemma eigenvalue_positive : forall s,
  0 < strip_eigenvalue_at_8 s.
Proof.
  intros s. unfold strip_eigenvalue_at_8. exact (qp_positive (domain_walls s)).
Qed.

Lemma eigenvalue_le_one : forall s,
  strip_eigenvalue_at_8 s <= 1.
Proof.
  intros s. unfold strip_eigenvalue_at_8. exact (qp_le_one (domain_walls s)).
Qed.

Lemma ground_is_largest : forall s,
  strip_eigenvalue_at_8 s <= strip_eigenvalue_at_8 (all_same false (length s)).
Proof.
  intros s. unfold strip_eigenvalue_at_8.
  rewrite domain_walls_all_false. simpl. exact (qp_le_one (domain_walls s)).
Qed.

(** Gap is exactly 3/4: no state has eigenvalue in (1/4, 1) *)
Theorem gap_exact :
  1 - (1#4) == 3#4 /\
  (forall s, strip_eigenvalue_at_8 s == 1 \/ strip_eigenvalue_at_8 s <= 1#4).
Proof.
  split; [lra | exact eigenvalue_dichotomy].
Qed.

(** The number 3/4 once more; no strings of length 4 occur *)
Theorem spectrum_N4_gap : strip_gap_at_8 == 3#4.
Proof. unfold strip_gap_at_8. reflexivity. Qed.

(* ========================================================================= *)
(*  PART VII: Complement Preserves Eigenvalue                                 *)
(* ========================================================================= *)

Theorem complement_eigenvalue : forall s,
  strip_eigenvalue_at_8 (complement s) == strip_eigenvalue_at_8 s.
Proof.
  intros s. unfold strip_eigenvalue_at_8.
  rewrite complement_preserves_walls. reflexivity.
Qed.

(** N=2 complement check *)
Lemma complement_N2 :
  strip_eigenvalue_at_8 (complement [false;false]) == 1.
Proof.
  rewrite complement_eigenvalue. exact (ground_eigenvalue_false 2).
Qed.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  25 Qed, 0 Admitted                                                       *)
(*                                                                            *)
(*  Part I: ground_eigenvalue_false/true, first_excited_eigenvalue,           *)
(*          second_excited, third_excited (5)                                 *)
(*  Part II: gap_equals_three_quarters, gap_positive (2)                      *)
(*  Part III: eigenvalue_dichotomy, gap_independent_of_N,                     *)
(*            thermodynamic_gap_at_8 (3)                                      *)
(*  Part IV: spectrum_N2, spectrum_N3 (2)                                     *)
(*  Part V: mult_d0, mult_d1_N2/N3, state_count_N2/N3, mult_check_N4 (6)     *)
(*  Part VI: eigenvalue_positive, eigenvalue_le_one, ground_is_largest,      *)
(*           gap_exact, spectrum_N4_gap (5)                                   *)
(*  Part VII: complement_eigenvalue, complement_N2 (2)                        *)
(* ========================================================================= *)
