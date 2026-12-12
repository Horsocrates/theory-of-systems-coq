(** * LiSymmetricPair.v — the Li model criterion in both directions as ToS System

    Elements: pairs of rationals (beta, gamma) — model points of the strip
              0 < beta < 1; finite lists of such pairs; the rational value
              li_process n zeros.
    Roles:    li_modulus_sq beta gamma — the squared modulus of 1 - 1/rho,
              rho = beta + i gamma: the pointer of the side (equal to 1 on
              the line beta = 1/2, greater than 1 to the left of it, less
              than 1 to the right of it); the reflection beta |-> 1 - beta
              inverts the modulus; the symmetric pair (beta, gamma),
              (1 - beta, gamma) is the unit of the count.
    Rules:    the contribution of a symmetric pair is
                (1 - m^n) + (1 - m^(-n)) = - (m^n - 1)^2 / m^n :
              it is non-positive and equals zero exactly at beta = 1/2
              (n >= 1). Hence for a symmetric list
                0 <= li_process n (sym_pairs l)  <->  all points on the line.
    Status:   the criterion is proved in BOTH directions for the model.
              P4 diagnostic (could it be otherwise?): the sign is forced by
              x + 1/x >= 2 for x > 0, with equality only at x = 1.

    HONEST BOUNDARY. This is a statement about the MODEL: the list is an
    arbitrary finite list of rational pairs, not the zeros of zeta; the
    model coefficient is 1 - |1 - 1/rho|^(2n) (the squared modulus to the
    n-th power), not the classical Li coefficient
    Re (1 - (1 - 1/rho)^n). In the model an off-line symmetric pair is
    detected at every n >= 1. The zeros of zeta as objects, the classical
    Li coefficients and Li's criterion for zeta are the horizon of the
    formalization.

    Audit of the tome «Математика», Part XIII, step 7 (2026-12-05):
    RH_FinalAssessment.v had only the direction "all on the line ->
    li_process >= 0", where every summand is zero (0 >= 0).

    STATUS: 42 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith.QArith.
From Stdlib Require Import micromega.Lqa.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Lists.List.
Import ListNotations.

From ToS Require Import SeriesConvergence.
From ToS Require Import zeta.LiCoefficients.
From ToS Require Import zeta.LiProcess.
From ToS Require Import zeta.WeilPositivity.

Open Scope Q_scope.

(* ================================================================== *)
(*  Part I: the modulus as a ratio                                     *)
(* ================================================================== *)

(** Numerator and denominator of |1 - 1/rho|^2 = |rho - 1|^2 / |rho|^2. *)
Definition li_num (beta gamma : Q) : Q := (1 - beta) * (1 - beta) + gamma * gamma.
Definition li_den (beta gamma : Q) : Q := beta * beta + gamma * gamma.

Lemma li_den_pos : forall beta gamma, 0 < beta -> 0 < li_den beta gamma.
Proof.
  intros beta gamma Hb. unfold li_den.
  assert (H1 : 0 < beta * beta) by (apply Qmult_lt_0_compat; assumption).
  assert (H2 := Qsq_nonneg gamma). lra.
Qed.

Lemma li_num_pos : forall beta gamma, beta < 1 -> 0 < li_num beta gamma.
Proof.
  intros beta gamma Hb. unfold li_num.
  assert (H1 : 0 < (1 - beta) * (1 - beta)) by (apply Qmult_lt_0_compat; lra).
  assert (H2 := Qsq_nonneg gamma). lra.
Qed.

(** The reflection beta |-> 1 - beta swaps numerator and denominator. *)
Lemma li_num_reflect : forall beta gamma, li_num (1 - beta) gamma == li_den beta gamma.
Proof. intros beta gamma. unfold li_num, li_den. ring. Qed.

Lemma li_den_reflect : forall beta gamma, li_den (1 - beta) gamma == li_num beta gamma.
Proof. intros beta gamma. unfold li_num, li_den. ring. Qed.

Lemma li_modulus_sq_ratio : forall beta gamma,
  0 < li_den beta gamma ->
  li_modulus_sq beta gamma == li_num beta gamma / li_den beta gamma.
Proof.
  intros beta gamma Hd. unfold li_modulus_sq, li_num, li_den in *. cbv zeta.
  field. lra.
Qed.

Lemma li_modulus_sq_minus_1 : forall beta gamma,
  0 < li_den beta gamma ->
  li_modulus_sq beta gamma - 1 == (1 - 2 * beta) / li_den beta gamma.
Proof.
  intros beta gamma Hd. unfold li_modulus_sq, li_den in *. cbv zeta.
  field. lra.
Qed.

Lemma li_modulus_sq_pos : forall beta gamma,
  0 < beta -> beta < 1 -> 0 < li_modulus_sq beta gamma.
Proof.
  intros beta gamma H0 H1.
  assert (Hd := li_den_pos beta gamma H0).
  assert (Hn := li_num_pos beta gamma H1).
  rewrite (li_modulus_sq_ratio beta gamma Hd).
  apply Qlt_shift_div_l; [exact Hd | lra].
Qed.

(** The reflection inverts the modulus. *)
Theorem li_modulus_sq_reflect : forall beta gamma,
  0 < beta -> beta < 1 ->
  li_modulus_sq (1 - beta) gamma * li_modulus_sq beta gamma == 1.
Proof.
  intros beta gamma H0 H1.
  assert (Hd := li_den_pos beta gamma H0).
  assert (Hn := li_num_pos beta gamma H1).
  assert (Hd' : 0 < li_den (1 - beta) gamma) by (rewrite li_den_reflect; exact Hn).
  rewrite (li_modulus_sq_ratio (1 - beta) gamma Hd').
  rewrite (li_modulus_sq_ratio beta gamma Hd).
  rewrite li_num_reflect, li_den_reflect.
  field. split; lra.
Qed.

(** Sign of a quotient with a positive denominator. *)
Lemma div_pos_sign : forall a d : Q, 0 < d -> (0 < a / d <-> 0 < a).
Proof.
  intros a d Hd.
  assert (Hk : d * (a / d) == a) by (apply Qmult_div_r; lra).
  split; intro H.
  - assert (Hp : 0 < d * (a / d)) by (apply Qmult_lt_0_compat; assumption).
    rewrite Hk in Hp. exact Hp.
  - apply Qlt_shift_div_l; [exact Hd | lra].
Qed.

Lemma div_zero_iff : forall a d : Q, 0 < d -> (a / d == 0 <-> a == 0).
Proof.
  intros a d Hd.
  assert (Hk : d * (a / d) == a) by (apply Qmult_div_r; lra).
  split; intro H.
  - rewrite H in Hk. lra.
  - rewrite H. unfold Qdiv. ring.
Qed.

(** The modulus is the pointer of the side: 1 exactly on the line. *)
Theorem li_modulus_sq_eq_1_iff : forall beta gamma,
  0 < li_den beta gamma ->
  (li_modulus_sq beta gamma == 1 <-> beta == 1 # 2).
Proof.
  intros beta gamma Hd.
  assert (Hm := li_modulus_sq_minus_1 beta gamma Hd).
  assert (Hz := div_zero_iff (1 - 2 * beta) (li_den beta gamma) Hd).
  set (q := (1 - 2 * beta) / li_den beta gamma) in *.
  split; intro H.
  - assert (Hq : q == 0) by lra.
    assert (Hb := proj1 Hz Hq). lra.
  - assert (Hb : 1 - 2 * beta == 0) by lra.
    assert (Hq := proj2 Hz Hb). lra.
Qed.

(** To the left of the line the modulus exceeds 1. *)
Theorem li_modulus_sq_gt_1_iff : forall beta gamma,
  0 < li_den beta gamma ->
  (1 < li_modulus_sq beta gamma <-> beta < 1 # 2).
Proof.
  intros beta gamma Hd.
  assert (Hm := li_modulus_sq_minus_1 beta gamma Hd).
  assert (Hs := div_pos_sign (1 - 2 * beta) (li_den beta gamma) Hd).
  set (q := (1 - 2 * beta) / li_den beta gamma) in *.
  split; intro H.
  - assert (Hq : 0 < q) by lra.
    assert (Hb := proj1 Hs Hq). lra.
  - assert (Hb : 0 < 1 - 2 * beta) by lra.
    assert (Hq := proj2 Hs Hb). lra.
Qed.

(** To the right of the line the modulus is below 1. *)
Theorem li_modulus_sq_lt_1_iff : forall beta gamma,
  0 < li_den beta gamma ->
  (li_modulus_sq beta gamma < 1 <-> 1 # 2 < beta).
Proof.
  intros beta gamma Hd.
  assert (Hm := li_modulus_sq_minus_1 beta gamma Hd).
  assert (Hs := div_pos_sign (2 * beta - 1) (li_den beta gamma) Hd).
  assert (Hneg : (2 * beta - 1) / li_den beta gamma == - ((1 - 2 * beta) / li_den beta gamma))
    by (unfold Qdiv; ring).
  set (q := (1 - 2 * beta) / li_den beta gamma) in *.
  set (r := (2 * beta - 1) / li_den beta gamma) in *.
  split; intro H.
  - assert (Hr : 0 < r) by lra.
    assert (Hb := proj1 Hs Hr). lra.
  - assert (Hb : 0 < 2 * beta - 1) by lra.
    assert (Hr := proj2 Hs Hb). lra.
Qed.

(* ================================================================== *)
(*  Part II: powers                                                    *)
(* ================================================================== *)

Lemma Qpow_pos_loc : forall (x : Q) (n : nat), 0 < x -> 0 < Qpow x n.
Proof.
  intros x n Hx. induction n as [|n IH]; cbn [Qpow].
  - lra.
  - apply Qmult_lt_0_compat; assumption.
Qed.

Lemma Qpow_of_one : forall (x : Q) (n : nat), x == 1 -> Qpow x n == 1.
Proof.
  intros x n H. induction n as [|n IH]; cbn [Qpow].
  - reflexivity.
  - assert (Hmul : x * Qpow x n == 1 * 1) by (apply Qmult_comp; assumption).
    lra.
Qed.

Lemma Qpow_inverse_pair : forall (x y : Q) (n : nat),
  x * y == 1 -> Qpow x n * Qpow y n == 1.
Proof.
  intros x y n H. induction n as [|n IH]; cbn [Qpow].
  - ring.
  - setoid_replace (x * Qpow x n * (y * Qpow y n))
      with ((x * y) * (Qpow x n * Qpow y n)) by ring.
    assert (Hmul : (x * y) * (Qpow x n * Qpow y n) == 1 * 1)
      by (apply Qmult_comp; assumption).
    lra.
Qed.

Lemma Qpow_lt_1 : forall (x : Q) (n : nat), 0 < x -> x < 1 -> Qpow x (S n) < 1.
Proof.
  intros x n H0 H1. induction n as [|n IH]; cbn [Qpow] in *.
  - lra.
  - assert (Hp : 0 < x * Qpow x n).
    { apply Qmult_lt_0_compat; [exact H0 | apply Qpow_pos_loc; exact H0]. }
    set (p := x * Qpow x n) in *.
    assert (Hlt : x * p < 1 * p) by (apply Qmult_lt_compat_r; assumption).
    lra.
Qed.

Lemma Qpow_gt_1 : forall (x : Q) (n : nat), 1 < x -> 1 < Qpow x (S n).
Proof.
  intros x n H1. induction n as [|n IH]; cbn [Qpow] in *.
  - lra.
  - set (p := x * Qpow x n) in *.
    assert (Hlt : 1 * p < x * p) by (apply Qmult_lt_compat_r; lra).
    lra.
Qed.

(** A positive base whose power with exponent >= 1 is 1 is itself 1. *)
Lemma Qpow_eq_1_base : forall (x : Q) (n : nat),
  0 < x -> Qpow x (S n) == 1 -> x == 1.
Proof.
  intros x n H0 H.
  destruct (Qlt_le_dec x 1) as [Hlt | Hge].
  - assert (Hc := Qpow_lt_1 x n H0 Hlt). lra.
  - destruct (Qle_lt_or_eq _ _ Hge) as [Hgt | Heq].
    + assert (Hc := Qpow_gt_1 x n Hgt). lra.
    + lra.
Qed.

(* ================================================================== *)
(*  Part III: the sum over an inverse pair                             *)
(* ================================================================== *)

(** (1 - x) + (1 - 1/x) = - (x - 1)^2 / x, written without division. *)
Lemma pair_sum_identity : forall x y : Q, x * y == 1 ->
  (1 - x) + (1 - y) == - ((x - 1) * (x - 1) * y).
Proof.
  intros x y H.
  setoid_replace (- ((x - 1) * (x - 1) * y))
    with (- (x * (x * y)) + 2 * (x * y) - y) by ring.
  assert (H1 : x * (x * y) == x * 1) by (apply Qmult_comp; [reflexivity | exact H]).
  lra.
Qed.

Lemma pair_sum_nonpos : forall x y : Q, 0 < y -> x * y == 1 ->
  (1 - x) + (1 - y) <= 0.
Proof.
  intros x y Hy H.
  assert (Hi := pair_sum_identity x y H).
  assert (H1 := Qsq_nonneg (x - 1)).
  assert (H2 : 0 <= (x - 1) * (x - 1) * y) by (apply Qmult_le_0_compat; lra).
  lra.
Qed.

Lemma pair_sum_zero_iff : forall x y : Q, 0 < y -> x * y == 1 ->
  ((1 - x) + (1 - y) == 0 <-> x == 1).
Proof.
  intros x y Hy H.
  assert (Hi := pair_sum_identity x y H).
  split; intro Hz.
  - assert (Hs : (x - 1) * (x - 1) * y == 0) by lra.
    destruct (Qmult_integral _ _ Hs) as [Hsq | Hy0]; [| lra].
    destruct (Qmult_integral _ _ Hsq) as [Ha | Ha]; lra.
  - assert (Hy1 : 1 * y == 1).
    { transitivity (x * y); [apply Qmult_comp; [symmetry; exact Hz | reflexivity] | exact H]. }
    lra.
Qed.

(* ================================================================== *)
(*  Part IV: the contribution of a symmetric pair                      *)
(* ================================================================== *)

Lemma li_pair_powers : forall n beta gamma,
  0 < beta -> beta < 1 ->
  Qpow (li_modulus_sq beta gamma) n * Qpow (li_modulus_sq (1 - beta) gamma) n == 1.
Proof.
  intros n beta gamma H0 H1. apply Qpow_inverse_pair.
  transitivity (li_modulus_sq (1 - beta) gamma * li_modulus_sq beta gamma);
    [ring | apply li_modulus_sq_reflect; assumption].
Qed.

Lemma li_pair_power_pos : forall n beta gamma,
  0 < beta -> beta < 1 -> 0 < Qpow (li_modulus_sq (1 - beta) gamma) n.
Proof.
  intros n beta gamma H0 H1. apply Qpow_pos_loc. apply li_modulus_sq_pos; lra.
Qed.

(** The contribution of a symmetric pair is never positive. *)
Theorem li_pair_contribution_nonpos : forall n beta gamma,
  0 < beta -> beta < 1 ->
  li_contribution_bound n beta gamma + li_contribution_bound n (1 - beta) gamma <= 0.
Proof.
  intros n beta gamma H0 H1. unfold li_contribution_bound.
  exact (pair_sum_nonpos _ _ (li_pair_power_pos n beta gamma H0 H1)
                             (li_pair_powers n beta gamma H0 H1)).
Qed.

(** It is zero exactly on the line (exponent >= 1). *)
Theorem li_pair_contribution_zero_iff : forall n beta gamma,
  0 < beta -> beta < 1 ->
  (li_contribution_bound (S n) beta gamma +
   li_contribution_bound (S n) (1 - beta) gamma == 0
   <-> beta == 1 # 2).
Proof.
  intros n beta gamma H0 H1. unfold li_contribution_bound.
  assert (Hm : 0 < li_modulus_sq beta gamma) by (apply li_modulus_sq_pos; assumption).
  assert (Hy := li_pair_power_pos (S n) beta gamma H0 H1).
  assert (Hxy := li_pair_powers (S n) beta gamma H0 H1).
  assert (Hline := li_modulus_sq_eq_1_iff beta gamma (li_den_pos beta gamma H0)).
  assert (Hsum := pair_sum_zero_iff _ _ Hy Hxy).
  split; intro H.
  - apply (proj1 Hline).
    apply (Qpow_eq_1_base (li_modulus_sq beta gamma) n Hm).
    exact (proj1 Hsum H).
  - apply (proj2 Hsum).
    apply Qpow_of_one. exact (proj2 Hline H).
Qed.

(* ================================================================== *)
(*  Part V: the model criterion for a symmetric pair                   *)
(* ================================================================== *)

Lemma li_process_pair : forall n beta gamma,
  li_process n [(beta, gamma); (1 - beta, gamma)] ==
  li_contribution_bound n beta gamma + li_contribution_bound n (1 - beta) gamma.
Proof.
  intros n beta gamma. unfold li_process. cbn [fold_left fst snd]. lra.
Qed.

(** The Li value of a symmetric pair is non-negative exactly on the line. *)
Theorem li_pair_criterion : forall n beta gamma,
  0 < beta -> beta < 1 ->
  (0 <= li_process (S n) [(beta, gamma); (1 - beta, gamma)] <-> beta == 1 # 2).
Proof.
  intros n beta gamma H0 H1.
  assert (Hp := li_process_pair (S n) beta gamma).
  assert (Hle := li_pair_contribution_nonpos (S n) beta gamma H0 H1).
  assert (Hz := li_pair_contribution_zero_iff n beta gamma H0 H1).
  split; intro H.
  - apply (proj1 Hz). lra.
  - assert (Hs := proj2 Hz H). lra.
Qed.

(** Off the line the Li value of a symmetric pair is negative at every n >= 1. *)
Corollary li_pair_off_line_negative : forall n beta gamma,
  0 < beta -> beta < 1 -> ~ beta == 1 # 2 ->
  li_process (S n) [(beta, gamma); (1 - beta, gamma)] < 0.
Proof.
  intros n beta gamma H0 H1 Hne.
  destruct (Qlt_le_dec (li_process (S n) [(beta, gamma); (1 - beta, gamma)]) 0)
    as [Hlt | Hge]; [exact Hlt | exfalso].
  apply Hne. exact (proj1 (li_pair_criterion n beta gamma H0 H1) Hge).
Qed.

(** The same with the quantifier over all n >= 1. *)
Corollary li_pair_criterion_all : forall beta gamma,
  0 < beta -> beta < 1 ->
  ((forall n, (1 <= n)%nat -> 0 <= li_process n [(beta, gamma); (1 - beta, gamma)])
   <-> beta == 1 # 2).
Proof.
  intros beta gamma H0 H1. split.
  - intro H. apply (proj1 (li_pair_criterion 0 beta gamma H0 H1)). apply H. lia.
  - intros Hb n Hn. destruct n as [|n]; [lia |].
    exact (proj2 (li_pair_criterion n beta gamma H0 H1) Hb).
Qed.

(* ================================================================== *)
(*  Part VI: symmetric lists                                           *)
(* ================================================================== *)

(** Every point together with its reflection. *)
Definition sym_pairs (l : list (Q * Q)) : list (Q * Q) :=
  flat_map (fun bg => [(fst bg, snd bg); (1 - fst bg, snd bg)]) l.

Definition in_strip_pt (bg : Q * Q) : Prop := 0 < fst bg /\ fst bg < 1.
Definition on_line_pt (bg : Q * Q) : Prop := fst bg == 1 # 2.

Lemma li_fold_shift : forall n zeros init,
  fold_left (fun acc bg => acc + li_contribution_bound n (fst bg) (snd bg)) zeros init
  == init + li_process n zeros.
Proof.
  intros n zeros. unfold li_process.
  induction zeros as [|z zs IH]; intro init; cbn [fold_left].
  - ring.
  - rewrite (IH (init + li_contribution_bound n (fst z) (snd z))).
    rewrite (IH (0 + li_contribution_bound n (fst z) (snd z))). ring.
Qed.

Lemma li_process_cons : forall n z zs,
  li_process n (z :: zs) ==
  li_contribution_bound n (fst z) (snd z) + li_process n zs.
Proof.
  intros n z zs. unfold li_process at 1. cbn [fold_left].
  rewrite li_fold_shift. ring.
Qed.

Lemma li_process_sym_nil : forall n, li_process n (sym_pairs []) == 0.
Proof. intro n. unfold sym_pairs. cbn [flat_map]. apply li_process_nil. Qed.

Lemma li_process_sym_cons : forall n bg l,
  li_process n (sym_pairs (bg :: l)) ==
  (li_contribution_bound n (fst bg) (snd bg) +
   li_contribution_bound n (1 - fst bg) (snd bg)) + li_process n (sym_pairs l).
Proof.
  intros n bg l. unfold sym_pairs. cbn [flat_map app].
  rewrite !li_process_cons. cbn [fst snd]. ring.
Qed.

(** The Li value of a symmetric list is never positive. *)
Theorem li_process_sym_nonpos : forall n l,
  Forall in_strip_pt l -> li_process n (sym_pairs l) <= 0.
Proof.
  intros n l H. induction H as [|bg l Hbg Hall IH].
  - rewrite li_process_sym_nil. lra.
  - destruct Hbg as [H0 H1].
    assert (Hs := li_process_sym_cons n bg l).
    assert (Hc := li_pair_contribution_nonpos n (fst bg) (snd bg) H0 H1). lra.
Qed.

(** THE MODEL CRITERION, both directions: for a symmetric list of points of
    the strip the Li value at n >= 1 is non-negative exactly when every
    point lies on the line. *)
Theorem li_sym_criterion : forall n l,
  Forall in_strip_pt l ->
  (0 <= li_process (S n) (sym_pairs l) <-> Forall on_line_pt l).
Proof.
  intros n l H. induction H as [|bg l Hbg Hall IH].
  - split; intro Hx.
    + constructor.
    + rewrite li_process_sym_nil. lra.
  - destruct Hbg as [H0 H1].
    assert (Hc := li_pair_contribution_nonpos (S n) (fst bg) (snd bg) H0 H1).
    assert (Hz := li_pair_contribution_zero_iff n (fst bg) (snd bg) H0 H1).
    assert (Hr := li_process_sym_nonpos (S n) l Hall).
    assert (Hs := li_process_sym_cons (S n) bg l).
    split; intro Hx.
    + constructor.
      * unfold on_line_pt. apply (proj1 Hz). lra.
      * apply (proj1 IH). lra.
    + inversion Hx as [| x0 l0 Hb Hl]; subst.
      unfold on_line_pt in Hb.
      assert (Hpz := proj2 Hz Hb).
      assert (Hrz := proj2 IH Hl). lra.
Qed.

(** A symmetric list with a point off the line has a negative Li value at
    every n >= 1. *)
Corollary li_sym_off_line_negative : forall n l,
  Forall in_strip_pt l -> ~ Forall on_line_pt l ->
  li_process (S n) (sym_pairs l) < 0.
Proof.
  intros n l H Hne.
  destruct (Qlt_le_dec (li_process (S n) (sym_pairs l)) 0) as [Hlt | Hge];
    [exact Hlt | exfalso].
  apply Hne. exact (proj1 (li_sym_criterion n l H) Hge).
Qed.

(** The diagonal positivity of WeilPositivity.v on symmetric lists: it holds
    exactly when every point lies on the line. *)
Theorem psd_diagonal_sym_iff : forall l,
  Forall in_strip_pt l ->
  (psd_diagonal (sym_pairs l) <-> Forall on_line_pt l).
Proof.
  intros l H. unfold psd_diagonal. split.
  - intro Hp. apply (proj1 (li_sym_criterion 0 l H)). apply Hp. lia.
  - intros Hb n Hn. destruct n as [|n]; [lia |].
    exact (proj2 (li_sym_criterion n l H) Hb).
Qed.

(* ================================================================== *)
(*  Part VII: examples and summary                                     *)
(* ================================================================== *)

(** Off the line: beta = 1/4, gamma = 1. The moduli are 25/17 and 17/25. *)
Example li_modulus_quarter : li_modulus_sq (1 # 4) 1 == 25 # 17.
Proof. vm_compute. reflexivity. Qed.

Example li_pair_quarter :
  li_process 1 [(1 # 4, 1); (1 - (1 # 4), 1)] == - (64 # 425).
Proof. vm_compute. reflexivity. Qed.

(** On the line: beta = 1/2, gamma = 14. *)
Example li_pair_half :
  li_process 3 [(1 # 2, 14 # 1); (1 - (1 # 2), 14 # 1)] == 0.
Proof. vm_compute. reflexivity. Qed.

Theorem li_symmetric_summary :
  (* the reflection inverts the modulus *)
  (forall beta gamma, 0 < beta -> beta < 1 ->
     li_modulus_sq (1 - beta) gamma * li_modulus_sq beta gamma == 1) /\
  (* the modulus is 1 exactly on the line *)
  (forall beta gamma, 0 < beta ->
     (li_modulus_sq beta gamma == 1 <-> beta == 1 # 2)) /\
  (* the criterion for a symmetric pair *)
  (forall n beta gamma, 0 < beta -> beta < 1 ->
     (0 <= li_process (S n) [(beta, gamma); (1 - beta, gamma)] <-> beta == 1 # 2)) /\
  (* the criterion for a symmetric list *)
  (forall n l, Forall in_strip_pt l ->
     (0 <= li_process (S n) (sym_pairs l) <-> Forall on_line_pt l)).
Proof.
  split; [| split; [| split]].
  - exact li_modulus_sq_reflect.
  - intros beta gamma H0.
    exact (li_modulus_sq_eq_1_iff beta gamma (li_den_pos beta gamma H0)).
  - exact li_pair_criterion.
  - exact li_sym_criterion.
Qed.
