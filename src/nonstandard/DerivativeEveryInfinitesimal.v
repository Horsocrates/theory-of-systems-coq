(** * DerivativeEveryInfinitesimal.v — the derivative is one shadow along every infinitely small step

    Elements: a function f : Q -> Q; steps h : nat -> Q, infinitely small and nowhere zero
    Roles:    the quotient (f(x+h) - f(x))/h; the derivative = the one shadow of this quotient along ALL
              such steps
    Rules:    one step is not enough: along 1/(n+1) the modulus has the quotient 1 at zero, along -1/(n+1)
              the quotient -1; for polynomials the shadow is one along every step
    P4:       the epsilon-delta derivative gives the shadow along every step without any premise.  The way
              back collects the steps into one: a step is found by search over the rational numbers, so no
              choice is used; the question "are there bad steps as small as one likes" costs at most
              LPO_omega.

    STATUS: 20 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa ZArith Lia Arith Bool List Cantor ConstructiveEpsilon.
Import ListNotations.
From ToS Require Import SeriesConvergence Differentiation.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import nonstandard.GermInfinitesimal.
From ToS Require nonstandard.StandardPart.
Open Scope Q_scope.

(** An infinitely small step, different from zero at every stage. *)
Definition step (h : GProc) : Prop := g_infinitesimal h /\ forall n, ~ h n == 0.

Definition quotient (f : Q -> Q) (x : Q) (h : GProc) : GProc := fun n => (f (x + h n) - f x) / h n.

(** The derivative in the language of infinitely small steps. *)
Definition one_shadow (f : Q -> Q) (x L : Q) : Prop :=
  forall h, step h -> StandardPart.converges (quotient f x h) L.

Lemma Qabs_pos_of_nonzero : forall q, ~ q == 0 -> 0 < Qabs q.
Proof.
  intros q H. destruct (Qlt_le_dec 0 (Qabs q)) as [P | P]; [ exact P | ]. exfalso. apply H.
  pose proof (Qle_Qabs q). pose proof (Qle_Qabs (- q)). rewrite Qabs_opp in *. lra.
Qed.

Lemma nonzero_of_Qabs_pos : forall q, 0 < Qabs q -> ~ q == 0.
Proof. intros q H E. rewrite (Qabs_wd _ _ E) in H. rewrite Qabs_pos in H; lra. Qed.

Lemma quotient_error : forall a L h, ~ h == 0 -> Qabs (a / h - L) * Qabs h == Qabs (a - L * h).
Proof. intros a L h H. rewrite <- Qabs_Qmult. apply Qabs_wd. field. exact H. Qed.

(* ================================================================== *)
(** ** 1. From the derivative to every step                             *)
(* ================================================================== *)

(** ★ The derivative gives the same shadow along every infinitely small step. *)
Theorem derivative_is_the_shadow_along_every_step : forall f x L, has_derivative f x L -> one_shadow f x L.
Proof.
  intros f x L D h [I NZ] eps Heps. destruct (D eps Heps) as [d [Hd K]]. destruct (I d Hd) as [N HN].
  exists N. intros n Hn. apply Qabs_Qlt_condition. unfold quotient.
  pose proof (Qabs_pos_of_nonzero _ (NZ n)) as P. specialize (K (h n) P (HN n Hn)).
  rewrite <- (quotient_error _ _ _ (NZ n)) in K. apply (Qmult_lt_r _ _ (Qabs (h n)) P). exact K.
Qed.

Lemma delta_positive : forall n, 0 < delta n.
Proof. intro n. unfold delta. apply Qinv_lt_0_compat. apply Qsn_pos. Qed.

Lemma delta_step : step delta.
Proof. split; [ exact delta_infinitesimal | intros n E; pose proof (delta_positive n); lra ]. Qed.

Lemma minus_delta_step : step (fun n => - delta n).
Proof.
  split.
  - intros eps Heps. destruct (delta_infinitesimal eps Heps) as [N HN]. exists N. intros n Hn. rewrite Qabs_opp. exact (HN n Hn).
  - intros n E. pose proof (delta_positive n). lra.
Qed.

(** The one shadow is unique: two derivatives of one function at one point are equal. *)
Theorem the_one_shadow_is_unique : forall f x L M, one_shadow f x L -> one_shadow f x M -> L == M.
Proof.
  intros f x L M H K. exact (StandardPart.shadow_unique _ _ _ (H delta delta_step) (K delta delta_step)).
Qed.

(* ================================================================== *)
(** ** 2. One step is not enough                                        *)
(* ================================================================== *)

(** The modulus at zero: 1 along the positive step, -1 along the negative one, and no derivative. *)
Theorem one_step_does_not_define_the_derivative :
  StandardPart.converges (quotient Qabs 0 delta) 1 /\
  StandardPart.converges (quotient Qabs 0 (fun n => - delta n)) (- (1)) /\
  ~ (exists L, one_shadow Qabs 0 L) /\ ~ (exists L, has_derivative Qabs 0 L).
Proof.
  assert (A : StandardPart.converges (quotient Qabs 0 delta) 1).
  { intros eps Heps. exists 0%nat. intros n _. apply Qabs_Qlt_condition. unfold quotient.
    pose proof (delta_positive n) as P. assert (E : (Qabs (0 + delta n) - Qabs 0) / delta n - 1 == 0).
    { rewrite (Qabs_wd (0 + delta n) (delta n)) by ring. rewrite (Qabs_pos (delta n)) by lra. rewrite (Qabs_pos 0) by lra.
      field. lra. }
    rewrite (Qabs_wd _ _ E). rewrite Qabs_pos; lra. }
  assert (B : StandardPart.converges (quotient Qabs 0 (fun n => - delta n)) (- (1))).
  { intros eps Heps. exists 0%nat. intros n _. apply Qabs_Qlt_condition. unfold quotient.
    pose proof (delta_positive n) as P. assert (E : (Qabs (0 + - delta n) - Qabs 0) / - delta n - - (1) == 0).
    { rewrite (Qabs_wd (0 + - delta n) (- delta n)) by ring. rewrite Qabs_opp, (Qabs_pos (delta n)) by lra.
      rewrite (Qabs_pos 0) by lra. field. lra. }
    rewrite (Qabs_wd _ _ E). rewrite Qabs_pos; lra. }
  assert (C : ~ (exists L, one_shadow Qabs 0 L)).
  { intros [L H]. pose proof (StandardPart.shadow_unique _ _ _ A (H _ delta_step)).
    pose proof (StandardPart.shadow_unique _ _ _ B (H _ minus_delta_step)). lra. }
  split; [ exact A | split; [ exact B | split; [ exact C | ] ] ].
  intros [L D]. apply C. exists L. exact (derivative_is_the_shadow_along_every_step _ _ _ D).
Qed.

(* ================================================================== *)
(** ** 3. Every polynomial                                              *)
(* ================================================================== *)

(** Coefficients from the constant term up. *)
Fixpoint poly (p : list Q) (x : Q) : Q := match p with [] => 0 | a :: p => a + x * poly p x end.

Fixpoint padd (p q : list Q) : list Q :=
  match p, q with [], _ => q | _, [] => p | a :: p, b :: q => (a + b) :: padd p q end.

(** (a + x p)' = p + x p'. *)
Fixpoint dpoly (p : list Q) : list Q := match p with [] => [] | _ :: p => padd p (0 :: dpoly p) end.

Lemma poly_padd : forall p q x, poly (padd p q) x == poly p x + poly q x.
Proof.
  induction p as [ | a p IH ]; intros [ | b q ] x; cbn [padd poly]; try ring. rewrite IH. ring.
Qed.

Theorem polynomial_has_a_derivative : forall p x, has_derivative (poly p) x (poly (dpoly p) x).
Proof.
  induction p as [ | a p IH ]; intro x; cbn [dpoly].
  - apply (has_derivative_ext (fun _ => 0)); [ intro w; reflexivity | apply deriv_const ].
  - apply (has_derivative_eq _ _ (0 + (1 * poly p x + x * poly (dpoly p) x))).
    + rewrite poly_padd. cbn [poly]. ring.
    + apply (has_derivative_ext (fun w => a + w * poly p w)); [ intro w; reflexivity | ].
      apply deriv_sum; [ apply deriv_const | ]. apply deriv_product; [ apply deriv_id | apply IH ].
Qed.

(** ★ Every polynomial has one shadow along every infinitely small step, and it is given by a polynomial. *)
Theorem polynomial_has_one_shadow : forall p x, one_shadow (poly p) x (poly (dpoly p) x).
Proof. intros p x. apply derivative_is_the_shadow_along_every_step. apply polynomial_has_a_derivative. Qed.

(** The powers: the shadow of the quotient of x^(n+1) is (n+1) x^n. *)
Theorem power_has_one_shadow : forall n x,
  one_shadow (fun w => Qpow w (S n)) x (inject_Z (Z.of_nat (S n)) * Qpow x n).
Proof. intros n x. apply derivative_is_the_shadow_along_every_step. apply deriv_power_succ. Qed.

(* ================================================================== *)
(** ** 4. The way back                                                  *)
(* ================================================================== *)

(** All written fractions in one list. *)
Definition fraction (n : nat) : Q :=
  let (a, b) := of_nat n in let (c, s) := of_nat a in Qmake (Z.of_nat c - Z.of_nat s) (Pos.of_succ_nat b).

Lemma fraction_surjective : forall q, exists n, fraction n = q.
Proof.
  intros [z p]. exists (to_nat (to_nat (Z.to_nat z, Z.to_nat (- z)), pred (Pos.to_nat p))).
  unfold fraction. rewrite !cancel_of_to. f_equal; [ lia | ]. apply Pos2Nat.inj. rewrite SuccNat2Pos.id_succ.
  pose proof (Pos2Nat.is_pos p). lia.
Qed.

Definition less (a b : Q) : bool := negb (Qle_bool b a).

Lemma less_iff : forall a b, less a b = true <-> a < b.
Proof.
  intros a b. unfold less. rewrite negb_true_iff. split; intro H.
  - apply Qnot_le_lt. intro K. apply Qle_bool_iff in K. congruence.
  - destruct (Qle_bool b a) eqn:E; [ | reflexivity ]. apply Qle_bool_iff in E. lra.
Qed.

Section Back.
  Variable f : Q -> Q.
  Variables x L eps : Q.

  (** "The step q is below 1/(k+1) and misses the accuracy eps." *)
  Definition bad (k : nat) (q : Q) : bool :=
    less 0 (Qabs q) && less (Qabs q) (delta k) && Qle_bool (eps * Qabs q) (Qabs (f (x + q) - f x - L * q)).

  Lemma bad_spec : forall k q, bad k q = true <->
    (0 < Qabs q /\ Qabs q < delta k /\ eps * Qabs q <= Qabs (f (x + q) - f x - L * q)).
  Proof. intros k q. unfold bad. rewrite !andb_true_iff, !less_iff, Qle_bool_iff. tauto. Qed.

  (** The first bad step in the list of fractions: found by search, no choice. *)
  Lemma a_bad_step_is_found : (forall k, exists q, bad k q = true) ->
    exists h : GProc, forall k, bad k (h k) = true.
  Proof.
    intro H.
    assert (S : forall k, {n | bad k (fraction n) = true}).
    { intro k. apply constructive_indefinite_ground_description_nat.
      - intro n. destruct (bad k (fraction n)); [ left; reflexivity | right; discriminate ].
      - destruct (H k) as [q Hq]. destruct (fraction_surjective q) as [n En]. exists n. rewrite En. exact Hq. }
    exists (fun k => fraction (proj1_sig (S k))). intro k. exact (proj2_sig (S k)).
  Qed.

  Lemma bad_steps_break_the_shadow : 0 < eps -> (forall k, exists q, bad k q = true) -> ~ one_shadow f x L.
  Proof.
    intros Heps H O. destruct (a_bad_step_is_found H) as [h Hh].
    assert (I : step h).
    { split.
      - intros e He. destruct (delta_infinitesimal e He) as [N HN]. exists N. intros n Hn.
        destruct (proj1 (bad_spec _ _) (Hh n)) as [_ [B _]]. specialize (HN n Hn).
        pose proof (Qle_Qabs (delta n)). lra.
      - intro n. destruct (proj1 (bad_spec _ _) (Hh n)) as [A _]. exact (nonzero_of_Qabs_pos _ A). }
    destruct (O h I eps Heps) as [N HN]. specialize (HN N (le_n N)). apply Qabs_Qlt_condition in HN.
    destruct (proj1 (bad_spec _ _) (Hh N)) as [A [_ C]]. unfold quotient in HN.
    rewrite <- (quotient_error _ _ _ (proj2 I N)) in C.
    apply (Qmult_lt_r _ _ (Qabs (h N)) A) in HN. lra.
  Qed.
End Back.

(** ★ One shadow along every step gives the epsilon-delta derivative; the premise is LPO_omega, and no
    choice is used. *)
Theorem one_shadow_gives_the_derivative : LPO_omega -> forall f x L, one_shadow f x L -> has_derivative f x L.
Proof.
  intros O f x L H eps Heps.
  destruct (O (fun k n => bad f x L eps k (fraction n))) as [[N HN] | HI].
  - exists (delta N). split; [ exact (delta_positive N) | ]. intros h P D.
    destruct (Qlt_le_dec (Qabs (f (x + h) - f x - L * h)) (eps * Qabs h)) as [K | K]; [ exact K | exfalso ].
    destruct (fraction_surjective h) as [n En]. apply (HN N (le_n N)). exists n. rewrite En.
    apply bad_spec. split; [ exact P | split; [ exact D | exact K ] ].
  - exfalso. apply (bad_steps_break_the_shadow f x L eps Heps); [ | exact H ]. intro k.
    destruct (HI k) as [j [Hj [n Hn]]]. exists (fraction n). apply bad_spec in Hn. destruct Hn as [A [B C]].
    apply bad_spec. split; [ exact A | split; [ | exact C ] ]. apply Qlt_le_trans with (delta j); [ exact B | ].
    unfold delta. apply Qle_shift_inv_l; [ apply Qsn_pos | ]. apply Qle_trans with (/ Qsn j * Qsn j).
    + rewrite !(Qmult_comm (/ Qsn j)). apply Qmult_le_compat_r; [ unfold Qsn; rewrite <- Zle_Qle; lia | ].
      apply Qlt_le_weak, Qinv_lt_0_compat, Qsn_pos.
    + rewrite Qmult_comm, Qmult_inv_r; [ apply Qle_refl | ]. pose proof (Qsn_pos j). lra.
Qed.

(** ★ CAPSTONE. *)
Theorem the_derivative_in_infinitesimals :
  (forall f x L, has_derivative f x L -> one_shadow f x L) /\
  (LPO_omega -> forall f x L, one_shadow f x L -> has_derivative f x L) /\
  (forall p x, one_shadow (poly p) x (poly (dpoly p) x)) /\
  (StandardPart.converges (quotient Qabs 0 delta) 1 /\ ~ (exists L, one_shadow Qabs 0 L)).
Proof.
  split; [ exact derivative_is_the_shadow_along_every_step | split; [ exact one_shadow_gives_the_derivative
    | split; [ exact polynomial_has_one_shadow | ] ] ].
  destruct one_step_does_not_define_the_derivative as [A [_ [C _]]]. split; assumption.
Qed.
