(** * GermRing.v — the ring of germs as a ring, its three roles, and what the shadow gives back

    Elements: germs of processes nat -> Q modulo "equal from some stage on" (geq, GermInfinitesimal.v)
    Roles:    finite, infinitely large, infinitely small; a unit; a germ equal to a rational number
    Rules:    the ring laws hold germ by germ; the infinitely small germs are an ideal of the finite ones;
              the shadow forgets exactly an infinitely small difference
    P4:       the three roles do not exhaust the germs: a process that grows on the even stages and is zero
              on the odd ones is neither finite nor infinitely large.  "Invertible" and "equal to a rational
              number" are two different questions: all four combinations occur.  The shadow is a rational
              number, or a Cauchy process without a rational value, or there is none — three cases, not two.

    The numbers of Part IV are found here again: two Cauchy processes are equal as numbers exactly when
    their difference is an infinitely small germ (equal_numbers_iff_infinitesimal_difference).

    STATUS: 31 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa ZArith Lia Arith Bool Setoid Morphisms Ring.
From ToS Require Import CauchyReal RealField stdlib.RefinementSqrt Sqrt2Processes.
From ToS Require Import analysis.Sqrt2Irrational analysis.ElementByEquality.
From ToS Require Import nonstandard.GermInfinitesimal.
From ToS Require nonstandard.StandardPart.
Open Scope Q_scope.

(* ================================================================== *)
(** ** 1. The ring laws                                                 *)
(* ================================================================== *)

Definition gopp (x : GProc) : GProc := fun n => - x n.
Definition gsub (x y : GProc) : GProc := fun n => x n - y n.

Lemma pointwise_geq : forall x y : GProc, (forall n, x n == y n) -> geq x y.
Proof. intros x y H. exists 0%nat. intros n _. apply H. Qed.

Global Instance geq_equivalence : Equivalence geq.
Proof. split; [ exact geq_refl | exact geq_sym | exact geq_trans ]. Qed.

Global Instance gadd_proper : Proper (geq ==> geq ==> geq) gadd.
Proof. intros x x' Hx y y' Hy. apply gadd_geq; assumption. Qed.

Global Instance gmul_proper : Proper (geq ==> geq ==> geq) gmul.
Proof. intros x x' Hx y y' Hy. apply gmul_geq; assumption. Qed.

Global Instance gopp_proper : Proper (geq ==> geq) gopp.
Proof. intros x x' [N HN]. exists N. intros n Hn. unfold gopp. rewrite (HN n Hn). reflexivity. Qed.

(** The germs are a commutative ring with unit; the equality of the ring is the equality of germs. *)
Theorem germs_are_a_ring : ring_theory (gconst 0) (gconst 1) gadd gmul gsub gopp geq.
Proof.
  constructor; intros; apply pointwise_geq; intro n; unfold gadd, gmul, gsub, gopp, gconst; ring.
Qed.

(** The rational numbers stand in it: sums and products of constants are constants, and different numbers
    are different germs. *)
Theorem rationals_stand_in_the_ring : forall p q : Q,
  geq (gadd (gconst p) (gconst q)) (gconst (p + q)) /\
  geq (gmul (gconst p) (gconst q)) (gconst (p * q)) /\
  (geq (gconst p) (gconst q) <-> p == q).
Proof.
  intros p q. split; [ | split; [ | split ] ].
  - apply pointwise_geq. intro n. reflexivity.
  - apply pointwise_geq. intro n. reflexivity.
  - intros [N HN]. exact (HN N (le_n N)).
  - intro H. apply pointwise_geq. intro n. exact H.
Qed.

(* ================================================================== *)
(** ** 2. The finite germs and the ideal                                *)
(* ================================================================== *)

Lemma gconst_finite : forall q, g_finite (gconst q).
Proof. intro q. exists (Qabs q), 0%nat. intros n _. apply Qle_refl. Qed.

Lemma finite_add : forall x y, g_finite x -> g_finite y -> g_finite (gadd x y).
Proof.
  intros x y [B [N H]] [C [M K]]. exists (B + C), (Nat.max N M). intros n Hn. unfold gadd.
  specialize (H n ltac:(lia)). specialize (K n ltac:(lia)).
  eapply Qle_trans; [ apply Qabs_triangle | lra ].
Qed.

Lemma finite_opp : forall x, g_finite x -> g_finite (gopp x).
Proof. intros x [B [N H]]. exists B, N. intros n Hn. unfold gopp. rewrite Qabs_opp. exact (H n Hn). Qed.

Lemma finite_mul : forall x y, g_finite x -> g_finite y -> g_finite (gmul x y).
Proof.
  intros x y [B [N H]] [C [M K]]. exists (B * C), (Nat.max N M). intros n Hn. unfold gmul.
  specialize (H n ltac:(lia)). specialize (K n ltac:(lia)). rewrite Qabs_Qmult.
  pose proof (Qabs_nonneg (x n)). pose proof (Qabs_nonneg (y n)).
  apply Qle_trans with (B * Qabs (y n)).
  - apply Qmult_le_compat_r; assumption.
  - rewrite (Qmult_comm B (Qabs (y n))), (Qmult_comm B C). apply Qmult_le_compat_r; [ assumption | lra ].
Qed.

Lemma infinitesimal_is_finite : forall x, g_infinitesimal x -> g_finite x.
Proof.
  intros x H. destruct (H 1 ltac:(lra)) as [N HN]. exists 1, N. intros n Hn. apply Qlt_le_weak. exact (HN n Hn).
Qed.

Lemma infinitesimal_opp : forall x, g_infinitesimal x -> g_infinitesimal (gopp x).
Proof.
  intros x H eps Heps. destruct (H eps Heps) as [N HN]. exists N. intros n Hn. unfold gopp. rewrite Qabs_opp.
  exact (HN n Hn).
Qed.

Lemma infinitesimal_geq : forall x y, geq x y -> g_infinitesimal x -> g_infinitesimal y.
Proof.
  intros x y [N HN] H eps Heps. destruct (H eps Heps) as [M HM]. exists (Nat.max N M). intros n Hn.
  rewrite <- (Qabs_wd _ _ (HN n ltac:(lia))). apply HM. lia.
Qed.

(** The finite germs are a ring with unit, and the infinitely small germs are an ideal of it. *)
Theorem infinitesimals_are_an_ideal_of_the_finite_germs :
  ((forall q, g_finite (gconst q)) /\ (forall x y, g_finite x -> g_finite y -> g_finite (gadd x y)) /\
   (forall x, g_finite x -> g_finite (gopp x)) /\ (forall x y, g_finite x -> g_finite y -> g_finite (gmul x y))) /\
  ((forall x, g_infinitesimal x -> g_finite x) /\ g_infinitesimal (gconst 0) /\
   (forall x y, g_infinitesimal x -> g_infinitesimal y -> g_infinitesimal (gadd x y)) /\
   (forall x, g_infinitesimal x -> g_infinitesimal (gopp x)) /\
   (forall x y, g_finite x -> g_infinitesimal y -> g_infinitesimal (gmul x y))) /\
  ~ g_infinitesimal (gconst 1).
Proof.
  split; [ | split ].
  - split; [ exact gconst_finite | split; [ exact finite_add | split; [ exact finite_opp | exact finite_mul ] ] ].
  - split; [ exact infinitesimal_is_finite | split; [ | split; [ exact infinitesimal_add
      | split; [ exact infinitesimal_opp | exact finite_times_infinitesimal ] ] ] ].
    intros eps Heps. exists 0%nat. intros n _. unfold gconst. rewrite Qabs_pos; lra.
  - intro H. destruct (H 1 ltac:(lra)) as [N HN]. specialize (HN N (le_n N)). unfold gconst in HN.
    rewrite Qabs_pos in HN; lra.
Qed.

(** Without "finite" the ideal fails: the infinitely large germ turns an infinitely small one into 1. *)
Theorem infinitesimals_are_not_an_ideal_of_all_germs :
  g_infinitesimal delta /\ geq (gmul omega delta) (gconst 1) /\ ~ g_infinitesimal (gmul omega delta).
Proof.
  split; [ exact delta_infinitesimal | split; [ exact omega_delta_one | ] ].
  intro H. destruct infinitesimals_are_an_ideal_of_the_finite_germs as [_ [_ N]]. apply N.
  exact (infinitesimal_geq _ _ omega_delta_one H).
Qed.

(* ================================================================== *)
(** ** 3. Infinitely large, and the gap between the roles               *)
(* ================================================================== *)

Lemma infinite_is_not_finite : forall x, g_infinite x -> ~ g_finite x.
Proof.
  intros x H [B [N HN]]. destruct (H B) as [M HM]. specialize (HN (Nat.max N M) ltac:(lia)).
  specialize (HM (Nat.max N M) ltac:(lia)). lra.
Qed.

(** An infinitely large germ has an inverse, and the inverse is infinitely small. *)
Theorem an_infinite_germ_has_an_infinitesimal_inverse : forall x, g_infinite x ->
  geq (gmul x (fun n => / x n)) (gconst 1) /\ g_infinitesimal (fun n => / x n).
Proof.
  intros x H. assert (NZ : exists N, forall n, (N <= n)%nat -> ~ x n == 0).
  { destruct (H 0) as [N HN]. exists N. intros n Hn E. specialize (HN n Hn). rewrite (Qabs_wd _ _ E) in HN.
    rewrite Qabs_pos in HN; lra. }
  split.
  - destruct NZ as [N HN]. exists N. intros n Hn. unfold gmul, gconst. field. exact (HN n Hn).
  - intros eps Heps. destruct (H (/ eps)) as [M HM]. exists M. intros n Hn. specialize (HM n Hn).
    rewrite Qabs_Qinv. apply Qinv_lt_swap; [ exact Heps | | exact HM ].
    apply Qlt_trans with (/ eps); [ apply Qinv_lt_0_compat; exact Heps | exact HM ].
Qed.

(** ... and the inverse of an infinitely small germ that is not zero from some stage on is infinitely
    large. *)
Theorem the_inverse_of_an_infinitesimal_is_infinite : forall x, g_infinitesimal x ->
  (exists N, forall n, (N <= n)%nat -> ~ x n == 0) -> g_infinite (fun n => / x n).
Proof.
  intros x H [N HN] B.
  destruct (H (/ (Qabs B + 1))) as [M HM].
  { pose proof (Qabs_nonneg B). apply Qinv_lt_0_compat. lra. }
  exists (Nat.max N M). intros n Hn. specialize (HN n ltac:(lia)). specialize (HM n ltac:(lia)).
  rewrite Qabs_Qinv. pose proof (Qabs_nonneg B). pose proof (Qle_Qabs B).
  assert (P : 0 < Qabs (x n)).
  { destruct (Qlt_le_dec 0 (Qabs (x n))) as [L | L]; [ exact L | ].
    exfalso. apply HN. pose proof (Qabs_nonneg (x n)). assert (E : Qabs (x n) == 0) by lra.
    pose proof (Qle_Qabs (x n)). pose proof (Qle_Qabs (- x n)). rewrite Qabs_opp in *. lra. }
  apply Qle_lt_trans with (Qabs B + 1 - 1); [ lra | ].
  apply Qlt_trans with (Qabs B + 1); [ lra | ].
  rewrite <- (Qinv_involutive (Qabs B + 1)).
  apply (proj1 (Qinv_lt_contravar (Qabs (x n)) (/ (Qabs B + 1)) P
    ltac:(apply Qinv_lt_0_compat; lra))). exact HM.
Qed.

(** A process that grows on the even stages and returns to zero on the odd ones. *)
Definition jumps : GProc := gmul omega even_ind.

(** It is neither finite nor infinitely large: unbounded is not the same as infinitely large. *)
Theorem the_three_roles_do_not_exhaust_the_germs :
  ~ g_finite jumps /\ ~ g_infinite jumps /\ ~ g_infinitesimal jumps.
Proof.
  assert (NF : ~ g_finite jumps).
  { intros [B [N HN]]. destruct (omega_infinite B) as [M HM].
    specialize (HN (2 * Nat.max N M)%nat ltac:(lia)). specialize (HM (2 * Nat.max N M)%nat ltac:(lia)).
    unfold jumps, gmul, even_ind in HN. rewrite Nat.even_mul in HN. cbn [Nat.even orb] in HN.
    assert (E : omega (2 * Nat.max N M)%nat * 1 == omega (2 * Nat.max N M)%nat) by ring.
    rewrite (Qabs_wd _ _ E) in HN. lra. }
  split; [ exact NF | split ].
  - intro H. destruct (H 0) as [N HN]. specialize (HN (S (2 * N)) ltac:(lia)). unfold jumps, gmul, even_ind in HN.
    rewrite Nat.even_succ, <- Nat.negb_even, Nat.even_mul in HN. cbn [Nat.even orb negb] in HN.
    assert (E : omega (S (2 * N)) * 0 == 0) by ring.
    rewrite (Qabs_wd _ _ E) in HN. rewrite Qabs_pos in HN; lra.
  - intro H. exact (NF (infinitesimal_is_finite _ H)).
Qed.

(* ================================================================== *)
(** ** 4. Invertible, and equal to a rational number                    *)
(* ================================================================== *)

Definition unit_germ (x : GProc) : Prop := exists y, geq (gmul x y) (gconst 1).

(** The germ is a finitely given number: it equals one constant from some stage on. *)
Definition rational_germ (x : GProc) : Prop := exists q, geq x (gconst q).

Lemma delta_is_not_rational : ~ rational_germ delta.
Proof.
  intros [q [N HN]]. pose proof (HN N (le_n N)) as A. pose proof (HN (S N) ltac:(lia)) as B.
  unfold delta, gconst in A, B. assert (E : Qsn N == Qsn (S N)).
  { rewrite <- (Qinv_involutive (Qsn N)), <- (Qinv_involutive (Qsn (S N))), A, B. reflexivity. }
  unfold Qsn in E. rewrite inject_Z_injective in E. lia.
Qed.

Lemma even_ind_is_not_rational : ~ rational_germ even_ind.
Proof.
  intros [q [N HN]]. pose proof (HN (2 * N)%nat ltac:(lia)) as A. pose proof (HN (S (2 * N)) ltac:(lia)) as B.
  unfold even_ind, gconst in A, B. rewrite Nat.even_succ, <- Nat.negb_even in B.
  rewrite Nat.even_mul in A, B. cbn [Nat.even orb negb] in A, B. lra.
Qed.

Lemma even_ind_is_not_a_unit : ~ unit_germ even_ind.
Proof.
  intros [y [N HN]]. specialize (HN (S (2 * N)) ltac:(lia)). unfold gmul, even_ind, gconst in HN.
  rewrite Nat.even_succ, <- Nat.negb_even, Nat.even_mul in HN. cbn [Nat.even orb negb] in HN. lra.
Qed.

(** "Invertible" and "equal to a rational number" are independent: 1 is both, 0 is only the second, delta
    only the first, the indicator of the even stages neither. *)
Theorem invertible_and_finitely_given_are_two_questions :
  (unit_germ (gconst 1) /\ rational_germ (gconst 1)) /\
  (~ unit_germ (gconst 0) /\ rational_germ (gconst 0)) /\
  (unit_germ delta /\ ~ rational_germ delta) /\
  (~ unit_germ even_ind /\ ~ rational_germ even_ind).
Proof.
  split; [ | split; [ | split ] ].
  - split; [ exists (gconst 1); apply pointwise_geq; intro n; unfold gmul, gconst; ring | exists 1; reflexivity ].
  - split; [ | exists 0; reflexivity ].
    intros [y [N HN]]. specialize (HN N (le_n N)). unfold gmul, gconst in HN. lra.
  - split; [ | exact delta_is_not_rational ].
    exists omega. apply geq_trans with (gmul omega delta); [ | exact omega_delta_one ].
    apply pointwise_geq. intro n. unfold gmul. ring.
  - split; [ exact even_ind_is_not_a_unit | exact even_ind_is_not_rational ].
Qed.

(** Invertibility depends on the ring: among the finite germs delta has no inverse, among all germs it has.
    A finite germ has a finite inverse exactly when from some stage on it stays away from zero by a given
    rational distance. *)
Theorem invertibility_depends_on_the_ring :
  unit_germ delta /\ ~ (exists y, g_finite y /\ geq (gmul delta y) (gconst 1)) /\
  (forall x, (exists y, g_finite y /\ geq (gmul x y) (gconst 1)) <->
             (exists c N, 0 < c /\ forall n, (N <= n)%nat -> c <= Qabs (x n))).
Proof.
  split; [ exact (proj1 (proj1 (proj2 (proj2 invertible_and_finitely_given_are_two_questions)))) | split ].
  - intros [y [F E]]. destruct infinitesimals_are_an_ideal_of_the_finite_germs as [_ [_ N]]. apply N.
    apply (infinitesimal_geq (gmul y delta)).
    + apply geq_trans with (gmul delta y); [ apply pointwise_geq; intro n; unfold gmul; ring | exact E ].
    + apply finite_times_infinitesimal; [ exact F | exact delta_infinitesimal ].
  - intro x. split.
    + intros [y [[B [N H]] [M E]]]. exists (/ (Qabs B + 1)), (Nat.max N M). pose proof (Qabs_nonneg B) as P.
      split; [ apply Qinv_lt_0_compat; lra | ]. intros n Hn. specialize (H n ltac:(lia)). specialize (E n ltac:(lia)).
      unfold gmul, gconst in E. pose proof (Qle_Qabs B) as L.
      assert (K : Qabs (x n) * Qabs (y n) == 1) by (rewrite <- Qabs_Qmult, (Qabs_wd _ _ E); reflexivity).
      pose proof (Qabs_nonneg (x n)) as Px.
      assert (K2 : 1 <= Qabs (x n) * (Qabs B + 1)).
      { assert (K3 : Qabs (y n) * Qabs (x n) <= (Qabs B + 1) * Qabs (x n)) by (apply Qmult_le_compat_r; [ lra | exact Px ]).
        lra. }
      apply Qle_trans with (1 / (Qabs B + 1)); [ unfold Qdiv; rewrite Qmult_1_l; apply Qle_refl | ].
      apply Qle_shift_div_r; [ lra | exact K2 ].
    + intros [c [N [Hc H]]].
      assert (NZ : forall n, (N <= n)%nat -> ~ x n == 0).
      { intros n Hn E. specialize (H n Hn). rewrite (Qabs_wd _ _ E) in H. rewrite Qabs_pos in H; lra. }
      exists (fun n => / x n). split.
      * exists (/ c), N. intros n Hn. rewrite Qabs_Qinv. specialize (H n Hn).
        apply Qle_shift_inv_l; [ exact Hc | ]. assert (P : 0 < Qabs (x n)) by lra.
        apply Qle_trans with (/ Qabs (x n) * Qabs (x n)).
        -- rewrite !(Qmult_comm (/ Qabs (x n))). apply Qmult_le_compat_r; [ exact H | ].
           apply Qlt_le_weak, Qinv_lt_0_compat, P.
        -- rewrite Qmult_comm, Qmult_inv_r; [ apply Qle_refl | lra ].
      * exists N. intros n Hn. unfold gmul, gconst. apply Qmult_inv_r. exact (NZ n Hn).
Qed.

(* ================================================================== *)
(** ** 5. The shadow                                                    *)
(* ================================================================== *)

(** The shadow of a process is L exactly when the difference is infinitely small. *)
Theorem shadow_is_an_infinitesimal_difference : forall (x : GProc) (L : Q),
  StandardPart.converges x L <-> g_infinitesimal (gsub x (gconst L)).
Proof.
  intros x L. split; intros H eps Heps; destruct (H eps Heps) as [N HN]; exists N; intros n Hn;
    specialize (HN n Hn); unfold gsub, gconst in *.
  - apply Qabs_Qlt_condition. exact HN.
  - apply Qabs_Qlt_condition in HN. exact HN.
Qed.

(** The numbers of Part IV: two Cauchy processes are one number exactly when they differ by an infinitely
    small germ. *)
Theorem equal_numbers_iff_infinitesimal_difference : forall P R : CauchySeq,
  cauchy_equiv P R <-> g_infinitesimal (gsub (cs_seq P) (cs_seq R)).
Proof. intros P R. split; intros H eps Heps; exact (H eps Heps). Qed.

(** The shadow is a rational number exactly when the number given by the process is one. *)
Theorem shadow_is_rational_iff_number_is_an_element : forall P : CauchySeq,
  StandardPart.has_shadow (cs_seq P) <-> number_element P.
Proof.
  intro P. split.
  - intros [L H]. exists L. intros eps Heps. exact (proj1 (shadow_is_an_infinitesimal_difference _ _) H eps Heps).
  - intros [L H]. exists L. apply (proj2 (shadow_is_an_infinitesimal_difference _ _)).
    intros eps Heps. exact (H eps Heps).
Qed.

(** A process whose stages draw together and which has no rational shadow: its square is 2. *)
Theorem a_cauchy_process_without_a_rational_shadow :
  exists P : CauchySeq, cauchy_equiv (cauchy_mul P P) (cauchy_const 2) /\ ~ StandardPart.has_shadow (cs_seq P).
Proof.
  destruct square_root_of_two_exists as [P HP]. exists P. split; [ exact HP | ].
  intro H. apply (square_two_is_not_element P HP). apply shadow_is_rational_iff_number_is_an_element. exact H.
Qed.

(** Three cases of the shadow: a rational number; a Cauchy process, its own number, without a rational
    value; a bounded process with no shadow at all. *)
Theorem three_cases_of_the_shadow :
  (forall q, StandardPart.has_shadow (gconst q)) /\
  (exists P : CauchySeq, cauchy_equiv (cauchy_mul P P) (cauchy_const 2) /\ ~ StandardPart.has_shadow (cs_seq P)) /\
  (g_finite StandardPart.alt /\ ~ StandardPart.is_cauchy StandardPart.alt /\ ~ StandardPart.has_shadow StandardPart.alt).
Proof.
  split; [ | split ].
  - intro q. exists q. intros eps Heps. exists 0%nat. intros n _. unfold gconst. lra.
  - exact a_cauchy_process_without_a_rational_shadow.
  - split; [ | split; [ exact StandardPart.alt_not_cauchy | exact StandardPart.no_shadow_for_alt ] ].
    destruct StandardPart.alt_bounded as [B HB]. exists B, 0%nat. intros n _. apply Qabs_Qle_condition. exact (HB n).
Qed.

(** ★ CAPSTONE. *)
Theorem the_ring_of_germs :
  ring_theory (gconst 0) (gconst 1) gadd gmul gsub gopp geq /\
  (~ g_finite jumps /\ ~ g_infinite jumps) /\
  (unit_germ delta /\ ~ rational_germ delta /\ rational_germ (gconst 0) /\ ~ unit_germ (gconst 0)) /\
  (forall P R : CauchySeq, cauchy_equiv P R <-> g_infinitesimal (gsub (cs_seq P) (cs_seq R))).
Proof.
  destruct the_three_roles_do_not_exhaust_the_germs as [A [B _]].
  destruct invertible_and_finitely_given_are_two_questions as [_ [[C D] [[E F] _]]].
  split; [ exact germs_are_a_ring | split; [ split; assumption | split ] ].
  - split; [ exact E | split; [ exact F | split; [ exact D | exact C ] ] ].
  - exact equal_numbers_iff_infinitesimal_difference.
Qed.
