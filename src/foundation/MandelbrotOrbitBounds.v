(** * MandelbrotOrbitBounds.v — Late escape and one horizon of observation as ToS System

    A small check of what a finite observation of an orbit can certify.  For the
    iteration z -> z*z + c from zero, whatever number of steps is chosen for the
    observation, there is a rational parameter whose orbit stays inside the
    circle of radius 2 up to that step and leaves it later.  A repeated value,
    in contrast, settles all later steps.  A separate module compares two
    notions of sameness of dynamics.

    Elements: rational parameters [param N] = 1/4 + [gap N], where [gap N] is
              1/(2*4^N); iterates [mandelbrot_iter]; numbers of steps; in the
              second module two systems on the booleans and their identity
              operators.
    Roles:    the horizon [N] — to bound the observation; [param] — to give, for
              a horizon, a parameter that escapes later; [escaped] — to test the
              radius at one step; [repeats] — to certify all later steps by one
              equality; [Conjugate], [IsoConjugate] — to test sameness by values
              and by values with relations.
    Rules:    the next iterate is the square of the present one plus the
              parameter; escape means that the squared modulus exceeds 4; every
              step raises the real coordinate by at least [gap N]; equal iterates
              have equal successors.
    Status:   a small check of the radius test, not a study of the Mandelbrot
              set.  Proved: no single horizon certifies non-escape for all
              rational parameters ([no_uniform_escape_horizon]); a repeat at one
              step is a repeat at all later steps ([repeat_iff]); conjugacy by
              values need not be an isomorphism conjugacy
              ([conjugate_without_iso]).
    STATUS: 17 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: to separate what a finite stretch of an orbit shows from what it
      guarantees for the later steps.
    Rules (they stand before the roles and the elements):
      - up to step [N] the iterate stays below 1/2, so inside the radius
        ([short_orbit], [no_early_escape]);
      - a positive lower bound on every increment carries the coordinate beyond
        any bound ([gains_unbounded], [beyond_any_bound]);
      - the horizon is chosen before the parameter: every horizon has a parameter
        of its own.
    Roles (the functions the rules call for): bounding the observation,
      answering it with a parameter, testing the radius, certifying by a repeat.
    Elements (selected for the roles): the sequence [gap], each term a quarter of
      the preceding one; the parameters -1, -2, i and 1 for the examples.
    P4 diagnostic (could it be otherwise? — answered by examples):
      - for a fixed parameter an exact repeat does settle the later steps
        ([three_periodic_tails]);
      - for the parameter 1 the escape comes at step 3 and not earlier
        ([first_escape_pos1]).
    Boundaries:
      1. The statement concerns the radius test only.  About deciding membership
         in the Mandelbrot set the file says nothing.
      2. The parameter depends on the horizon.  For one fixed parameter no bound
         on the step of escape is given.
      3. [repeat_dec] decides a repeat for a given pair of numbers; it does not
         search for one.  A repeat after [k] steps need not have least period
         [k].
      4. Values are exact pairs of rationals compared by [c_eq].
      5. [ConjugacyBoundary] does not use the iteration.  It shows that the
         implication from [IsoConjugate] to [Conjugate] of [ERRTierIIResidue] has
         no converse.
*)


From Stdlib Require Import ZArith QArith Qpower Lqa Lia.
From ToS.foundation Require Import MandelbrotERR.

(* ================================================================== *)
(** ** 1. Late escape                                                  *)
(* ================================================================== *)

(** Module [OrbitBounds]: one horizon of observation against all rational
    parameters, then the certificate given by a repeat. *)
Module OrbitBounds.
Open Scope Q_scope.

(** The gap for a horizon [N]: 1/2 divided by 4 to the power [N].  The parameter
    is 1/4 + [gap N] on the real axis. *)
Fixpoint gap (N : nat) : Q :=
  match N with
  | O => 1#2
  | S k => (1#4) * gap k
  end.

Lemma gap_range n : 0 < gap n /\ gap n <= (1#2).
Proof.
  induction n as [|n IH].
  - change (0 < (1#2) /\ (1#2) <= (1#2)). split; lra.
  - change (0 < (1#4) * gap n /\ (1#4) * gap n <= (1#2)). split; lra.
Qed.

Lemma gap_decreases n N : (n <= N)%nat -> gap N <= gap n.
Proof.
  intro H. induction H as [|m _ IH].
  - apply Qle_refl.
  - pose proof (gap_range m). change ((1#4) * gap m <= gap n). lra.
Qed.

(** A sequence that starts from a value not below zero and gains at least
    [gap N] at every step goes beyond any bound.  Four gains of one scale make
    one gain of the scale before it. *)
Lemma gains_unbounded N : forall (a : nat -> Q) (B : Q),
  0 <= a O -> (forall n, a n + gap N <= a (S n)) ->
  (exists k : nat, B < a k).
Proof.
  induction N as [|N IH]; intros a B H0 H.
  - change (forall n, a n + (1#2) <= a (S n)) in H.
    destruct (Qarchimedean (2*B)) as [p Hp].
    assert (Hlower : forall n : nat, inject_Z (Z.of_nat n) <= 2 * a n).
    { induction n as [|n IHn].
      - change (0 <= 2 * a O). lra.
      - rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus.
        change (inject_Z (Z.of_nat n) + 1 <= 2 * a (S n)).
        specialize (H n). lra. }
    exists (Pos.to_nat p). specialize (Hlower (Pos.to_nat p)).
    rewrite positive_nat_Z in Hlower. change (2 * B < inject_Z (Z.pos p)) in Hp. lra.
  - apply (IH (fun n => a (4*n)%nat) B) in H0.
    + destruct H0 as [k Hk]. exists (4*k)%nat. exact Hk.
    + intro n. change (a (4*n)%nat + gap N <= a (4*S n)%nat).
      replace (4*S n)%nat with (S (S (S (S (4*n))))) by lia.
      change (forall k, a k + (1#4)*gap N <= a (S k)) in H.
      pose proof (H (4*n)%nat). pose proof (H (S (4*n))).
      pose proof (H (S (S (4*n)))). pose proof (H (S (S (S (4*n))))).
      lra.
Qed.

(** With the parameter 1/4 + [d] one step raises the value by at least [d]. *)
Lemma step_gain (x d : Q) : x + d <= x * x + ((1#4) + d).
Proof. pose proof (Qsqr_nonneg (x - (1#2))). lra. Qed.

(** With a margin [d] below one half and a parameter 1/4 + [e], where [e] is at
    most a quarter of [d], one step leaves at least a quarter of the margin. *)
Lemma step_upper (x d e : Q) :
  0 < d -> d <= (1#2) -> 0 < e -> e <= (1#4) * d ->
  0 <= x -> x <= (1#2) - d ->
  0 <= x * x + ((1#4) + e) /\ x * x + ((1#4) + e) <= (1#2) - (1#4) * d.
Proof.
  intros. assert (0 <= ((1#2) - d - x) * ((1#2) - d + x))
    by (apply Qmult_le_0_compat; lra).
  assert (0 <= d * ((1#2) - d)) by (apply Qmult_le_0_compat; lra).
  assert (0 <= x * x) by (apply Qmult_le_0_compat; lra).
  split; lra.
Qed.

(** The parameter for a horizon and the real coordinate of its iterates. *)
Definition param N : C := ((1#4) + gap N, 0).
Definition value (N n : nat) := fst (mandelbrot_iter (param N) n).

Lemma real_axis N n : snd (mandelbrot_iter (param N) n) == 0.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (value N n * snd (mandelbrot_iter (param N) n) +
          snd (mandelbrot_iter (param N) n) * value N n + 0 == 0).
  rewrite IH. ring.
Qed.

Lemma value_step N n :
  value N (S n) == value N n * value N n + ((1#4) + gap N).
Proof.
  change (value N n * value N n -
          snd (mandelbrot_iter (param N) n) * snd (mandelbrot_iter (param N) n) +
          ((1#4) + gap N) == value N n * value N n + ((1#4) + gap N)).
  rewrite real_axis. ring.
Qed.

Lemma radius_squared N n :
  mod_sq (mandelbrot_iter (param N) n) == value N n * value N n.
Proof.
  unfold mod_sq, value. rewrite real_axis. ring.
Qed.

(** Up to step [N] inclusive the real coordinate is still below one half. *)
Lemma short_orbit N n : (n <= N)%nat ->
  0 <= value N n /\ value N n <= (1#2) - gap n.
Proof.
  induction n as [|n IH]; intro Hn.
  - change (0 <= 0 /\ 0 <= (1#2) - (1#2)). split; lra.
  - destruct (IH (ltac:(lia))) as [Ha Hb].
    destruct (gap_range n) as [Hd Hh].
    rewrite value_step.
    exact (step_upper (value N n) (gap n) (gap N) Hd Hh
      (proj1 (gap_range N)) (gap_decreases (S n) N Hn) Ha Hb).
Qed.

(** Up to step [N] inclusive the orbit has not left the circle of radius 2. *)
Theorem no_early_escape N n : (n <= N)%nat ->
  ~ escaped (mandelbrot_iter (param N) n).
Proof.
  intro Hn. destruct (short_orbit N n Hn) as [Ha Hb].
  destruct (gap_range n).
  assert (0 <= (2 - value N n) * (2 + value N n))
    by (apply Qmult_le_0_compat; lra).
  unfold escaped. rewrite radius_squared. lra.
Qed.

(** The same orbit goes beyond any bound: every step raises the real coordinate
    by at least the positive [gap N]. *)
Theorem beyond_any_bound N (B : Q) :
  exists n : nat, B < value N n.
Proof.
  apply (gains_unbounded N (value N) B).
  - change (0 <= 0). lra.
  - intro n. rewrite value_step. apply step_gain.
Qed.

(** Escape can come later than any step chosen beforehand: for every [N] there
    is a rational parameter with no escape up to [N] and an escape after it. *)
Theorem no_uniform_escape_horizon (N : nat) :
  exists c : C,
    (forall n, (n <= N)%nat -> ~ escaped (mandelbrot_iter c n)) /\
    (exists k, (N < k)%nat /\ escaped (mandelbrot_iter c k)).
Proof.
  exists (param N). split; [exact (no_early_escape N)|].
  destruct (beyond_any_bound N 2) as [k Hk].
  assert (Hesc : escaped (mandelbrot_iter (param N) k)).
  { unfold escaped. rewrite radius_squared.
    assert (0 < (value N k - 2) * (value N k + 2))
      by (apply Qmult_lt_0_compat; lra). lra. }
  exists k. split; [|exact Hesc].
  destruct (Nat.le_gt_cases k N) as [Hle | Hgt].
  - exfalso. exact (no_early_escape N k Hle Hesc).
  - exact Hgt.
Qed.

(* ================================================================== *)
(** ** 2. A repeat settles the later steps                             *)
(* ================================================================== *)

(** Equal iterates have equal successors. *)
Lemma equal_step c z w :
  c_eq z w -> c_eq (mandelbrot_step c z) (mandelbrot_step c w).
Proof.
  intros [Hx Hy]. unfold mandelbrot_step, c_add, c_sq, c_mul, c_eq.
  cbn [fst snd]. rewrite Hx, Hy. split; reflexivity.
Qed.

(** From step [m] on every value comes back after [k] steps; [k] need not be the
    least such number. *)
Definition repeats (c : C) (m k : nat) : Prop :=
  forall t : nat, c_eq (mandelbrot_iter c (t + (m + k))%nat)
                       (mandelbrot_iter c (t + m)%nat).

(** One equality of iterates is enough for all later steps. *)
Theorem repeat_iff c m k :
  repeats c m k <-> c_eq (mandelbrot_iter c (m + k)%nat) (mandelbrot_iter c m).
Proof.
  split.
  - intro H. exact (H O).
  - intros H t. induction t as [|t IH].
    + exact H.
    + cbn [Nat.add mandelbrot_iter]. apply equal_step. exact IH.
Qed.

(** For given [m] and [k] the repeat is decided by comparing two iterates. *)
Definition repeat_dec c m k : {repeats c m k} + {~ repeats c m k}.
Proof.
  destruct (Qeq_dec (fst (mandelbrot_iter c (m+k)%nat))
                    (fst (mandelbrot_iter c m))) as [Hr|Hr].
  - destruct (Qeq_dec (snd (mandelbrot_iter c (m+k)%nat))
                      (snd (mandelbrot_iter c m))) as [Hi|Hi].
    + left. apply repeat_iff. split; assumption.
    + right. intro H. apply Hi. exact (proj2 (proj1 (repeat_iff c m k) H)).
  - right. intro H. apply Hr. exact (proj1 (proj1 (repeat_iff c m k) H)).
Defined.

(** Three examples: -1 repeats from step 0 after 2 steps, -2 from step 2 after
    1 step, i from step 2 after 2 steps. *)
Theorem three_periodic_tails :
  repeats c_neg1 0 2 /\ repeats c_neg2 2 1 /\ repeats c_i 2 2.
Proof.
  split.
  - apply repeat_iff. exact orbit_neg1_at_2.
  - split.
    + apply repeat_iff. unfold c_eq. split; vm_compute; reflexivity.
    + apply repeat_iff. exact (proj1 c_i_pre_period_2).
Qed.

(** For the parameter 1 the orbit is outside the radius at step 3 and at no step
    before it. *)
Theorem first_escape_pos1 :
  (forall n, (n < 3)%nat -> ~ escaped (mandelbrot_iter c_pos1 n)) /\
  escaped (mandelbrot_iter c_pos1 3).
Proof.
  split.
  - intros [|[|[|n]]] H; [| | |lia]; unfold escaped; vm_compute; discriminate.
  - unfold escaped. vm_compute. reflexivity.
Qed.

End OrbitBounds.

(* ================================================================== *)
(** ** 3. Conjugacy by values without an isomorphism                   *)
(* ================================================================== *)

From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS.foundation Require Import ERRComposition ERRQuotient ERRIso ERRDynamics
  ERRDynamicsConjugacy ERRTierIIResidue.

(** Module [ConjugacyBoundary]: an independent check.  [IsoConjugate] implies
    [Conjugate] ([ERRTierIIResidue]); two identity operators show that the
    converse fails. *)
Module ConjugacyBoundary.

Definition full := fs_quotient SDisc Efull Efull_congruence.

(** The identity on the booleans with equality and the identity on the booleans
    with every pair related are conjugate by values, and no isomorphism of the
    two systems conjugates them. *)
Theorem conjugate_without_iso :
  Conjugate (err_id SDisc) (err_id full) /\
  ~ IsoConjugate (err_id SDisc) (err_id full).
Proof.
  split.
  - exists (fun x => x), (fun x => x). repeat split; reflexivity.
  - intros [u [[v [Hvu _]] _]].
    pose proof (err_pres v (err_map u true) (err_map u false) I) as Heq.
    change (err_map v (err_map u true) = err_map v (err_map u false)) in Heq.
    assert (Ht : err_map v (err_map u true) = true) by exact (Hvu true).
    assert (Hf : err_map v (err_map u false) = false) by exact (Hvu false).
    rewrite Ht, Hf in Heq. discriminate.
Qed.

End ConjugacyBoundary.
