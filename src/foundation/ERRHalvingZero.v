(** * ERRHalvingZero.v — Halving, its limit and the meaning of zero as ToS System

    Small checks on one trajectory: start from a rational value and halve it at
    every step.  Three questions are kept apart: whether the values come closer
    than any tolerance, whether some step has the value zero, and which number
    the whole record gives.  Then the origin of the count is moved, and zero is
    read as an absence, over a list and against a point of reference.

    Elements: rational values of the trajectory; tolerances; records of numbers
              [CauchySeq]; origins (rational marks); finite lists of acts of
              distinction; onsets of two players as rational times.
    Roles:    [halve] — to give the next value; zero — to serve as the value the
              trajectory from one approaches, a role-limit of this trajectory;
              [orbit_record] — to record the whole trajectory as one number;
              [target] — to mark the same place after the origin is moved;
              [counts] and an origin — to fix what a zero is the absence of.
    Rules:    the next value is half of the present one; values are compared by
              [Qeq], records of numbers by [cauchy_equiv], written fractions by
              [reaches]; moving the origin subtracts one and the same mark from
              every value and from the place approached.
    Status:   small checks, not a theory of limits.  Proved: approach together
              with absence of arrival if and only if the start is not zero
              ([approach_without_arrival]); the record from one gives the number
              zero and never has the value zero
              ([one_represents_zero_without_hitting_it]); moving the origin keeps
              the remaining gap ([same_gap], [translated_limit]); zero of a count
              and zero of an offset ([count_zero_iff_no_member],
              [zero_offset_iff_same_position]).
    STATUS: 22 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: to say of what a zero is the absence, and what exactly a trajectory
      does not reach.
    Rules (they stand before the roles and the elements):
      - the question about steps names the start and the rule of the step;
      - the question about the number names the criterion of equality of records;
      - the question about a coordinate names the origin.
    Roles (the functions the rules call for): giving the next value, serving as
      the value approached, recording, marking the origin, counting.
    Elements (selected for the roles): the start 1; the two-step alternation
      [swing] for the converse check; the marks 0 and 1/2.
    P4 diagnostic (could it be otherwise? — answered by examples):
      - from the start 0 the value zero is there at every step
        ([halve_value_zero_iff]): zero is a role-limit of this trajectory, given
        its start and its rule;
      - a trajectory between two bounds need not approach anything
        ([bounded_without_convergence]);
      - the mark 0 can be put on any step already passed, and the gap to the
        place approached stays positive ([any_step_can_be_zero]).
    Boundaries:
      1. The estimate of convergence from one is already proved in
         [ERRDynamicsArrow] ([the_halving_orbit_tends_to_zero]).  Here it is
         joined with the formula for the value and with the absence of arrival
         from [ERRDynamicsGroupBasin].
      2. Values are compared by [Qeq].  [no_strict_tail] is about written
         fractions and holds for the start zero as well.
      3. The checks about zero concern two readings, a count over a given list
         and an offset from an origin.  They do not run through all models.
      4. A count of zero speaks of the list presented.  That the list is
         complete is not assumed and not proved.
      5. All values are rational; the limit in [tends] is a rational number.
*)


From Stdlib Require Import QArith Qabs Lqa Lia.
From ToS Require Import TheoryOfSystems_Core_ERR CauchyReal.
From ToS.foundation Require Import ERRComposition ERRDynamics RoleLimitSpecies
                                  ERRDynamicsArrow ERRDynamicsGroupBasin.
From ToS Require Import analysis.ElementByEquality.

(* ================================================================== *)
(** ** 1. Halving: approach, arrival, the number recorded              *)
(* ================================================================== *)

(** Module [Halving]: convergence of the values, arrival at a step, equality of
    records.  A two-step alternation checks the converse. *)
Module Halving.
Open Scope Q_scope.

(** The values come closer to [q] than any tolerance and stay so. *)
Definition tends (a : nat -> Q) (q : Q) : Prop :=
  forall eps : Q, 0 < eps ->
  exists N : nat, forall n : nat, (N <= n)%nat -> Qabs (a n - q) < eps.

(** From one: from some step on every value is less than the tolerance, and it
    is still positive. *)
Theorem halve_one_tail :
  forall eps : Q, 0 < eps ->
  exists N : nat, forall n : nat, (N <= n)%nat ->
    0 < evolve halve 1 n /\ evolve halve 1 n < eps.
Proof.
  intros eps Heps. destruct (the_halving_orbit_tends_to_zero eps Heps) as [N H].
  exists N. intros n Hn. split.
  - change (0 < trajectory halve 1 n). rewrite traj_halve. apply halfpow_pos.
  - exact (proj2 (H n Hn)).
Qed.

(** From any rational start the values tend to zero.  Scaling by |x|+1 covers
    zero, positive and negative starts. *)
Theorem halve_tends_to_zero (x : Q) : tends (evolve halve x) 0.
Proof.
  intros eps Heps. set (d := Qabs x + 1).
  assert (Hd : 0 < d) by (unfold d; pose proof (Qabs_nonneg x); lra).
  assert (Ht : 0 < eps / d).
  { apply Qmult_lt_0_compat; [exact Heps | apply Qinv_lt_0_compat; exact Hd]. }
  destruct (halve_one_tail _ Ht) as [N HN].
  exists N. intros n Hn. specialize (HN n Hn).
  change (0 < trajectory halve 1 n /\ trajectory halve 1 n < eps / d) in HN.
  rewrite traj_halve in HN. destruct HN as [Hp Hlt].
  rewrite evolve_halve_val.
  setoid_replace (halfpow n * x - 0) with (halfpow n * x) by ring.
  rewrite Qabs_Qmult, (Qabs_pos _ (Qlt_le_weak _ _ Hp)).
  apply Qle_lt_trans with (halfpow n * d).
  - rewrite (Qmult_comm (halfpow n) (Qabs x)), (Qmult_comm (halfpow n) d).
    apply Qmult_le_compat_r; [unfold d | ]; lra.
  - assert (Hcancel : eps / d * d == eps) by (field; lra).
    rewrite <- Hcancel at 1. apply (proj2 (Qmult_lt_r _ _ d Hd)). exact Hlt.
Qed.

(** The value at a step is zero if and only if the start is zero. *)
Theorem halve_value_zero_iff (x : Q) (n : nat) :
  evolve halve x n == 0 <-> x == 0.
Proof.
  split; [exact (halve_arrival_only_zero x n) |].
  intro H. rewrite evolve_halve_val, H. ring.
Qed.

(** Approach without arrival: the values tend to zero and no step has the value
    zero if and only if the start is not zero. *)
Theorem approach_without_arrival (x : Q) :
  (tends (evolve halve x) 0 /\ forall n, ~ (evolve halve x n == 0)) <-> ~ (x == 0).
Proof.
  split.
  - intros [_ H] Hx. apply (H O). exact Hx.
  - intro Hx. split; [apply halve_tends_to_zero |].
    intros n H. exact (Hx (halve_arrival_only_zero x n H)).
Qed.

(** [reaches] compares written fractions.  The written denominator grows at
    every step, from the start zero as well, so no written fraction is kept. *)
Theorem no_strict_tail (x q : Q) : ~ reaches halve x q.
Proof.
  intros [N H]. apply (halve_has_no_equilibrium_in_the_strict_sense q).
  pose proof (H (S N) ltac:(lia)) as Hnext.
  change (err_map halve (evolve halve x N) = q) in Hnext.
  rewrite (H N (le_n N)) in Hnext. exact Hnext.
Qed.

(** A trajectory with a rational limit is a record of a number. *)
Lemma tends_cauchy (a : nat -> Q) (q : Q) : tends a q -> is_cauchy a.
Proof.
  intros H eps Heps.
  destruct (H (eps * (1#2)) ltac:(lra)) as [N HN].
  exists N. intros m n Hm Hn.
  pose proof (HN m Hm) as Em. pose proof (HN n Hn) as En.
  apply Qabs_Qlt_condition in Em. apply Qabs_Qlt_condition in En.
  apply Qabs_Qlt_condition. lra.
Qed.

Definition orbit_record (x : Q) : CauchySeq :=
  mkCauchy _ (tends_cauchy _ _ (halve_tends_to_zero x)).

(** The record from one gives the number zero, has the value zero at no step and
    never stops.  Equality of numbers does not require arrival of the record. *)
Theorem one_represents_zero_without_hitting_it :
  cauchy_equiv (orbit_record 1) (cauchy_const 0) /\
  (forall n, ~ (cs_seq (orbit_record 1) n == 0)) /\
  number_element (orbit_record 1) /\ ~ stops (orbit_record 1).
Proof.
  split; [exact (halve_tends_to_zero 1) |].
  pose proof (proj1 halve_one_approaches_never_arrives) as Hneq.
  split; [exact Hneq |]. split.
  - exists 0. exact (halve_tends_to_zero 1).
  - intros [N H]. apply (Hneq N).
    apply (proj1 (the_only_equilibrium_of_halve_up_to_Qeq_is_zero _)).
    exact (H (S N) ltac:(lia)).
Qed.

(** The alternation 0, 1, 0, 1, ... stays between two bounds and is no record of
    a number. *)
Definition swing : InsideOperator SQ :=
  @mkERRMorphism L2 SQ SQ (fun q : Q => 1 - q) (fun _ _ _ => I).

Lemma swing_even_odd (k : nat) :
  evolve swing 0 (k * 2)%nat = 0 /\ evolve swing 0 (S (k * 2)) = 1.
Proof.
  assert (H : evolve swing 0 (k * 2)%nat = 0).
  { apply (periodic_closes SQ swing 0 2); split; [lia | reflexivity]. }
  split; [exact H |].
  change (1 - evolve swing 0 (k * 2)%nat = 1). rewrite H. reflexivity.
Qed.

Lemma swing_bounds (n : nat) : 0 <= evolve swing 0 n <= 1.
Proof.
  induction n as [|n IH].
  - change (0 <= 0 <= 1). lra.
  - change (0 <= 1 - evolve swing 0 n <= 1). lra.
Qed.

Lemma swing_not_cauchy : ~ is_cauchy (evolve swing 0).
Proof.
  intro H. destruct (H 1 ltac:(lra)) as [N HN].
  specialize (HN (S (N * 2)) (N * 2)%nat ltac:(lia) ltac:(lia)).
  destruct (swing_even_odd N) as [He Ho].
  rewrite Ho, He in HN. apply Qabs_Qlt_condition in HN. lra.
Qed.

(** Bounds on both sides do not give a limit. *)
Theorem bounded_without_convergence :
  bounded_orbit swing 0 (fun q => q) /\
  (forall n, 0 <= evolve swing 0 n <= 1) /\
  ~ (exists q : Q, tends (evolve swing 0) q).
Proof.
  split; [exists 1; intro n; exact (proj2 (swing_bounds n)) |].
  split; [exact swing_bounds |].
  intros [q Hq]. exact (swing_not_cauchy (tends_cauchy _ q Hq)).
Qed.

End Halving.

(* ================================================================== *)
(** ** 2. Moving the origin                                            *)
(* ================================================================== *)

From Stdlib Require Import QArith Qabs Lqa.
From ToS Require Import TheoryOfSystems_Core_ERR CauchyReal.
From ToS.foundation Require Import ERRComposition ERRDynamics ERRDynamicsArrow
                                  ERRDynamicsGroupBasin.
Import Halving.

(** Module [ZeroReference]: the trajectory from one is read with another origin.
    [marked a] gives the values after the origin is moved to [a], [target a] the
    place approached in the same coordinates, [toward] the rule of halving the
    way to a place. *)
Module ZeroReference.
Open Scope Q_scope.

Definition x (n : nat) : Q := evolve halve 1 n.
Definition marked (a : Q) (n : nat) := x n - a.
Definition target (a : Q) := 0 - a.
Definition toward (p y : Q) := p + (1#2) * (y - p).

(** Moving the origin keeps the remaining gap at every step. *)
Lemma same_gap (a : Q) (n : nat) : marked a n - target a == x n.
Proof. unfold marked, target. ring. Qed.

(** The same transition in the moved coordinates: half of the remaining way to
    the place approached. *)
Theorem translated_step (a : Q) (n : nat) :
  marked a (S n) == toward (target a) (marked a n).
Proof.
  assert (E : x (S n) == (1#2) * x n) by reflexivity.
  unfold marked, toward, target. rewrite E. ring.
Qed.

(** At every step the gap is positive, so no step stands at the place
    approached. *)
Theorem gap_positive (a : Q) (n : nat) : 0 < marked a n - target a.
Proof.
  rewrite same_gap. change (0 < trajectory halve 1 n).
  rewrite traj_halve. apply halfpow_pos.
Qed.

Theorem no_finite_hit (a : Q) (n : nat) : ~ (marked a n == target a).
Proof. pose proof (gap_positive a n). lra. Qed.

(** With any origin the marked values tend to the marked place. *)
Theorem translated_limit (a : Q) : tends (marked a) (target a).
Proof.
  intros eps Heps. destruct (halve_one_tail eps Heps) as [N H].
  exists N. intros n Hn. destruct (H n Hn) as [Hp Hlt].
  rewrite (Qabs_wd _ _ (same_gap a n)). unfold x.
  rewrite (Qabs_pos _ (Qlt_le_weak _ _ Hp)). exact Hlt.
Qed.

(** The origin can be put on any chosen step: the coordinate there is zero, and
    the place approached is still not reached.  Zero of a coordinate is the
    absence of an offset from the origin, not the end of the way. *)
Theorem any_step_can_be_zero (n : nat) :
  marked (x n) n == 0 /\ ~ (marked (x n) n == target (x n)).
Proof. split; [unfold marked; ring | apply no_finite_hit]. Qed.

(** An example in numbers: with the origin at the value of step 1 the values are
    1/2, 0, -1/4, and the place approached is at -1/2. *)
Example first_step_origin :
  marked (1#2) 0%nat == (1#2) /\ marked (1#2) 1%nat == 0 /\
  marked (1#2) 2%nat == -(1#4) /\ target (1#2) == -(1#2).
Proof. repeat split; reflexivity. Qed.

End ZeroReference.

(* ================================================================== *)
(** ** 3. Zero as an absence                                           *)
(* ================================================================== *)

From Stdlib Require Import List QArith Lqa.
From ToS.foundation Require Import Distinction CountingPresence.

(** Module [ZeroAbsence]: the list and the point of reference fix of what the
    zero is the absence.  Two readings are checked, not all models. *)
Module ZeroAbsence.

(** Zero of a count: no act stands in the given list.  Full observation is not
    assumed. *)
Theorem count_zero_iff_no_member (ds : list Distinction) :
  counts ds 0 <-> forall d, ~ In d ds.
Proof.
  rewrite zero_from_absence. split.
  - intros -> d. simpl. tauto.
  - intros H. destruct ds as [|d tail]; [reflexivity |].
    exfalso. apply (H d). left. reflexivity.
Qed.

Open Scope Q_scope.

(** Zero of an offset: the position coincides with the origin. *)
Theorem zero_offset_iff_same_position (position origin : Q) :
  position - origin == 0 <-> position == origin.
Proof. split; intros H; lra. Qed.

(** The gap between two players and the deviation from the agreed time answer
    different questions: the gap is zero if and only if the deviations are
    equal. *)
Theorem same_start_same_deviation (drum guitar cue : Q) :
  drum - guitar == 0 <-> drum - cue == guitar - cue.
Proof. split; intros H; lra. Qed.

(** Both enter late by the same delay: the gap is zero, neither deviation is. *)
Theorem shared_delay (cue delay : Q) (H : 0 < delay) :
  let drum := cue + delay in
  let guitar := cue + delay in
  drum - guitar == 0 /\ drum - cue == delay /\ guitar - cue == delay /\
  ~ (drum - cue == 0) /\ ~ (guitar - cue == 0).
Proof. cbv zeta. repeat split; lra. Qed.

End ZeroAbsence.
