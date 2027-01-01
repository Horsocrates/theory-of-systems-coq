(** * ERRDynamicsArrow.v — deepening the dynamics (thread ②): a dynamics has TWO ARROWS, and its long
      run is a ROLE-LIMIT.

    ERRDynamics gave a system DYNAMICS (evolve / trajectory / equilibrium / collapse_irreversible).
    This file deepens it along the two axes named for the thread:

      ★ TWO ARROWS.  The STATE arrow is CONTINGENT: it may be reversible (flip, a period-2 involution)
        or irreversible (collapse, from ERRDynamics).  The TIME / STAGE arrow is the L5 arrow
        (foundation/L5_Arrow.v): it is irreversible UNCONDITIONALLY — even a periodic dynamics whose
        STATE returns (evolve flip x0 2 = x0) has a stage number that does not (arrow_never_returns:
        S K <> K).  The reading: recurrence is a fact about STATES, never about time.

      ★ RECURRENCE is the Element side.  A periodic orbit CLOSES: it returns at every multiple of its
        period (periodic_closes) — a finite cycle, the dynamical face of "returns <=> rational"
        (cf. CircleRotation.v, removed on 2027-01-01).

      ★ THE ATTRACTOR is a ROLE-LIMIT (the finitization boundary H1, RoleLimitSpecies.v).  The orbit's
        size at each finite stage is an actual rational; its long run is classified: BOUNDED ABOVE (the
        reading: an attractor regime, Species I — the halving orbit from 1) vs ESCAPE (Species II —
        double runs away).  The two regimes are mutually EXCLUSIVE (attractor_excludes_escape).

    ============================== E/R/R разбор ==============================
    Rules (the generative rule first):
      evolution rides an irreversible STAGE-arrow (L5) whether or not the state-step is invertible;
      RECURRENCE is a property of STATES (a periodic orbit closes), never of TIME; the orbit's long run
      is a ROLE-LIMIT — bounded above (the reading: attractor, Species I) or escaping (Species II).
    Roles (L4): flip / collapse (the two state-arrows — reversible vs not); arrow_forward (the
      time-arrow); periodic / periodic_closes (state recurrence); bounded_orbit / escaping_orbit
      (the role-limit regimes); attractor_excludes_escape (exclusivity).
    Elements (L1+P4): stages (nat); states; the size of a state (a rational at each finite stage —
      actual; the long-run limit never actual).
    P4 diagnostic (could it be otherwise?):
      the STATE could return (period 2 — flip) or collapse (collapse); but the STAGE could NOT return —
      arrow_never_returns: S K <> K by the definition (the reading: time, the L5 arrow).  The attractor
      is a role-limit: each finite size is actual (P4), boundedness is a claim over ALL stages.
    Honesty wall:
      discrete dynamics (not a continuous flow).  The EXHAUSTIVE "every orbit is bounded-or-escaping"
      is the L3 disjunction (RoleLimitSpecies.species_dichotomy) — deliberately NOT re-proved here, so
      this file stays 0-axiom; we prove the two sides INHABITED (concrete halve / double witnesses,
      reusing halfpow_regular / pow2_singular verbatim) and mutually EXCLUSIVE (regular_not_singular,
      constructive).  flip is a period-2 involution (the simplest reversible dynamics); the role-limit
      witnesses live on a ℚ-carrier system.  Ties ERRDynamics + L5_Arrow + RoleLimitSpecies.  0 axioms.

    STATUS: 19 Qed, 0 Admitted, 0 axioms (what the formulas hold: the closing note)
    Author: Horsocrates | Date: June 2026
*)

From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import foundation.ERRComposition.   (* ERRMorphism, mkERRMorphism, err_map *)
From ToS Require Import foundation.ERRDynamics.       (* InsideOperator, evolve, trajectory, reversible, SB, collapse, collapse_irreversible, evolve_compose *)
From ToS Require Import foundation.L5_Arrow.          (* arrow_forward, arrow_never_returns *)
From ToS Require Import RoleLimitSpecies.             (* RegularLimit, SingularLimit, regular_not_singular, halfpow, halfpow_regular, pow2, pow2_singular *)
From Stdlib Require Import QArith Lia.

Arguments fs_constitution {L}.
Arguments fs_domain {L}.
Arguments fs_relations {L}.
Arguments fs_functional {L}.
Arguments fs_element_level {L}.
Arguments fs_level_valid {L}.

(* ===================================================================== *)
(*  RECURRENCE — the Element side (a periodic orbit closes)               *)
(* ===================================================================== *)

(** A dynamics is PERIODIC at x0 with period p if it returns to x0 after p>0 steps. *)
Definition periodic {L} {Sys : FunctionalSystem L} (f : InsideOperator Sys)
  (x0 : get_Elements Sys) (p : nat) : Prop :=
  (0 < p)%nat /\ evolve f x0 p = x0.

(** ★★ A periodic orbit CLOSES: it returns to x0 at every multiple of its period — a finite cycle
    (the dynamical "returns <=> rational", the Element side). *)
Lemma periodic_closes : forall {L} (Sys : FunctionalSystem L) (f : InsideOperator Sys)
  (x0 : get_Elements Sys) (p : nat),
  periodic f x0 p -> forall k, trajectory f x0 (k * p) = x0.
Proof.
  intros L Sys f x0 p [Hp Hper] k. induction k as [|k IH].
  - reflexivity.
  - replace (S k * p)%nat with (p + k * p)%nat by lia.
    rewrite evolve_compose. rewrite IH. exact Hper.
Qed.

(* ===================================================================== *)
(*  THE STATE ARROW — reversible (flip) or irreversible (collapse)        *)
(* ===================================================================== *)

(** A REVERSIBLE dynamics on SB: flip = the boolean involution (negb). *)
Definition flip : InsideOperator SB :=
  @mkERRMorphism L2 SB SB negb (fun x y _ => I).

(** ★ flip is REVERSIBLE: it is its own two-sided inverse (negb is an involution). *)
Lemma flip_reversible : reversible flip.
Proof. exists flip. split; intro x; destruct x; reflexivity. Qed.

(** ★ flip has PERIOD 2: two steps return every state to itself. *)
Lemma flip_period2 : forall x0, evolve flip x0 2 = x0.
Proof. intro x0. unfold evolve. simpl. destruct x0; reflexivity. Qed.

(** ★ The flip orbit CLOSES at every even step (Element-side recurrence). *)
Lemma flip_orbit_closes : forall k, trajectory flip true (k * 2) = true.
Proof.
  intro k. apply (periodic_closes SB flip true 2).
  split; [ lia | apply flip_period2 ].
Qed.

(* ===================================================================== *)
(*  THE TWO ARROWS — the state may return, the stage number does not      *)
(* ===================================================================== *)

(** ★★★ The two arrows.  Even for the reversible, periodic flip, the STATE returns after 2 steps
    (evolve flip x0 2 = x0) while the stage number does not (arrow_never_returns): two facts side by
    side.  The reading: the irreversible time-arrow (L5) underlies every dynamics.  Recurrence is
    a fact about states, never about time. *)
Lemma state_recurs_time_does_not :
  (forall x0, evolve flip x0 2 = x0) /\ (forall K, arrow_forward K <> K).
Proof. split; [ exact flip_period2 | exact arrow_never_returns ]. Qed.

(* ===================================================================== *)
(*  THE LONG RUN AS A ROLE-LIMIT (H1): BOUNDED / ESCAPING — a ℚ-carrier   *)
(* ===================================================================== *)

Open Scope Q_scope.

(** A ℚ-carrier system (states = rationals; trivial constitution, full relation). *)
Definition SQ : FunctionalSystem L2.
Proof.
  refine {| fs_constitution := TrivialConstitution; fs_domain := Q;
            fs_relations := (fun _ _ => True); fs_functional := I;
            fs_element_level := fun _ => L1; fs_level_valid := fun _ => _ |}.
  exact L1_lt_L2.
Defined.

(** A CONTRACTING dynamics (halving) — 0 is its fixed point up to Qeq (see the end of the file). *)
Definition halve : InsideOperator SQ :=
  @mkERRMorphism L2 SQ SQ (fun q => (1#2) * q) (fun x y _ => I).

(** An EXPANDING dynamics (doubling) — it runs away. *)
Definition double : InsideOperator SQ :=
  @mkERRMorphism L2 SQ SQ (fun q => 2 * q) (fun x y _ => I).

(** An orbit is BOUNDED above (reading: attractor regime, Species I) / ESCAPING (Species II) by the
    long run of its size (here the size IS the state, a rational). *)
Definition bounded_orbit {L} {Sys : FunctionalSystem L} (f : InsideOperator Sys)
  (x0 : get_Elements Sys) (size : get_Elements Sys -> Q) : Prop :=
  RegularLimit (fun n => size (trajectory f x0 n)).

Definition escaping_orbit {L} {Sys : FunctionalSystem L} (f : InsideOperator Sys)
  (x0 : get_Elements Sys) (size : get_Elements Sys -> Q) : Prop :=
  SingularLimit (fun n => size (trajectory f x0 n)).

(** The halving trajectory from 1 IS the canonical Species-I sequence (1/2)^n. *)
Lemma traj_halve : forall n, trajectory halve 1 n = halfpow n.
Proof.
  induction n as [|k IH].
  - reflexivity.
  - change (trajectory halve 1 (S k)) with ((1#2) * trajectory halve 1 k).
    rewrite IH. reflexivity.
Qed.

(** The doubling trajectory from 1 IS the canonical Species-II sequence 2^n. *)
Lemma traj_double : forall n, trajectory double 1 n = pow2 n.
Proof.
  induction n as [|k IH].
  - reflexivity.
  - change (trajectory double 1 (S k)) with (2 * trajectory double 1 k).
    rewrite IH. reflexivity.
Qed.

(** ★★ The contracting orbit is BOUNDED above (Species I; the reading: an attractor). *)
Lemma halve_orbit_bounded : bounded_orbit halve 1 (fun q => q).
Proof.
  unfold bounded_orbit. cbv beta.
  destruct halfpow_regular as [M HM]. exists M. intro n.
  rewrite traj_halve. apply HM.
Qed.

(** ★★ The expanding orbit ESCAPES (Species II). *)
Lemma double_orbit_escapes : escaping_orbit double 1 (fun q => q).
Proof.
  unfold escaping_orbit. cbv beta. intro M.
  destruct (pow2_singular M) as [n Hn]. exists n.
  rewrite traj_double. exact Hn.
Qed.

(** ★★ The two regimes are mutually EXCLUSIVE: a bounded orbit cannot also escape (constructive —
    this side needs no L3; it is regular_not_singular at the orbit). *)
Lemma attractor_excludes_escape : forall {L} (Sys : FunctionalSystem L) (f : InsideOperator Sys)
  (x0 : get_Elements Sys) (size : get_Elements Sys -> Q),
  bounded_orbit f x0 size -> ~ escaping_orbit f x0 size.
Proof. intros L Sys f x0 size Hb He. exact (regular_not_singular _ Hb He). Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** ★★★ DYNAMICS DEEPENED — two arrows + role-limit:
      (state irreversible)  collapse has no inverse (the contingent irreversible state-arrow);
      (state reversible)    flip is its own inverse (the contingent reversible state-arrow);
      (two arrows)          flip's STATE returns (period 2); the stage number does not;
      (bounded)             the contracting orbit is bounded above — Species I (H1);
      (escape)              the expanding orbit runs away — Species II (H1);
      (exclusive)           bounded and escaping are mutually exclusive (constructive).
    The state-arrow is contingent (reversible or not); the reading: the time-arrow is the L5 arrow;
    the long run is a role-limit (bounded vs escape). *)
Theorem err_dynamics_deepened :
  (~ reversible collapse)
  /\ reversible flip
  /\ ((forall x0, evolve flip x0 (2)%nat = x0) /\ (forall K, arrow_forward K <> K))
  /\ bounded_orbit halve 1 (fun q => q)
  /\ escaping_orbit double 1 (fun q => q)
  /\ (forall N, RegularLimit N -> ~ SingularLimit N).
Proof.
  split; [ exact collapse_irreversible | ].
  split; [ exact flip_reversible | ].
  split; [ exact state_recurs_time_does_not | ].
  split; [ exact halve_orbit_bounded | ].
  split; [ exact double_orbit_escapes | exact regular_not_singular ].
Qed.

Print Assumptions err_dynamics_deepened.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  19 Qed, 0 Admitted, 0 axioms.                                            *)
(*  Deepens ERRDynamics (thread ②) along its two named axes.                  *)
(*  TWO ARROWS: flip (reversible involution) vs collapse (irreversible) =      *)
(*  the contingent STATE-arrow; arrow_never_returns (L5_Arrow) = the           *)
(*  unconditional TIME-arrow.  state_recurs_time_does_not: a periodic STATE    *)
(*  returns (evolve flip x0 2 = x0) but TIME never does.  RECURRENCE is the     *)
(*  Element side: periodic_closes (orbit returns at every multiple),           *)
(*  flip_orbit_closes (even steps).  THE ATTRACTOR is a ROLE-LIMIT (H1):        *)
(*  on a ℚ-carrier, halve_orbit_bounded (contraction -> Species I attractor,   *)
(*  via halfpow_regular) vs double_orbit_escapes (expansion -> Species II, via  *)
(*  pow2_singular); attractor_excludes_escape (constructive exclusivity).       *)
(*  Capstone err_dynamics_deepened.  HONEST: discrete dynamics; the EXHAUSTIVE  *)
(*  bounded-or-escaping disjunction is the L3 species_dichotomy (cited, not     *)
(*  re-proved) — this file proves both sides inhabited + exclusive, 0-axiom.    *)
(* ========================================================================= *)

(* ===================================================================== *)
(*  DECEMBER 2026: WHAT RETURNS, WHAT IS BOUNDED, WHAT TENDS TO ZERO     *)
(* ===================================================================== *)

From Stdlib Require Import Lqa.

(** The two arrows in one formula: along a periodic orbit the state at stage n + p is the state at
    stage n, and the two stages are different numbers. *)
Theorem a_periodic_orbit_repeats_at_different_stages :
  forall {L} (Sys : FunctionalSystem L) (f : InsideOperator Sys) (x0 : get_Elements Sys) (p : nat),
  periodic f x0 p ->
  forall n : nat, trajectory f x0 (n + p) = trajectory f x0 n /\ (n + p <> n)%nat.
Proof.
  intros L Sys f x0 p [Hp Hper] n. split; [ | lia ].
  rewrite (evolve_compose Sys f x0 n p).
  change (trajectory f x0 p) with (evolve f x0 p). rewrite Hper. reflexivity.
Qed.

(** The fixed point of halve.  equilibrium is stated with the equality of records; a rational of
    the standard library is a record (numerator, denominator), and halving doubles the
    denominator.  So in the strict sense halve has no equilibrium at all. *)
Theorem halve_has_no_equilibrium_in_the_strict_sense : forall q : Q, ~ equilibrium halve q.
Proof.
  intros [a d] H. unfold equilibrium in H. apply (f_equal Qden) in H. simpl in H. lia.
Qed.

(** Up to the equality of rationals (Qeq) the fixed point is zero, and only zero. *)
Theorem the_only_equilibrium_of_halve_up_to_Qeq_is_zero : forall q : Q,
  err_map halve q == q <-> q == 0.
Proof. intro q. simpl. split; intro H; lra. Qed.

(** An upper bound is not yet an attractor: the doubling orbit from -1 is bounded above by 0 and
    runs away downwards. *)
Lemma traj_double_minus_one : forall n, trajectory double (-1) n == - pow2 n.
Proof.
  induction n as [| k IH].
  - reflexivity.
  - change (trajectory double (-1) (S k)) with (2 * trajectory double (-1) k).
    rewrite IH. simpl pow2. ring.
Qed.

Theorem the_doubling_orbit_from_minus_one_is_bounded_and_runs_away :
  bounded_orbit double (-1) (fun q => q) /\
  (forall M : Q, exists n : nat, trajectory double (-1) n < M).
Proof.
  split.
  - unfold bounded_orbit, RegularLimit. exists 0. intro n. rewrite traj_double_minus_one.
    assert (H := grow_pos pow2 2 pow2_grows n). lra.
  - intro M. destruct (pow2_singular (- M)) as [n Hn]. exists n.
    rewrite traj_double_minus_one. lra.
Qed.

(** With content: the halving orbit from 1 does tend to zero. *)
Lemma halfpow_times_pow2 : forall n, halfpow n * pow2 n == 1.
Proof.
  induction n as [| k IH].
  - reflexivity.
  - simpl.
    setoid_replace ((1 # 2) * halfpow k * (2 * pow2 k)) with (halfpow k * pow2 k) by ring.
    exact IH.
Qed.

Lemma halfpow_antitone : forall n m, (n <= m)%nat -> halfpow m <= halfpow n.
Proof.
  intros n m H. induction H as [| m H IH].
  - apply Qle_refl.
  - apply Qle_trans with (halfpow m);
      [ exact (decay_monotone halfpow (1#2) halfpow_decay m) | exact IH ].
Qed.

Theorem the_halving_orbit_tends_to_zero :
  forall eps : Q, 0 < eps ->
  exists N : nat, forall n : nat, (N <= n)%nat ->
    0 <= trajectory halve 1 n /\ trajectory halve 1 n < eps.
Proof.
  intros eps Heps. destruct (pow2_singular (/ eps)) as [N HN]. exists N. intros n Hn.
  rewrite traj_halve. split; [ apply halfpow_nonneg | ].
  apply Qle_lt_trans with (halfpow N); [ apply halfpow_antitone; exact Hn | ].
  assert (Hp : 0 < pow2 N) by (exact (grow_pos pow2 2 pow2_grows N)).
  apply (Qmult_lt_r _ _ (pow2 N) Hp).
  rewrite halfpow_times_pow2.
  apply Qle_lt_trans with (eps * / eps).
  - rewrite Qmult_inv_r; [ apply Qle_refl | intro E; rewrite E in Heps; exact (Qlt_irrefl 0 Heps) ].
  - apply (Qmult_lt_l _ _ eps Heps). exact HN.
Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, second reading, step 50, December 2026.)
    1. periodic_closes: a periodic orbit returns at every multiple of the period.  flip is its own
       inverse and has period 2.
    2. state_recurs_time_does_not puts two facts side by side: flip returns after two steps, and
       arrow_forward K <> K.  arrow_forward K is S K by its definition (L5_Arrow.v), so the second
       fact is about a number and names no dynamics.  The tie in one formula
       (a_periodic_orbit_repeats_at_different_stages): the state at stage n + p is the state at
       stage n, and the stages differ.  That the time-arrow underlies every dynamics is the reading.
    3. bounded_orbit is RegularLimit of the size: an upper bound exists.  halve_orbit_bounded and
       double_orbit_escapes are halfpow_regular and pow2_singular at the two orbits;
       attractor_excludes_escape is regular_not_singular at an orbit.
    4. An upper bound is not yet an attractor: the doubling orbit from -1 is bounded above and
       runs away downwards (the_doubling_orbit_from_minus_one_is_bounded_and_runs_away).  What the
       halving orbit from 1 does: it tends to zero (the_halving_orbit_tends_to_zero).
    5. The fixed point.  equilibrium uses the equality of records, and halving doubles the
       denominator: in the strict sense halve has no equilibrium
       (halve_has_no_equilibrium_in_the_strict_sense); up to Qeq the fixed point is zero and only
       zero (the_only_equilibrium_of_halve_up_to_Qeq_is_zero).  The words its fixed point are true
       up to Qeq.
    6. Neighbours: an orbit of halve arrives at zero only from zero,
       ERRDynamicsGroupBasin.halve_arrival_only_zero; the exhaustive disjunction bounded or
       escaping is RoleLimitSpecies.species_dichotomy (on classic), not used in this file.
    7. The reading: the time-arrow is the L5 arrow; the long run is a role-limit, an attractor.
       The formulas hold items 1-5; the notion of an attractor is not defined in this file.
    PRICE: all 19 statements are closed under the global context. *)
