(** * SharkovskiiGeneral.v — Orbits of length 1 to 6 of one map f_pl
    Elements: periodic orbits of periods 1 to 6, Sharkovskii ordering
    Roles:    orbit verification for f_pl; period forcing is not proved
    Rules:    period 3 implies all periods (Sharkovskii's theorem, quoted only)
    STATUS: 14 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)
From Stdlib Require Import QArith Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From ToS Require Import stdlib.SharkovskiiCovering.
From ToS Require Import stdlib.SharkovskiiComposition.
Open Scope Q_scope.

(** ================================================================ *)
(** Part 1: Sharkovskii ordering *)
(** ================================================================ *)

(** The Sharkovskii ordering on positive integers:
    3 ◁ 5 ◁ 7 ◁ ... ◁ 2·3 ◁ 2·5 ◁ 2·7 ◁ ... ◁ 4·3 ◁ ... ◁ 8 ◁ 4 ◁ 2 ◁ 1
    Period m forces period n whenever m ◁ n.
    Period 3 is first, so it forces ALL other periods. *)

(** A coarse label of a period:
    0 = odd > 1 (strongest forcing)
    1 = every even n > 2 (the classes 2^k * odd are not separated,
        and the powers of two 4, 8, 16, ... also get 1)
    98, 99 = periods 2 and 1 (weakest); 100 = undefined, n = 0 *)
Close Scope Q_scope.

Definition sharkovskii_tier (n : nat) : nat :=
  match n with
  | O => 100  (* undefined for 0 *)
  | S O => 99 (* period 1 is weakest *)
  | S (S O) => 98 (* period 2 next weakest *)
  | _ => if Nat.odd n then 0  (* odd > 2 are strongest *)
         else 1  (* every even n > 2, the powers of 2 included *)
  end.

Lemma tier_3 : sharkovskii_tier 3 = 0.
Proof. reflexivity. Qed.

Lemma tier_5 : sharkovskii_tier 5 = 0.
Proof. reflexivity. Qed.

Lemma tier_4 : sharkovskii_tier 4 = 1.
Proof. reflexivity. Qed.

Lemma tier_1 : sharkovskii_tier 1 = 99.
Proof. reflexivity. Qed.

Open Scope Q_scope.

(** ================================================================ *)
(** Part 2: Period-6 orbit — full verification *)
(** ================================================================ *)

(** Period-6 orbit: 1/5 -> 7/10 -> 3/5 -> 4/5 -> 2/5 -> 9/10 -> 1/5 *)

Lemma orbit6_step1 : f_pl (1#5) == 7#10.
Proof. unfold f_pl. vm_compute. reflexivity. Qed.

Lemma orbit6_step2 : f_pl (7#10) == 3#5.
Proof. unfold f_pl. vm_compute. reflexivity. Qed.

Lemma orbit6_step3 : f_pl (3#5) == 4#5.
Proof. unfold f_pl. vm_compute. reflexivity. Qed.

Lemma orbit6_step4 : f_pl (4#5) == 2#5.
Proof. unfold f_pl. vm_compute. reflexivity. Qed.

Lemma orbit6_step5 : f_pl (2#5) == 9#10.
Proof. unfold f_pl. vm_compute. reflexivity. Qed.

Lemma orbit6_step6 : f_pl (9#10) == 1#5.
Proof. unfold f_pl. vm_compute. reflexivity. Qed.

(** ================================================================ *)
(** Part 3: Return after m steps; verification for f_pl *)
(** ================================================================ *)

(** Sharkovskii theorem for continuous maps f : [a,b] -> [a,b] (quoted):
    if f has a periodic orbit of period 3, then f has periodic orbits
    of ALL periods m >= 1.

    It is not proved here; the PL map is checked for m = 1..6. *)

Definition has_period (f : Q -> Q) (m : nat) (x : Q) : Prop :=
  iterate_Q f m x == x.

Definition has_periodic_orbit (f : Q -> Q) (m : nat) : Prop :=
  exists x : Q, has_period f m x.

(** Concrete verification: f_pl has periodic orbits of periods 1 through 6 *)
Theorem sharkovskii_periods_1_to_6 :
  has_periodic_orbit f_pl 1 /\
  has_periodic_orbit f_pl 2 /\
  has_periodic_orbit f_pl 3 /\
  has_periodic_orbit f_pl 4 /\
  has_periodic_orbit f_pl 5 /\
  has_periodic_orbit f_pl 6.
Proof.
  unfold has_periodic_orbit, has_period.
  split; [exists (2#3); vm_compute; reflexivity|].
  split; [exists (1#3); vm_compute; reflexivity|].
  split; [exists 0; vm_compute; reflexivity|].
  split; [exists (2#9); vm_compute; reflexivity|].
  split; [exists (1#9); vm_compute; reflexivity|].
  exists (1#5); vm_compute; reflexivity.
Qed.

(** ================================================================ *)
(** Part 4: Process interpretation *)
(** ================================================================ *)

(** In the Theory of Systems framework, iteration of f corresponds to
    a process: the sequence x, f(x), f^2(x), ... is a process (nat -> Q)
    that describes the dynamical evolution of the system.

    A periodic orbit of period m means the process is eventually periodic:
    process(n+m) = process(n) for all n >= N.

    Sharkovskii's theorem (quoted, not proved here) says that a period-3
    process of a continuous interval map comes with processes of ALL periods.
    Period 3 as a sign of chaos is the subject of Li-Yorke, also quoted. *)

Definition orbit_process (f : Q -> Q) (x0 : Q) : nat -> Q :=
  fun n => iterate_Q f n x0.

(** The period-3 orbit process *)
Lemma orbit3_process_periodic :
  let p := orbit_process f_pl 0 in
  p 0%nat == 0 /\ p 1%nat == 1#2 /\ p 2%nat == 1 /\ p 3%nat == 0.
Proof.
  simpl. unfold orbit_process, iterate_Q, f_pl.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  vm_compute. reflexivity.
Qed.

(** The period-6 orbit process *)
Lemma orbit6_process_periodic :
  let p := orbit_process f_pl (1#5) in
  p 0%nat == 1#5 /\ p 3%nat == 4#5 /\ p 6%nat == 1#5.
Proof.
  simpl. unfold orbit_process, iterate_Q, f_pl.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  vm_compute. reflexivity.
Qed.

(** ================================================================ *)
(** Part 5: Minimality of orbit — period-3 points are NOT period-1 *)
(** ================================================================ *)

(** 0 is period-3 but NOT a fixed point *)
Lemma zero_not_fixed : ~ (f_pl 0 == 0).
Proof.
  unfold f_pl. vm_compute. discriminate.
Qed.
