(** * ProcessStrongCP.v — Strong CP on a Finite Lattice: a Quadratic Model

    Theory of Systems — Process Physics (Wave 2, Phase C1)

    Elements: topological charge, winding number, θ vacuum energy, χ_top
    Roles:    number 2K+1 of sectors, minimum of the form χ·θ²/2
    Rules:    χ·θ²/2 > 0 for χ > 0 and θ ≠ 0; the value of θ in nature is the horizon
    Status:   complete

    STATUS: 39 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lia ZArith.
From Stdlib Require Import Lqa.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Q_scope.

From ToS Require Import process.ProcessCore.
From ToS Require Import gauge.CharacterTransfer.
From ToS Require Import gauge.ExactMassGap.

(* ================================================================== *)
(*  Part I: Topological Charge on Lattice (~12 Qed)                   *)
(* ================================================================== *)

(** Topological charge density at site x: q(x) ∈ Q.
    In this file zero_winding_number is 0 for every list of links;
    the winding of a general configuration is not defined. *)

Definition zero_winding_number (links : list Q) : Z :=
  0%Z. (* Trivial vacuum has Q=0 *)

(** On a finite lattice with K sites:
    possible winding numbers: Q ∈ {-K, ..., 0, ..., K} *)
Definition max_winding (K : nat) : Z := Z.of_nat K.

(** The number 2K+1 is positive *)
Lemma two_K_plus_1_positive : forall K : nat,
  (2 * K + 1 > 0)%nat.
Proof. lia. Qed.

(** Arithmetic: 2K+1 is the successor of 2K *)
Lemma two_K_plus_1_is_succ : forall K : nat,
  (2 * K + 1 = S (2 * K))%nat.
Proof. lia. Qed.

(** Sector count grows with lattice *)
Lemma sector_count_grows : forall K : nat,
  (2 * K + 1 < 2 * (S K) + 1)%nat.
Proof. lia. Qed.

(** Partition function at θ=0: sum over all sectors *)
Definition Z_at_theta_zero (K : nat) (Z_sector : Z -> Q) : Q :=
  fold_left (fun acc q => acc + Z_sector q)
    (map Z.of_nat (seq 0 (2*K+1))) 0.

(** Z(θ=0) with trivial sector function at K=0 *)
Lemma Z_trivial_K0 :
  Z_at_theta_zero 0 (fun _ => 1) == 1.
Proof.
  unfold Z_at_theta_zero. simpl. ring.
Qed.

(** Z(θ=0) with trivial sector function at K=1 *)
Lemma Z_trivial_K1 :
  Z_at_theta_zero 1 (fun _ => 1) == 3.
Proof.
  unfold Z_at_theta_zero. simpl. ring.
Qed.

(** Topological charge is bounded *)
Lemma winding_bounded : forall links,
  (Z.abs (zero_winding_number links) <= 0)%Z.
Proof.
  intros. unfold zero_winding_number. simpl. lia.
Qed.

(** Winding of empty config *)
Lemma winding_empty : zero_winding_number [] = 0%Z.
Proof. reflexivity. Qed.

(** Winding of trivial config *)
Lemma trivial_winding : zero_winding_number [0; 0] = 0%Z.
Proof. reflexivity. Qed.

(** Winding of trivial config at any size *)
Lemma trivial_winding_repeat : forall n,
  zero_winding_number (repeat (0:Q) n) = 0%Z.
Proof. intros. reflexivity. Qed.

(** Max winding is nonneg *)
Lemma max_winding_nonneg : forall K,
  (0 <= max_winding K)%Z.
Proof. intros. unfold max_winding. lia. Qed.

(** Max winding grows with lattice *)
Lemma max_winding_grows : forall K,
  (max_winding K < max_winding (S K))%Z.
Proof. intros. unfold max_winding. lia. Qed.

(** Topological charge process *)
Definition Q_process : RealProcess :=
  fun K => inject_Z (zero_winding_number (repeat (0:Q) (S K))).

(** Topological charge = 0 for trivial vacuum *)
Lemma Q_process_trivial : forall n, Q_process n == 0.
Proof.
  intros n. unfold Q_process. rewrite trivial_winding_repeat.
  simpl. ring.
Qed.

(* ================================================================== *)
(*  Part II: θ=0 is Natural (~12 Qed)                                *)
(* ================================================================== *)

(** Topological susceptibility: χ_top = ⟨Q²⟩/V *)
Definition topological_susceptibility (K : nat) (avg_Q2 : Q) : Q :=
  avg_Q2 / inject_Z (Z.of_nat (S K)).

(** S K as positive Q *)
Lemma SK_pos : forall K, 0 < inject_Z (Z.of_nat (S K)).
Proof.
  intros K. unfold Qlt. simpl. lia.
Qed.

(** χ_top ≥ 0 (it's an average of Q² ≥ 0) *)
Lemma chi_top_nonneg : forall K avg_Q2,
  0 <= avg_Q2 ->
  0 <= topological_susceptibility K avg_Q2.
Proof.
  intros K avg_Q2 Hq. unfold topological_susceptibility.
  apply Qle_shift_div_l.
  - exact (SK_pos K).
  - lra.
Qed.

(** χ_top at K=0: just avg_Q2 *)
Lemma chi_top_K0 : forall avg_Q2,
  topological_susceptibility 0 avg_Q2 == avg_Q2.
Proof.
  intros. unfold topological_susceptibility. simpl. field.
Qed.

(** χ_top decreases with volume; for general K this is not proved here:
    avg_Q2 / (S(S K)) ≤ avg_Q2 / (S K)  when avg_Q2 ≥ 0 *)
(** Concrete: at avg_Q2=1, K=0 gives 1, K=1 gives 1/2 *)
Lemma chi_top_at_1_K0 : topological_susceptibility 0 1 == 1.
Proof. unfold topological_susceptibility, Qeq. simpl. lia. Qed.

Lemma chi_top_at_1_K1 : topological_susceptibility 1 1 == 1 # 2.
Proof. unfold topological_susceptibility, Qeq. simpl. lia. Qed.

Lemma chi_top_K1_le_K0 :
  topological_susceptibility 1 1 <= topological_susceptibility 0 1.
Proof.
  assert (H0 := chi_top_at_1_K0). assert (H1 := chi_top_at_1_K1). lra.
Qed.

(** The form χ·θ²/2 is taken as given; E(θ) is not defined in this file *)
(** For χ > 0 the form is non-negative: theta_zero_is_minimum *)
Lemma Q_square_nonneg : forall q : Q, 0 <= q * q.
Proof.
  intros q. destruct (Qlt_le_dec q 0).
  - assert (0 < (-q) * (-q)).
    { apply Qmult_lt_0_compat; lra. }
    assert ((-q) * (-q) == q * q) by ring. lra.
  - destruct (Qlt_le_dec 0 q).
    + assert (0 < q * q) by (apply Qmult_lt_0_compat; lra). lra.
    + assert (q == 0) by lra. rewrite H. lra.
Qed.

Theorem theta_zero_is_minimum : forall chi,
  0 < chi ->
  forall theta, 0 <= chi * theta * theta / 2.
Proof.
  intros chi Hchi theta.
  assert (Hsq := Q_square_nonneg theta).
  assert (H1 : 0 <= chi * (theta * theta)).
  { apply Qmult_le_0_compat; lra. }
  assert (H2 : chi * theta * theta == chi * (theta * theta)) by ring.
  assert (H3 : 0 <= chi * theta * theta) by lra.
  apply Qle_shift_div_l. lra. lra.
Qed.

(** For θ≠0 and χ > 0 the form χ·θ²/2 is strictly positive *)
Lemma Q_square_pos : forall q : Q, ~(q == 0) -> 0 < q * q.
Proof.
  intros q Hne. destruct (Qlt_le_dec q 0).
  - assert (0 < (-q) * (-q)) by (apply Qmult_lt_0_compat; lra).
    assert ((-q) * (-q) == q * q) by ring. lra.
  - destruct (Qlt_le_dec 0 q).
    + apply Qmult_lt_0_compat; lra.
    + exfalso. apply Hne. lra.
Qed.

Theorem theta_zero_strict_minimum : forall chi theta,
  0 < chi -> ~(theta == 0) ->
  0 < chi * theta * theta / 2.
Proof.
  intros chi theta Hchi Hne.
  assert (Hsq := Q_square_pos theta Hne).
  assert (H1 : 0 < chi * (theta * theta)).
  { apply Qmult_lt_0_compat; lra. }
  assert (H2 : chi * theta * theta == chi * (theta * theta)) by ring.
  assert (H3 : 0 < chi * theta * theta) by lra.
  apply Qlt_shift_div_l. lra. lra.
Qed.

(** Adding 0 does not change a number: S = S + 0 *)
(** Why θ is small in nature is not derived here: horizon *)
Theorem add_zero_keeps_value :
  forall S_gauge : Q, S_gauge == S_gauge + 0.
Proof. intros. ring. Qed.

(** Adding θ ≠ 0 changes the number *)
Theorem theta_is_additional :
  forall S_gauge theta : Q,
  ~(theta == 0) ->
  ~(S_gauge + theta == S_gauge).
Proof.
  intros S_gauge theta Hne Heq.
  apply Hne. lra.
Qed.

(* ================================================================== *)
(*  Part III: Comparison with CC Resolution (~10 Qed)                 *)
(* ================================================================== *)

(** A reading next to the cosmological constant (Phase 42):
    CC:   a sum over K terms is finite at every stage K
    P4:   each stage gives a rational number

    Strong CP:   a sum over 2K+1 sectors is finite at every stage K
    P4:          the value of θ is not derived from finiteness here: horizon *)

(** Finite sum principle: K terms of bounded size → bounded sum *)
(** (Structural fact, concrete instances computed) *)
Lemma finite_sum_K0 : forall f,
  fold_left (fun acc i => acc + f i) (seq 0 0) 0 == 0.
Proof. intros. simpl. ring. Qed.

Lemma finite_sum_K1 : forall f,
  fold_left (fun acc i => acc + f i) (seq 0 1) 0 == f 0%nat.
Proof. intros. simpl. ring. Qed.

(** Finiteness principle: P4 truncates infinite sums *)
Definition p4_truncation (K : nat) (series : nat -> Q) : Q :=
  fold_left (fun acc i => acc + series i) (seq 0 K) 0.

(** Truncation at K=0 is 0 *)
Lemma p4_trunc_0 : forall series,
  p4_truncation 0 series == 0.
Proof. intros. unfold p4_truncation. simpl. ring. Qed.

(** Truncation at K=1 is first term *)
Lemma p4_trunc_1 : forall series,
  p4_truncation 1 series == series 0%nat.
Proof. intros. unfold p4_truncation. simpl. ring. Qed.

(** |Q| ≤ K+1 for the winding number, which is 0 by definition *)
Theorem zero_winding_le_volume :
  forall K, (Z.abs (zero_winding_number (repeat (0:Q) (S K))) <= max_winding (S K))%Z.
Proof.
  intros K. rewrite trivial_winding_repeat. simpl.
  unfold max_winding. lia.
Qed.

(** Topological density for trivial vacuum = 0 *)
Theorem topological_density_trivial : forall K,
  inject_Z (Z.abs (zero_winding_number (repeat (0:Q) (S K)))) /
  inject_Z (Z.of_nat (S K)) == 0.
Proof.
  intros K. rewrite trivial_winding_repeat. simpl.
  unfold Qdiv, Qeq. simpl. lia.
Qed.

(* ================================================================== *)
(*  Part IV: Concrete Topological Charge (~11 Qed)                   *)
(* ================================================================== *)

(** Background, not formalized here: instanton action S_inst = 8π²/g² *)
(** instanton_bound K d is K^d by definition *)
(** Instantons and their charges are not defined in this file *)
(** Proved below: growth of K^d in K and three values *)

Definition instanton_bound (K d : nat) : nat := Nat.pow K d.

Lemma instanton_bound_grows : forall K d,
  (instanton_bound K d <= instanton_bound (S K) d)%nat.
Proof.
  intros K d. unfold instanton_bound.
  apply Nat.pow_le_mono_l. lia.
Qed.

(** At K=1, d=1: at most 1 instanton *)
Lemma inst_K1_d1 : instanton_bound 1 1 = 1%nat.
Proof. reflexivity. Qed.

(** At K=2, d=2: at most 4 instantons *)
Lemma inst_K2_d2 : instanton_bound 2 2 = 4%nat.
Proof. reflexivity. Qed.

(** At K=3, d=3: at most 27 instantons *)
Lemma inst_K3_d3 : instanton_bound 3 3 = 27%nat.
Proof. reflexivity. Qed.

(** The fraction 1/(K+1) is at most 1; its limit 0 is not proved here *)
Theorem inverse_volume_le_1 : forall K,
  (1 <= K)%nat ->
  1 / inject_Z (Z.of_nat (S K)) <= 1.
Proof.
  intros K HK.
  apply Qle_shift_div_r.
  - exact (SK_pos K).
  - assert (1 <= inject_Z (Z.of_nat (S K))).
    { unfold Qle. simpl. lia. }
    lra.
Qed.

(** The statement has the form 2K <= 2K; no polynomial in θ is defined *)
Lemma two_K_le_two_K : forall K,
  (2 * K <= 2 * K)%nat.
Proof. lia. Qed.

(** Three facts in one theorem: *)
Theorem sectors_form_winding_facts :
  (* Stated below:
     1. The number 2K+1 is positive
     2. χ·θ²/2 is non-negative for χ > 0
     3. zero_winding_number [0; 0] = 0
     The strong CP problem itself stays the horizon *)
  (forall K, (2 * K + 1 > 0)%nat) /\
  (forall theta chi, 0 < chi -> 0 <= chi * theta * theta / 2) /\
  (zero_winding_number [0; 0] = 0%Z).
Proof.
  split; [|split].
  - exact two_K_plus_1_positive.
  - intros theta chi Hchi. exact (theta_zero_is_minimum chi Hchi theta).
  - exact trivial_winding.
Qed.

(* ================================================================== *)
(*  Part V: Summary                                                   *)
(* ================================================================== *)

Theorem strong_cp_summary :
  (* Stated below: 2K+1 > 0; for χ > 0 the form χ·θ²/2 is positive away from θ=0;
     a bound for the winding number, which is 0.
     The sum over sectors and E(θ) are not part of the statement.
     Why θ is small in nature is not derived: horizon *)
  (forall K, (2 * K + 1 > 0)%nat) /\
  (forall chi theta, 0 < chi -> ~(theta == 0) -> 0 < chi * theta * theta / 2) /\
  (forall K, (Z.abs (zero_winding_number (repeat (0:Q) (S K))) <= max_winding (S K))%Z).
Proof.
  split; [|split].
  - exact two_K_plus_1_positive.
  - intros chi theta Hchi Hne. exact (theta_zero_strict_minimum chi theta Hchi Hne).
  - exact zero_winding_le_volume.
Qed.

Theorem phase_C1_complete :
  (* Stated below:
     the number 2K+1 is positive
     χ·θ²/2 is non-negative for χ > 0
     |Q| ≤ K+1 and zero_winding_number [0; 0] = 0
     Naturalness of θ=0 is not stated
     A limit of large volume is not stated *)
  (forall K, (2 * K + 1 > 0)%nat) /\
  (forall theta chi, 0 < chi -> 0 <= chi * theta * theta / 2) /\
  (forall K, (Z.abs (zero_winding_number (repeat (0:Q) (S K))) <= max_winding (S K))%Z) /\
  (zero_winding_number [0; 0] = 0%Z).
Proof.
  split; [|split; [|split]].
  - exact two_K_plus_1_positive.
  - intros. apply theta_zero_is_minimum. exact H.
  - exact zero_winding_le_volume.
  - exact trivial_winding.
Qed.
