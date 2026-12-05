(** * ZetaExplicitModulus.v — Zeta as a process with written-out witnesses, as ToS System
    Elements: partial sums zeta_partial k N (rational numbers); the stage N; a rational
              accuracy eps; a rational bound M; the numbers 1/(n+1)
    Roles:    zeta_modulus eps — the MODULUS of convergence: a written-out stage after which
              all stages differ by less than eps (k >= 2); harmonic_index M — the WITNESS of
              unboundedness: a written-out stage at which the harmonic sum exceeds M (k = 1);
              the limit of the process is a role-limit and is not built
    Rules:    for k >= 2 the tail of the sum is bounded by the telescoping difference
              1/(m+1) - 1/(n+1); every doubled block of the harmonic sum adds at least 1/2;
              hence the Cauchy property with N(eps) = denominator of eps, and
              M < H at the stage 2^(2 * numerator of M) - 1
    Status:   complete. No excluded middle: every "exists N" is answered by a number.
    STATUS: 21 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

(* ========================================================================= *)
(*  WHY THIS FILE (audit of Part XIII, step 3, 2026-12-05)                   *)
(*                                                                           *)
(*  ZetaProcess.v proves zeta_process_cauchy (k >= 2) through monotone       *)
(*  convergence of a bounded sequence, and ComplexZeta.v proves              *)
(*  pole_unbounded from the failure of the Cauchy property; both proofs use  *)
(*  the law of excluded middle and name no stage. The pages spoke of an      *)
(*  explicit telescoping estimate and an explicit modulus.                   *)
(*                                                                           *)
(*  Here both statements are proved with the stage written out:              *)
(*   1. zeta_process_cauchy_explicit: for k >= 2 and eps > 0, all stages     *)
(*      from zeta_modulus eps on differ by less than eps;                    *)
(*   2. harmonic_unbounded_explicit: M < zeta_partial 1 (harmonic_index M)   *)
(*      for every rational M;                                                *)
(*   3. the former statements follow without excluded middle                 *)
(*      (zeta_process_cauchy_constructive, pole_unbounded_constructive,      *)
(*      zeta_dichotomy_constructive).                                        *)
(*                                                                           *)
(*  P4 diagnostic: could it be otherwise? The appeal to excluded middle was  *)
(*  not forced by the statements: the telescoping bound and the doubling of  *)
(*  blocks name the stage. The price belonged to the proof, not to the       *)
(*  theorem. The limit itself stays a role-limit.                            *)
(* ========================================================================= *)

From Stdlib Require Import QArith.
From Stdlib Require Import Qabs.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.

From ToS Require Import CauchyReal.
From ToS Require Import SeriesConvergence.
From ToS Require Import ProcessGeneral.
From ToS Require Import zeta.ZetaProcess.

Open Scope Q_scope.

(* ========================================================================= *)
(* SECTION 1: THE NUMBERS 1/(n+1)                                            *)
(* ========================================================================= *)

(** 1/(n+1) *)
Definition inv_succ (n : nat) : Q := / inject_Z (Z.of_nat (S n)).

Lemma inv_succ_pos : forall n : nat, 0 < inv_succ n.
Proof.
  intro n. unfold inv_succ. apply Qinv_lt_0_compat. apply inject_Z_Sn_pos.
Qed.

Lemma inv_succ_antitone : forall m n : nat,
  (m <= n)%nat -> inv_succ n <= inv_succ m.
Proof.
  intros m n H. unfold inv_succ. apply Qinv_le_compat.
  - apply inject_Z_Sn_pos.
  - rewrite <- Zle_Qle. lia.
Qed.

(* ========================================================================= *)
(* SECTION 2: THE TELESCOPING BOUND OF THE TAIL (k >= 2)                     *)
(* ========================================================================= *)

(** One term: 1/(n+2)^k <= 1/(n+1) - 1/(n+2) *)
Lemma zeta_term_tele : forall k n : nat,
  (2 <= k)%nat ->
  zeta_term k (S n) <= inv_succ n - inv_succ (S n).
Proof.
  intros k n Hk.
  apply Qle_trans with (zeta_term 2 (S n)).
  - apply zeta_term_k_monotone. exact Hk.
  - unfold inv_succ. apply zeta_term_2_le_shifted_tele. lia.
Qed.

(** The tail from stage m to stage m + d *)
Lemma zeta_tail_tele : forall k m d : nat,
  (2 <= k)%nat ->
  zeta_partial k (m + d) - zeta_partial k m <= inv_succ m - inv_succ (m + d).
Proof.
  intros k m d Hk. induction d as [|d IH].
  - rewrite Nat.add_0_r. lra.
  - rewrite Nat.add_succ_r. unfold zeta_partial in *. cbn [partial_sum].
    assert (Ht := zeta_term_tele k (m + d) Hk). lra.
Qed.

(** The tail is non-negative (for every k) *)
Lemma zeta_tail_nonneg : forall k m d : nat,
  0 <= zeta_partial k (m + d) - zeta_partial k m.
Proof.
  intros k m d. induction d as [|d IH].
  - rewrite Nat.add_0_r. lra.
  - rewrite Nat.add_succ_r. unfold zeta_partial in *. cbn [partial_sum].
    assert (Ht := zeta_term_nonneg k (S (m + d))). lra.
Qed.

(** The error of stage m: every later stage is closer than 1/(m+1) *)
Theorem zeta_stage_error : forall k m d : nat,
  (2 <= k)%nat ->
  Qabs (zeta_partial k (m + d) - zeta_partial k m) < inv_succ m.
Proof.
  intros k m d Hk.
  assert (H1 := zeta_tail_tele k m d Hk).
  assert (H2 := zeta_tail_nonneg k m d).
  assert (H3 := inv_succ_pos (m + d)).
  rewrite Qabs_pos by exact H2. lra.
Qed.

(* ========================================================================= *)
(* SECTION 3: THE MODULUS OF CONVERGENCE                                     *)
(* ========================================================================= *)

(** The stage for accuracy eps: the denominator of eps *)
Definition zeta_modulus (eps : Q) : nat := Pos.to_nat (Qden eps).

(** 1/(N(eps)+1) < eps *)
Lemma inv_succ_modulus_lt : forall eps : Q,
  0 < eps -> inv_succ (zeta_modulus eps) < eps.
Proof.
  intros [p q] Hp. unfold zeta_modulus, inv_succ. cbn [Qden].
  assert (Hp' : (0 < p)%Z).
  { unfold Qlt in Hp. cbn [Qnum Qden] in Hp. lia. }
  apply Qlt_shift_inv_r.
  - apply inject_Z_Sn_pos.
  - unfold Qlt, Qmult, inject_Z. cbn [Qnum Qden].
    rewrite Nat2Z.inj_succ, positive_nat_Z.
    assert (H0 : (0 <= (p - 1) * Z.succ (Z.pos q))%Z).
    { apply Z.mul_nonneg_nonneg; lia. }
    lia.
Qed.

(** The Cauchy property with the stage written out *)
Theorem zeta_process_cauchy_explicit : forall k : nat,
  (2 <= k)%nat ->
  forall eps : Q, 0 < eps ->
    forall m n : nat,
      (zeta_modulus eps <= m)%nat -> (zeta_modulus eps <= n)%nat ->
      Qabs (zeta_process k m - zeta_process k n) < eps.
Proof.
  intros k Hk eps Heps m n Hm Hn. unfold zeta_process.
  assert (Hmod := inv_succ_modulus_lt eps Heps).
  destruct (Nat.le_ge_cases m n) as [Hle | Hle].
  - assert (E : n = (m + (n - m))%nat) by lia.
    rewrite E. rewrite Qabs_Qminus.
    assert (H := zeta_stage_error k m (n - m) Hk).
    assert (Ha := inv_succ_antitone (zeta_modulus eps) m Hm).
    apply Qlt_le_trans with (inv_succ m); [exact H|].
    apply Qle_trans with (inv_succ (zeta_modulus eps)); [exact Ha | apply Qlt_le_weak; exact Hmod].
  - assert (E : m = (n + (m - n))%nat) by lia.
    rewrite E.
    assert (H := zeta_stage_error k n (m - n) Hk).
    assert (Ha := inv_succ_antitone (zeta_modulus eps) n Hn).
    apply Qlt_le_trans with (inv_succ n); [exact H|].
    apply Qle_trans with (inv_succ (zeta_modulus eps)); [exact Ha | apply Qlt_le_weak; exact Hmod].
Qed.

(** The former statement, without excluded middle *)
Theorem zeta_process_cauchy_constructive : forall k : nat,
  (2 <= k)%nat -> is_cauchy (zeta_process k).
Proof.
  intros k Hk eps Heps. exists (zeta_modulus eps). intros m n Hm Hn.
  exact (zeta_process_cauchy_explicit k Hk eps Heps m n Hm Hn).
Qed.

(** The Cauchy real zeta(k), k >= 2, with the constructive proof inside *)
Definition zeta_real_explicit (k : nat) (Hk : (2 <= k)%nat) : CauchySeq :=
  mkCauchy (zeta_process k) (zeta_process_cauchy_constructive k Hk).

Lemma zeta_gen_cauchy_constructive : forall k : nat,
  (2 <= k)%nat ->
  is_cauchy_gen Qdist (zeta_gen_process k).
Proof.
  intros k Hk. unfold is_cauchy_gen, Qdist, zeta_gen_process.
  exact (zeta_process_cauchy_constructive k Hk).
Qed.

(** An example of the modulus: accuracy 1/1000 is reached from stage 1000 on *)
Example zeta_modulus_example : zeta_modulus (1#1000) = 1000%nat.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* SECTION 4: THE HARMONIC SUMS ARE UNBOUNDED, WITH THE STAGE WRITTEN OUT    *)
(* ========================================================================= *)

(** The stages 0, 1, 3, 7, ... : each next one doubles the number of terms *)
Fixpoint dyadic_index (j : nat) : nat :=
  match j with
  | O => O
  | S j' => (dyadic_index j' + S (dyadic_index j'))%nat
  end.

(** dyadic_index j = 2^j - 1 *)
Lemma dyadic_index_closed : forall j : nat, S (dyadic_index j) = (2 ^ j)%nat.
Proof.
  induction j as [|j IH].
  - reflexivity.
  - cbn [dyadic_index]. rewrite Nat.pow_succ_r'. lia.
Qed.

(** A doubled block adds at least 1/2 *)
Lemma harmonic_block_half : forall N0 : nat,
  (1#2) <= zeta_partial 1 (N0 + S N0) - zeta_partial 1 N0.
Proof.
  intro N0. unfold zeta_partial.
  assert (H := harmonic_block_lower_bound N0 (S N0) (Nat.le_refl _)).
  unfold Qge in H.
  assert (Hhalf : inject_Z (Z.of_nat (S N0)) * / inject_Z (Z.of_nat (2 * S N0)) == (1#2)).
  { rewrite Nat2Z.inj_mul, inject_Z_mult.
    change (inject_Z (Z.of_nat 2)) with 2.
    field. apply inject_Z_Sn_neq_0. }
  apply Qle_trans with (inject_Z (Z.of_nat (S N0)) * / inject_Z (Z.of_nat (2 * S N0))).
  - rewrite Hhalf. apply Qle_refl.
  - exact H.
Qed.

(** At the stage 2^j - 1 the harmonic sum is at least 1 + j/2 *)
Theorem harmonic_at_dyadic : forall j : nat,
  1 + inject_Z (Z.of_nat j) * (1#2) <= zeta_partial 1 (dyadic_index j).
Proof.
  induction j as [|j IH].
  - cbn [dyadic_index]. unfold zeta_partial. cbn [partial_sum].
    assert (H := zeta_term_0_eq_1 1).
    change (inject_Z (Z.of_nat 0)) with 0. lra.
  - cbn [dyadic_index].
    assert (Hb := harmonic_block_half (dyadic_index j)).
    assert (HS : inject_Z (Z.of_nat (S j)) == inject_Z (Z.of_nat j) + 1).
    { rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. reflexivity. }
    rewrite HS. lra.
Qed.

(** Every rational is below 1 + its numerator (taken as a natural number) *)
Lemma Q_lt_succ_num : forall M : Q,
  M < 1 + inject_Z (Z.of_nat (Z.to_nat (Qnum M))).
Proof.
  intros [p q]. cbn [Qnum]. destruct p as [|p|p].
  - unfold Qlt. simpl. lia.
  - rewrite Z2Nat.id by lia. unfold Qlt, Qplus, inject_Z. cbn [Qnum Qden].
    assert (H0 : (0 <= Z.pos p * (Z.pos q - 1))%Z).
    { apply Z.mul_nonneg_nonneg; lia. }
    lia.
  - unfold Qlt. simpl. lia.
Qed.

(** The stage at which the harmonic sum exceeds M *)
Definition harmonic_index (M : Q) : nat :=
  dyadic_index (2 * Z.to_nat (Qnum M)).

(** Unboundedness with the stage written out; no condition on M *)
Theorem harmonic_unbounded_explicit : forall M : Q,
  M < zeta_partial 1 (harmonic_index M).
Proof.
  intro M. unfold harmonic_index.
  assert (H := harmonic_at_dyadic (2 * Z.to_nat (Qnum M))).
  assert (Hn := Q_lt_succ_num M).
  assert (H2 : inject_Z (Z.of_nat (2 * Z.to_nat (Qnum M))) * (1#2)
               == inject_Z (Z.of_nat (Z.to_nat (Qnum M)))).
  { rewrite Nat2Z.inj_mul, inject_Z_mult.
    change (inject_Z (Z.of_nat 2)) with 2. ring. }
  rewrite H2 in H. lra.
Qed.

(** The former statement, without excluded middle *)
Corollary pole_unbounded_constructive : forall M : Q,
  0 < M -> exists N : nat, M < zeta_partial 1 N.
Proof.
  intros M _. exists (harmonic_index M). apply harmonic_unbounded_explicit.
Qed.

(** An example of the witness: the harmonic sum exceeds 3 at stage 63 *)
Example harmonic_index_example : harmonic_index 3 = 63%nat.
Proof. reflexivity. Qed.

Corollary harmonic_exceeds_3 : 3 < zeta_partial 1 63.
Proof.
  rewrite <- harmonic_index_example. apply harmonic_unbounded_explicit.
Qed.

(* ========================================================================= *)
(* SECTION 5: THE DICHOTOMY k = 1 / k >= 2 WITHOUT EXCLUDED MIDDLE           *)
(* ========================================================================= *)

Theorem zeta_dichotomy_constructive :
  (~ is_cauchy (zeta_process 1)) /\
  (forall k : nat, (2 <= k)%nat -> is_cauchy (zeta_process k)).
Proof.
  split; [exact zeta_diverges_at_1 | exact zeta_process_cauchy_constructive].
Qed.

(** Both witnesses together *)
Theorem zeta_process_witnesses :
  (forall k : nat, (2 <= k)%nat -> forall eps : Q, 0 < eps ->
     forall m n : nat, (zeta_modulus eps <= m)%nat -> (zeta_modulus eps <= n)%nat ->
       Qabs (zeta_process k m - zeta_process k n) < eps) /\
  (forall M : Q, M < zeta_partial 1 (harmonic_index M)).
Proof.
  split; [exact zeta_process_cauchy_explicit | exact harmonic_unbounded_explicit].
Qed.
