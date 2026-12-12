(** * ProcessWalshUncertainty.v — Rational Donoho–Stark Uncertainty Principle
      for the Walsh–Hadamard Transform over Q (Part VII, Direction VII-А)

    Elements: rational signals f : nat -> Q on N = 2^k points; boolean support
              mask q_nonzero_b; integer support cardinalities |supp(f)|, |supp(Hf)|
    Roles:    time-domain localization |supp(f)| vs Walsh-frequency localization |supp(Hf)|;
              Hausdorff–Young (l^1 -> l^inf) envelope and restricted Cauchy–Schwarz
    Rules:    (1) Pointwise spectral bound: ((Hf)_i)^2 <= |supp(f)| * ||f||_2^2;
              (2) l^1 -> l^inf chain: |(Hf)_i| <= ||f||_1 and ||f||_1^2 <= |supp(f)| * ||f||_2^2;
              (3) Donoho–Stark uncertainty: for every non-zero f on N = 2^k,
                    2^k <= |supp(f)| * |supp(Hf)|   and   2 * 2^k <= |supp(f)|^2 + |supp(Hf)|^2;
              (4) Exact sharpness for ALL k: achieved by ket 0 (1 * 2^k = 2^k)
                  and constant DC wave dc_one (2^k * 1 = 2^k);
              (5) Sparse incompressibility: S-sparse signals require >= ceil(2^k / S)
                  non-zero Walsh modes for exact reconstruction.

    Proves a genuine harmonic uncertainty principle 100% over Q with 0 axioms —
    no pi, no e^(2*pi*i*x), no C, and no square roots!

    STATUS: 30 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs ZArith Lia Lqa Bool PeanoNat.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessMCT.
From ToS Require Import process.ProcessFubiniGeneral.
From ToS Require Import process.ProcessL2CauchySchwarz.
From ToS Require Import process.ProcessCompactSpectral.
From ToS Require Import process.ProcessSelfAdjointSpectral.
From ToS Require Import process.ProcessL2BesselGeneral.
From ToS Require Import process.ProcessPositionMomentum.
From ToS Require Import process.ProcessWalshHadamard.
From ToS Require Import process.ProcessFourierON.

Open Scope Q_scope.

(* ===================================================================== *)
(*  Part I: Exact Support Cardinality over Q                             *)
(* ===================================================================== *)

Definition walsh_transform (k : nat) (f : nat -> Q) : nat -> Q :=
  op_apply (had k) f (pow2 k).

Definition q_nonzero_b (x : Q) : bool :=
  negb (Qeq_bool x 0).

Lemma q_nonzero_b_false_iff : forall x : Q,
  q_nonzero_b x = false <-> x == 0.
Proof.
  intro x. unfold q_nonzero_b.
  rewrite negb_false_iff.
  apply Qeq_bool_iff.
Qed.

Lemma q_nonzero_b_true_iff : forall x : Q,
  q_nonzero_b x = true <-> ~ x == 0.
Proof.
  intro x. destruct (q_nonzero_b x) eqn:E.
  - split; [ intros _ H0; apply q_nonzero_b_false_iff in H0; congruence | reflexivity ].
  - split; [ discriminate | intro Hne; exfalso; apply Hne, q_nonzero_b_false_iff, E ].
Qed.

Lemma q_nonzero_b_wd : forall x y : Q,
  x == y -> q_nonzero_b x = q_nonzero_b y.
Proof.
  intros x y Hxy.
  destruct (q_nonzero_b x) eqn:Ex; destruct (q_nonzero_b y) eqn:Ey; try reflexivity.
  - apply q_nonzero_b_true_iff in Ex.
    apply q_nonzero_b_false_iff in Ey.
    exfalso. apply Ex. lra.
  - apply q_nonzero_b_false_iff in Ex.
    apply q_nonzero_b_true_iff in Ey.
    exfalso. apply Ey. lra.
Qed.

(** Number of indices j < N where ~(f j == 0). *)
Fixpoint support_count (f : nat -> Q) (N : nat) : nat :=
  match N with
  | O => 0%nat
  | S m => (support_count f m + if q_nonzero_b (f m) then 1 else 0)%nat
  end.

Lemma support_count_ext : forall (f g : nat -> Q) (N : nat),
  (forall j, (j < N)%nat -> f j == g j) ->
  support_count f N = support_count g N.
Proof.
  intros f g N. induction N as [| m IH]; intro Hext; cbn [support_count].
  - reflexivity.
  - rewrite (IH (fun j Hj => Hext j ltac:(lia))).
    rewrite (q_nonzero_b_wd (f m) (g m) (Hext m ltac:(lia))).
    reflexivity.
Qed.

Lemma support_count_le_N : forall (f : nat -> Q) (N : nat),
  (support_count f N <= N)%nat.
Proof.
  intros f N. induction N as [| m IH]; cbn [support_count]; [ lia | ].
  destruct (q_nonzero_b (f m)); lia.
Qed.

Lemma inject_Z_of_nat_add : forall a b : nat,
  inject_Z (Z.of_nat (a + b)) == inject_Z (Z.of_nat a) + inject_Z (Z.of_nat b).
Proof.
  intros a b. rewrite Nat2Z.inj_add, inject_Z_plus. reflexivity.
Qed.

Lemma inject_Z_of_nat_mul : forall a b : nat,
  inject_Z (Z.of_nat (a * b)) == inject_Z (Z.of_nat a) * inject_Z (Z.of_nat b).
Proof.
  intros a b. rewrite Nat2Z.inj_mul, inject_Z_mult. reflexivity.
Qed.

Lemma inject_Z_of_nat_nonneg : forall n : nat,
  0 <= inject_Z (Z.of_nat n).
Proof.
  intro n. unfold Qle, inject_Z; simpl; lia.
Qed.

Lemma inject_Z_of_nat_le_inv : forall a b : nat,
  inject_Z (Z.of_nat a) <= inject_Z (Z.of_nat b) -> (a <= b)%nat.
Proof.
  intros a b Hle. unfold Qle, inject_Z in Hle; simpl in Hle; lia.
Qed.

Lemma q_sum_support_indicator : forall (f : nat -> Q) (N : nat),
  q_sum (fun j => if q_nonzero_b (f j) then 1 else 0) N
  == inject_Z (Z.of_nat (support_count f N)).
Proof.
  intros f N. induction N as [| m IH]; cbn [q_sum support_count].
  - reflexivity.
  - rewrite IH, inject_Z_of_nat_add.
    destruct (q_nonzero_b (f m)); cbn [Z.of_nat inject_Z]; ring.
Qed.

Lemma support_mask_mul : forall x : Q,
  (if q_nonzero_b x then 1 else 0) * x == x.
Proof.
  intro x. destruct (q_nonzero_b x) eqn:E.
  - ring.
  - apply q_nonzero_b_false_iff in E. rewrite E. ring.
Qed.

Lemma nonzero_signal_pos_energy : forall (f : nat -> Q) (N : nat),
  (exists j, (j < N)%nat /\ ~ f j == 0) <-> 0 < seq_inner f f N.
Proof.
  intros f N. unfold seq_inner.
  induction N as [| m IH]; cbn [q_sum].
  - split; [ intros [j [Hj _]]; lia | lra ].
  - pose proof (q_sum_nonneg (fun i => f i * f i) m (fun i => q_sq_nonneg (f i))) as Hnn.
    pose proof (q_sq_nonneg (f m)) as Hsq.
    split.
    + intros [j [Hj Hne]].
      assert (j < m \/ j = m)%nat as [Hlt | ->] by lia.
      * assert (0 < q_sum (fun i => f i * f i) m) by (apply IH; exists j; auto).
        lra.
      * assert (0 < f m * f m).
        { assert (f m < 0 \/ 0 < f m) as [Hneg | Hpos] by lra; nra. }
        lra.
    + intro Hpos.
      destruct (q_nonzero_b (f m)) eqn:Em.
      * apply q_nonzero_b_true_iff in Em. exists m. split; [ lia | exact Em ].
      * apply q_nonzero_b_false_iff in Em.
        assert (Hsq0 : f m * f m == 0) by (rewrite Em; ring).
        assert (Hsum_pos : 0 < q_sum (fun i => f i * f i) m) by lra.
        apply IH in Hsum_pos.
        destruct Hsum_pos as [j [Hj Hne]].
        exists j. split; [ lia | exact Hne ].
Qed.

(* ===================================================================== *)
(*  Part II: Hausdorff–Young (l^1 -> l^inf) & Support Cauchy–Schwarz     *)
(* ===================================================================== *)

Lemma had_abs_one : forall k i j, Qabs (had k i j) == 1.
Proof.
  intros k i j.
  pose proof (had_sq k i j) as Hsq.
  assert (Hpm : had k i j == 1 \/ had k i j == - (1)).
  { assert ((had k i j - 1) * (had k i j + 1) == 0) by lra.
    destruct (Qeq_dec (had k i j - 1) 0) as [H1 | H1].
    - left. lra.
    - right. nra. }
  destruct Hpm as [H1 | Hm1]; [ rewrite H1 | rewrite Hm1 ]; vm_compute; reflexivity.
Qed.

Lemma q_sum_abs_triangle : forall (g : nat -> Q) (N : nat),
  Qabs (q_sum g N) <= q_sum (fun j => Qabs (g j)) N.
Proof.
  intros g N. induction N as [| m IH]; cbn [q_sum].
  - rewrite Qabs_pos; lra.
  - apply Qle_trans with (Qabs (q_sum g m) + Qabs (g m)).
    + apply Qabs_triangle.
    + lra.
Qed.

(** Discrete Hausdorff–Young (l^1 -> l^inf) bound: |(Hf)_i| <= ||f||_1. *)
Theorem walsh_linf_l1_bound : forall k (f : nat -> Q) i,
  Qabs (walsh_transform k f i) <= q_sum (fun j => Qabs (f j)) (pow2 k).
Proof.
  intros k f i. unfold walsh_transform, op_apply.
  apply Qle_trans with (q_sum (fun j => Qabs (had k i j * f j)) (pow2 k)).
  - apply q_sum_abs_triangle.
  - assert (Heq : q_sum (fun j => Qabs (had k i j * f j)) (pow2 k)
                  == q_sum (fun j => Qabs (f j)) (pow2 k)).
    { apply q_sum_ext. intro j.
      rewrite Qabs_Qmult, had_abs_one. ring. }
    lra.
Qed.

(** Squared l^1 norm bounded by support * l^2 energy: ||f||_1^2 <= |supp(f)| * ||f||_2^2. *)
Theorem l1_sq_le_support_l2 : forall (f : nat -> Q) (N : nat),
  let l1 := q_sum (fun j => Qabs (f j)) N in
  l1 * l1 <= inject_Z (Z.of_nat (support_count f N)) * seq_inner f f N.
Proof.
  intros f N. cbn zeta. unfold seq_inner.
  set (a := fun j => if q_nonzero_b (f j) then 1 else 0).
  set (b := fun j => Qabs (f j)).
  assert (Hl1 : q_sum (fun j => Qabs (f j)) N == q_sum (fun j => a j * b j) N).
  { apply q_sum_ext. intro j. unfold a, b.
    destruct (q_nonzero_b (f j)) eqn:E.
    - ring.
    - apply q_nonzero_b_false_iff in E.
      rewrite (Qabs_wd _ _ E).
      assert (Qabs 0 == 0) by (vm_compute; reflexivity). lra. }
  assert (Ha2 : q_sum (fun j => a j * a j) N == inject_Z (Z.of_nat (support_count f N))).
  { transitivity (q_sum (fun j => if q_nonzero_b (f j) then 1 else 0) N).
    - apply q_sum_ext. intro j. unfold a. destruct (q_nonzero_b (f j)); ring.
    - apply q_sum_support_indicator. }
  assert (Hb2 : q_sum (fun j => b j * b j) N == q_sum (fun j => f j * f j) N).
  { apply q_sum_ext. intro j. unfold b.
    rewrite <- Qabs_Qmult.
    apply Qabs_pos, q_sq_nonneg. }
  pose proof (q_sum_cauchy_schwarz a b N) as Hcs.
  unfold b at 1 2.
  rewrite Hl1, <- Ha2, <- Hb2.
  exact Hcs.
Qed.

(** ★ Pointwise spectral bound (direct restricted Cauchy–Schwarz):
      ((Hf)_i)^2 <= |supp(f)| * ||f||_2^2  for every frequency index i. *)
Theorem walsh_pointwise_support_bound : forall k (f : nat -> Q) i,
  walsh_transform k f i * walsh_transform k f i
  <= inject_Z (Z.of_nat (support_count f (pow2 k))) * seq_inner f f (pow2 k).
Proof.
  intros k f i. unfold walsh_transform, op_apply, seq_inner.
  set (N := pow2 k).
  set (a := fun j => had k i j * (if q_nonzero_b (f j) then 1 else 0)).
  assert (Hsum_eq : q_sum (fun j => had k i j * f j) N == q_sum (fun j => a j * f j) N).
  { apply q_sum_ext. intro j. unfold a.
    transitivity (had k i j * ((if q_nonzero_b (f j) then 1 else 0) * f j)); [ | ring ].
    rewrite support_mask_mul. reflexivity. }
  assert (Ha2 : q_sum (fun j => a j * a j) N == inject_Z (Z.of_nat (support_count f N))).
  { transitivity (q_sum (fun j => if q_nonzero_b (f j) then 1 else 0) N).
    - apply q_sum_ext. intro j. unfold a.
      pose proof (had_sq k i j) as Hh.
      destruct (q_nonzero_b (f j)); nra.
    - apply q_sum_support_indicator. }
  rewrite Hsum_eq, <- Ha2.
  exact (q_sum_cauchy_schwarz a f N).
Qed.

(* ===================================================================== *)
(*  Part III: Donoho–Stark Uncertainty Principle over Q (0 axioms)       *)
(* ===================================================================== *)

(** Energy of any sequence g is bounded by |supp(g)| times a uniform square bound M. *)
Lemma seq_inner_le_support_times_bound : forall (g : nat -> Q) (N : nat) (M : Q),
  0 <= M ->
  (forall i, (i < N)%nat -> g i * g i <= M) ->
  seq_inner g g N <= inject_Z (Z.of_nat (support_count g N)) * M.
Proof.
  intros g N M HM. unfold seq_inner.
  induction N as [| m IH]; intro Hbd; cbn [q_sum support_count].
  - change (inject_Z (Z.of_nat 0)) with 0. assert (0 * M == 0) by ring. lra.
  - specialize (IH (fun i Hi => Hbd i ltac:(lia))).
    rewrite inject_Z_of_nat_add.
    destruct (q_nonzero_b (g m)) eqn:E.
    + change (inject_Z (Z.of_nat 1)) with 1.
      assert ((inject_Z (Z.of_nat (support_count g m)) + 1) * M ==
              inject_Z (Z.of_nat (support_count g m)) * M + M) by ring.
      pose proof (Hbd m ltac:(lia)).
      lra.
    + apply q_nonzero_b_false_iff in E.
      assert (Hg0 : g m * g m == 0) by (rewrite E; ring).
      change (inject_Z (Z.of_nat 0)) with 0.
      assert ((inject_Z (Z.of_nat (support_count g m)) + 0) * M ==
              inject_Z (Z.of_nat (support_count g m)) * M) by ring.
      lra.
Qed.

(** ★★ DONOHO–STARK DISCRETE UNCERTAINTY PRINCIPLE OVER Q (0 axioms):
    For EVERY non-zero rational signal f on N = 2^k points,
      2^k  <=  |supp(f)| * |supp(Hf)|. *)
Theorem walsh_donoho_stark_uncertainty : forall k (f : nat -> Q),
  0 < seq_inner f f (pow2 k) ->
  (pow2 k <= support_count f (pow2 k) * support_count (walsh_transform k f) (pow2 k))%nat.
Proof.
  intros k f Hpos.
  set (N := pow2 k) in *.
  set (Hf := walsh_transform k f).
  set (Sf := support_count f N).
  set (SHf := support_count Hf N).
  set (E := seq_inner f f N) in *.
  pose proof (parseval_walsh k f) as Hplan.
  change (op_apply (had k) f (pow2 k)) with Hf in Hplan.
  fold N E in Hplan.
  assert (HM_nn : 0 <= inject_Z (Z.of_nat Sf) * E).
  { apply Qmult_le_0_compat; [ apply inject_Z_of_nat_nonneg | lra ]. }
  assert (Hspec_le : seq_inner Hf Hf N <= inject_Z (Z.of_nat SHf) * (inject_Z (Z.of_nat Sf) * E)).
  { apply seq_inner_le_support_times_bound; [ exact HM_nn | ].
    intros i _. unfold Hf, Sf, E, N. apply walsh_pointwise_support_bound. }
  assert (Hprod_Q : E * inject_Z (Z.of_nat N) <= E * inject_Z (Z.of_nat (Sf * SHf))).
  { rewrite inject_Z_of_nat_mul.
    assert (Hl : E * inject_Z (Z.of_nat N) == inject_Z (Z.of_nat N) * E) by ring.
    assert (Hr : E * (inject_Z (Z.of_nat Sf) * inject_Z (Z.of_nat SHf)) ==
                 inject_Z (Z.of_nat SHf) * (inject_Z (Z.of_nat Sf) * E)) by ring.
    lra. }
  apply inject_Z_of_nat_le_inv.
  apply Qmult_le_l with (z := E); [ exact Hpos | exact Hprod_Q ].
Qed.

(** Equivalent formulation from a single non-zero sample witness j < 2^k. *)
Corollary walsh_uncertainty_from_witness : forall k (f : nat -> Q) j,
  (j < pow2 k)%nat ->
  ~ f j == 0 ->
  (pow2 k <= support_count f (pow2 k) * support_count (walsh_transform k f) (pow2 k))%nat.
Proof.
  intros k f j Hj Hne.
  apply walsh_donoho_stark_uncertainty.
  apply nonzero_signal_pos_energy.
  exists j; auto.
Qed.

(** Additive quadratic uncertainty: 2 * 2^k <= |supp(f)|^2 + |supp(Hf)|^2. *)
Corollary walsh_quadratic_sum_uncertainty : forall k (f : nat -> Q),
  0 < seq_inner f f (pow2 k) ->
  (2 * pow2 k <=
     support_count f (pow2 k) * support_count f (pow2 k) +
     support_count (walsh_transform k f) (pow2 k) *
       support_count (walsh_transform k f) (pow2 k))%nat.
Proof.
  intros k f Hpos.
  pose proof (walsh_donoho_stark_uncertainty k f Hpos) as Hds.
  set (a := support_count f (pow2 k)) in *.
  set (b := support_count (walsh_transform k f) (pow2 k)) in *.
  set (d := (Z.of_nat a - Z.of_nat b)%Z).
  assert (Hsq : (0 <= d * d)%Z) by nia.
  assert (Hexp : (d * d = Z.of_nat a * Z.of_nat a - 2 * Z.of_nat a * Z.of_nat b + Z.of_nat b * Z.of_nat b)%Z)
    by (unfold d; ring).
  nia.
Qed.

(** Exact AM–GM sum bound on even dimensions N = 2^(2m) = 4^m:
    |supp(f)| + |supp(Hf)| >= 2 * 2^m = 2 * sqrt(N) — completely sqrt-free! *)
Corollary walsh_even_dim_sum_uncertainty : forall m (f : nat -> Q),
  0 < seq_inner f f (pow2 (2 * m)) ->
  (2 * pow2 m <=
     support_count f (pow2 (2 * m)) +
     support_count (walsh_transform (2 * m) f) (pow2 (2 * m)))%nat.
Proof.
  intros m f Hpos.
  pose proof (walsh_donoho_stark_uncertainty (2 * m) f Hpos) as Hds.
  set (a := support_count f (pow2 (2 * m))) in *.
  set (b := support_count (walsh_transform (2 * m) f) (pow2 (2 * m))) in *.
  assert (Hpow_sq : pow2 (2 * m) = (pow2 m * pow2 m)%nat).
  { clear f Hpos a b Hds. induction m as [| m' IH]; [ reflexivity | ].
    replace (2 * S m')%nat with (S (S (2 * m')))%nat by lia.
    cbn [pow2]. rewrite IH. nia. }
  rewrite Hpow_sq in Hds.
  set (p := pow2 m) in *.
  set (d := (Z.of_nat a - Z.of_nat b)%Z).
  assert (Hsq : (0 <= d * d)%Z) by nia.
  set (u := (Z.of_nat a + Z.of_nat b - 2 * Z.of_nat p)%Z).
  set (v := (Z.of_nat a + Z.of_nat b + 2 * Z.of_nat p)%Z).
  assert (Huv : (u * v = d * d + 4 * (Z.of_nat a * Z.of_nat b - Z.of_nat p * Z.of_nat p))%Z)
    by (unfold u, v, d; ring).
  pose proof (pow2_pos m) as Hp. fold p in Hp.
  assert (Hvpos : (0 < v)%Z) by (unfold v; lia).
  nia.
Qed.

(** Sparse Incompressibility Theorem (Part VII.5):
    If a non-zero signal is S-sparse in time (|supp(f)| <= S), its Walsh spectrum
    has at least ceil(2^k / S) non-zero coefficients: 2^k <= S * |supp(Hf)|. *)
Corollary walsh_sparse_incompressibility : forall k (f : nat -> Q) (S_time : nat),
  0 < seq_inner f f (pow2 k) ->
  (support_count f (pow2 k) <= S_time)%nat ->
  (pow2 k <= S_time * support_count (walsh_transform k f) (pow2 k))%nat.
Proof.
  intros k f S_time Hpos Hsparse.
  pose proof (walsh_donoho_stark_uncertainty k f Hpos) as Hds.
  nia.
Qed.

(* ===================================================================== *)
(*  Part IV: Exact Sharpness for ALL k (Dirac ket 0 and Constant DC Wave) *)
(* ===================================================================== *)

Lemma had_col_zero : forall k i, had k i 0%nat == 1.
Proof.
  induction k as [| k' IH]; intro i; cbn [had].
  - reflexivity.
  - assert (Hb : Nat.leb (pow2 k') 0%nat = false) by (apply Nat.leb_gt, pow2_pos).
    rewrite Hb, andb_false_r.
    rewrite (Nat.mod_small 0%nat (pow2 k') (pow2_pos k')).
    rewrite (IH (i mod pow2 k')%nat). ring.
Qed.

Lemma had_row_zero : forall k j, had k 0%nat j == 1.
Proof.
  intros k j. rewrite had_symmetric. apply had_col_zero.
Qed.

Lemma support_count_all_nonzero : forall (g : nat -> Q) (N : nat),
  (forall j, (j < N)%nat -> ~ g j == 0) ->
  support_count g N = N.
Proof.
  intros g N. induction N as [| m IH]; intro Hnz; cbn [support_count].
  - reflexivity.
  - rewrite (IH (fun j Hj => Hnz j ltac:(lia))).
    assert (Eb : q_nonzero_b (g m) = true)
      by (apply q_nonzero_b_true_iff, Hnz; lia).
    rewrite Eb. lia.
Qed.

Lemma support_count_ket0 : forall N : nat,
  (1 <= N)%nat -> support_count (ket 0%nat) N = 1%nat.
Proof.
  intros N HN. induction N as [| m IH]; [ lia | ].
  destruct m as [| m'].
  - vm_compute. reflexivity.
  - change (support_count (ket 0%nat) (S (S m')))
      with (support_count (ket 0%nat) (S m') + if q_nonzero_b (ket 0%nat (S m')) then 1 else 0)%nat.
    rewrite (IH ltac:(lia)).
    unfold ket. cbn [Nat.eqb]. vm_compute. reflexivity.
Qed.

(** Sharpness Witness 1: Dirac delta (ket 0) achieves 1 * 2^k = 2^k for ALL k! *)
Theorem walsh_uncertainty_sharp_dirac : forall k : nat,
  support_count (ket 0%nat) (pow2 k) = 1%nat /\
  support_count (walsh_transform k (ket 0%nat)) (pow2 k) = pow2 k /\
  (support_count (ket 0%nat) (pow2 k) *
   support_count (walsh_transform k (ket 0%nat)) (pow2 k) = pow2 k)%nat.
Proof.
  intro k.
  assert (Hs1 : support_count (ket 0%nat) (pow2 k) = 1%nat).
  { apply support_count_ket0. pose proof (pow2_pos k); lia. }
  assert (Hval : forall i, walsh_transform k (ket 0%nat) i == 1).
  { intro i. unfold walsh_transform, op_apply, ket.
    transitivity (q_sum (fun j => (if Nat.eqb 0 j then 1 else 0) * had k i j) (pow2 k)).
    - apply q_sum_ext. intro j. rewrite Nat.eqb_sym. ring.
    - rewrite (q_sum_delta 1 (had k i) 0%nat (pow2 k) (pow2_pos k)).
      rewrite had_col_zero. ring. }
  assert (Hs2 : support_count (walsh_transform k (ket 0%nat)) (pow2 k) = pow2 k).
  { apply support_count_all_nonzero. intros i _.
    pose proof (Hval i). lra. }
  rewrite Hs1, Hs2. repeat split; lia.
Qed.

Definition dc_one : nat -> Q := fun _ => 1.

Lemma support_count_scale_nonzero : forall (c : Q) (g : nat -> Q) (N : nat),
  ~ c == 0 ->
  support_count (fun i => c * g i) N = support_count g N.
Proof.
  intros c g N Hc.
  induction N as [| m IH]; cbn [support_count]; [ reflexivity | ].
  rewrite IH. f_equal.
  destruct (q_nonzero_b (c * g m)) eqn:E1;
  destruct (q_nonzero_b (g m)) eqn:E2; try reflexivity.
  - apply q_nonzero_b_true_iff in E1. apply q_nonzero_b_false_iff in E2.
    exfalso; apply E1; nra.
  - apply q_nonzero_b_false_iff in E1. apply q_nonzero_b_true_iff in E2.
    exfalso; apply E2; nra.
Qed.

(** Sharpness Witness 2: Constant DC signal achieves 2^k * 1 = 2^k for ALL k! *)
Theorem walsh_uncertainty_sharp_dc : forall k : nat,
  support_count dc_one (pow2 k) = pow2 k /\
  support_count (walsh_transform k dc_one) (pow2 k) = 1%nat /\
  (support_count dc_one (pow2 k) *
   support_count (walsh_transform k dc_one) (pow2 k) = pow2 k)%nat.
Proof.
  intro k.
  assert (Hs1 : support_count dc_one (pow2 k) = pow2 k).
  { apply support_count_all_nonzero. intros j _. unfold dc_one. lra. }
  assert (Hval : forall i, (i < pow2 k)%nat ->
    walsh_transform k dc_one i == inject_Z (Z.of_nat (pow2 k)) * ket 0%nat i).
  { intros i Hi. unfold walsh_transform, op_apply, dc_one, ket.
    transitivity (q_sum (fun j => had k i j * had k 0%nat j) (pow2 k)).
    - apply q_sum_ext. intro j. rewrite had_row_zero. reflexivity.
    - rewrite (hadamard_orthogonal k i 0%nat Hi (pow2_pos k)).
      destruct (Nat.eqb i 0%nat); ring. }
  assert (Hs2 : support_count (walsh_transform k dc_one) (pow2 k) = 1%nat).
  { transitivity (support_count (fun i => inject_Z (Z.of_nat (pow2 k)) * ket 0%nat i) (pow2 k)).
    - apply support_count_ext. exact Hval.
    - rewrite support_count_scale_nonzero.
      + apply support_count_ket0. pose proof (pow2_pos k); lia.
      + intro Hc.
        pose proof (pow2_pos k) as Hp.
        assert (Hz : (0 < Z.of_nat (pow2 k))%Z) by lia.
        assert (Hq : 0 < inject_Z (Z.of_nat (pow2 k))).
        { revert Hz. generalize (Z.of_nat (pow2 k)); intros z Hz.
          unfold Qlt, inject_Z; simpl; lia. }
        lra. }
  rewrite Hs1, Hs2. repeat split; lia.
Qed.

