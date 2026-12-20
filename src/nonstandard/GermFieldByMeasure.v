(** * GermFieldByMeasure.v — what a free measure adds to the ring of germs, and what it does not

    Elements: processes nat -> Q; formulas of the ordered field without quantifiers; a measure m
    Roles:    "equal for m" = the stages of equality are a large set; the m-shadow = the number the process
              is near to on a large set of stages; a transferred statement
    Rules:    with a measure every process is equal to zero or invertible, and any two are comparable; a
              formula without quantifiers holds of processes exactly when the stages where it holds are large
    P4:       "from some stage on" passes through "and" and stops at "or": at every stage the even indicator
              is 0 or 1, and yet it is equal to neither from any stage on.  The measure is needed for "or"
              and "not" and for nothing else in these formulas.  Where the shadow is given by the process,
              every free measure gives the same one: the calculus does not see the measure.

    The measure stands as a premise in every theorem; the existence of a free one is not asserted.
    Formulas with quantifiers are outside this file; the Q-linear ones: QuantifiedLosAndLinearElimination.v.

    STATUS: 29 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa ZArith Lia Arith Bool List.
From ToS Require Import CauchyReal.
From ToS Require Import nonstandard.GermInfinitesimal nonstandard.GermRing nonstandard.GermDichotomy.
From ToS Require Import nonstandard.UltrafilterMeasure.
From ToS Require nonstandard.StandardPart.
Open Scope Q_scope.

Definition Qlt_bool (a b : Q) : bool := negb (Qle_bool b a).

Lemma Qlt_bool_iff : forall a b, Qlt_bool a b = true <-> a < b.
Proof.
  intros a b. unfold Qlt_bool. rewrite negb_true_iff. split; intro H.
  - apply Qnot_le_lt. intro K. apply Qle_bool_iff in K. congruence.
  - destruct (Qle_bool b a) eqn:E; [ | reflexivity ]. apply Qle_bool_iff in E. lra.
Qed.

Lemma Qlt_bool_false : forall a b, Qlt_bool a b = false <-> b <= a.
Proof. intros a b. unfold Qlt_bool. rewrite negb_false_iff. apply Qle_bool_iff. Qed.

(* ================================================================== *)
(** ** 1. Formulas without quantifiers                                  *)
(* ================================================================== *)

Inductive term := Var (i : nat) | Num (q : Q) | Add (s t : term) | Mul (s t : term) | Opp (s : term) | Inv (s : term).

Inductive formula := Eq (s t : term) | Lt (s t : term) | And (A B : formula) | Or (A B : formula) | Not (A : formula).

Fixpoint value (v : nat -> Q) (t : term) : Q :=
  match t with
  | Var i => v i | Num q => q | Add s t => value v s + value v t | Mul s t => value v s * value v t
  | Opp s => - value v s | Inv s => / value v s
  end.

Fixpoint holds (v : nat -> Q) (A : formula) : bool :=
  match A with
  | Eq s t => Qeq_bool (value v s) (value v t) | Lt s t => Qlt_bool (value v s) (value v t)
  | And A B => holds v A && holds v B | Or A B => holds v A || holds v B | Not A => negb (holds v A)
  end.

(** Processes in the places of the variables; a term gives a process, stage by stage. *)
Definition at_stage (e : nat -> GProc) (n : nat) : nat -> Q := fun i => e i n.
Definition process_of (e : nat -> GProc) (t : term) : GProc := fun n => value (at_stage e n) t.
Definition stages (e : nat -> GProc) (A : formula) : nat -> bool := fun n => holds (at_stage e n) A.

(* ================================================================== *)
(** ** 2. "From some stage on" passes "and" and stops at "or"           *)
(* ================================================================== *)

Definition eventually (S : nat -> bool) : Prop := cofinite S.

Theorem eventually_passes_and : forall e A B,
  eventually (stages e (And A B)) <-> (eventually (stages e A) /\ eventually (stages e B)).
Proof.
  intros e A B. split.
  - intros [N H]. split; exists N; intros n Hn; specialize (H n Hn); unfold stages in *; cbn [holds] in H;
      apply andb_true_iff in H; apply H.
  - intros [[N H] [M K]]. exists (Nat.max N M). intros n Hn. unfold stages in *. cbn [holds].
    rewrite (H n ltac:(lia)), (K n ltac:(lia)). reflexivity.
Qed.

(** A statement that holds of all rational numbers holds of all processes at every stage; from premises that
    hold from some stage on it gives a conclusion that holds from some stage on. *)
Theorem eventually_passes_conclusions : forall e A B,
  (forall v, holds v A = true -> holds v B = true) -> eventually (stages e A) -> eventually (stages e B).
Proof. intros e A B H [N K]. exists N. intros n Hn. unfold stages. apply H. exact (K n Hn). Qed.

Definition even_is_zero : formula := Eq (Var 0) (Num 0).
Definition even_is_one : formula := Eq (Var 0) (Num 1).
Definition even_stage : nat -> GProc := fun _ => even_ind.

Theorem eventually_stops_at_or :
  (forall n, stages even_stage (Or even_is_zero even_is_one) n = true) /\
  ~ eventually (stages even_stage even_is_zero) /\ ~ eventually (stages even_stage even_is_one) /\
  ~ eventually (stages even_stage (Not even_is_zero)).
Proof.
  assert (V0 : forall k, stages even_stage even_is_zero (2 * k)%nat = false).
  { intro k. unfold stages, even_is_zero, at_stage, even_stage, even_ind. cbn [holds value].
    rewrite Nat.even_mul. reflexivity. }
  assert (V1 : forall k, stages even_stage even_is_one (S (2 * k)) = false).
  { intro k. unfold stages, even_is_one, at_stage, even_stage, even_ind. cbn [holds value].
    rewrite Nat.even_succ, <- Nat.negb_even, Nat.even_mul. reflexivity. }
  assert (V2 : forall k, stages even_stage (Not even_is_zero) (S (2 * k)) = false).
  { intro k. unfold stages, even_is_zero, at_stage, even_stage, even_ind. cbn [holds value].
    rewrite Nat.even_succ, <- Nat.negb_even, Nat.even_mul. reflexivity. }
  split; [ | split; [ | split ] ].
  - intro n. unfold stages, even_is_zero, even_is_one, at_stage, even_stage, even_ind. cbn [holds value].
    destruct (Nat.even n); reflexivity.
  - intros [N H]. specialize (H (2 * N)%nat ltac:(lia)). rewrite V0 in H. discriminate.
  - intros [N H]. specialize (H (S (2 * N)) ltac:(lia)). rewrite V1 in H. discriminate.
  - intros [N H]. specialize (H (S (2 * N)) ltac:(lia)). rewrite V2 in H. discriminate.
Qed.

(* ================================================================== *)
(** ** 3. With a measure: a field with a total order                    *)
(* ================================================================== *)

Section Measure.
  Variable m : rule.
  Hypothesis U : ultrafilter m.

  Definition meq (x y : GProc) : Prop := m (fun n => Qeq_bool (x n) (y n)) = true.
  Definition mlt (x y : GProc) : Prop := m (fun n => Qlt_bool (x n) (y n)) = true.

  Lemma meq_refl : forall x, meq x x.
  Proof.
    intro x. unfold meq. rewrite (uf_ext m U _ all); [ exact (proj1 U) | ].
    intro n. apply Qeq_bool_iff. reflexivity.
  Qed.

  Lemma meq_sym : forall x y, meq x y -> meq y x.
  Proof.
    intros x y. apply (uf_mono m U). intros n H. apply Qeq_bool_iff in H. apply Qeq_bool_iff. symmetry. exact H.
  Qed.

  Lemma meq_trans : forall x y z, meq x y -> meq y z -> meq x z.
  Proof.
    intros x y z H K. apply (uf_mono m U _ _) with (2 := uf_meet m U _ _ H K). intros n E. unfold meet in E.
    apply andb_true_iff in E. destruct E as [A B]. apply Qeq_bool_iff in A. apply Qeq_bool_iff in B.
    apply Qeq_bool_iff. rewrite A. exact B.
  Qed.

  Lemma meq_add : forall x x' y y', meq x x' -> meq y y' -> meq (gadd x y) (gadd x' y').
  Proof.
    intros x x' y y' H K. apply (uf_mono m U _ _) with (2 := uf_meet m U _ _ H K). intros n E. unfold meet in E.
    apply andb_true_iff in E. destruct E as [A B]. apply Qeq_bool_iff in A. apply Qeq_bool_iff in B.
    apply Qeq_bool_iff. unfold gadd. rewrite A, B. reflexivity.
  Qed.

  Lemma meq_mul : forall x x' y y', meq x x' -> meq y y' -> meq (gmul x y) (gmul x' y').
  Proof.
    intros x x' y y' H K. apply (uf_mono m U _ _) with (2 := uf_meet m U _ _ H K). intros n E. unfold meet in E.
    apply andb_true_iff in E. destruct E as [A B]. apply Qeq_bool_iff in A. apply Qeq_bool_iff in B.
    apply Qeq_bool_iff. unfold gmul. rewrite A, B. reflexivity.
  Qed.

  (** ★ Every process is equal to zero for the measure, or invertible; and 1 is not 0. *)
  Theorem with_a_measure_the_germs_are_a_field :
    ~ meq (gconst 1) (gconst 0) /\
    forall x, meq x (gconst 0) \/ meq (gmul x (fun n => / x n)) (gconst 1).
  Proof.
    split.
    - intro H. unfold meq in H. rewrite (uf_ext m U _ none) in H; [ | intro n; reflexivity ].
      rewrite (proj1 (proj2 U)) in H. discriminate.
    - intro x. destruct (proj2 (proj2 (proj2 (proj2 U))) (fun n => Qeq_bool (x n) (gconst 0 n))) as [H | H].
      + left. exact H.
      + right. revert H. apply (uf_mono m U). intros n E. unfold compl in E. apply negb_true_iff in E.
        apply Qeq_bool_iff. unfold gmul, gconst. field. intro Z. apply Qeq_bool_iff in Z. unfold gconst in E. congruence.
  Qed.

  (** Of two processes exactly one relation holds. *)
  Theorem with_a_measure_the_order_is_total : forall x y,
    (mlt x y \/ meq x y \/ mlt y x) /\ ~ (mlt x y /\ meq x y) /\ ~ (mlt y x /\ meq x y) /\ ~ (mlt x y /\ mlt y x).
  Proof.
    intros x y.
    assert (N : forall S T, m S = true -> m T = true -> (forall n, S n = true -> T n = true -> False) -> False).
    { intros S T A B D. pose proof (uf_meet m U _ _ A B) as K. rewrite (uf_ext m U _ none) in K.
      - rewrite (proj1 (proj2 U)) in K. discriminate.
      - intro n. unfold meet, none. destruct (S n) eqn:E; [ | reflexivity ]. destruct (T n) eqn:F; [ | reflexivity ].
        exfalso. exact (D n E F). }
    split; [ | split; [ | split ] ].
    - destruct (m (fun n => Qlt_bool (x n) (y n))) eqn:E; [ left; exact E | right ].
      destruct (m (fun n => Qeq_bool (x n) (y n))) eqn:F; [ left; exact F | right ].
      unfold mlt. assert (A : m (compl (fun n => Qlt_bool (x n) (y n))) = true) by (rewrite (uf_compl m U), E; reflexivity).
      assert (B : m (compl (fun n => Qeq_bool (x n) (y n))) = true) by (rewrite (uf_compl m U), F; reflexivity).
      apply (uf_mono m U _ _) with (2 := uf_meet m U _ _ A B). intros n H. unfold meet, compl in H.
      apply andb_true_iff in H. destruct H as [H1 H2]. apply negb_true_iff in H1. apply negb_true_iff in H2.
      apply Qlt_bool_false in H1. apply Qlt_bool_iff. apply Qle_lteq in H1. destruct H1 as [H1 | H1]; [ exact H1 | ].
      exfalso. symmetry in H1. apply Qeq_bool_iff in H1. congruence.
    - intros [A B]. apply (N _ _ A B). intros n H K. apply Qlt_bool_iff in H. apply Qeq_bool_iff in K. lra.
    - intros [A B]. apply (N _ _ A B). intros n H K. apply Qlt_bool_iff in H. apply Qeq_bool_iff in K. lra.
    - intros [A B]. apply (N _ _ A B). intros n H K. apply Qlt_bool_iff in H. apply Qlt_bool_iff in K. lra.
  Qed.

  (** Truth about processes, read with "and", "or", "not" of the language itself. *)
  Fixpoint true_of (e : nat -> GProc) (A : formula) : Prop :=
    match A with
    | Eq s t => meq (process_of e s) (process_of e t)
    | Lt s t => mlt (process_of e s) (process_of e t)
    | And A B => true_of e A /\ true_of e B
    | Or A B => true_of e A \/ true_of e B
    | Not A => ~ true_of e A
    end.

  (** ★ A formula without quantifiers is true of processes exactly when its stages of truth are large. *)
  Theorem truth_is_read_stage_by_stage : forall e A, true_of e A <-> m (stages e A) = true.
  Proof.
    intros e A. induction A as [ s t | s t | A IHA B IHB | A IHA B IHB | A IHA ]; cbn [true_of].
    - reflexivity.
    - reflexivity.
    - rewrite IHA, IHB. split.
      + intros [H K]. exact (uf_meet m U _ _ H K).
      + intro H. split; revert H; apply (uf_mono m U); intros n H; unfold stages in *; cbn [holds] in H;
          apply andb_true_iff in H; apply H.
    - rewrite IHA, IHB. change (stages e (Or A B)) with (join (stages e A) (stages e B)).
      rewrite (uf_join m U), orb_true_iff. reflexivity.
    - rewrite IHA. change (stages e (Not A)) with (compl (stages e A)). rewrite (uf_compl m U), negb_true_iff.
      destruct (m (stages e A)); split; intro H; try reflexivity; try discriminate; exfalso; apply H; reflexivity.
  Qed.

  (** Transfer: what holds of all rational numbers holds of all processes, and back. *)
  Theorem transfer_without_quantifiers : forall A,
    (forall v, holds v A = true) <-> (forall e, true_of e A).
  Proof.
    intro A. split.
    - intros H e. apply truth_is_read_stage_by_stage. rewrite (uf_ext m U _ all); [ exact (proj1 U) | ].
      intro n. unfold stages, all. apply H.
    - intros H v. specialize (H (fun i _ => v i)). apply truth_is_read_stage_by_stage in H.
      destruct (holds v A) eqn:E; [ reflexivity | ]. rewrite (uf_ext m U _ none) in H.
      + rewrite (proj1 (proj2 U)) in H. discriminate.
      + intro n. exact E.
  Qed.

  (* ================================================================ *)
  (** ** 4. The shadow for a measure                                   *)
  (* ================================================================ *)

  Definition near (x : GProc) (L eps : Q) : nat -> bool := fun n => Qlt_bool (Qabs (x n - L)) eps.
  Definition mshadow (x : GProc) (L : Q) : Prop := forall eps, 0 < eps -> m (near x L eps) = true.

  Lemma mshadow_unique : forall x L M, mshadow x L -> mshadow x M -> L == M.
  Proof.
    intros x L M H K. destruct (Qeq_dec L M) as [E | E]; [ exact E | exfalso ].
    assert (P : 0 < Qabs (L - M)).
    { destruct (Qlt_le_dec 0 (Qabs (L - M))) as [P | P]; [ exact P | ]. exfalso. apply E.
      pose proof (Qle_Qabs (L - M)). pose proof (Qle_Qabs (- (L - M))). rewrite Qabs_opp in *. lra. }
    pose proof (uf_meet m U _ _ (H (Qabs (L - M) * (1 # 2)) ltac:(lra)) (K (Qabs (L - M) * (1 # 2)) ltac:(lra))) as C.
    rewrite (uf_ext m U _ none) in C; [ rewrite (proj1 (proj2 U)) in C; discriminate | ].
    intro n. unfold meet, near, none. destruct (Qlt_bool (Qabs (x n - L)) _) eqn:A; [ | reflexivity ].
    destruct (Qlt_bool (Qabs (x n - M)) _) eqn:B; [ | reflexivity ]. exfalso.
    apply Qlt_bool_iff in A. apply Qlt_bool_iff in B.
    assert (D : L - M == (x n - M) + - (x n - L)) by ring.
    pose proof (Qabs_triangle (x n - M) (- (x n - L))) as T. rewrite <- (Qabs_wd _ _ D), Qabs_opp in T. lra.
  Qed.

  (** The bisection that the measure carries out on a bounded process. *)
  Definition between (x : GProc) (a b : Q) : nat -> bool := fun n => Qle_bool a (x n) && Qle_bool (x n) b.

  Fixpoint halves (x : GProc) (B : Q) (k : nat) : Q * Q :=
    match k with
    | O => (- B, B)
    | S k => let (a, b) := halves x B k in
             if m (between x a ((a + b) * (1 # 2))) then (a, (a + b) * (1 # 2)) else ((a + b) * (1 # 2), b)
    end.

  Fixpoint half_power (k : nat) : Q := match k with O => 1 | S k => half_power k * (1 # 2) end.

  Lemma half_power_pos : forall k, 0 < half_power k.
  Proof. induction k as [ | k IH ]; cbn [half_power]; lra. Qed.

  Lemma half_power_delta : forall k, half_power k <= delta k.
  Proof.
    assert (E : forall k, half_power k * Qsn k <= 1).
    { induction k as [ | k IH ].
      - vm_compute. discriminate.
      - cbn [half_power]. assert (S1 : Qsn (S k) == Qsn k + 1).
        { unfold Qsn. rewrite (Nat2Z.inj_succ (S k)), <- Z.add_1_r, inject_Z_plus. reflexivity. }
        assert (S2 : 1 <= Qsn k).
        { unfold Qsn. change 1 with (inject_Z 1). rewrite <- Zle_Qle. lia. }
        rewrite S1. pose proof (half_power_pos k).
        assert (P : half_power k * 1 <= half_power k * Qsn k) by (apply Qmult_le_l; assumption).
        assert (R : half_power k * (1 # 2) * (Qsn k + 1) == (1 # 2) * (half_power k * Qsn k) + (1 # 2) * (half_power k * 1)) by ring.
        rewrite R. lra. }
    intro k. unfold delta. pose proof (Qsn_pos k) as P.
    apply Qle_trans with (1 / Qsn k); [ apply Qle_shift_div_l; [ exact P | exact (E k) ]
      | unfold Qdiv; rewrite Qmult_1_l; apply Qle_refl ].
  Qed.

  Variable x : GProc.
  Variable B : Q.
  Hypothesis HB : 0 < B.
  Hypothesis Bound : forall n, Qabs (x n) <= B.

  Lemma halves_hold : forall k,
    m (between x (fst (halves x B k)) (snd (halves x B k))) = true /\
    snd (halves x B k) - fst (halves x B k) == 2 * B * half_power k.
  Proof.
    induction k as [ | k [IH1 IH2] ].
    - cbn [halves fst snd half_power]. split; [ | ring ].
      rewrite (uf_ext m U _ all); [ exact (proj1 U) | ]. intro n. unfold between, all.
      specialize (Bound n). apply Qabs_Qle_condition in Bound. apply andb_true_iff.
      split; apply Qle_bool_iff; lra.
    - cbn [halves]. destruct (halves x B k) as [a b]. cbn [fst snd] in IH1, IH2.
      destruct (m (between x a ((a + b) * (1 # 2)))) eqn:E; cbn [fst snd half_power]; (split; [ | lra ]).
      + exact E.
      + assert (N : m (compl (between x a ((a + b) * (1 # 2)))) = true) by (rewrite (uf_compl m U), E; reflexivity).
        apply (uf_mono m U _ _) with (2 := uf_meet m U _ _ IH1 N). intros n H. unfold meet, compl, between in *.
        apply andb_true_iff in H. destruct H as [H K]. apply andb_true_iff in H. destruct H as [H1 H2].
        rewrite H1 in K. cbn [andb] in K. apply negb_true_iff in K. apply andb_true_iff. split; [ | exact H2 ].
        apply Qle_bool_iff. destruct (Qlt_le_dec ((a + b) * (1 # 2)) (x n)) as [L | L]; [ lra | ].
        apply Qle_bool_iff in L. congruence.
  Qed.

  Lemma halves_nest : forall j k, (k <= j)%nat ->
    fst (halves x B k) <= fst (halves x B j) /\ snd (halves x B j) <= snd (halves x B k).
  Proof.
    induction j as [ | j IH ]; intros k Hk.
    - replace k with 0%nat by lia. split; apply Qle_refl.
    - destruct (Nat.eq_dec k (S j)) as [-> | Hne]; [ split; apply Qle_refl | ].
      destruct (IH k ltac:(lia)) as [L R]. pose proof (proj2 (halves_hold j)) as W. pose proof (half_power_pos j) as P.
      assert (Q : 0 < 2 * B * half_power j) by (apply Qmult_lt_0_compat; lra).
      cbn [halves]. destruct (halves x B j) as [a b]. cbn [fst snd] in *.
      destruct (m (between x a ((a + b) * (1 # 2)))); cbn [fst snd]; split; lra.
  Qed.

  Definition left_end (k : nat) : Q := fst (halves x B k).

  Lemma width_is_small : g_infinitesimal (fun k => 2 * B * half_power k).
  Proof.
    intros eps Heps. destruct (finite_times_infinitesimal (gconst (2 * B)) delta (gconst_finite _) delta_infinitesimal eps Heps) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn). unfold gmul, gconst in HN.
    pose proof (half_power_pos n) as P. pose proof (half_power_delta n) as D.
    assert (D0 : 0 < delta n) by (unfold delta; apply Qinv_lt_0_compat; apply Qsn_pos).
    assert (E : 2 * B * half_power n <= 2 * B * delta n) by (apply Qmult_le_l; lra).
    assert (A0 : 0 <= 2 * B * half_power n) by (apply Qlt_le_weak, Qmult_lt_0_compat; lra).
    assert (A1 : 0 <= 2 * B * delta n) by lra. rewrite Qabs_pos in HN |- *; lra.
  Qed.

  Lemma left_end_cauchy : is_cauchy left_end.
  Proof.
    intros eps Heps. destruct (width_is_small eps Heps) as [N HN]. exists N. intros i j Hi Hj.
    specialize (HN N (le_n N)). pose proof (proj2 (halves_hold N)) as W. pose proof (half_power_pos N) as P.
    destruct (halves_nest i N Hi) as [A1 A2]. destruct (halves_nest j N Hj) as [B1 B2].
    pose proof (proj2 (halves_hold i)) as Wi. pose proof (proj2 (halves_hold j)) as Wj.
    pose proof (half_power_pos i) as Pi. pose proof (half_power_pos j) as Pj.
    assert (Qi : 0 < 2 * B * half_power i) by (apply Qmult_lt_0_compat; lra).
    assert (Qj : 0 < 2 * B * half_power j) by (apply Qmult_lt_0_compat; lra).
    pose proof (Qle_Qabs (2 * B * half_power N)). unfold left_end. apply Qabs_Qlt_condition. lra.
  Qed.

  (** ★ The measure finds a shadow for every bounded process: a Cauchy process, whose stages the given one is
      near to on a large set. *)
  Theorem a_bounded_process_gets_a_shadow : exists P : CauchySeq, forall eps, 0 < eps ->
    exists K, forall k, (K <= k)%nat -> m (near x (cs_seq P k) eps) = true.
  Proof.
    exists (mkCauchy left_end left_end_cauchy). intros eps Heps. cbn [cs_seq].
    destruct (width_is_small eps Heps) as [N HN]. exists N. intros k Hk. specialize (HN k Hk).
    destruct (halves_hold k) as [H W]. revert H. apply (uf_mono m U). intros n H. unfold between in H.
    apply andb_true_iff in H. destruct H as [H1 H2]. apply Qle_bool_iff in H1. apply Qle_bool_iff in H2.
    unfold near, left_end. apply Qlt_bool_iff. pose proof (Qle_Qabs (2 * B * half_power k)).
    rewrite Qabs_pos; lra.
  Qed.
End Measure.

(* ================================================================== *)
(** ** 5. A free measure: the calculus does not see it                  *)
(* ================================================================== *)

(** ★ If the process has a shadow, every free measure gives this shadow and no other. *)
Theorem the_shadow_does_not_depend_on_the_measure : forall x L, StandardPart.converges x L ->
  forall m, ultrafilter m -> free m -> mshadow m x L /\ forall M, mshadow m x M -> M == L.
Proof.
  intros x L H m U F.
  assert (S : mshadow m x L).
  { intros eps Heps. apply (free_cofinite m U F). destruct (H eps Heps) as [N HN]. exists N. intros n Hn.
    unfold near. apply Qlt_bool_iff. apply Qabs_Qlt_condition. exact (HN n Hn). }
  split; [ exact S | ]. intros M K. exact (mshadow_unique m U x M L K S).
Qed.

(** The same for a Cauchy process without a rational value: its stages are near to the process itself for
    every free measure, and a Cauchy process with this property is the same number of Part IV. *)
Theorem a_cauchy_process_is_its_own_shadow : forall (P : CauchySeq) m, ultrafilter m -> free m ->
  (forall eps, 0 < eps -> exists K, forall k, (K <= k)%nat -> m (near (cs_seq P) (cs_seq P k) eps) = true) /\
  (forall R : CauchySeq,
     (forall eps, 0 < eps -> exists K, forall k, (K <= k)%nat -> m (near (cs_seq P) (cs_seq R k) eps) = true) ->
     cauchy_equiv P R).
Proof.
  intros P m U F. split.
  - intros eps Heps. destruct (cs_cauchy P eps Heps) as [N HN]. exists N. intros k Hk.
    apply (free_cofinite m U F). exists N. intros n Hn. unfold near. apply Qlt_bool_iff. exact (HN n k Hn Hk).
  - intros R H eps Heps. assert (H3 : 0 < eps * (1 # 3)) by lra.
    destruct (cs_cauchy P _ H3) as [N HN]. destruct (H _ H3) as [K HK]. exists (Nat.max N K). intros k Hk.
    specialize (HK k ltac:(lia)).
    destruct (Qlt_le_dec (Qabs (cs_seq P k - cs_seq R k)) eps) as [L | L]; [ exact L | exfalso ].
    rewrite F in HK; [ discriminate | ]. exists N. intros n Hn. unfold near. apply Qlt_bool_false.
    specialize (HN k n ltac:(lia) Hn).
    assert (E : cs_seq P k - cs_seq R k == (cs_seq P k - cs_seq P n) + (cs_seq P n - cs_seq R k)) by ring.
    pose proof (Qabs_triangle (cs_seq P k - cs_seq P n) (cs_seq P n - cs_seq R k)) as T.
    rewrite <- (Qabs_wd _ _ E) in T. lra.
Qed.

Lemma alt_shadow_for_a_measure : forall m, ultrafilter m ->
  mshadow m StandardPart.alt (if m Nat.even then 1 else - (1)).
Proof.
  intros m U eps Heps. destruct (m Nat.even) eqn:E.
  - revert E. apply (uf_mono m U). intros n K. unfold near, StandardPart.alt. rewrite K. apply Qlt_bool_iff.
    rewrite Qabs_pos; lra.
  - assert (C : m (compl Nat.even) = true) by (rewrite (uf_compl m U), E; reflexivity).
    revert C. apply (uf_mono m U). intros n K. unfold compl in K. apply negb_true_iff in K.
    unfold near, StandardPart.alt. rewrite K. apply Qlt_bool_iff. rewrite (Qabs_wd _ 0); [ rewrite Qabs_pos; lra | ring ].
Qed.

(** The principal measure "look at the stage k" makes of the processes the rational numbers themselves: two
    processes are equal for it exactly when they agree at the stage k. *)
Theorem a_look_gives_the_rationals : forall k,
  (forall x y, meq (look k) x y <-> x k == y k) /\
  (forall x, meq (look k) x (gconst (x k))).
Proof.
  intro k. split.
  - intros x y. unfold meq, look. apply Qeq_bool_iff.
  - intro x. unfold meq, look. apply Qeq_bool_iff. reflexivity.
Qed.

(** The oscillator gets a shadow from every measure, and from two free measures two opposite ones. *)
Theorem the_shadow_of_the_oscillator_is_the_measure_s_own : forall m, ultrafilter m -> free m ->
  exists m1 m2, (ultrafilter m1 /\ free m1 /\ mshadow m1 StandardPart.alt 1) /\
                (ultrafilter m2 /\ free m2 /\ mshadow m2 StandardPart.alt (- (1))).
Proof.
  intros m U F. destruct (no_free_measure_is_distinguished m U F) as [[m1 [U1 [F1 E1]]] [m2 [U2 [F2 E2]]]].
  exists m1, m2. split; (split; [ assumption | split; [ assumption | ] ]).
  - pose proof (alt_shadow_for_a_measure m1 U1) as H. rewrite E1 in H. exact H.
  - pose proof (alt_shadow_for_a_measure m2 U2) as H. rewrite E2 in H. exact H.
Qed.

(** Infinitely small and not zero, infinitely large: the order of the field with a free measure is not
    Archimedean. *)
Theorem the_field_is_not_archimedean : forall m, ultrafilter m -> free m -> forall q, 0 < q ->
  mlt m (gconst 0) delta /\ mlt m delta (gconst q) /\ mlt m (gconst q) omega.
Proof.
  intros m U F q Hq. split; [ | split ]; apply (free_cofinite m U F).
  - exists 0%nat. intros n _. apply Qlt_bool_iff. unfold gconst, delta. apply Qinv_lt_0_compat. apply Qsn_pos.
  - destruct (delta_infinitesimal q Hq) as [N HN]. exists N. intros n Hn. apply Qlt_bool_iff. unfold gconst.
    specialize (HN n Hn). pose proof (Qle_Qabs (delta n)). lra.
  - destruct (omega_infinite q) as [N HN]. exists N. intros n Hn. apply Qlt_bool_iff. unfold gconst.
    specialize (HN n Hn). unfold omega in *. pose proof (Qsn_pos n). rewrite Qabs_pos in HN; lra.
Qed.

(** ★ CAPSTONE. *)
Theorem what_the_measure_adds_and_what_it_does_not :
  (forall m, ultrafilter m -> forall x, meq m x (gconst 0) \/ meq m (gmul x (fun n => / x n)) (gconst 1)) /\
  (forall m, ultrafilter m -> forall A, (forall v, holds v A = true) <-> (forall e, true_of m e A)) /\
  (~ eventually (stages even_stage even_is_zero) /\ ~ eventually (stages even_stage (Not even_is_zero))) /\
  (forall x L, StandardPart.converges x L -> forall m, ultrafilter m -> free m -> mshadow m x L).
Proof.
  split; [ intros m U; exact (proj2 (with_a_measure_the_germs_are_a_field m U)) | split; [ | split ] ].
  - exact transfer_without_quantifiers.
  - destruct eventually_stops_at_or as [_ [A [_ B]]]. split; assumption.
  - intros x L H m U F. exact (proj1 (the_shadow_does_not_depend_on_the_measure x L H m U F)).
Qed.
