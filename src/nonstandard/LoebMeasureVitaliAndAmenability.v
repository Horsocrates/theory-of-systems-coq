(** * LoebMeasureVitaliAndAmenability.v — hyperfinite counting measure and its shadow (Loeb pre-measure), Evens density 1/2, Folner averages on Z, and Vitali/Hamel anchors

    Elements: internal hyperfinite predicates A : nat -> nat -> bool on grids {0, ..., n};
              integer sets S : Z -> bool with symmetric Folner windows [-n, n];
              CauchySeq reals and Q-additive maps
    Roles:    hyperfinite_prob A = stage-n counting probability |{k <= n : A n k}| / (n + 1);
              loeb_premeasure A L = constructive rational Loeb shadow;
              is_loeb_shadow_m m A P = CauchySeq shadow of the counting probability under an ultrafilter m;
              folner_Z S = symmetric Folner average on Z, shift-invariant up to an infinitesimal
    Rules:    the length b - a of a grid interval [a, b) in [0, 1] and the density 1/2 of Evens and Odds
              hold at 0 axioms without any ultrafilter; every ultrafilter m gives every internal set a
              CauchySeq shadow of its counting probability, unique up to cauchy_equiv, finitely additive,
              and agreeing with loeb_premeasure under every free measure (the sigma-additive Loeb
              extension is not formalized); symmetric Folner averages on Z are shift-invariant up to an
              infinitesimal germ, so Z has no doubling of decidable pieces by translations (in contrast
              to the two rational rotations of ParadoxicalDoubling.v); the arithmetic core of the Vitali
              argument, WLPO from deciding equality to 0, and Cauchy-Hamel rigidity anchor Chapter 19.6
    P4:       where a hyperfinite counting ratio stabilizes, its shadow is a process invariant
              needing no ultrafilter (intervals, Evens); where it oscillates, the ultrafilter picks a
              CauchySeq shadow; translations of Z keep the Folner average, while the two rotations of
              ParadoxicalDoubling.v admit no kept measure — both at 0 axioms.

    STATUS: 66 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa ZArith Lia Arith Bool List.
Import ListNotations.
From ToS Require Import CauchyReal.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import nonstandard.GermInfinitesimal nonstandard.GermRing nonstandard.GermDichotomy.
From ToS Require Import nonstandard.UltrafilterMeasure nonstandard.GermFieldByMeasure.
From ToS Require Import nonstandard.DerivativeEveryInfinitesimal.
From ToS Require Import nonstandard.InfinitesimalCalculusAndTranscendentals.
From ToS Require nonstandard.StandardPart.

Open Scope Q_scope.

(* ================================================================== *)
(** ** 1. Hyperfinite counting probability and Loeb pre-measure       *)
(* ================================================================== *)

Definition bweight (b : bool) : nat := if b then 1%nat else 0%nat.

Fixpoint count_up_to (P : nat -> bool) (n : nat) : nat :=
  match n with
  | O => bweight (P 0%nat)
  | S k => (count_up_to P k + bweight (P (S k)))%nat
  end.

Lemma count_up_to_le : forall P n,
  (count_up_to P n <= S n)%nat.
Proof.
  intros P n. induction n as [| k IH]; cbn [count_up_to]; unfold bweight.
  - destruct (P 0%nat); lia.
  - destruct (P (S k)); lia.
Qed.

Lemma count_up_to_all : forall n,
  count_up_to (fun _ => true) n = S n.
Proof.
  induction n as [| k IH]; cbn [count_up_to bweight]; lia.
Qed.

Lemma count_up_to_none : forall n,
  count_up_to (fun _ => false) n = 0%nat.
Proof.
  induction n as [| k IH]; cbn [count_up_to bweight]; lia.
Qed.

Lemma count_up_to_compl : forall P n,
  (count_up_to P n + count_up_to (fun k => negb (P k)) n = S n)%nat.
Proof.
  intros P n. induction n as [| k IH]; cbn [count_up_to]; unfold bweight.
  - destruct (P 0%nat); cbn [negb]; lia.
  - destruct (P (S k)); cbn [negb]; lia.
Qed.

Lemma count_up_to_mono : forall P R n,
  (forall k, (k <= n)%nat -> P k = true -> R k = true) ->
  (count_up_to P n <= count_up_to R n)%nat.
Proof.
  intros P R n. induction n as [| k IH]; intro Hsub; cbn [count_up_to].
  - specialize (Hsub 0%nat (le_n 0%nat)). unfold bweight.
    destruct (P 0%nat) eqn:Ep; [ rewrite (Hsub eq_refl); lia | destruct (R 0%nat); lia ].
  - assert (Hprev : (count_up_to P k <= count_up_to R k)%nat)
      by (apply IH; intros j Hj; apply Hsub; lia).
    specialize (Hsub (S k) (le_n (S k))). unfold bweight.
    destruct (P (S k)) eqn:Ep; [ rewrite (Hsub eq_refl); lia | destruct (R (S k)); lia ].
Qed.

Lemma count_up_to_disjoint_add : forall P R n,
  (forall k, (k <= n)%nat -> P k && R k = false) ->
  count_up_to (fun k => P k || R k) n = (count_up_to P n + count_up_to R n)%nat.
Proof.
  intros P R n. induction n as [| k IH]; intro Hdis; cbn [count_up_to].
  - specialize (Hdis 0%nat (le_n 0%nat)). unfold bweight.
    destruct (P 0%nat), (R 0%nat); try discriminate; cbn [orb]; lia.
  - rewrite (IH (fun j Hj => Hdis j ltac:(lia))).
    specialize (Hdis (S k) (le_n (S k))). unfold bweight.
    destruct (P (S k)), (R (S k)); try discriminate; cbn [orb]; lia.
Qed.

Lemma count_up_to_zero_of_false : forall P n,
  (forall k, (k <= n)%nat -> P k = false) ->
  count_up_to P n = 0%nat.
Proof.
  intros P n. induction n as [| k IH]; intro H; cbn [count_up_to].
  - rewrite (H 0%nat (le_n 0%nat)). reflexivity.
  - rewrite (H (S k) (le_n (S k))), (IH (fun j Hj => H j ltac:(lia))). reflexivity.
Qed.

Lemma count_up_to_singleton_le_1 : forall (k0 n : nat),
  (count_up_to (fun k => Nat.eqb k k0) n <= 1)%nat.
Proof.
  intros k0 n. induction n as [| k IH]; cbn [count_up_to]; unfold bweight.
  - destruct (Nat.eqb 0 k0); lia.
  - destruct (Nat.eqb (S k) k0) eqn:E; [ | lia ].
    apply Nat.eqb_eq in E. subst k0.
    rewrite (count_up_to_zero_of_false (fun j => Nat.eqb j (S k)) k
      (fun j Hj => proj2 (Nat.eqb_neq j (S k)) ltac:(lia))).
    lia.
Qed.

(** Stage-n hyperfinite counting probability on {0, ..., n}. *)
Definition hyperfinite_prob (A : nat -> nat -> bool) : GProc :=
  fun n => inject_Z (Z.of_nat (count_up_to (A n) n)) / Qsn n.

Lemma hyperfinite_prob_bounds : forall A n,
  0 <= hyperfinite_prob A n /\ hyperfinite_prob A n <= 1.
Proof.
  intros A n. unfold hyperfinite_prob.
  pose proof (Qsn_pos n) as Hpos.
  pose proof (count_up_to_le (A n) n) as Hle.
  assert (Hc_nn : 0 <= inject_Z (Z.of_nat (count_up_to (A n) n)))
    by (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
  assert (Hc_ub : inject_Z (Z.of_nat (count_up_to (A n) n)) <= Qsn n)
    by (unfold Qsn; rewrite <- Zle_Qle; lia).
  split.
  - unfold Qdiv. apply Qmult_le_0_compat; [ exact Hc_nn | apply Qlt_le_weak, Qinv_lt_0_compat; exact Hpos ].
  - apply Qle_shift_div_r; [ exact Hpos | lra ].
Qed.

Lemma hyperfinite_prob_abs_le_1 : forall A n,
  Qabs (hyperfinite_prob A n) <= 1.
Proof.
  intros A n. destruct (hyperfinite_prob_bounds A n) as [H0 H1].
  rewrite (Qabs_pos _ H0). exact H1.
Qed.

Lemma hyperfinite_prob_all : forall n,
  hyperfinite_prob (fun _ _ => true) n == 1.
Proof.
  intro n. unfold hyperfinite_prob. rewrite count_up_to_all.
  unfold Qsn. pose proof (Qsn_pos n) as Hpos. unfold Qsn in Hpos.
  field. lra.
Qed.

Lemma hyperfinite_prob_none : forall n,
  hyperfinite_prob (fun _ _ => false) n == 0.
Proof.
  intro n. unfold hyperfinite_prob. rewrite count_up_to_none.
  pose proof (Qsn_pos n). cbn [Z.of_nat inject_Z]. field. lra.
Qed.

Lemma hyperfinite_prob_compl : forall A n,
  hyperfinite_prob (fun p k => negb (A p k)) n == 1 - hyperfinite_prob A n.
Proof.
  intros A n. unfold hyperfinite_prob.
  pose proof (count_up_to_compl (A n) n) as Hc.
  assert (Hz : (Z.of_nat (count_up_to (A n) n) + Z.of_nat (count_up_to (fun k => negb (A n k)) n) =
                Z.of_nat (S n))%Z) by lia.
  assert (Hq : inject_Z (Z.of_nat (count_up_to (A n) n)) +
               inject_Z (Z.of_nat (count_up_to (fun k => negb (A n k)) n)) == Qsn n).
  { unfold Qsn. rewrite <- inject_Z_plus, Hz. reflexivity. }
  pose proof (Qsn_pos n) as Hpos.
  apply (Qmult_inj_r _ _ (Qsn n) ltac:(lra)).
  assert (E1 : inject_Z (Z.of_nat (count_up_to (fun k => negb (A n k)) n)) / Qsn n * Qsn n ==
               inject_Z (Z.of_nat (count_up_to (fun k => negb (A n k)) n))) by (field; lra).
  assert (E2 : (1 - inject_Z (Z.of_nat (count_up_to (A n) n)) / Qsn n) * Qsn n ==
               Qsn n - inject_Z (Z.of_nat (count_up_to (A n) n))) by (field; lra).
  lra.
Qed.

Lemma hyperfinite_prob_mono : forall A B n,
  (forall k, (k <= n)%nat -> A n k = true -> B n k = true) ->
  hyperfinite_prob A n <= hyperfinite_prob B n.
Proof.
  intros A B n Hsub. unfold hyperfinite_prob, Qdiv.
  pose proof (Qsn_pos n) as Hpos.
  pose proof (count_up_to_mono (A n) (B n) n Hsub) as Hle.
  apply Qmult_le_compat_r; [ rewrite <- Zle_Qle; lia | apply Qlt_le_weak, Qinv_lt_0_compat; exact Hpos ].
Qed.

Lemma hyperfinite_prob_disjoint_add : forall A B n,
  (forall k, (k <= n)%nat -> A n k && B n k = false) ->
  hyperfinite_prob (fun p k => A p k || B p k) n == hyperfinite_prob A n + hyperfinite_prob B n.
Proof.
  intros A B n Hdis. unfold hyperfinite_prob.
  rewrite (count_up_to_disjoint_add (A n) (B n) n Hdis).
  rewrite Nat2Z.inj_add, inject_Z_plus.
  pose proof (Qsn_pos n). field. lra.
Qed.

(** Constructive rational Loeb pre-measure (no ultrafilter needed where counting density converges). *)
Definition loeb_premeasure (A : nat -> nat -> bool) (L : Q) : Prop :=
  StandardPart.converges (hyperfinite_prob A) L.

Lemma loeb_premeasure_unique : forall A L1 L2,
  loeb_premeasure A L1 -> loeb_premeasure A L2 -> L1 == L2.
Proof.
  intros A L1 L2 H1 H2. exact (StandardPart.shadow_unique _ L1 L2 H1 H2).
Qed.

Lemma loeb_premeasure_bounds : forall A L,
  loeb_premeasure A L -> 0 <= L /\ L <= 1.
Proof.
  intros A L HL. split.
  - destruct (Qlt_le_dec L 0) as [Hneg | Hnn]; [ exfalso | exact Hnn ].
    destruct (HL (- L) ltac:(lra)) as [N HN].
    destruct (HN N (le_n N)) as [_ Hup].
    destruct (hyperfinite_prob_bounds A N) as [H0 _]. lra.
  - destruct (Qlt_le_dec 1 L) as [Hgt | Hle1]; [ exfalso | exact Hle1 ].
    destruct (HL (L - 1) ltac:(lra)) as [N HN].
    destruct (HN N (le_n N)) as [Hlow _].
    destruct (hyperfinite_prob_bounds A N) as [_ H1]. lra.
Qed.

Theorem loeb_premeasure_compl : forall A L,
  loeb_premeasure A L ->
  loeb_premeasure (fun p k => negb (A p k)) (1 - L).
Proof.
  intros A L HL eps Heps.
  destruct (HL eps Heps) as [N HN]. exists N. intros n Hn.
  pose proof (hyperfinite_prob_compl A n) as Hc.
  destruct (HN n Hn) as [H1 H2]. split; lra.
Qed.

Theorem loeb_premeasure_disjoint_add : forall A B LA LB,
  (forall n k, (k <= n)%nat -> A n k && B n k = false) ->
  loeb_premeasure A LA ->
  loeb_premeasure B LB ->
  loeb_premeasure (fun p k => A p k || B p k) (LA + LB).
Proof.
  intros A B LA LB Hdis HA HB.
  apply (converges_ext (gadd (hyperfinite_prob A) (hyperfinite_prob B))).
  - intro n. symmetry. exact (hyperfinite_prob_disjoint_add A B n (Hdis n)).
  - exact (converges_add _ _ LA LB HA HB).
Qed.

Theorem loeb_premeasure_singleton_zero : forall k0 : nat,
  loeb_premeasure (fun _ k => Nat.eqb k k0) 0.
Proof.
  intro k0. apply converges_to_zero_iff_infinitesimal.
  intros eps Heps. destruct (delta_infinitesimal eps Heps) as [N HN].
  exists N. intros n Hn. specialize (HN n Hn).
  destruct (hyperfinite_prob_bounds (fun _ k => Nat.eqb k k0) n) as [H0 _].
  rewrite (Qabs_pos _ H0).
  pose proof (delta_positive n) as Hd. rewrite (Qabs_pos (delta n)) in HN by lra.
  assert (Hle : hyperfinite_prob (fun _ k => Nat.eqb k k0) n <= delta n).
  { unfold hyperfinite_prob, delta, Qdiv.
    pose proof (count_up_to_singleton_le_1 k0 n) as Hc.
    pose proof (Qsn_pos n) as Hs.
    assert (Hq : inject_Z (Z.of_nat (count_up_to (fun k => Nat.eqb k k0) n)) <= 1)
      by (change 1 with (inject_Z 1); rewrite <- Zle_Qle; lia).
    apply Qle_trans with (1 * / Qsn n);
      [ apply Qmult_le_compat_r; [ exact Hq | apply Qlt_le_weak, Qinv_lt_0_compat; exact Hs ] | lra ]. }
  lra.
Qed.

(* ================================================================== *)
(** ** 2. Evens density 1/2 and the length of a grid interval [a, b)  *)
(* ================================================================== *)

Lemma count_evens_formula : forall n : nat,
  (2 * count_up_to Nat.even n = S n + bweight (Nat.even n))%nat.
Proof.
  induction n as [| k IH]; cbn [count_up_to]; unfold bweight in *.
  - reflexivity.
  - rewrite Nat.even_succ, <- Nat.negb_even.
    destruct (Nat.even k); cbn [negb]; lia.
Qed.

(** ★ Machine-checked proof of the Chapter 19.4 / 19.5 claim:
      the set of even stages is undecided by Frechet, yet has exact Loeb/asymptotic density 1/2! *)
Theorem evens_loeb_density_half :
  loeb_premeasure (fun _ k => Nat.even k) (1 # 2).
Proof.
  apply converges_qabs_iff. intros eps Heps.
  destruct (delta_infinitesimal eps Heps) as [N HN].
  exists N. intros n Hn. specialize (HN n Hn).
  pose proof (delta_positive n) as Hd. rewrite (Qabs_pos (delta n)) in HN by lra.
  unfold hyperfinite_prob.
  pose proof (count_evens_formula n) as Hce.
  pose proof (Qsn_pos n) as Hs.
  assert (Hz : (2 * Z.of_nat (count_up_to Nat.even n) =
                Z.of_nat (S n) + Z.of_nat (bweight (Nat.even n)))%Z) by lia.
  assert (Hq : 2 * inject_Z (Z.of_nat (count_up_to Nat.even n)) ==
               Qsn n + inject_Z (Z.of_nat (bweight (Nat.even n)))).
  { unfold Qsn.
    change 2 with (inject_Z 2). rewrite <- inject_Z_mult, <- inject_Z_plus, Hz. reflexivity. }
  assert (Ediff : inject_Z (Z.of_nat (count_up_to Nat.even n)) / Qsn n - (1 # 2) ==
                  inject_Z (Z.of_nat (bweight (Nat.even n))) / (2 * Qsn n)).
  { apply (Qmult_inj_r _ _ (2 * Qsn n) ltac:(lra)).
    assert (E1 : (inject_Z (Z.of_nat (count_up_to Nat.even n)) / Qsn n - (1 # 2)) * (2 * Qsn n) ==
                 2 * inject_Z (Z.of_nat (count_up_to Nat.even n)) - Qsn n) by (field; lra).
    assert (E2 : inject_Z (Z.of_nat (bweight (Nat.even n))) / (2 * Qsn n) * (2 * Qsn n) ==
                 inject_Z (Z.of_nat (bweight (Nat.even n)))) by (field; lra).
    lra. }
  rewrite (Qabs_wd _ _ Ediff).
  assert (Hb_bounds : 0 <= inject_Z (Z.of_nat (bweight (Nat.even n))) /\
                      inject_Z (Z.of_nat (bweight (Nat.even n))) <= 1).
  { unfold bweight. destruct (Nat.even n); split; vm_compute; discriminate. }
  assert (Hpos_q : 0 <= inject_Z (Z.of_nat (bweight (Nat.even n))) / (2 * Qsn n)).
  { unfold Qdiv. apply Qmult_le_0_compat; [ lra | apply Qlt_le_weak, Qinv_lt_0_compat; lra ]. }
  rewrite (Qabs_pos _ Hpos_q).
  assert (Hle_delta : inject_Z (Z.of_nat (bweight (Nat.even n))) / (2 * Qsn n) <= delta n).
  { unfold delta. apply (Qmult_le_r _ _ (2 * Qsn n) ltac:(lra)).
    assert (E1 : inject_Z (Z.of_nat (bweight (Nat.even n))) / (2 * Qsn n) * (2 * Qsn n) ==
                 inject_Z (Z.of_nat (bweight (Nat.even n)))) by (field; lra).
    assert (E2 : / Qsn n * (2 * Qsn n) == 2) by (field; lra).
    lra. }
  lra.
Qed.

Corollary odds_loeb_density_half :
  loeb_premeasure (fun _ k => negb (Nat.even k)) (1 # 2).
Proof.
  apply (converges_eq _ (1 - (1 # 2))); [ lra | ].
  exact (loeb_premeasure_compl _ (1 # 2) evens_loeb_density_half).
Qed.

Corollary evens_undecided_by_frechet_yet_loeb_half :
  undecided Nat.even /\ loeb_premeasure (fun _ k => Nat.even k) (1 # 2).
Proof.
  split.
  - exact (proj2 (proj2 given_sets_have_free_answers)).
  - exact evens_loeb_density_half.
Qed.

(** Downward-closed counting lemma for grid prefixes {k <= n : k / (n + 1) < b}. *)
Lemma downward_closed_count_spec : forall (P : nat -> bool) (n : nat),
  (forall i j, (i <= j)%nat -> (j <= n)%nat -> P j = true -> P i = true) ->
  ((0 < count_up_to P n)%nat -> P (Nat.pred (count_up_to P n)) = true) /\
  ((count_up_to P n <= n)%nat -> P (count_up_to P n) = false).
Proof.
  intros P n. induction n as [| k IH]; intro Hdc; cbn [count_up_to].
  - unfold bweight. destruct (P 0%nat) eqn:E0; cbn [Nat.pred].
    + split; [ intros _; exact E0 | intro H; exfalso; lia ].
    + split; [ intro H; exfalso; lia | intros _; exact E0 ].
  - assert (Hdc_k : forall i j, (i <= j)%nat -> (j <= k)%nat -> P j = true -> P i = true)
      by (intros i j Hij Hjk; apply Hdc; lia).
    destruct (IH Hdc_k) as [IH1 IH2].
    unfold bweight. destruct (P (S k)) eqn:Esk.
    + assert (Hall : forall j, (j <= k)%nat -> P j = true)
        by (intros j Hj; exact (Hdc j (S k) ltac:(lia) (le_n (S k)) Esk)).
      assert (Hc_full : count_up_to P k = S k).
      { destruct (Nat.le_gt_cases (count_up_to P k) k) as [Hle | Hgt].
        - pose proof (IH2 Hle) as Hfalse. rewrite (Hall _ Hle) in Hfalse. discriminate.
        - pose proof (count_up_to_le P k). lia. }
      rewrite Hc_full. replace (S k + 1)%nat with (S (S k)) by lia.
      cbn [Nat.pred]. split; [ intros _; exact Esk | intro H; exfalso; lia ].
    + rewrite Nat.add_0_r. split.
      * exact IH1.
      * intro Hle. destruct (Nat.eq_dec (count_up_to P k) (S k)) as [Heq | Hne].
        -- rewrite Heq. exact Esk.
        -- apply IH2. lia.
Qed.

Definition grid_prefix (b : Q) (n k : nat) : bool :=
  Qlt_bool (inject_Z (Z.of_nat k) / Qsn n) b.

Definition grid_interval (a b : Q) (n k : nat) : bool :=
  Qle_bool a (inject_Z (Z.of_nat k) / Qsn n) && Qlt_bool (inject_Z (Z.of_nat k) / Qsn n) b.

Lemma loeb_grid_prefix_is_endpoint : forall b : Q,
  0 <= b -> b <= 1 ->
  loeb_premeasure (grid_prefix b) b.
Proof.
  intros b Hb0 Hb1. apply converges_qabs_iff. intros eps Heps.
  destruct (delta_infinitesimal eps Heps) as [N HN].
  exists N. intros n Hn. specialize (HN n Hn).
  pose proof (delta_positive n) as Hd. rewrite (Qabs_pos (delta n)) in HN by lra.
  pose proof (Qsn_pos n) as Hs.
  assert (Hdc : forall i j, (i <= j)%nat -> (j <= n)%nat ->
    grid_prefix b n j = true -> grid_prefix b n i = true).
  { intros i j Hij _ Hj. unfold grid_prefix in *.
    apply Qlt_bool_iff in Hj. apply Qlt_bool_iff.
    assert (Hij_q : inject_Z (Z.of_nat i) / Qsn n <= inject_Z (Z.of_nat j) / Qsn n).
    { unfold Qdiv. apply Qmult_le_compat_r; [ rewrite <- Zle_Qle; lia | apply Qlt_le_weak, Qinv_lt_0_compat; exact Hs ]. }
    lra. }
  destruct (downward_closed_count_spec (grid_prefix b n) n Hdc) as [Hhi Hlo].
  pose (c := count_up_to (grid_prefix b n) n). fold c in Hhi, Hlo.
  assert (Hlow_q : b <= inject_Z (Z.of_nat c) / Qsn n).
  { destruct (Nat.le_gt_cases c n) as [Hcn | Hgt].
    - pose proof (Hlo Hcn) as Hfalse. unfold grid_prefix in Hfalse.
      apply Qlt_bool_false in Hfalse. exact Hfalse.
    - pose proof (count_up_to_le (grid_prefix b n) n) as Hcle. fold c in Hcle.
      assert (Heq_c : c = S n) by lia. rewrite Heq_c.
      change (inject_Z (Z.of_nat (S n))) with (Qsn n).
      assert (E1 : Qsn n / Qsn n == 1) by (field; lra). lra. }
  assert (Hup_q : inject_Z (Z.of_nat c) / Qsn n <= b + delta n).
  { destruct (Nat.eq_dec c 0%nat) as [Hc0 | Hcnz].
    - rewrite Hc0. change (inject_Z (Z.of_nat 0)) with 0.
      assert (E0 : 0 / Qsn n == 0) by (field; lra). rewrite E0. lra.
    - pose proof (Hhi ltac:(lia)) as Htrue. unfold grid_prefix in Htrue.
      apply Qlt_bool_iff in Htrue.
      assert (Ec : inject_Z (Z.of_nat c) == inject_Z (Z.of_nat (Nat.pred c)) + 1).
      { replace c with (S (Nat.pred c)) at 1 by lia.
        rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus. reflexivity. }
      assert (Ediv : inject_Z (Z.of_nat c) / Qsn n ==
                     inject_Z (Z.of_nat (Nat.pred c)) / Qsn n + delta n)
        by (rewrite Ec; unfold delta; field; lra).
      lra. }
  unfold hyperfinite_prob. fold c.
  apply Qabs_Qlt_condition. split; lra.
Qed.

(** ★ The Loeb pre-measure of the grid interval [a, b) in [0, 1] equals its length b - a (0 axioms). *)
Theorem loeb_interval_is_length : forall a b : Q,
  0 <= a -> a <= b -> b <= 1 ->
  loeb_premeasure (grid_interval a b) (b - a).
Proof.
  intros a b Ha0 Hab Hb1.
  pose proof (loeb_grid_prefix_is_endpoint a Ha0 ltac:(lra)) as Hpa.
  pose proof (loeb_grid_prefix_is_endpoint b ltac:(lra) Hb1) as Hpb.
  assert (Hsplit : forall n,
    hyperfinite_prob (grid_interval a b) n ==
    hyperfinite_prob (grid_prefix b) n - hyperfinite_prob (grid_prefix a) n).
  { intro n.
    assert (Hdis : forall k, (k <= n)%nat -> grid_prefix a n k && grid_interval a b n k = false).
    { intros k _. unfold grid_prefix, grid_interval.
      destruct (Qlt_bool (inject_Z (Z.of_nat k) / Qsn n) a) eqn:Ea; [ | reflexivity ].
      destruct (Qle_bool a (inject_Z (Z.of_nat k) / Qsn n)) eqn:Ege; [ exfalso | reflexivity ].
      apply Qlt_bool_iff in Ea. apply Qle_bool_iff in Ege. lra. }
    pose proof (hyperfinite_prob_disjoint_add (grid_prefix a) (grid_interval a b) n Hdis) as Hadd.
    assert (Hunion : count_up_to (fun k => grid_prefix a n k || grid_interval a b n k) n =
                     count_up_to (grid_prefix b n) n).
    { assert (H1 : (count_up_to (fun k => grid_prefix a n k || grid_interval a b n k) n <=
                    count_up_to (grid_prefix b n) n)%nat).
      { apply count_up_to_mono; intros k _ Hk.
        apply orb_true_iff in Hk. unfold grid_prefix, grid_interval in *.
        destruct Hk as [Hka | Hkab].
        - apply Qlt_bool_iff in Hka. apply Qlt_bool_iff. lra.
        - apply andb_true_iff in Hkab. exact (proj2 Hkab). }
      assert (H2 : (count_up_to (grid_prefix b n) n <=
                    count_up_to (fun k => grid_prefix a n k || grid_interval a b n k) n)%nat).
      { apply count_up_to_mono; intros k _ Hk.
        unfold grid_prefix, grid_interval in *. apply orb_true_iff.
        destruct (Qlt_bool (inject_Z (Z.of_nat k) / Qsn n) a) eqn:Eka; [ left; reflexivity | right ].
        apply Qlt_bool_false in Eka. apply Qle_bool_iff in Eka.
        rewrite Eka, Hk. reflexivity. }
      lia. }
    unfold hyperfinite_prob in Hadd |- *. rewrite Hunion in Hadd. lra. }
  apply (converges_ext (gadd (hyperfinite_prob (grid_prefix b)) (gopp (hyperfinite_prob (grid_prefix a))))).
  - intro n. unfold gadd, gopp. symmetry. exact (Hsplit n).
  - exact (converges_add _ _ b (- a) Hpb (converges_opp _ a Hpa)).
Qed.

(* ================================================================== *)
(** ** 3. CauchySeq shadow of the counting measure under m            *)
(* ================================================================== *)

Definition is_loeb_shadow_m (m : rule) (A : nat -> nat -> bool) (P : CauchySeq) : Prop :=
  forall eps : Q, 0 < eps ->
    exists K : nat, forall k : nat, (K <= k)%nat ->
      m (GermFieldByMeasure.near (hyperfinite_prob A) (cs_seq P k) eps) = true.

(** ★ Under every ultrafilter m, EVERY internal hyperfinite set has a CauchySeq shadow of its counting probability. *)
Theorem loeb_measure_m_exists : forall (m : rule) (A : nat -> nat -> bool),
  ultrafilter m ->
  exists P : CauchySeq, is_loeb_shadow_m m A P.
Proof.
  intros m A U.
  exact (GermFieldByMeasure.a_bounded_process_gets_a_shadow m U (hyperfinite_prob A) 1 ltac:(lra)
           (hyperfinite_prob_abs_le_1 A)).
Qed.

Theorem loeb_measure_m_unique : forall m A (P R : CauchySeq),
  ultrafilter m ->
  is_loeb_shadow_m m A P ->
  is_loeb_shadow_m m A R ->
  cauchy_equiv P R.
Proof.
  intros m A P R U HP HR eps Heps.
  assert (H2 : 0 < eps * (1 # 2)) by lra.
  destruct (HP _ H2) as [K1 HK1].
  destruct (HR _ H2) as [K2 HK2].
  exists (Nat.max K1 K2). intros k Hk.
  pose proof (uf_meet m U _ _ (HK1 k ltac:(lia)) (HK2 k ltac:(lia))) as Hmeet.
  destruct (Qlt_le_dec (Qabs (cs_seq P k - cs_seq R k)) eps) as [Hlt | Hge]; [ exact Hlt | exfalso ].
  rewrite (uf_ext m U _ none) in Hmeet; [ rewrite (proj1 (proj2 U)) in Hmeet; discriminate | ].
  intro n. unfold meet, GermFieldByMeasure.near, none.
  destruct (Qlt_bool (Qabs (hyperfinite_prob A n - cs_seq P k)) (eps * (1 # 2))) eqn:E1; [ | reflexivity ].
  destruct (Qlt_bool (Qabs (hyperfinite_prob A n - cs_seq R k)) (eps * (1 # 2))) eqn:E2; [ | reflexivity ].
  exfalso. apply Qlt_bool_iff in E1. apply Qlt_bool_iff in E2.
  assert (Ed : cs_seq P k - cs_seq R k ==
               (hyperfinite_prob A n - cs_seq R k) + (- (hyperfinite_prob A n - cs_seq P k))) by ring.
  pose proof (Qabs_triangle (hyperfinite_prob A n - cs_seq R k)
                            (- (hyperfinite_prob A n - cs_seq P k))) as T.
  rewrite <- (Qabs_wd _ _ Ed), Qabs_opp in T. lra.
Qed.

Theorem loeb_measure_m_disjoint_additive : forall m A B (P R : CauchySeq),
  ultrafilter m ->
  (forall n k, (k <= n)%nat -> A n k && B n k = false) ->
  is_loeb_shadow_m m A P ->
  is_loeb_shadow_m m B R ->
  is_loeb_shadow_m m (fun p k => A p k || B p k) (cauchy_add P R).
Proof.
  intros m A B P R U Hdis HP HR eps Heps.
  assert (H2 : 0 < eps * (1 # 2)) by lra.
  destruct (HP _ H2) as [K1 HK1].
  destruct (HR _ H2) as [K2 HK2].
  exists (Nat.max K1 K2). intros k Hk.
  pose proof (uf_meet m U _ _ (HK1 k ltac:(lia)) (HK2 k ltac:(lia))) as Hmeet.
  revert Hmeet. apply (uf_mono m U). intros n Hn.
  unfold meet, GermFieldByMeasure.near in *.
  apply andb_true_iff in Hn. destruct Hn as [E1 E2].
  apply Qlt_bool_iff in E1. apply Qlt_bool_iff in E2. apply Qlt_bool_iff.
  cbn [cs_seq cauchy_add].
  pose proof (hyperfinite_prob_disjoint_add A B n (Hdis n)) as Hadd.
  assert (Ed : hyperfinite_prob (fun p j => A p j || B p j) n - (cs_seq P k + cs_seq R k) ==
               (hyperfinite_prob A n - cs_seq P k) + (hyperfinite_prob B n - cs_seq R k)) by lra.
  rewrite (Qabs_wd _ _ Ed).
  pose proof (Qabs_triangle (hyperfinite_prob A n - cs_seq P k)
                            (hyperfinite_prob B n - cs_seq R k)).
  lra.
Qed.

Theorem loeb_measure_m_agrees_with_premeasure : forall m A L,
  ultrafilter m -> free m ->
  loeb_premeasure A L ->
  GermFieldByMeasure.mshadow m (hyperfinite_prob A) L /\
  (forall M, GermFieldByMeasure.mshadow m (hyperfinite_prob A) M -> M == L).
Proof.
  intros m A L U F HL.
  exact (GermFieldByMeasure.the_shadow_does_not_depend_on_the_measure (hyperfinite_prob A) L HL m U F).
Qed.

(* ================================================================== *)
(** ** 4. Folner-Loeb amenability on Z: 1D contrast to Banach-Tarski  *)
(* ================================================================== *)

Definition zweight (b : bool) : Z := if b then 1%Z else 0%Z.

Fixpoint zsum_window (E : Z -> bool) (start : Z) (len : nat) : Z :=
  match len with
  | O => 0%Z
  | S k => (zweight (E start) + zsum_window E (start + 1)%Z k)%Z
  end.

Lemma zsum_window_bounds : forall E start len,
  (0 <= zsum_window E start len <= Z.of_nat len)%Z.
Proof.
  intros E start len. revert start.
  induction len as [| k IH]; intro start; cbn [zsum_window]; [ lia | ].
  specialize (IH (start + 1)%Z). unfold zweight.
  destruct (E start); lia.
Qed.

Lemma zsum_window_all : forall start len,
  zsum_window (fun _ => true) start len = Z.of_nat len.
Proof.
  intros start len. revert start.
  induction len as [| k IH]; intro start; cbn [zsum_window zweight]; [ reflexivity | ].
  rewrite IH. lia.
Qed.

(** Telescoping identity: shifting by +1 changes the window sum over len points by at most 1! *)
Lemma zsum_window_shift1_diff : forall E start len,
  (Z.abs (zsum_window (fun z => E (z + 1)%Z) start len - zsum_window E start len) <= 1)%Z.
Proof.
  intros E start len.
  assert (Htele : forall a m,
    (zsum_window (fun z => E (z + 1)%Z) a m - zsum_window E a m =
     zweight (E (a + Z.of_nat m)%Z) - zweight (E a))%Z).
  { intros a m. revert a. induction m as [| k IH]; intro a.
    - cbn [zsum_window Z.of_nat]. replace (a + 0)%Z with a by lia. lia.
    - cbn [zsum_window]. specialize (IH (a + 1)%Z).
      replace (a + 1 + Z.of_nat k)%Z with (a + Z.of_nat (S k))%Z in IH by lia.
      lia. }
  rewrite Htele. unfold zweight.
  destruct (E (start + Z.of_nat len)%Z), (E start); lia.
Qed.

Lemma zsum_window_ext : forall (E1 E2 : Z -> bool) start len,
  (forall z, E1 z = E2 z) ->
  zsum_window E1 start len = zsum_window E2 start len.
Proof.
  intros E1 E2 start len Heq. revert start.
  induction len as [| k IH]; intro start; cbn [zsum_window]; [ reflexivity | ].
  rewrite (Heq start), (IH (start + 1)%Z). reflexivity.
Qed.

Lemma zsum_window_shift_nat_diff : forall E start len (d : nat),
  (Z.abs (zsum_window (fun z => E (z + Z.of_nat d)%Z) start len - zsum_window E start len) <=
   Z.of_nat d)%Z.
Proof.
  intros E start len d. induction d as [| d IH].
  - rewrite (zsum_window_ext (fun z => E (z + Z.of_nat 0)%Z) E start len ltac:(intro z; cbv beta; f_equal; lia)).
    lia.
  - pose (Ed := fun z : Z => E (z + Z.of_nat d)%Z).
    assert (Heq : zsum_window (fun z => E (z + Z.of_nat (S d))%Z) start len =
                  zsum_window (fun z => Ed (z + 1)%Z) start len).
    { apply zsum_window_ext. intro z. unfold Ed. f_equal. lia. }
    rewrite Heq.
    pose proof (zsum_window_shift1_diff Ed start len) as H1.
    change (fun z : Z => E (z + Z.of_nat d)%Z) with Ed in IH.
    lia.
Qed.

Definition shift_Z (t : Z) (E : Z -> bool) : Z -> bool :=
  fun z => E (z + t)%Z.

Lemma zsum_window_shift_Z_diff : forall E start len (t : Z),
  (Z.abs (zsum_window (shift_Z t E) start len - zsum_window E start len) <= Z.abs t)%Z.
Proof.
  intros E start len t.
  destruct (Z_le_gt_dec 0 t) as [Hpos | Hneg].
  - replace t with (Z.of_nat (Z.to_nat t)) by lia.
    unfold shift_Z.
    pose proof (zsum_window_shift_nat_diff E start len (Z.to_nat t)) as Hd.
    lia.
  - pose (d := Z.to_nat (- t)).
    assert (Ht : (- t = Z.of_nat d)%Z) by (unfold d; lia).
    assert (Hback : zsum_window E start len =
                    zsum_window (fun z => shift_Z t E (z + Z.of_nat d)%Z) start len).
    { apply zsum_window_ext. intro z. unfold shift_Z. f_equal. lia. }
    pose proof (zsum_window_shift_nat_diff (shift_Z t E) start len d) as Hd.
    rewrite <- Hback in Hd. lia.
Qed.

(** Symmetric Folner average on [-n, n] (2n + 1 integer points). *)
Definition folner_Z (E : Z -> bool) (n : nat) : Q :=
  inject_Z (zsum_window E (- Z.of_nat n)%Z (2 * n + 1)%nat) /
  inject_Z (Z.of_nat (2 * n + 1)%nat).

Lemma folner_den_pos : forall n : nat,
  0 < inject_Z (Z.of_nat (2 * n + 1)%nat).
Proof.
  intro n. change 0 with (inject_Z 0). rewrite <- Zlt_Qlt. lia.
Qed.

Lemma folner_Z_all : forall n : nat,
  folner_Z (fun _ => true) n == 1.
Proof.
  intro n. unfold folner_Z. rewrite zsum_window_all.
  pose proof (folner_den_pos n). field. lra.
Qed.

(** ★ Translation invariance of Folner-Loeb averages on Z up to an infinitesimal germ! *)
Theorem folner_Z_shift_infinitesimal : forall (E : Z -> bool) (t : Z),
  g_infinitesimal (fun n => folner_Z (shift_Z t E) n - folner_Z E n).
Proof.
  intros E t.
  pose (C := inject_Z (Z.abs t) + 1).
  assert (HC_pos : 0 < C)
    by (unfold C; assert (0 <= inject_Z (Z.abs t)) by (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia); lra).
  intros eps Heps.
  destruct (delta_infinitesimal (eps / C) ltac:(apply Qlt_shift_div_l; lra)) as [N HN].
  exists N. intros n Hn. specialize (HN n Hn).
  pose proof (delta_positive n) as Hd. rewrite (Qabs_pos (delta n)) in HN by lra.
  unfold folner_Z.
  pose proof (folner_den_pos n) as Hden.
  assert (Ed : inject_Z (zsum_window (shift_Z t E) (- Z.of_nat n) (2 * n + 1)%nat) /
                 inject_Z (Z.of_nat (2 * n + 1)%nat) -
               inject_Z (zsum_window E (- Z.of_nat n) (2 * n + 1)%nat) /
                 inject_Z (Z.of_nat (2 * n + 1)%nat) ==
               inject_Z (zsum_window (shift_Z t E) (- Z.of_nat n) (2 * n + 1)%nat -
                         zsum_window E (- Z.of_nat n) (2 * n + 1)%nat) /
                 inject_Z (Z.of_nat (2 * n + 1)%nat)).
  { replace (zsum_window (shift_Z t E) (- Z.of_nat n) (2 * n + 1)%nat -
             zsum_window E (- Z.of_nat n) (2 * n + 1)%nat)%Z
      with (zsum_window (shift_Z t E) (- Z.of_nat n) (2 * n + 1)%nat +
            (- zsum_window E (- Z.of_nat n) (2 * n + 1)%nat))%Z by lia.
    rewrite inject_Z_plus, inject_Z_opp. field. lra. }
  rewrite (Qabs_wd _ _ Ed).
  unfold Qdiv. rewrite Qabs_Qmult, Qabs_Qinv, (Qabs_pos (inject_Z (Z.of_nat (2 * n + 1)%nat))) by lra.
  assert (Hqabs_z : forall z : Z, Qabs (inject_Z z) == inject_Z (Z.abs z)).
  { intro z. destruct (Z_le_gt_dec 0 z) as [Hz | Hz].
    - rewrite Qabs_pos by (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
      rewrite Z.abs_eq by lia. reflexivity.
    - rewrite Qabs_neg by (change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
      rewrite Z.abs_neq by lia. rewrite <- inject_Z_opp. reflexivity. }
  rewrite Hqabs_z.
  pose proof (zsum_window_shift_Z_diff E (- Z.of_nat n) (2 * n + 1)%nat t) as Hzdiff.
  assert (Hnum_le : inject_Z (Z.abs (zsum_window (shift_Z t E) (- Z.of_nat n) (2 * n + 1)%nat -
                                     zsum_window E (- Z.of_nat n) (2 * n + 1)%nat)) <=
                    inject_Z (Z.abs t)) by (rewrite <- Zle_Qle; exact Hzdiff).
  assert (Hden_ge_sn : Qsn n <= inject_Z (Z.of_nat (2 * n + 1)%nat))
    by (unfold Qsn; rewrite <- Zle_Qle; lia).
  pose proof (Qsn_pos n) as Hsn.
  assert (Hinv_le : / inject_Z (Z.of_nat (2 * n + 1)%nat) <= delta n).
  { unfold delta. apply (Qmult_le_r _ _ (inject_Z (Z.of_nat (2 * n + 1)%nat)) Hden).
    assert (E1 : / inject_Z (Z.of_nat (2 * n + 1)%nat) * inject_Z (Z.of_nat (2 * n + 1)%nat) == 1)
      by (field; lra).
    rewrite E1.
    apply (Qmult_le_l _ _ (Qsn n) Hsn).
    assert (E2 : Qsn n * (/ Qsn n * inject_Z (Z.of_nat (2 * n + 1)%nat)) ==
                 inject_Z (Z.of_nat (2 * n + 1)%nat)) by (field; lra).
    lra. }
  assert (Hle_cd : inject_Z (Z.abs (zsum_window (shift_Z t E) (- Z.of_nat n) (2 * n + 1)%nat -
                                    zsum_window E (- Z.of_nat n) (2 * n + 1)%nat)) *
                   / inject_Z (Z.of_nat (2 * n + 1)%nat) <= C * delta n).
  { apply Qle_trans with (inject_Z (Z.abs t) * / inject_Z (Z.of_nat (2 * n + 1)%nat)).
    - apply Qmult_le_compat_r; [ exact Hnum_le | apply Qlt_le_weak, Qinv_lt_0_compat; exact Hden ].
    - apply Qle_trans with (inject_Z (Z.abs t) * delta n).
      + apply qmult_le_l_nonneg; [ exact Hinv_le | change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia ].
      + apply Qmult_le_compat_r; [ unfold C; lra | lra ]. }
  pose proof (proj2 (Qmult_lt_r (delta n) (eps / C) C HC_pos) HN) as Hmul.
  assert (Ec : eps / C * C == eps) by (field; lra).
  lra.
Qed.

(** Finite list of pieces and shifted covers on Z. *)
Fixpoint pieces_weight_at (Ps : list (Z -> bool)) (z : Z) : Z :=
  match Ps with
  | [] => 0%Z
  | P :: Ps' => (zweight (P z) + pieces_weight_at Ps' z)%Z
  end.

Fixpoint folner_sum_pieces (Ps : list (Z -> bool)) (n : nat) : Q :=
  match Ps with
  | [] => 0
  | P :: Ps' => folner_Z P n + folner_sum_pieces Ps' n
  end.

Fixpoint apply_shifts (Ps : list (Z -> bool)) (ts : list Z) : list (Z -> bool) :=
  match Ps, ts with
  | P :: Ps', t :: ts' => shift_Z t P :: apply_shifts Ps' ts'
  | _, _ => []
  end.

Lemma folner_sum_pieces_app : forall Ps1 Ps2 n,
  folner_sum_pieces (Ps1 ++ Ps2) n == folner_sum_pieces Ps1 n + folner_sum_pieces Ps2 n.
Proof.
  induction Ps1 as [| P Ps1 IH]; intros Ps2 n; cbn [app folner_sum_pieces]; [ ring | ].
  rewrite IH. ring.
Qed.

Fixpoint window_pieces_sum (Ps : list (Z -> bool)) (start : Z) (len : nat) : Z :=
  match len with
  | O => 0%Z
  | S k => (pieces_weight_at Ps start + window_pieces_sum Ps (start + 1)%Z k)%Z
  end.

Lemma zsum_window_sum_pieces : forall Ps start len,
  window_pieces_sum Ps start len =
  fold_right Z.add 0%Z (map (fun P => zsum_window P start len) Ps).
Proof.
  induction Ps as [| P Ps IH]; intros start len; cbn [map fold_right].
  - revert start. induction len as [| k IHk]; intro start; cbn [window_pieces_sum pieces_weight_at]; [ reflexivity | ].
    rewrite (IHk (start + 1)%Z). lia.
  - revert start. induction len as [| k IHk]; intro start.
    + rewrite <- (IH start 0%nat). reflexivity.
    + rewrite <- (IH start (S k)).
      change (zsum_window P start (S k)) with (zweight (P start) + zsum_window P (start + 1)%Z k)%Z.
      cbn [window_pieces_sum pieces_weight_at].
      rewrite (IHk (start + 1)%Z), <- (IH (start + 1)%Z k).
      lia.
Qed.

Lemma folner_sum_pieces_pointwise_le : forall (Ps Qs : list (Z -> bool)) (n : nat),
  (forall z : Z, (pieces_weight_at Ps z <= pieces_weight_at Qs z)%Z) ->
  folner_sum_pieces Ps n <= folner_sum_pieces Qs n.
Proof.
  intros Ps Qs n Hle.
  pose (start := (- Z.of_nat n)%Z).
  pose (len := (2 * n + 1)%nat).
  assert (Hsum_z :
    (fold_right Z.add 0%Z (map (fun P => zsum_window P start len) Ps) <=
     fold_right Z.add 0%Z (map (fun Qp => zsum_window Qp start len) Qs))%Z).
  { rewrite <- (zsum_window_sum_pieces Ps start len), <- (zsum_window_sum_pieces Qs start len).
    assert (Hwle : forall m s, (window_pieces_sum Ps s m <= window_pieces_sum Qs s m)%Z).
    { induction m as [| k IHk]; intro s; cbn [window_pieces_sum]; [ lia | ].
      pose proof (Hle s). specialize (IHk (s + 1)%Z). lia. }
    exact (Hwle len start). }
  assert (Hsum_q : forall Rs,
    folner_sum_pieces Rs n ==
    inject_Z (fold_right Z.add 0%Z (map (fun R => zsum_window R start len) Rs)) /
    inject_Z (Z.of_nat len)).
  { induction Rs as [| R Rs IHR]; cbn [folner_sum_pieces map fold_right].
    - pose proof (folner_den_pos n). unfold len. field. lra.
    - rewrite IHR, inject_Z_plus. unfold folner_Z, start, len.
      pose proof (folner_den_pos n). field. lra. }
  rewrite (Hsum_q Ps), (Hsum_q Qs).
  unfold Qdiv. apply Qmult_le_compat_r.
  - rewrite <- Zle_Qle. exact Hsum_z.
  - apply Qlt_le_weak, Qinv_lt_0_compat. unfold len. exact (folner_den_pos n).
Qed.

Lemma folner_apply_shifts_diff_infinitesimal : forall Ps ts,
  List.length Ps = List.length ts ->
  g_infinitesimal (fun n => folner_sum_pieces (apply_shifts Ps ts) n - folner_sum_pieces Ps n).
Proof.
  induction Ps as [| P Ps IH]; intros [| t ts] Hlen; try discriminate; cbn [apply_shifts folner_sum_pieces].
  - intros eps Heps. exists 0%nat. intros n _.
    assert (E : 0 - 0 == 0) by ring. rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
  - inversion Hlen as [Hlen'].
    pose proof (folner_Z_shift_infinitesimal P t) as I1.
    pose proof (IH ts Hlen') as I2.
    pose proof (infinitesimal_add _ _ I1 I2) as Isum.
    intros eps Heps. destruct (Isum eps Heps) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn). unfold gadd in HN.
    assert (E : (folner_Z (shift_Z t P) n + folner_sum_pieces (apply_shifts Ps ts) n) -
                (folner_Z P n + folner_sum_pieces Ps n) ==
                (folner_Z (shift_Z t P) n - folner_Z P n) +
                (folner_sum_pieces (apply_shifts Ps ts) n - folner_sum_pieces Ps n)) by ring.
    rewrite (Qabs_wd _ _ E). exact HN.
Qed.

(** ★ NO PARADOXICAL DOUBLING ON Z BY TRANSLATIONS (0 axioms, amenable 1D contrast to Chapter 19.6!):
      if Ps1 ++ Ps2 are pairwise-disjoint pieces of Z, no translates of Ps1 and translates of Ps2
      can simultaneously cover Z! *)
Theorem no_paradoxical_doubling_on_Z_0ax : forall (Ps1 Ps2 : list (Z -> bool)) (ts1 ts2 : list Z),
  List.length Ps1 = List.length ts1 ->
  List.length Ps2 = List.length ts2 ->
  (forall z : Z, (pieces_weight_at (Ps1 ++ Ps2) z <= 1)%Z) ->
  (forall z : Z, (1 <= pieces_weight_at (apply_shifts Ps1 ts1) z)%Z) ->
  (forall z : Z, (1 <= pieces_weight_at (apply_shifts Ps2 ts2) z)%Z) ->
  False.
Proof.
  intros Ps1 Ps2 ts1 ts2 Hlen1 Hlen2 Hdis Hcov1 Hcov2.
  destruct (folner_apply_shifts_diff_infinitesimal Ps1 ts1 Hlen1 (1 # 4) ltac:(lra)) as [N1 HN1].
  destruct (folner_apply_shifts_diff_infinitesimal Ps2 ts2 Hlen2 (1 # 4) ltac:(lra)) as [N2 HN2].
  pose (N := Nat.max N1 N2).
  pose proof (HN1 N ltac:(lia)) as Hd1. apply Qabs_Qlt_condition in Hd1.
  pose proof (HN2 N ltac:(lia)) as Hd2. apply Qabs_Qlt_condition in Hd2.
  assert (Hub : folner_sum_pieces Ps1 N + folner_sum_pieces Ps2 N <= 1).
  { rewrite <- (folner_sum_pieces_app Ps1 Ps2 N), <- (folner_Z_all N).
    assert (He1 : folner_Z (fun _ => true) N == folner_sum_pieces [fun _ => true] N)
      by (cbn [folner_sum_pieces]; ring).
    rewrite He1. apply folner_sum_pieces_pointwise_le.
    intro z. cbn [pieces_weight_at zweight]. pose proof (Hdis z). lia. }
  assert (Hlb1 : 1 <= folner_sum_pieces (apply_shifts Ps1 ts1) N).
  { rewrite <- (folner_Z_all N).
    assert (He1 : folner_Z (fun _ => true) N == folner_sum_pieces [fun _ => true] N)
      by (cbn [folner_sum_pieces]; ring).
    rewrite He1. apply folner_sum_pieces_pointwise_le.
    intro z. cbn [pieces_weight_at zweight]. pose proof (Hcov1 z). lia. }
  assert (Hlb2 : 1 <= folner_sum_pieces (apply_shifts Ps2 ts2) N).
  { rewrite <- (folner_Z_all N).
    assert (He1 : folner_Z (fun _ => true) N == folner_sum_pieces [fun _ => true] N)
      by (cbn [folner_sum_pieces]; ring).
    rewrite He1. apply folner_sum_pieces_pointwise_le.
    intro z. cbn [pieces_weight_at zweight]. pose proof (Hcov2 z). lia. }
  lra.
Qed.

(* ================================================================== *)
(** ** 5. Vitali and Hamel anchors for Chapter 19.6 (0 axioms)        *)
(* ================================================================== *)

Lemma cauchy_const_q_is_cauchy : forall q : Q,
  CauchyReal.is_cauchy (fun _ => q).
Proof.
  intros q eps Heps. exists 0%nat. intros m n _ _.
  assert (E : q - q == 0) by ring. rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
Qed.

Definition cauchy_const_q (q : Q) : CauchySeq :=
  mkCauchy (fun _ => q) (cauchy_const_q_is_cauchy q).

Lemma cauchy_nat_scale_is_cauchy : forall (k : nat) (x : CauchySeq),
  CauchyReal.is_cauchy (fun n => inject_Z (Z.of_nat k) * cs_seq x n).
Proof.
  intros k x eps Heps.
  destruct (Nat.eq_dec k 0%nat) as [-> | Hknz].
  - exists 0%nat. intros i j _ _.
    change (inject_Z (Z.of_nat 0)) with 0.
    assert (E0 : 0 * cs_seq x i - 0 * cs_seq x j == 0) by ring.
    rewrite (Qabs_wd _ _ E0), Qabs_pos; lra.
  - assert (Hkpos : 0 < inject_Z (Z.of_nat k))
      by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
    destruct (cs_cauchy x (eps / inject_Z (Z.of_nat k)) ltac:(apply Qlt_shift_div_l; lra)) as [N0 HN0].
    exists N0. intros i j Hi Hj.
    pose proof (HN0 i j Hi Hj) as Hij.
    assert (Ed : inject_Z (Z.of_nat k) * cs_seq x i - inject_Z (Z.of_nat k) * cs_seq x j ==
                 inject_Z (Z.of_nat k) * (cs_seq x i - cs_seq x j)) by ring.
    rewrite (Qabs_wd _ _ Ed), Qabs_Qmult, (Qabs_pos (inject_Z (Z.of_nat k))) by lra.
    pose proof (proj2 (Qmult_lt_l _ _ (inject_Z (Z.of_nat k)) Hkpos) Hij) as Hmul.
    assert (Ec : inject_Z (Z.of_nat k) * (eps / inject_Z (Z.of_nat k)) == eps) by (field; lra).
    lra.
Qed.

Definition cauchy_nat_scale (k : nat) (x : CauchySeq) : CauchySeq :=
  mkCauchy (fun n => inject_Z (Z.of_nat k) * cs_seq x n) (cauchy_nat_scale_is_cauchy k x).

Definition same_Q_coset (x y : CauchySeq) : Prop :=
  exists q : Q, cauchy_equiv x (cauchy_add y (cauchy_const_q q)).

Lemma same_Q_coset_refl : forall x : CauchySeq, same_Q_coset x x.
Proof.
  intro x. exists 0. intros eps Heps. exists 0%nat. intros n _.
  cbn [cs_seq cauchy_add cauchy_const_q].
  assert (E : cs_seq x n - (cs_seq x n + 0) == 0) by ring.
  rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
Qed.

Lemma same_Q_coset_sym : forall x y : CauchySeq,
  same_Q_coset x y -> same_Q_coset y x.
Proof.
  intros x y [q Hq]. exists (- q). intros eps Heps.
  destruct (Hq eps Heps) as [N HN]. exists N. intros n Hn.
  specialize (HN n Hn). cbn [cs_seq cauchy_add cauchy_const_q] in *.
  assert (E : cs_seq y n - (cs_seq x n + - q) == - (cs_seq x n - (cs_seq y n + q))) by ring.
  rewrite (Qabs_wd _ _ E), Qabs_opp. exact HN.
Qed.

Lemma same_Q_coset_trans : forall x y z : CauchySeq,
  same_Q_coset x y -> same_Q_coset y z -> same_Q_coset x z.
Proof.
  intros x y z [q1 H1] [q2 H2]. exists (q1 + q2). intros eps Heps.
  assert (He2 : 0 < eps * (1 # 2)) by lra.
  destruct (H1 _ He2) as [N1 HN1]. destruct (H2 _ He2) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  pose proof (HN1 n ltac:(lia)) as A1.
  pose proof (HN2 n ltac:(lia)) as A2.
  cbn [cs_seq cauchy_add cauchy_const_q] in *.
  assert (E : cs_seq x n - (cs_seq z n + (q1 + q2)) ==
              (cs_seq x n - (cs_seq y n + q1)) + (cs_seq y n - (cs_seq z n + q2))) by ring.
  rewrite (Qabs_wd _ _ E).
  pose proof (Qabs_triangle (cs_seq x n - (cs_seq y n + q1))
                            (cs_seq y n - (cs_seq z n + q2))).
  lra.
Qed.

(** Distinct rational shifts of a Vitali transversal (at most one point per Q-coset) are disjoint! *)
Theorem vitali_shifts_disjoint : forall (V : CauchySeq -> Prop) (q1 q2 : Q) (z : CauchySeq),
  (forall u v, V u -> V v -> same_Q_coset u v -> cauchy_equiv u v) ->
  ~ q1 == q2 ->
  (exists u, V u /\ cauchy_equiv z (cauchy_add u (cauchy_const_q q1))) ->
  (exists v, V v /\ cauchy_equiv z (cauchy_add v (cauchy_const_q q2))) ->
  False.
Proof.
  intros V q1 q2 z Htrans Hneq [u [Hu Hzu]] [v [Hv Hzv]].
  assert (Hcos : same_Q_coset u v).
  { exists (q2 - q1). intros eps Heps.
    assert (He2 : 0 < eps * (1 # 2)) by lra.
    destruct (Hzu _ He2) as [N1 HN1]. destruct (Hzv _ He2) as [N2 HN2].
    exists (Nat.max N1 N2). intros n Hn.
    pose proof (HN1 n ltac:(lia)) as A1. pose proof (HN2 n ltac:(lia)) as A2.
    cbn [cs_seq cauchy_add cauchy_const_q] in *.
    assert (E : cs_seq u n - (cs_seq v n + (q2 - q1)) ==
                (cs_seq z n - (cs_seq v n + q2)) + (- (cs_seq z n - (cs_seq u n + q1)))) by ring.
    rewrite (Qabs_wd _ _ E).
    pose proof (Qabs_triangle (cs_seq z n - (cs_seq v n + q2))
                              (- (cs_seq z n - (cs_seq u n + q1)))) as T.
    rewrite Qabs_opp in T. lra. }
  pose proof (Htrans u v Hu Hv Hcos) as Huv.
  pose proof (Qabs_pos_of_nonzero (q1 - q2) ltac:(lra)) as Hgap.
  assert (He3 : 0 < Qabs (q1 - q2) * (1 # 3)) by lra.
  destruct (Hzu _ He3) as [N1 HN1].
  destruct (Hzv _ He3) as [N2 HN2].
  destruct (Huv _ He3) as [N3 HN3].
  pose (N := Nat.max N1 (Nat.max N2 N3)).
  pose proof (HN1 N ltac:(lia)) as B1.
  pose proof (HN2 N ltac:(lia)) as B2.
  pose proof (HN3 N ltac:(lia)) as B3.
  cbn [cs_seq cauchy_add cauchy_const_q] in B1, B2, B3.
  assert (Ed : q1 - q2 ==
               (cs_seq z N - (cs_seq v N + q2)) +
               (- (cs_seq z N - (cs_seq u N + q1))) +
               (- (cs_seq u N - cs_seq v N))) by ring.
  pose proof (Qabs_triangle
                ((cs_seq z N - (cs_seq v N + q2)) + (- (cs_seq z N - (cs_seq u N + q1))))
                (- (cs_seq u N - cs_seq v N))) as T1.
  pose proof (Qabs_triangle
                (cs_seq z N - (cs_seq v N + q2))
                (- (cs_seq z N - (cs_seq u N + q1)))) as T2.
  rewrite <- (Qabs_wd _ _ Ed) in T1.
  rewrite !Qabs_opp in T1, T2. lra.
Qed.

(** Arithmetic core of the Vitali obstruction: a constant term c >= 0 cannot have partial sums (n + 1) * c
    bounded by 2 and converging to a total >= 1 (the measure and the translates are not objects of the statement). *)
Fixpoint const_partial_sum (c : Q) (n : nat) : Q :=
  match n with
  | O => c
  | S k => const_partial_sum c k + c
  end.

Lemma const_partial_sum_closed : forall (c : Q) (n : nat),
  const_partial_sum c n == Qsn n * c.
Proof.
  intros c n. induction n as [| k IH]; cbn [const_partial_sum].
  - unfold Qsn. cbn [Z.of_nat inject_Z]. ring.
  - rewrite IH. unfold Qsn.
    replace (Z.of_nat (S (S k))) with (Z.of_nat (S k) + 1)%Z by lia.
    rewrite inject_Z_plus. change (inject_Z 1) with 1. ring.
Qed.

Theorem no_vitali_transversal_sigma_measurable : forall (c total : Q),
  0 <= c ->
  1 <= total ->
  (forall n : nat, const_partial_sum c n <= 2) ->
  StandardPart.converges (const_partial_sum c) total ->
  False.
Proof.
  intros c total Hc0 Htot1 Hle2 Hconv.
  destruct (Qeq_dec c 0) as [Hc_zero | Hc_nz].
  - destruct (Hconv (1 # 2) ltac:(lra)) as [N HN].
    destruct (HN N (le_n N)) as [Hlow _].
    rewrite const_partial_sum_closed, Hc_zero in Hlow. lra.
  - assert (Hc_pos : 0 < c) by lra.
    destruct (omega_infinite (2 / c)) as [N HN].
    specialize (HN N (le_n N)). unfold omega in HN.
    pose proof (Qsn_pos N) as Hsn.
    rewrite (Qabs_pos (Qsn N)) in HN by lra.
    pose proof (proj2 (Qmult_lt_r (2 / c) (Qsn N) c Hc_pos) HN) as Hgt.
    assert (Ec : 2 / c * c == 2) by (field; lra).
    pose proof (Hle2 N) as Hub. rewrite const_partial_sum_closed in Hub.
    lra.
Qed.

(** Constructive omniscience anchor: deciding Cauchy equality to 0 implies WLPO! *)
Fixpoint jump_at_first_hit (g : nat -> bool) (n : nat) : Q :=
  match n with
  | O => if g 0%nat then 1 else 0
  | S k => if UltrafilterMeasure.seen g k then jump_at_first_hit g k
           else if g (S k) then GermFieldByMeasure.half_power (S k) else 0
  end.

Lemma jump_at_first_hit_zero_of_unseen : forall g n,
  UltrafilterMeasure.seen g n = false -> jump_at_first_hit g n = 0.
Proof.
  intros g n. induction n as [| k IH]; cbn [UltrafilterMeasure.seen jump_at_first_hit].
  - intro H; rewrite H; reflexivity.
  - intro H. apply orb_false_iff in H. destruct H as [Hs Hg].
    rewrite Hs, Hg. reflexivity.
Qed.

Lemma jump_at_first_hit_const_after_seen : forall g k d,
  UltrafilterMeasure.seen g k = true ->
  jump_at_first_hit g (k + d)%nat = jump_at_first_hit g k.
Proof.
  intros g k d Hs. induction d as [| d IH].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite Nat.add_succ_r. cbn [jump_at_first_hit].
    assert (Hsd : UltrafilterMeasure.seen g (k + d)%nat = true).
    { apply UltrafilterMeasure.seen_spec in Hs. destruct Hs as [j [Hjk Hgj]].
      apply UltrafilterMeasure.seen_spec. exists j. split; [ lia | exact Hgj ]. }
    rewrite Hsd. exact IH.
Qed.

Lemma jump_at_first_hit_bound_after_unseen : forall g k d,
  UltrafilterMeasure.seen g k = false ->
  0 <= jump_at_first_hit g (k + d)%nat /\
  jump_at_first_hit g (k + d)%nat <= GermFieldByMeasure.half_power k.
Proof.
  intros g k d Huns. induction d as [| d [IH0 IH1]].
  - rewrite Nat.add_0_r, (jump_at_first_hit_zero_of_unseen g k Huns).
    pose proof (GermFieldByMeasure.half_power_pos k). split; lra.
  - rewrite Nat.add_succ_r. cbn [jump_at_first_hit].
    destruct (UltrafilterMeasure.seen g (k + d)%nat) eqn:Es; [ split; assumption | ].
    destruct (g (S (k + d))) eqn:Eg.
    + pose proof (GermFieldByMeasure.half_power_pos (S (k + d))).
      assert (Hmon : forall a b, (a <= b)%nat ->
        GermFieldByMeasure.half_power b <= GermFieldByMeasure.half_power a).
      { intros a b Hab. induction Hab as [| b _ IHb]; [ apply Qle_refl | ].
        cbn [GermFieldByMeasure.half_power].
        pose proof (GermFieldByMeasure.half_power_pos b). lra. }
      pose proof (Hmon k (S (k + d)) ltac:(lia)). split; lra.
    + pose proof (GermFieldByMeasure.half_power_pos k). split; lra.
Qed.

Lemma jump_at_first_hit_is_cauchy : forall g : nat -> bool,
  CauchyReal.is_cauchy (jump_at_first_hit g).
Proof.
  intros g eps Heps.
  destruct (delta_infinitesimal eps Heps) as [N HN].
  exists N. intros m n Hm Hn.
  pose proof (HN N (le_n N)) as HdN.
  pose proof (delta_positive N) as Hdp.
  rewrite (Qabs_pos (delta N)) in HdN by lra.
  pose proof (GermFieldByMeasure.half_power_delta N) as Hhd.
  destruct (UltrafilterMeasure.seen g N) eqn:Es.
  - replace m with (N + (m - N))%nat by lia.
    replace n with (N + (n - N))%nat by lia.
    rewrite !(jump_at_first_hit_const_after_seen g N _ Es).
    assert (E0 : jump_at_first_hit g N - jump_at_first_hit g N == 0) by ring.
    rewrite (Qabs_wd _ _ E0), Qabs_pos; lra.
  - pose proof (jump_at_first_hit_bound_after_unseen g N (m - N)%nat Es) as [Hm0 Hm1].
    pose proof (jump_at_first_hit_bound_after_unseen g N (n - N)%nat Es) as [Hn0 Hn1].
    replace (N + (m - N))%nat with m in Hm0, Hm1 by lia.
    replace (N + (n - N))%nat with n in Hn0, Hn1 by lia.
    apply Qabs_Qlt_condition. split; lra.
Qed.

Definition jump_cauchy (g : nat -> bool) : CauchySeq :=
  mkCauchy (jump_at_first_hit g) (jump_at_first_hit_is_cauchy g).

Theorem cauchy_zero_decision_gives_WLPO :
  (forall x : CauchySeq, cauchy_equiv x (cauchy_const_q 0) \/ ~ cauchy_equiv x (cauchy_const_q 0)) ->
  WLPO.
Proof.
  intros Hdec g.
  destruct (Hdec (jump_cauchy g)) as [Hz | Hnz].
  - left. intro n. destruct (g n) eqn:Egn; [ exfalso | reflexivity ].
    destruct (exists_hit_has_first_hit g n Egn) as [k [_ Hfk]].
    assert (Hval : jump_at_first_hit g k == GermFieldByMeasure.half_power k).
    { destruct k as [| k']; cbn [first_hit jump_at_first_hit] in *.
      - rewrite Hfk. reflexivity.
      - apply andb_true_iff in Hfk. destruct Hfk as [Hgk Hns].
        apply negb_true_iff in Hns. rewrite Hns, Hgk. reflexivity. }
    pose proof (GermFieldByMeasure.half_power_pos k) as Hpos.
    destruct (Hz (GermFieldByMeasure.half_power k * (1 # 2)) ltac:(lra)) as [N HN].
    pose (M := Nat.max k N).
    assert (Hsk : UltrafilterMeasure.seen g k = true)
      by (apply UltrafilterMeasure.seen_spec; exists k; split; [ lia | exact (first_hit_true_gives_hit g k Hfk) ]).
    pose proof (HN M ltac:(lia)) as HM.
    cbn [cs_seq jump_cauchy cauchy_const_q] in HM.
    replace M with (k + (M - k))%nat in HM by lia.
    rewrite (jump_at_first_hit_const_after_seen g k (M - k)%nat Hsk) in HM.
    assert (E : jump_at_first_hit g k - 0 == GermFieldByMeasure.half_power k) by lra.
    rewrite (Qabs_wd _ _ E), (Qabs_pos (GermFieldByMeasure.half_power k)) in HM by lra. lra.
  - right. intro Hall. apply Hnz.
    intros eps Heps. exists 0%nat. intros n _.
    cbn [cs_seq jump_cauchy cauchy_const_q].
    assert (Huns : UltrafilterMeasure.seen g n = false).
    { destruct (UltrafilterMeasure.seen g n) eqn:Es; [ exfalso | reflexivity ].
      apply UltrafilterMeasure.seen_spec in Es. destruct Es as [k [_ Hgk]].
      rewrite (Hall k) in Hgk. discriminate. }
    rewrite (jump_at_first_hit_zero_of_unseen g n Huns).
    assert (E0 : 0 - 0 == 0) by ring. rewrite (Qabs_wd _ _ E0), Qabs_pos; lra.
Qed.

(** Cauchy-Hamel Rigidity (0 axioms):
    every Q-additive function f : Q -> Q is automatically linear (f q == f 1 * q),
    and an additive functional F : CauchySeq -> CauchySeq, continuous at 0 and vanishing at 1, vanishes
    on every CauchySeq — so no such F vanishes at 1 and stays nonzero at an irrational. *)
Definition is_Q_additive (f : Q -> Q) : Prop :=
  (forall u v, u == v -> f u == f v) /\
  (forall x y, f (x + y) == f x + f y).

Lemma q_additive_zero : forall f, is_Q_additive f -> f 0 == 0.
Proof.
  intros f [Hwd Hadd].
  pose proof (Hadd 0 0) as H0.
  assert (E : 0 + 0 == 0) by ring. rewrite (Hwd _ _ E) in H0. lra.
Qed.

Lemma q_additive_opp : forall f x, is_Q_additive f -> f (- x) == - f x.
Proof.
  intros f x H. destruct H as [Hwd Hadd].
  pose proof (q_additive_zero f (conj Hwd Hadd)) as Hz.
  pose proof (Hadd x (- x)) as Hx.
  assert (E : x + - x == 0) by ring. rewrite (Hwd _ _ E), Hz in Hx. lra.
Qed.

Lemma q_additive_nat_mul : forall f (n : nat) (x : Q),
  is_Q_additive f -> f (inject_Z (Z.of_nat n) * x) == inject_Z (Z.of_nat n) * f x.
Proof.
  intros f n x H. destruct H as [Hwd Hadd].
  induction n as [| k IH].
  - cbn [Z.of_nat inject_Z].
    assert (E : 0 * x == 0) by ring. rewrite (Hwd _ _ E), (q_additive_zero f (conj Hwd Hadd)). ring.
  - replace (Z.of_nat (S k)) with (Z.of_nat k + 1)%Z by lia.
    rewrite inject_Z_plus. change (inject_Z 1) with 1.
    assert (E : (inject_Z (Z.of_nat k) + 1) * x == inject_Z (Z.of_nat k) * x + x) by ring.
    rewrite (Hwd _ _ E), Hadd, IH. ring.
Qed.

Lemma q_additive_Z_mul : forall f (z : Z) (x : Q),
  is_Q_additive f -> f (inject_Z z * x) == inject_Z z * f x.
Proof.
  intros f z x H. destruct H as [Hwd Hadd].
  destruct (Z_le_gt_dec 0 z) as [Hnn | Hneg].
  - replace z with (Z.of_nat (Z.to_nat z)) by lia.
    exact (q_additive_nat_mul f (Z.to_nat z) x (conj Hwd Hadd)).
  - pose (k := Z.to_nat (- z)).
    assert (Hz : (z = - Z.of_nat k)%Z) by (unfold k; lia).
    rewrite Hz, inject_Z_opp.
    assert (E : (- inject_Z (Z.of_nat k)) * x == - (inject_Z (Z.of_nat k) * x)) by ring.
    rewrite (Hwd _ _ E), (q_additive_opp f _ (conj Hwd Hadd)),
            (q_additive_nat_mul f k x (conj Hwd Hadd)).
    ring.
Qed.

(** ★ Every Q-additive map f : Q -> Q is automatically linear: f(q) == f(1) * q! *)
Theorem q_additive_is_linear_on_Q : forall (f : Q -> Q),
  is_Q_additive f -> forall q : Q, f q == f 1 * q.
Proof.
  intros f H [num den]. destruct H as [Hwd Hadd].
  assert (Hden_pos : 0 < inject_Z (Z.pos den))
    by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; lia).
  assert (Eq_den : inject_Z (Z.pos den) * (num # den) == inject_Z num).
  { unfold Qeq; cbn [Qnum Qden inject_Z Qmult]. lia. }
  pose proof (q_additive_Z_mul f (Z.pos den) (num # den) (conj Hwd Hadd)) as H1.
  rewrite (Hwd _ _ Eq_den) in H1.
  assert (Eq_num : inject_Z num == inject_Z num * 1) by ring.
  rewrite (Hwd _ _ Eq_num), (q_additive_Z_mul f num 1 (conj Hwd Hadd)) in H1.
  apply (Qmult_inj_l _ _ (inject_Z (Z.pos den)) ltac:(lra)).
  rewrite <- H1.
  assert (E2 : inject_Z (Z.pos den) * (f 1 * (num # den)) ==
               (inject_Z (Z.pos den) * (num # den)) * f 1) by ring.
  rewrite E2, Eq_den. ring.
Qed.

Lemma cauchy_additive_vanishes_on_Q : forall (F : CauchySeq -> CauchySeq),
  (forall x y, cauchy_equiv x y -> cauchy_equiv (F x) (F y)) ->
  (forall x y, cauchy_equiv (F (cauchy_add x y)) (cauchy_add (F x) (F y))) ->
  cauchy_equiv (F (cauchy_const_q 1)) (cauchy_const_q 0) ->
  forall q : Q, cauchy_equiv (F (cauchy_const_q q)) (cauchy_const_q 0).
Proof.
  intros F Hwd Hadd HF1.
  assert (Hconst_add : forall a b : Q,
    cauchy_equiv (cauchy_const_q (a + b)) (cauchy_add (cauchy_const_q a) (cauchy_const_q b))).
  { intros a b eps Heps. exists 0%nat. intros n _. cbn [cs_seq cauchy_add cauchy_const_q].
    assert (E : a + b - (a + b) == 0) by ring. rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
  assert (HF0 : cauchy_equiv (F (cauchy_const_q 0)) (cauchy_const_q 0)).
  { intros eps Heps.
    pose proof (cauchy_equiv_trans _ _ _ (Hwd _ _ (Hconst_add 0 0))
                  (Hadd (cauchy_const_q 0) (cauchy_const_q 0))) as Hdup.
    destruct (Hdup eps Heps) as [N HN]. exists N. intros n Hn.
    specialize (HN n Hn). cbn [cs_seq cauchy_add cauchy_const_q] in *.
    assert (E : cs_seq (F (cauchy_const_q 0)) n - 0 ==
                - (cs_seq (F (cauchy_const_q 0)) n -
                   (cs_seq (F (cauchy_const_q 0)) n + cs_seq (F (cauchy_const_q 0)) n))) by ring.
    rewrite (Qabs_wd _ _ E), Qabs_opp. exact HN. }
  assert (HF_nat_scale : forall (k : nat) (r : Q),
    cauchy_equiv (F (cauchy_const_q r)) (cauchy_const_q 0) ->
    cauchy_equiv (F (cauchy_const_q (inject_Z (Z.of_nat k) * r))) (cauchy_const_q 0)).
  { induction k as [| k IH]; intros r Hr.
    - apply cauchy_equiv_trans with (F (cauchy_const_q 0)); [ | exact HF0 ].
      apply Hwd. intros eps Heps. exists 0%nat. intros n _. cbn [cs_seq cauchy_const_q Z.of_nat inject_Z].
      assert (E : 0 * r - 0 == 0) by ring. rewrite (Qabs_wd _ _ E), Qabs_pos; lra.
    - assert (Estep : cauchy_equiv (cauchy_const_q (inject_Z (Z.of_nat (S k)) * r))
                        (cauchy_add (cauchy_const_q (inject_Z (Z.of_nat k) * r)) (cauchy_const_q r))).
      { intros eps Heps. exists 0%nat. intros n _. cbn [cs_seq cauchy_add cauchy_const_q].
        replace (Z.of_nat (S k)) with (Z.of_nat k + 1)%Z by lia.
        rewrite inject_Z_plus. change (inject_Z 1) with 1.
        assert (E : (inject_Z (Z.of_nat k) + 1) * r - (inject_Z (Z.of_nat k) * r + r) == 0) by ring.
        rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
      apply cauchy_equiv_trans with
        (cauchy_add (F (cauchy_const_q (inject_Z (Z.of_nat k) * r))) (F (cauchy_const_q r))).
      + exact (cauchy_equiv_trans _ _ _ (Hwd _ _ Estep) (Hadd _ _)).
      + intros eps Heps. assert (He2 : 0 < eps * (1 # 2)) by lra.
        destruct (IH r Hr _ He2) as [N1 HN1]. destruct (Hr _ He2) as [N2 HN2].
        exists (Nat.max N1 N2). intros n Hn.
        pose proof (HN1 n ltac:(lia)) as A1. pose proof (HN2 n ltac:(lia)) as A2.
        cbn [cs_seq cauchy_add cauchy_const_q] in *.
        assert (E : cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat k) * r))) n +
                    cs_seq (F (cauchy_const_q r)) n - 0 ==
                    (cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat k) * r))) n - 0) +
                    (cs_seq (F (cauchy_const_q r)) n - 0)) by ring.
        rewrite (Qabs_wd _ _ E).
        pose proof (Qabs_triangle (cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat k) * r))) n - 0)
                                  (cs_seq (F (cauchy_const_q r)) n - 0)).
        lra. }
  assert (HF_unit_frac : forall p : positive,
    cauchy_equiv (F (cauchy_const_q (1 # p))) (cauchy_const_q 0)).
  { intro p.
    assert (Hmul_p : cauchy_equiv (F (cauchy_const_q (inject_Z (Z.of_nat (Pos.to_nat p)) * (1 # p))))
                                  (cauchy_const_q 0)).
    { apply cauchy_equiv_trans with (F (cauchy_const_q 1)); [ | exact HF1 ].
      apply Hwd. intros eps Heps. exists 0%nat. intros n _. cbn [cs_seq cauchy_const_q].
      rewrite positive_nat_Z.
      assert (E : inject_Z (Z.pos p) * (1 # p) - 1 == 0)
        by (unfold Qeq; cbn [Qnum Qden inject_Z Qmult Qminus Qplus Qopp]; lia).
      rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
    (* Also by linearity of addition Pos.to_nat p times, F(p * (1#p)) ~~ Pos.to_nat p * F(1#p)! *)
    assert (Hrep : forall k : nat,
      cauchy_equiv (F (cauchy_const_q (inject_Z (Z.of_nat k) * (1 # p))))
                   (cauchy_nat_scale k (F (cauchy_const_q (1 # p))))).
    { induction k as [| k IHk].
      - intros eps Heps.
        assert (Heq0 : cauchy_equiv (cauchy_const_q (inject_Z (Z.of_nat 0) * (1 # p))) (cauchy_const_q 0)).
        { intros e He. exists 0%nat. intros n _. cbn [cs_seq cauchy_const_q].
          change (inject_Z (Z.of_nat 0)) with 0.
          assert (E : 0 * (1 # p) - 0 == 0) by ring. rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
        assert (He2 : 0 < eps * (1 # 2)) by lra.
        destruct (Hwd _ _ Heq0 _ He2) as [N1 HN1].
        destruct (HF0 _ He2) as [N2 HN2].
        exists (Nat.max N1 N2). intros n Hn.
        pose proof (HN1 n ltac:(lia)) as A1. pose proof (HN2 n ltac:(lia)) as A2.
        cbn [cs_seq cauchy_const_q cauchy_nat_scale] in *.
        change (inject_Z (Z.of_nat 0)) with 0 in *.
        assert (E : cs_seq (F (cauchy_const_q (0 * (1 # p)))) n -
                    0 * cs_seq (F (cauchy_const_q (1 # p))) n ==
                    (cs_seq (F (cauchy_const_q (0 * (1 # p)))) n - cs_seq (F (cauchy_const_q 0)) n) +
                    (cs_seq (F (cauchy_const_q 0)) n - 0)) by ring.
        rewrite (Qabs_wd _ _ E).
        pose proof (Qabs_triangle (cs_seq (F (cauchy_const_q (0 * (1 # p)))) n - cs_seq (F (cauchy_const_q 0)) n)
                                  (cs_seq (F (cauchy_const_q 0)) n - 0)).
        lra.
      - assert (Estep : cauchy_equiv (cauchy_const_q (inject_Z (Z.of_nat (S k)) * (1 # p)))
                          (cauchy_add (cauchy_const_q (inject_Z (Z.of_nat k) * (1 # p))) (cauchy_const_q (1 # p)))).
        { intros eps Heps. exists 0%nat. intros n _. cbn [cs_seq cauchy_add cauchy_const_q].
          replace (Z.of_nat (S k)) with (Z.of_nat k + 1)%Z by lia.
          rewrite inject_Z_plus. change (inject_Z 1) with 1.
          assert (E : (inject_Z (Z.of_nat k) + 1) * (1 # p) - (inject_Z (Z.of_nat k) * (1 # p) + (1 # p)) == 0) by ring.
          rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
        pose proof (cauchy_equiv_trans _ _ _ (Hwd _ _ Estep) (Hadd _ _)) as H1.
        intros eps Heps. assert (He2 : 0 < eps * (1 # 2)) by lra.
        destruct (H1 _ He2) as [N1 HN1]. destruct (IHk _ He2) as [N2 HN2].
        exists (Nat.max N1 N2). intros n Hn.
        pose proof (HN1 n ltac:(lia)) as A1. pose proof (HN2 n ltac:(lia)) as A2.
        cbn [cs_seq cauchy_add cauchy_nat_scale] in *.
        assert (Esk : inject_Z (Z.of_nat (S k)) == inject_Z (Z.of_nat k) + 1).
        { replace (Z.of_nat (S k)) with (Z.of_nat k + 1)%Z by lia.
          rewrite inject_Z_plus. reflexivity. }
        assert (Ed : cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat (S k)) * (1 # p)))) n -
                     inject_Z (Z.of_nat (S k)) * cs_seq (F (cauchy_const_q (1 # p))) n ==
                     (cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat (S k)) * (1 # p)))) n -
                      (cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat k) * (1 # p)))) n +
                       cs_seq (F (cauchy_const_q (1 # p))) n)) +
                     (cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat k) * (1 # p)))) n -
                      inject_Z (Z.of_nat k) * cs_seq (F (cauchy_const_q (1 # p))) n)).
        { rewrite Esk at 2. ring. }
        rewrite (Qabs_wd _ _ Ed).
        pose proof (Qabs_triangle
          (cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat (S k)) * (1 # p)))) n -
           (cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat k) * (1 # p)))) n +
            cs_seq (F (cauchy_const_q (1 # p))) n))
          (cs_seq (F (cauchy_const_q (inject_Z (Z.of_nat k) * (1 # p)))) n -
           inject_Z (Z.of_nat k) * cs_seq (F (cauchy_const_q (1 # p))) n)).
        lra. }
    pose proof (cauchy_equiv_trans _ _ _ (cauchy_equiv_sym _ _ (Hrep (Pos.to_nat p))) Hmul_p) as Hscaled0.
    intros eps Heps.
    assert (Hp_pos : 0 < inject_Z (Z.of_nat (Pos.to_nat p)))
      by (change 0 with (inject_Z 0); rewrite <- Zlt_Qlt; pose proof (Pos2Nat.is_pos p); lia).
    destruct (Hscaled0 (inject_Z (Z.of_nat (Pos.to_nat p)) * eps)
      ltac:(apply Qmult_lt_0_compat; assumption)) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn).
    cbn [cs_seq cauchy_const_q cauchy_nat_scale] in *.
    assert (E : inject_Z (Z.of_nat (Pos.to_nat p)) * cs_seq (F (cauchy_const_q (1 # p))) n - 0 ==
                inject_Z (Z.of_nat (Pos.to_nat p)) * (cs_seq (F (cauchy_const_q (1 # p))) n - 0)) by ring.
    rewrite (Qabs_wd _ _ E), Qabs_Qmult, (Qabs_pos (inject_Z (Z.of_nat (Pos.to_nat p)))) in HN by lra.
    apply (Qmult_lt_l _ _ (inject_Z (Z.of_nat (Pos.to_nat p))) Hp_pos). exact HN. }
  intros [num den].
  destruct (Z_le_gt_dec 0 num) as [Hnn | Hneg].
  - assert (Eq_pos : cauchy_equiv (cauchy_const_q (num # den))
                       (cauchy_const_q (inject_Z (Z.of_nat (Z.to_nat num)) * (1 # den)))).
    { intros eps Heps. exists 0%nat. intros n _. cbn [cs_seq cauchy_const_q].
      rewrite Z2Nat.id by lia.
      assert (E : (num # den) - inject_Z num * (1 # den) == 0)
        by (unfold Qeq; cbn [Qnum Qden inject_Z Qmult Qminus Qplus Qopp]; lia).
      rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
    exact (cauchy_equiv_trans _ _ _ (Hwd _ _ Eq_pos)
             (HF_nat_scale (Z.to_nat num) (1 # den) (HF_unit_frac den))).
  - pose (k := Z.to_nat (- num)).
    assert (Hpos_part : cauchy_equiv (F (cauchy_const_q ((- num) # den))) (cauchy_const_q 0)).
    { assert (Eq_pos : cauchy_equiv (cauchy_const_q ((- num) # den))
                         (cauchy_const_q (inject_Z (Z.of_nat k) * (1 # den)))).
      { intros eps Heps. exists 0%nat. intros n _. cbn [cs_seq cauchy_const_q].
        unfold k. rewrite Z2Nat.id by lia.
        assert (E : ((- num) # den) - inject_Z (- num) * (1 # den) == 0)
          by (unfold Qeq; cbn [Qnum Qden inject_Z Qmult Qminus Qplus Qopp]; lia).
        rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
      exact (cauchy_equiv_trans _ _ _ (Hwd _ _ Eq_pos)
               (HF_nat_scale k (1 # den) (HF_unit_frac den))). }
    assert (Hsum0 : cauchy_equiv (cauchy_add (cauchy_const_q (num # den)) (cauchy_const_q ((- num) # den)))
                                 (cauchy_const_q 0)).
    { intros eps Heps. exists 0%nat. intros n _. cbn [cs_seq cauchy_add cauchy_const_q].
      assert (E : (num # den) + ((- num) # den) - 0 == 0)
        by (unfold Qeq; cbn [Qnum Qden Qplus Qminus Qopp]; lia).
      rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
    pose proof (cauchy_equiv_trans _ _ _
                  (cauchy_equiv_sym _ _ (Hadd (cauchy_const_q (num # den)) (cauchy_const_q ((- num) # den))))
                  (cauchy_equiv_trans _ _ _ (Hwd _ _ Hsum0) HF0)) as Hpair0.
    intros eps Heps. assert (He2 : 0 < eps * (1 # 2)) by lra.
    destruct (Hpair0 _ He2) as [N1 HN1]. destruct (Hpos_part _ He2) as [N2 HN2].
    exists (Nat.max N1 N2). intros n Hn.
    pose proof (HN1 n ltac:(lia)) as A1. pose proof (HN2 n ltac:(lia)) as A2.
    cbn [cs_seq cauchy_add cauchy_const_q] in *.
    assert (E : cs_seq (F (cauchy_const_q (num # den))) n - 0 ==
                (cs_seq (F (cauchy_const_q (num # den))) n +
                 cs_seq (F (cauchy_const_q ((- num) # den))) n - 0) +
                (- (cs_seq (F (cauchy_const_q ((- num) # den))) n - 0))) by ring.
    rewrite (Qabs_wd _ _ E).
    pose proof (Qabs_triangle
      (cs_seq (F (cauchy_const_q (num # den))) n + cs_seq (F (cauchy_const_q ((- num) # den))) n - 0)
      (- (cs_seq (F (cauchy_const_q ((- num) # den))) n - 0))) as T.
    rewrite Qabs_opp in T. lra.
Qed.

(** ★ Cauchy-Hamel Rigidity on CauchySeq reals:
      any continuous Q-additive functional F : CauchySeq -> CauchySeq vanishing on 1
      vanishes identically on ALL CauchySeq reals! *)
Theorem no_continuous_hamel_projection_0ax : forall (F : CauchySeq -> CauchySeq),
  (forall x y, cauchy_equiv x y -> cauchy_equiv (F x) (F y)) ->
  (forall x y, cauchy_equiv (F (cauchy_add x y)) (cauchy_add (F x) (F y))) ->
  (forall eps, 0 < eps -> exists d, 0 < d /\
     forall r : CauchySeq, (exists N, forall n, (N <= n)%nat -> Qabs (cs_seq r n) < d) ->
               exists M, forall n, (M <= n)%nat -> Qabs (cs_seq (F r) n) < eps) ->
  cauchy_equiv (F (cauchy_const_q 1)) (cauchy_const_q 0) ->
  forall x : CauchySeq, cauchy_equiv (F x) (cauchy_const_q 0).
Proof.
  intros F Hwd Hadd Hcont HF1 x eps Heps.
  assert (He3 : 0 < eps * (1 # 3)) by lra.
  destruct (Hcont (eps * (1 # 3)) He3) as [d [Hd_pos Hd_spec]].
  destruct (cs_cauchy x d Hd_pos) as [K HK].
  pose (q := cs_seq x K).
  pose (rem := cauchy_add x (cauchy_const_q (- q))).
  assert (Hrem_small : exists N, forall n, (N <= n)%nat -> Qabs (cs_seq rem n) < d).
  { exists K. intros n Hn. cbn [cs_seq rem cauchy_add cauchy_const_q].
    unfold q.
    assert (E : cs_seq x n + - cs_seq x K == cs_seq x n - cs_seq x K) by ring.
    rewrite (Qabs_wd _ _ E). exact (HK n K Hn (le_n K)). }
  destruct (Hd_spec rem Hrem_small) as [M1 HM1].
  assert (Hx_decomp : cauchy_equiv x (cauchy_add rem (cauchy_const_q q))).
  { intros e He. exists 0%nat. intros n _. cbn [cs_seq rem cauchy_add cauchy_const_q].
    assert (E : cs_seq x n - (cs_seq x n + - q + q) == 0) by ring.
    rewrite (Qabs_wd _ _ E), Qabs_pos; lra. }
  pose proof (cauchy_equiv_trans _ _ _ (Hwd _ _ Hx_decomp) (Hadd rem (cauchy_const_q q))) as Hsplit.
  destruct (Hsplit _ He3) as [M2 HM2].
  destruct (cauchy_additive_vanishes_on_Q F Hwd Hadd HF1 q _ He3) as [M3 HM3].
  exists (Nat.max M1 (Nat.max M2 M3)). intros n Hn.
  pose proof (HM1 n ltac:(lia)) as A1.
  pose proof (HM2 n ltac:(lia)) as A2.
  pose proof (HM3 n ltac:(lia)) as A3.
  cbn [cs_seq cauchy_add cauchy_const_q] in *.
  assert (Ed : cs_seq (F x) n - 0 ==
               (cs_seq (F x) n - (cs_seq (F rem) n + cs_seq (F (cauchy_const_q q)) n)) +
               cs_seq (F rem) n +
               (cs_seq (F (cauchy_const_q q)) n - 0)) by ring.
  pose proof (Qabs_triangle
    ((cs_seq (F x) n - (cs_seq (F rem) n + cs_seq (F (cauchy_const_q q)) n)) + cs_seq (F rem) n)
    (cs_seq (F (cauchy_const_q q)) n - 0)) as T1.
  pose proof (Qabs_triangle
    (cs_seq (F x) n - (cs_seq (F rem) n + cs_seq (F (cauchy_const_q q)) n))
    (cs_seq (F rem) n)) as T2.
  rewrite <- (Qabs_wd _ _ Ed) in T1. lra.
Qed.

(** ★ CAPSTONE. *)
Theorem loeb_measure_vitali_and_amenability_capstone :
  loeb_premeasure (fun _ k => Nat.even k) (1 # 2) /\
  (forall a b : Q, 0 <= a -> a <= b -> b <= 1 -> loeb_premeasure (grid_interval a b) (b - a)) /\
  (forall m A, ultrafilter m -> exists P : CauchySeq, is_loeb_shadow_m m A P) /\
  (forall (Ps1 Ps2 : list (Z -> bool)) (ts1 ts2 : list Z),
      List.length Ps1 = List.length ts1 ->
      List.length Ps2 = List.length ts2 ->
      (forall z : Z, (pieces_weight_at (Ps1 ++ Ps2) z <= 1)%Z) ->
      (forall z : Z, (1 <= pieces_weight_at (apply_shifts Ps1 ts1) z)%Z) ->
      (forall z : Z, (1 <= pieces_weight_at (apply_shifts Ps2 ts2) z)%Z) ->
      False) /\
  (forall f : Q -> Q, is_Q_additive f -> forall q : Q, f q == f 1 * q).
Proof.
  split; [ exact evens_loeb_density_half | ].
  split; [ exact loeb_interval_is_length | ].
  split; [ exact loeb_measure_m_exists | ].
  split; [ exact no_paradoxical_doubling_on_Z_0ax | ].
  exact q_additive_is_linear_on_Q.
Qed.
