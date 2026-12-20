(** * QuestionPriceHierarchyAndCantorBendixson.v — the six-tier constructive price hierarchy
      of questions about real processes and closed collections, together with the transfinite
      Cantor-Bendixson derivative CB_ord along Ord (Part XX, Ch. 1 and Ch. 6).

    Elements: rated rational approximations; modulated Cauchy records; computable pruned trees
              on finite binary prefixes; ordinal notations alpha : Ord and rational point sets.
    Roles:    multi-valued weak order relation vs single-valued real invariant; positive
              apartness witness; cascade threshold counter on a matrix of searches; transfinite
              accumulation operator CB_ord.
    Rules:    margin comparison costs nothing (rung 0); relational weak comparison x <= q \/ q <= x
              on rated reals is equivalent to LLPO; equality x = q on rated and modulated Cauchy
              reals is equivalent to WLPO while extracting positive apartness from non-equality
              is equivalent to MP; deciding equality vs positive apartness is equivalent to LPO
              (rung 1); the dichotomy "enumerable or with a perfect subtree" on all pruned trees
              implies LPO_omega (rung 2); along Ord, CB_ord preserves every perfect subset and
              reaches the perfect kernel at any transfinite stabilization stage.
    P4:       every finite stage inspects only finite prefixes and rational margins; the exact
              omniscience rung measures how much completed infinity a boundary question demands.

    KNOWN:    Bishop and Ishihara constructive reverse mathematics of real comparison and
              apartness (LLPO, WLPO, MP, LPO); Cantor-Bendixson transfinite derivative (1883)
              and ATR_0 calibration of the tree dichotomy (Simpson V.5.5).
    NEW in this library:
      (1) exact LLPO equivalence for relational weak comparison of rated reals: the
          multi-valued order question stands at LLPO, equality at WLPO (WLPO -> LLPO is
          proved; that the converse fails is a known metatheorem, not proved here);
      (2) re-indexing of arbitrary ModulatedCauchy records to rated processes, MP equivalence
          for apartness-from-non-zero, and LPO equivalence for zero-or-apartness;
      (3) choice-free 0-axiom upgrade of DichotomyOfCollections from LPO to LPO_omega (rung 2)
          via the computable diagonal cascade tree;
      (4) transfinite Cantor-Bendixson iteration CB_ord : PointSet -> Ord -> PointSet, the
          continuation named in the HONEST SCOPE of CantorBendixsonFull.v: the kernel theorem
          holds at a stage of stabilization (that such a stage exists for a given set is not
          proved here), with exact rank-2 and successor-rank theorems.

    STATUS: 47 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith Arith List Bool.
From ToS Require Import CauchyReal.
From ToS Require Import ProcessTypes.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import foundation.QuantifierDepthLadder.
From ToS Require Import foundation.Ordinal.
From ToS Require Import foundation.QuestionsAboutANumber.
From ToS Require Import foundation.DichotomyOfCollections.
From ToS Require Import settheory.CantorBendixsonFull.
Import ListNotations.

Open Scope Q_scope.
Local Open Scope cauchy_scope.

(* ========================================================================= *)
(** ** Part I: Relational Weak Comparison of Rated Reals Is Equivalent to LLPO *)
(* ========================================================================= *)

Definition rated_le (x : nat -> Q) (q : Q) : Prop :=
  forall n : nat, x n - q <= half n.

Definition rated_ge (x : nat -> Q) (q : Q) : Prop :=
  forall n : nat, q - x n <= half n.

Lemma rated_le_iff_eps : forall (x : nat -> Q) (q : Q),
  rated x ->
  (rated_le x q <->
   forall eps : Q, 0 < eps -> exists N : nat, forall n : nat, (N <= n)%nat -> x n - q < eps).
Proof.
  intros x q Hrat. split.
  - intros Hle eps Heps.
    destruct (half_small eps Heps) as [N HN].
    exists N. intros n Hn.
    pose proof (Hle n) as H1.
    pose proof (half_le N n Hn) as H2.
    lra.
  - intros Heps n.
    destruct (Qlt_le_dec (half n) (x n - q)) as [Hgt | Hle]; [ exfalso | exact Hle ].
    set (gap := (x n - q) - half n).
    assert (Hgap : 0 < gap) by (unfold gap; lra).
    destruct (Heps gap Hgap) as [N HN].
    set (M := Nat.max n N).
    pose proof (HN M (Nat.le_max_r n N)) as HM.
    pose proof (Hrat n n M (Nat.le_refl n) (Nat.le_max_l n N)) as Hclose.
    apply Qabs_Qle_condition in Hclose.
    unfold gap in HM. lra.
Qed.

Lemma rated_ge_iff_eps : forall (x : nat -> Q) (q : Q),
  rated x ->
  (rated_ge x q <->
   forall eps : Q, 0 < eps -> exists N : nat, forall n : nat, (N <= n)%nat -> q - x n < eps).
Proof.
  intros x q Hrat. split.
  - intros Hge eps Heps.
    destruct (half_small eps Heps) as [N HN].
    exists N. intros n Hn.
    pose proof (Hge n) as H1.
    pose proof (half_le N n Hn) as H2.
    lra.
  - intros Heps n.
    destruct (Qlt_le_dec (half n) (q - x n)) as [Hgt | Hle]; [ exfalso | exact Hle ].
    set (gap := (q - x n) - half n).
    assert (Hgap : 0 < gap) by (unfold gap; lra).
    destruct (Heps gap Hgap) as [N HN].
    set (M := Nat.max n N).
    pose proof (HN M (Nat.le_max_r n N)) as HM.
    pose proof (Hrat n n M (Nat.le_refl n) (Nat.le_max_l n N)) as Hclose.
    apply Qabs_Qle_condition in Hclose.
    unfold gap in HM. lra.
Qed.

Lemma rated_le_and_ge_iff_goes_to : forall (x : nat -> Q) (q : Q),
  rated x -> ((rated_le x q /\ rated_ge x q) <-> goes_to x q).
Proof.
  intros x q Hrat.
  rewrite (rated_goes_to x q Hrat).
  split.
  - intros [Hle Hge] n.
    pose proof (Hle n). pose proof (Hge n).
    apply Qabs_Qle_condition. split; lra.
  - intros Hn. split; intro n;
      pose proof (Hn n) as H; apply Qabs_Qle_condition in H; lra.
Qed.

(** Signed first-firing process: stays 0 until a or b fires; at the first firing k,
    locks onto +half (S k) if a k = true, and -half (S k) otherwise. *)
Definition zig_signal (a b : nat -> bool) (m : nat) : Q :=
  match first (fun k => a k || b k) m with
  | None => 0
  | Some k => if a k then half (S k) else - half (S k)
  end.

Lemma zig_signal_abs_after_none : forall (a b : nat -> bool) (k m : nat),
  first (fun i => a i || b i) k = None ->
  (k <= m)%nat ->
  Qabs (zig_signal a b m) <= half (S k).
Proof.
  intros a b k m Hnone Hkm.
  unfold zig_signal.
  destruct (first (fun i => a i || b i) m) as [i | ] eqn:Em.
  - pose proof (first_later (fun j => a j || b j) k m i Hnone Em) as Hlt.
    assert (Hle : half (S i) <= half (S k)) by (apply half_le; lia).
    pose proof (half_pos (S i)) as Hpos.
    destruct (a i); apply Qabs_Qle_condition; split; lra.
  - pose proof (half_pos (S k)).
    apply Qabs_Qle_condition. split; lra.
Qed.

Lemma zig_signal_rated : forall a b : nat -> bool, rated (zig_signal a b).
Proof.
  intros a b k m n Hm Hn.
  destruct (first (fun i => a i || b i) k) as [i | ] eqn:Ek.
  - assert (Em : zig_signal a b m = (if a i then half (S i) else - half (S i))).
    { unfold zig_signal. rewrite (first_stays (fun j => a j || b j) k m i Hm Ek). reflexivity. }
    assert (En : zig_signal a b n = (if a i then half (S i) else - half (S i))).
    { unfold zig_signal. rewrite (first_stays (fun j => a j || b j) k n i Hn Ek). reflexivity. }
    rewrite Em, En.
    pose proof (half_pos k).
    apply Qabs_Qle_condition. split; lra.
  - pose proof (zig_signal_abs_after_none a b k m Ek Hm) as Am.
    pose proof (zig_signal_abs_after_none a b k n Ek Hn) as An.
    apply Qabs_Qle_condition in Am.
    apply Qabs_Qle_condition in An.
    assert (Hhalf : half (S k) + half (S k) == half k) by (cbn [half]; ring).
    apply Qabs_Qle_condition. split; lra.
Qed.

Lemma zig_signal_le_zero_silences_a : forall a b : nat -> bool,
  ~ ((exists n : nat, a n = true) /\ (exists n : nat, b n = true)) ->
  rated_le (zig_signal a b) 0 ->
  forall n : nat, a n = false.
Proof.
  intros a b Hexcl Hle n.
  destruct (a n) eqn:Ean; [ exfalso | reflexivity ].
  assert (Hab : a n || b n = true) by (rewrite Ean; reflexivity).
  destruct (first_found (fun i => a i || b i) n Hab) as [k Hfk].
  destruct (first_some (fun i => a i || b i) n k Hfk) as [Hkn Hor].
  apply orb_true_iff in Hor.
  assert (Hak : a k = true).
  { destruct Hor as [Hak | Hbk]; [ exact Hak | ].
    exfalso. apply Hexcl. split; [ exists n; exact Ean | exists k; exact Hbk ]. }
  set (M := Nat.max n (S (S k))).
  pose proof (Hle M) as HM.
  unfold zig_signal in HM.
  rewrite (first_stays (fun i => a i || b i) n M k (Nat.le_max_l n (S (S k))) Hfk) in HM.
  rewrite Hak in HM.
  pose proof (half_le (S (S k)) M (Nat.le_max_r n (S (S k)))) as HhM.
  pose proof (half_pos (S k)) as Hpos.
  assert (Hstep : half (S (S k)) == half (S k) * (1 # 2)) by reflexivity.
  lra.
Qed.

Lemma zig_signal_ge_zero_silences_b : forall a b : nat -> bool,
  ~ ((exists n : nat, a n = true) /\ (exists n : nat, b n = true)) ->
  rated_ge (zig_signal a b) 0 ->
  forall n : nat, b n = false.
Proof.
  intros a b Hexcl Hge n.
  destruct (b n) eqn:Ebn; [ exfalso | reflexivity ].
  assert (Hab : a n || b n = true) by (rewrite Ebn, orb_true_r; reflexivity).
  destruct (first_found (fun i => a i || b i) n Hab) as [k Hfk].
  destruct (first_some (fun i => a i || b i) n k Hfk) as [Hkn Hor].
  assert (Hak_false : a k = false).
  { destruct (a k) eqn:Eak; [ | reflexivity ].
    exfalso. apply Hexcl. split; [ exists k; exact Eak | exists n; exact Ebn ]. }
  set (M := Nat.max n (S (S k))).
  pose proof (Hge M) as HM.
  unfold zig_signal in HM.
  rewrite (first_stays (fun i => a i || b i) n M k (Nat.le_max_l n (S (S k))) Hfk) in HM.
  rewrite Hak_false in HM.
  pose proof (half_le (S (S k)) M (Nat.le_max_r n (S (S k)))) as HhM.
  pose proof (half_pos (S k)) as Hpos.
  assert (Hstep : half (S (S k)) == half (S k) * (1 # 2)) by reflexivity.
  lra.
Qed.

(** ★ Exact LLPO calibration of relational weak comparison on rated reals (0 axioms):
      asking "is x <= q or q <= x?" (where both answers are valid at x = q) costs LLPO;
      equality costs WLPO, and WLPO -> LLPO (strictness of this gap is a known
      metatheorem, not proved here). *)
Theorem weak_comparison_of_rated_reals_iff_LLPO :
  (forall (x : nat -> Q) (q : Q), rated x -> rated_le x q \/ rated_ge x q) <-> LLPO.
Proof.
  split.
  - intros Hcmp a b Hexcl.
    destruct (Hcmp (zig_signal a b) 0 (zig_signal_rated a b)) as [Hle | Hge].
    + left. exact (zig_signal_le_zero_silences_a a b Hexcl Hle).
    + right. exact (zig_signal_ge_zero_silences_b a b Hexcl Hge).
  - intros Hllpo x q Hrat.
    set (a := fun n : nat => negb (Qle_bool (x n - q) (half n))).
    set (b := fun n : nat => negb (Qle_bool (q - x n) (half n))).
    assert (Hexcl : ~ ((exists m : nat, a m = true) /\ (exists n : nat, b n = true))).
    { intros [[m Hm] [n Hn]].
      unfold a in Hm. unfold b in Hn.
      apply Bool.negb_true_iff in Hm. apply Bool.negb_true_iff in Hn.
      assert (Hgt_m : half m < x m - q).
      { destruct (Qlt_le_dec (half m) (x m - q)) as [Hlt | Hle]; [ exact Hlt | ].
        apply Qle_bool_iff in Hle. rewrite Hle in Hm. discriminate Hm. }
      assert (Hgt_n : half n < q - x n).
      { destruct (Qlt_le_dec (half n) (q - x n)) as [Hlt | Hle]; [ exact Hlt | ].
        apply Qle_bool_iff in Hle. rewrite Hle in Hn. discriminate Hn. }
      destruct (le_lt_dec m n) as [Hmn | Hnm].
      - pose proof (Hrat m m n (Nat.le_refl m) Hmn) as Hclose.
        apply Qabs_Qle_condition in Hclose.
        pose proof (half_pos n). lra.
      - pose proof (Hrat n m n ltac:(lia) (Nat.le_refl n)) as Hclose.
        apply Qabs_Qle_condition in Hclose.
        pose proof (half_pos m). lra. }
    destruct (Hllpo a b Hexcl) as [Ha | Hb].
    + left. intro n. specialize (Ha n). unfold a in Ha.
      apply Bool.negb_false_iff in Ha. apply Qle_bool_iff in Ha. exact Ha.
    + right. intro n. specialize (Hb n). unfold b in Hb.
      apply Bool.negb_false_iff in Hb. apply Qle_bool_iff in Hb. exact Hb.
Qed.

(* ========================================================================= *)
(** ** Part II: Modulated Cauchy Re-indexing, MP Apartness, and LPO Split     *)
(* ========================================================================= *)

Record ModulatedCauchy := mkModulatedCauchy {
  mc_seq : nat -> Q;
  mc_mod : nat -> nat;
  mc_rate : forall k m n : nat,
    (mc_mod k <= m)%nat -> (mc_mod k <= n)%nat ->
    Qabs (mc_seq m - mc_seq n) <= half k
}.

Fixpoint mc_cumul_mod (x : ModulatedCauchy) (k : nat) : nat :=
  match k with
  | O => mc_mod x O
  | S j => Nat.max (S (mc_cumul_mod x j)) (mc_mod x (S j))
  end.

Lemma mc_cumul_mod_ge_raw : forall (x : ModulatedCauchy) (k : nat),
  (mc_mod x k <= mc_cumul_mod x k)%nat.
Proof.
  intros x [| j].
  - apply Nat.le_refl.
  - change (mc_mod x (S j) <= Nat.max (S (mc_cumul_mod x j)) (mc_mod x (S j)))%nat.
    apply Nat.le_max_r.
Qed.

Lemma mc_cumul_mod_ge_index : forall (x : ModulatedCauchy) (k : nat),
  (k <= mc_cumul_mod x k)%nat.
Proof.
  intros x k. induction k as [| k IH].
  - lia.
  - change (S k <= Nat.max (S (mc_cumul_mod x k)) (mc_mod x (S k)))%nat.
    eapply Nat.le_trans; [ apply le_n_S, IH | apply Nat.le_max_l ].
Qed.

Lemma mc_cumul_mod_mono : forall (x : ModulatedCauchy) (k m : nat),
  (k <= m)%nat -> (mc_cumul_mod x k <= mc_cumul_mod x m)%nat.
Proof.
  intros x k m Hkm. induction Hkm as [| m Hkm IH]; [ lia | ].
  change (mc_cumul_mod x k <= Nat.max (S (mc_cumul_mod x m)) (mc_mod x (S m)))%nat.
  eapply Nat.le_trans; [ exact IH | ].
  eapply Nat.le_trans; [ apply Nat.le_succ_diag_r | apply Nat.le_max_l ].
Qed.

Definition mc_reindex (x : ModulatedCauchy) (k : nat) : Q :=
  mc_seq x (mc_cumul_mod x k).

Lemma mc_reindex_is_rated : forall x : ModulatedCauchy, rated (mc_reindex x).
Proof.
  intros x k m n Hm Hn.
  unfold mc_reindex.
  apply (mc_rate x k).
  - eapply Nat.le_trans; [ apply mc_cumul_mod_ge_raw | apply mc_cumul_mod_mono; exact Hm ].
  - eapply Nat.le_trans; [ apply mc_cumul_mod_ge_raw | apply mc_cumul_mod_mono; exact Hn ].
Qed.

Lemma mc_goes_to_iff_reindex : forall (x : ModulatedCauchy) (q : Q),
  goes_to (mc_seq x) q <-> goes_to (mc_reindex x) q.
Proof.
  intros x q. split.
  - intros Hgo eps Heps.
    destruct (Hgo eps Heps) as [N HN].
    exists N. intros k Hk.
    unfold mc_reindex. apply HN.
    eapply Nat.le_trans; [ exact Hk | apply mc_cumul_mod_ge_index ].
  - intros Hre eps Heps.
    assert (Heps2 : 0 < eps * (1 # 2)) by lra.
    destruct (half_small (eps * (1 # 2)) Heps2) as [K HK].
    destruct (Hre (eps * (1 # 2)) Heps2) as [N1 HN1].
    set (M := Nat.max K N1).
    exists (mc_cumul_mod x M).
    intros n Hn.
    pose proof (HN1 M (Nat.le_max_r K N1)) as Hclose1.
    unfold mc_reindex in Hclose1.
    assert (Hmod : (mc_mod x K <= mc_cumul_mod x M)%nat).
    { eapply Nat.le_trans; [ apply mc_cumul_mod_ge_raw | apply mc_cumul_mod_mono; lia ]. }
    pose proof (mc_rate x K n (mc_cumul_mod x M) ltac:(lia) Hmod) as Hclose2.
    pose proof (Qabs_triangle (mc_seq x n - mc_seq x (mc_cumul_mod x M))
                              (mc_seq x (mc_cumul_mod x M) - q)) as Htri.
    assert (Hsum : (mc_seq x n - mc_seq x (mc_cumul_mod x M)) +
                   (mc_seq x (mc_cumul_mod x M) - q) == mc_seq x n - q) by ring.
    rewrite (Qabs_wd _ _ Hsum) in Htri.
    lra.
Qed.

Definition rated_as_modulated (a : nat -> Q) (Ha : rated a) : ModulatedCauchy :=
  mkModulatedCauchy a (fun k => k) Ha.

(** ★ Equality with a rational on ALL modulated Cauchy processes is equivalent to WLPO. *)
Theorem equality_of_modulated_reals_iff_WLPO :
  (forall (x : ModulatedCauchy) (q : Q), goes_to (mc_seq x) q \/ ~ goes_to (mc_seq x) q) <-> WLPO.
Proof.
  split.
  - intros Hmod. apply equality_of_rated_numbers_is_WLPO.
    intros a q Ha.
    exact (Hmod (rated_as_modulated a Ha) q).
  - intros Hwlpo x q.
    pose proof (proj1 equality_of_rated_numbers_is_WLPO Hwlpo
                  (mc_reindex x) q (mc_reindex_is_rated x)) as [Hyes | Hno].
    + left. apply mc_goes_to_iff_reindex. exact Hyes.
    + right. intro Hgo. apply Hno. apply mc_goes_to_iff_reindex. exact Hgo.
Qed.

(** Positive apartness witness on a rated process: stage k already exceeds its error bound half k. *)
Definition rated_apart (x : nat -> Q) (q : Q) : Prop :=
  exists k : nat, half k < Qabs (x k - q).

Lemma rated_apart_iff_uniform_gap : forall (x : nat -> Q) (q : Q),
  rated x ->
  (rated_apart x q <->
   exists (gap : Q) (N : nat), 0 < gap /\ forall n : nat, (N <= n)%nat -> gap <= Qabs (x n - q)).
Proof.
  intros x q Hrat. split.
  - intros [k Hk].
    exists (Qabs (x k - q) - half k), k.
    split; [ lra | ].
    intros n Hkn.
    pose proof (Hrat k k n (Nat.le_refl k) Hkn) as Hclose.
    pose proof (Qabs_triangle (x k - x n) (x n - q)) as Htri.
    assert (Hsum : (x k - x n) + (x n - q) == x k - q) by ring.
    rewrite (Qabs_wd _ _ Hsum) in Htri.
    lra.
  - intros [gap [N [Hgap HN]]].
    destruct (half_small gap Hgap) as [M HM].
    exists (Nat.max N M).
    pose proof (HN (Nat.max N M) (Nat.le_max_l N M)) as H1.
    pose proof (half_le M (Nat.max N M) (Nat.le_max_r N M)) as H2.
    lra.
Qed.

Lemma rated_apart_excludes_goes_to : forall (x : nat -> Q) (q : Q),
  rated x -> rated_apart x q -> ~ goes_to x q.
Proof.
  intros x q Hrat [k Hk] Hgo.
  pose proof (proj1 (rated_goes_to x q Hrat) Hgo k) as Hle.
  lra.
Qed.

(** ★ Promoting ~ (x = 0) to positive apartness |x| > 0 on rated reals is equivalent to MP. *)
Theorem apartness_from_not_zero_iff_MP :
  (forall x : nat -> Q, rated x -> ~ goes_to x 0 -> rated_apart x 0) <-> MP.
Proof.
  split.
  - intros Hprom g Hnot_all.
    assert (Hngo : ~ goes_to (signal g) 0).
    { intro Hgo. apply Hnot_all. apply signal_silent. exact Hgo. }
    destruct (Hprom (signal g) (signal_rated g) Hngo) as [k Hk].
    unfold signal in Hk.
    destruct (first g k) as [i | ] eqn:Ef.
    + destruct (first_some g k i Ef) as [_ Hgi].
      exists i. exact Hgi.
    + assert (Hz : Qabs (0 - 0) == 0) by reflexivity.
      pose proof (half_pos k). lra.
  - intros Hmp x Hrat Hngo.
    set (g := fun k : nat => negb (Qle_bool (Qabs (x k - 0)) (half k))).
    assert (Hnf : ~ (forall k : nat, g k = false)).
    { intro Hall. apply Hngo. apply (rated_goes_to x 0 Hrat).
      intro k. specialize (Hall k). unfold g in Hall.
      apply Bool.negb_false_iff in Hall. apply Qle_bool_iff in Hall. exact Hall. }
    destruct (Hmp g Hnf) as [k Hgk].
    exists k. unfold g in Hgk. apply Bool.negb_true_iff in Hgk.
    destruct (Qlt_le_dec (half k) (Qabs (x k - 0))) as [Hlt | Hle]; [ exact Hlt | ].
    apply Qle_bool_iff in Hle. rewrite Hle in Hgk. discriminate Hgk.
Qed.

(** ★ Deciding x = q vs positive apartness |x - q| > 0 on rated reals is equivalent to LPO (rung 1). *)
Theorem zero_or_apartness_of_rated_reals_iff_LPO :
  (forall (x : nat -> Q) (q : Q), rated x -> goes_to x q \/ rated_apart x q) <-> LPO.
Proof.
  rewrite lpo_iff_wlpo_and_mp.
  split.
  - intros Hdec. split.
    + apply equality_of_rated_numbers_is_WLPO.
      intros a q Ha.
      destruct (Hdec a q Ha) as [Hgo | Hap].
      * left. exact Hgo.
      * right. exact (rated_apart_excludes_goes_to a q Ha Hap).
    + apply apartness_from_not_zero_iff_MP.
      intros x Hrat Hngo.
      destruct (Hdec x 0 Hrat) as [Hgo | Hap]; [ contradiction | exact Hap ].
  - intros [Hwlpo Hmp] x q Hrat.
    destruct (proj1 equality_of_rated_numbers_is_WLPO Hwlpo x q Hrat) as [Hgo | Hngo].
    + left. exact Hgo.
    + right.
      set (y := fun n : nat => x n - q).
      assert (Hy_rat : rated y).
      { intros k m n Hm Hn. unfold y.
        assert (Hd : (x m - q) - (x n - q) == x m - x n) by ring.
        rewrite (Qabs_wd _ _ Hd). exact (Hrat k m n Hm Hn). }
      assert (Hy_ngo : ~ goes_to y 0).
      { intro Hy0. apply Hngo. intros eps Heps.
        destruct (Hy0 eps Heps) as [N HN]. exists N. intros n Hn.
        pose proof (HN n Hn) as H1. unfold y in H1.
        assert (Hd : x n - q - 0 == x n - q) by ring.
        rewrite (Qabs_wd _ _ Hd) in H1. exact H1. }
      destruct (proj2 apartness_from_not_zero_iff_MP Hmp y Hy_rat Hy_ngo) as [k Hk].
      exists k. unfold y in Hk.
      assert (Hd : x k - q - 0 == x k - q) by ring.
      rewrite (Qabs_wd _ _ Hd) in Hk. exact Hk.
Qed.

(* ========================================================================= *)
(** ** Part III: Upgrading the Tree Dichotomy Price to LPO_omega (Rung 2)    *)
(* ========================================================================= *)

Definition row_fired_by (a : nat -> nat -> bool) (k t : nat) : bool :=
  existsb (a k) (seq 0 (S t)).

Definition any_row_fired_in (a : nat -> nat -> bool) (N t : nat) : bool :=
  existsb (fun k => row_fired_by a k t) (seq N (S t - N)).

Fixpoint cascade_threshold (a : nat -> nat -> bool) (t : nat) : nat :=
  match t with
  | O => O
  | S s =>
      let N := cascade_threshold a s in
      if any_row_fired_in a N s then S N else N
  end.

Definition cascade_allow_one (a : nat -> nat -> bool) (t : nat) : bool :=
  any_row_fired_in a (cascade_threshold a t) t.

Definition cascade_tree (a : nat -> nat -> bool) : PrunedTree :=
  fun sigma =>
    forallb (fun t => negb (nth t sigma false) || cascade_allow_one a t)
            (seq 0 (length sigma)).

Lemma cascade_tree_spec : forall (a : nat -> nat -> bool) (sigma : list bool),
  cascade_tree a sigma = true <->
  forall t : nat, (t < length sigma)%nat -> nth t sigma false = true ->
    cascade_allow_one a t = true.
Proof.
  intros a sigma. unfold cascade_tree. rewrite forallb_forall. split.
  - intros H t Ht Hnth.
    specialize (H t ltac:(apply in_seq; lia)).
    rewrite Hnth in H. exact H.
  - intros H t Hin. apply in_seq in Hin.
    destruct (nth t sigma false) eqn:E; [ | reflexivity ].
    simpl. apply H; [ lia | exact E ].
Qed.

Lemma cascade_tree_is_tree : forall a : nat -> nat -> bool, is_tree (cascade_tree a).
Proof.
  intro a. split; [ reflexivity | ].
  intros sigma H. rewrite cascade_tree_spec in *.
  intros t Ht Hnth.
  destruct sigma as [| b sigma] using rev_ind; [ simpl in Ht; lia | ].
  clear IHsigma. rewrite removelast_last in Ht, Hnth.
  apply H.
  - rewrite length_app. simpl. lia.
  - rewrite app_nth1 by exact Ht. exact Hnth.
Qed.

Lemma cascade_path_spec : forall (a : nat -> nat -> bool) (p : BinProcess),
  is_path (cascade_tree a) p <->
  forall t : nat, p t = true -> cascade_allow_one a t = true.
Proof.
  intros a p. split.
  - intros Hp t Ht.
    specialize (Hp (S t)). rewrite cascade_tree_spec in Hp.
    apply Hp.
    + rewrite bp_prefix_length. lia.
    + rewrite bp_prefix_nth by lia. exact Ht.
  - intros H n. rewrite cascade_tree_spec.
    intros t Ht Hnth. rewrite bp_prefix_length in Ht.
    rewrite bp_prefix_nth in Hnth by exact Ht.
    exact (H t Hnth).
Qed.

Lemma cascade_threshold_mono : forall (a : nat -> nat -> bool) (s t : nat),
  (s <= t)%nat -> (cascade_threshold a s <= cascade_threshold a t)%nat.
Proof.
  intros a s t Hle.
  induction Hle as [| t Hle IH]; [ lia | ].
  simpl. destruct (any_row_fired_in a (cascade_threshold a t) t); lia.
Qed.

Lemma cascade_enumerable_implies_finitely_many :
  forall a : nat -> nat -> bool,
    is_enumerable (is_path (cascade_tree a)) ->
    exists N : nat, forall k : nat, (N <= k)%nat -> ~ fires a k.
Proof.
  intros a [f Hf].
  set (p_diag := fun t : nat =>
    if cascade_allow_one a t then negb (f (cascade_threshold a t) t) else false).
  assert (Hp : is_path (cascade_tree a) p_diag).
  { apply cascade_path_spec. intros t Ht. unfold p_diag in Ht.
    destruct (cascade_allow_one a t); [ reflexivity | discriminate Ht ]. }
  destruct (Hf p_diag Hp) as [r Hr].
  assert (Hblock : forall t : nat,
    cascade_threshold a t = r -> cascade_allow_one a t = false).
  { intros t Htr.
    destruct (cascade_allow_one a t) eqn:Eallow; [ exfalso | reflexivity ].
    specialize (Hr t). unfold p_diag in Hr.
    rewrite Eallow, Htr in Hr.
    destruct (f r t); discriminate Hr. }
  assert (Hbound : forall t : nat, (cascade_threshold a t <= r)%nat).
  { induction t as [| t IH]; [ simpl; lia | ].
    simpl.
    destruct (Nat.eq_dec (cascade_threshold a t) r) as [Heq | Hne].
    - pose proof (Hblock t Heq) as Hno.
      unfold cascade_allow_one in Hno. rewrite Hno. lia.
    - destruct (any_row_fired_in a (cascade_threshold a t) t); lia. }
  exists r. intros k Hrk [m Hm].
  set (t0 := Nat.max k m).
  assert (Halways : forall t : nat, (t0 <= t)%nat -> cascade_allow_one a t = true).
  { intros t Ht.
    pose proof (Hbound t) as Hbt.
    unfold cascade_allow_one, any_row_fired_in.
    apply existsb_exists. exists k. split.
    - apply in_seq. unfold t0 in Ht. lia.
    - unfold row_fired_by. apply existsb_exists. exists m. split.
      + apply in_seq. unfold t0 in Ht. lia.
      + exact Hm. }
  assert (Hgrow : forall j : nat, (j <= cascade_threshold a (t0 + j))%nat).
  { induction j as [| j IH]; [ lia | ].
    replace (t0 + S j)%nat with (S (t0 + j))%nat by lia.
    simpl.
    pose proof (Halways (t0 + j)%nat ltac:(lia)) as Hstep.
    unfold cascade_allow_one in Hstep. rewrite Hstep. lia. }
  pose proof (Hgrow (S r)) as Hbig.
  pose proof (Hbound (t0 + S r)%nat) as Hsmall.
  lia.
Qed.

Lemma cascade_perfect_implies_infinitely_many :
  forall a : nat -> nat -> bool,
    has_perfect_subtree (cascade_tree a) ->
    forall N : nat, exists k : nat, (N <= k)%nat /\ fires a k.
Proof.
  intros a [mem [H0 [HT [_ HS]]]].
  assert (Hreach : forall N : nat,
    exists sigma : list bool, mem sigma /\ (N <= cascade_threshold a (length sigma))%nat).
  { induction N as [| N [sigma [Hmem HN]]].
    - exists []. split; [ exact H0 | simpl; lia ].
    - destruct (HS sigma Hmem) as [tau [_ [_ Htrue]]].
      exists ((sigma ++ tau) ++ [true]). split.
      + rewrite <- app_assoc. exact Htrue.
      + set (t := length (sigma ++ tau)).
        assert (Hlen : length ((sigma ++ tau) ++ [true]) = S t).
        { unfold t. rewrite length_app. simpl. lia. }
        rewrite Hlen.
        assert (Hst : (length sigma <= t)%nat).
        { unfold t. rewrite length_app. lia. }
        pose proof (cascade_threshold_mono a (length sigma) t Hst) as Hmono.
        assert (Hallow : cascade_allow_one a t = true).
        { pose proof (HT (sigma ++ tau ++ [true]) Htrue) as Htree.
          rewrite app_assoc in Htree.
          rewrite cascade_tree_spec in Htree.
          apply (Htree t).
          - rewrite Hlen. lia.
          - unfold t. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. }
        simpl. unfold cascade_allow_one in Hallow. rewrite Hallow. lia. }
  intro N.
  destruct (Hreach N) as [sigma [Hmem HN]].
  destruct (HS sigma Hmem) as [tau [_ [_ Htrue]]].
  set (t := length (sigma ++ tau)).
  assert (Hst : (length sigma <= t)%nat) by (unfold t; rewrite length_app; lia).
  pose proof (cascade_threshold_mono a (length sigma) t Hst) as Hmono.
  assert (Hallow : cascade_allow_one a t = true).
  { pose proof (HT (sigma ++ tau ++ [true]) Htrue) as Htree.
    rewrite app_assoc in Htree.
    rewrite cascade_tree_spec in Htree.
    apply (Htree t).
    - rewrite length_app. simpl. unfold t. lia.
    - unfold t. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. }
  unfold cascade_allow_one, any_row_fired_in in Hallow.
  apply existsb_exists in Hallow.
  destruct Hallow as [k [Hk_in Hrow]].
  apply in_seq in Hk_in.
  unfold row_fired_by in Hrow.
  apply existsb_exists in Hrow.
  destruct Hrow as [m [_ Hm]].
  exists k. split; [ lia | exists m; exact Hm ].
Qed.

(** ★ Choice-free 0-axiom upgrade of DichotomyOfCollections.the_dichotomy_costs_LPO:
      the dichotomy "enumerable or has a perfect subtree" on ALL pruned trees implies
      the cascade principle LPO_omega (rung 2 of the quantifier-depth ladder)! *)
Theorem dichotomy_of_trees_costs_LPO_omega :
  dichotomy_of_trees -> LPO_omega.
Proof.
  intros Hdich a.
  destruct (Hdich (cascade_tree a) (cascade_tree_is_tree a)) as [Henum | Hperf].
  - left. exact (cascade_enumerable_implies_finitely_many a Henum).
  - right. exact (cascade_perfect_implies_infinitely_many a Hperf).
Qed.

Corollary dichotomy_of_trees_reaches_rung_2 :
  dichotomy_of_trees -> rung 2.
Proof.
  intro Hdich.
  apply depth_2_is_LPO_omega.
  exact (dichotomy_of_trees_costs_LPO_omega Hdich).
Qed.

Theorem cascade_sides_mutually_exclusive_0ax : forall a : nat -> nat -> bool,
  ~ (is_enumerable (is_path (cascade_tree a)) /\ has_perfect_subtree (cascade_tree a)).
Proof.
  intros a [Henum Hperf].
  destruct (cascade_enumerable_implies_finitely_many a Henum) as [N HN].
  destruct (cascade_perfect_implies_infinitely_many a Hperf N) as [k [Hnk Hfires]].
  exact (HN k Hnk Hfires).
Qed.

(* ========================================================================= *)
(** ** Part IV: Transfinite Cantor-Bendixson Derivative CB_ord along Ord     *)
(* ========================================================================= *)

Fixpoint CB_ord (S : PointSet) (alpha : Ord) : PointSet :=
  match alpha with
  | OZero => S
  | OSucc beta => CB_deriv (CB_ord S beta)
  | OLim f => fun x => forall n : nat, CB_ord S (f n) x
  end.

Lemma CB_deriv_monotone : forall A B : PointSet,
  subset A B -> subset (CB_deriv A) (CB_deriv B).
Proof.
  intros A B Hsub x [Hx Hacc].
  split; [ exact (Hsub x Hx) | ].
  intros eps Heps.
  destruct (Hacc eps Heps) as [y [Hy [Hne Hd]]].
  exists y. split; [ exact (Hsub y Hy) | split; assumption ].
Qed.

Lemma CB_deriv_ext : forall A B : PointSet,
  (forall x : Q, A x <-> B x) ->
  forall x : Q, CB_deriv A x <-> CB_deriv B x.
Proof.
  intros A B Heq x. split.
  - apply CB_deriv_monotone. intros z Hz. apply Heq. exact Hz.
  - apply CB_deriv_monotone. intros z Hz. apply Heq. exact Hz.
Qed.

Lemma CB_ord_agrees_with_iter : forall (S : PointSet) (n : nat) (x : Q),
  CB_ord S (nat_to_ord n) x <-> CB_iter S n x.
Proof.
  intros S n. induction n as [| n IH]; intro x; simpl.
  - reflexivity.
  - apply CB_deriv_ext. exact IH.
Qed.

Lemma CB_ord_omega_agrees : forall (S : PointSet) (x : Q),
  CB_ord S omega x <-> CB_omega S x.
Proof.
  intros S x. unfold omega, CB_omega. simpl.
  split; intros H n; apply CB_ord_agrees_with_iter; exact (H n).
Qed.

Lemma CB_ord_subset : forall (S : PointSet) (alpha : Ord) (x : Q),
  CB_ord S alpha x -> S x.
Proof.
  intros S alpha. induction alpha as [| beta IH | f IH]; intros x Hx; simpl in Hx.
  - exact Hx.
  - apply IH. exact (CB_deriv_subset (CB_ord S beta) x Hx).
  - exact (IH 0%nat x (Hx 0%nat)).
Qed.

Lemma CB_ord_succ_subset : forall (S : PointSet) (alpha : Ord) (x : Q),
  CB_ord S (OSucc alpha) x -> CB_ord S alpha x.
Proof.
  intros S alpha x Hx. simpl in Hx. exact (CB_deriv_subset (CB_ord S alpha) x Hx).
Qed.

Lemma CB_ord_respects_ord_eq : forall (S : PointSet) (alpha beta : Ord),
  ord_eq alpha beta -> forall x : Q, CB_ord S alpha x <-> CB_ord S beta x.
Proof.
  intros S alpha beta Heq.
  induction Heq as [| a b _ IH | f g _ IH]; intro x; simpl.
  - reflexivity.
  - apply CB_deriv_ext. exact IH.
  - split; intros H n; apply (IH n); exact (H n).
Qed.

(** ★ Transfinite composition law: iterating along alpha + beta equals iterating along beta
      on top of the alpha-th Cantor-Bendixson derivative! *)
Theorem CB_ord_ord_add_0ax : forall (S : PointSet) (alpha beta : Ord) (x : Q),
  CB_ord S (ord_add alpha beta) x <-> CB_ord (CB_ord S alpha) beta x.
Proof.
  intros S alpha beta.
  induction beta as [| beta IH | f IH]; intro x; simpl.
  - reflexivity.
  - apply CB_deriv_ext. exact IH.
  - split; intros H n; apply (IH n); exact (H n).
Qed.

Corollary CB_ord_add_monotone_0ax : forall (S : PointSet) (alpha beta : Ord) (x : Q),
  CB_ord S (ord_add alpha beta) x -> CB_ord S alpha x.
Proof.
  intros S alpha beta x Hx.
  apply CB_ord_ord_add_0ax in Hx.
  exact (CB_ord_subset (CB_ord S alpha) beta x Hx).
Qed.

(** ★ Every perfect subset of S survives ALL transfinite ordinal derivatives CB_ord S alpha
      (including omega, omega + 1, omega^omega, and epsilon_0) — 0 axioms! *)
Theorem perfect_survives_all_ordinals_0ax : forall (S P : PointSet) (alpha : Ord),
  subset P S -> is_perfect P -> subset P (CB_ord S alpha).
Proof.
  intros S P alpha Hsub Hperf.
  induction alpha as [| beta IH | f IH]; intros x Hx; simpl.
  - exact (Hsub x Hx).
  - exact (CB_deriv_monotone P (CB_ord S beta) IH x (Hperf x Hx)).
  - intro n. exact (IH n x Hx).
Qed.

(** ★ Transfinite Perfect Kernel Theorem (continuing CantorBendixsonFull.v):
      if CB_ord S alpha stabilizes (CB_ord S alpha <= CB_ord S (OSucc alpha)), then
      CB_ord S alpha is a perfect set, remains invariant under all further ordinal additions
      alpha + beta, and contains every perfect subset of S! *)
Theorem transfinite_stable_stage_is_perfect_kernel_0ax :
  forall (S : PointSet) (alpha : Ord),
    (forall x : Q, CB_ord S alpha x -> CB_ord S (OSucc alpha) x) ->
    is_perfect (CB_ord S alpha) /\
    (forall (beta : Ord) (x : Q), CB_ord S (ord_add alpha beta) x <-> CB_ord S alpha x) /\
    (forall P : PointSet, subset P S -> is_perfect P -> subset P (CB_ord S alpha)).
Proof.
  intros S alpha Hst.
  assert (Hperf_alpha : is_perfect (CB_ord S alpha)).
  { intros x Hx. exact (Hst x Hx). }
  split; [ exact Hperf_alpha | split ].
  - intros beta x. split.
    + apply CB_ord_add_monotone_0ax.
    + intro Hx. apply CB_ord_ord_add_0ax.
      exact (perfect_survives_all_ordinals_0ax
               (CB_ord S alpha) (CB_ord S alpha) beta
               (fun z Hz => Hz) Hperf_alpha x Hx).
  - intros P Hsub Hperf.
    exact (perfect_survives_all_ordinals_0ax S P alpha Hsub Hperf).
Qed.

(** Concrete rank-2 rational set S_rank2 = {0} U {1/2^n : n in N}:
    its 1st CB derivative is the singleton {0}, and its 2nd CB derivative is empty. *)
Definition S_rank2 (x : Q) : Prop :=
  x == 0 \/ exists n : nat, x == half n.

Lemma S_rank2_zero_acc : CB_deriv S_rank2 0.
Proof.
  split; [ left; reflexivity | ].
  intros eps Heps.
  destruct (half_small eps Heps) as [N HN].
  exists (half N). split; [ right; exists N; reflexivity | split ].
  - pose proof (half_pos N). lra.
  - pose proof (half_pos N).
    apply Qabs_Qlt_condition. split; lra.
Qed.

Lemma half_double_succ : forall n : nat, half n == 2 * half (S n).
Proof.
  intro n. cbn [half]. ring.
Qed.

Lemma S_rank2_half_isolated : forall n : nat, is_isolated S_rank2 (half n).
Proof.
  intro n. split; [ right; exists n; reflexivity | ].
  exists (half (S n)). split; [ apply half_pos | ].
  intros y [Hy0 | [m Hym]] Hdist.
  - apply Qabs_Qlt_condition in Hdist.
    pose proof (half_double_succ n).
    pose proof (half_pos (S n)). lra.
  - destruct (lt_eq_lt_dec m n) as [[Hlt | ->] | Hgt].
    + assert (Hle : half n <= half (S m)) by (apply half_le; lia).
      pose proof (half_double_succ m).
      pose proof (half_double_succ n).
      pose proof (half_pos (S n)).
      apply Qabs_Qlt_condition in Hdist. lra.
    + symmetry. exact Hym.
    + assert (Hle : half m <= half (S n)) by (apply half_le; lia).
      pose proof (half_double_succ n).
      pose proof (half_pos (S n)).
      apply Qabs_Qlt_condition in Hdist. lra.
Qed.

Lemma S_rank2_first_deriv_is_singleton_zero : forall x : Q,
  CB_deriv S_rank2 x <-> x == 0.
Proof.
  intro x. split.
  - intros Hacc.
    destruct Hacc as [[Hx0 | [n Hxn]] Hclose]; [ exact Hx0 | exfalso ].
    assert (Hacc_n : is_accumulation S_rank2 (half n)).
    { split; [ right; exists n; reflexivity | ].
      intros eps Heps.
      destruct (Hclose eps Heps) as [y [Hy [Hne Hd]]].
      exists y. split; [ exact Hy | split ].
      - intro Heq. apply Hne. lra.
      - assert (Hdiff : half n - y == x - y) by lra.
        rewrite (Qabs_wd _ _ Hdiff). exact Hd. }
    exact (isolated_not_accumulation S_rank2 (half n) (S_rank2_half_isolated n) Hacc_n).
  - intro Hx0.
    destruct S_rank2_zero_acc as [_ H0acc].
    split; [ left; exact Hx0 | ].
    intros eps Heps.
    destruct (H0acc eps Heps) as [y [Hy [Hne Hd]]].
    exists y. split; [ exact Hy | split ].
    + intro Heq. apply Hne. lra.
    + assert (Hdiff : x - y == 0 - y) by lra.
      rewrite (Qabs_wd _ _ Hdiff). exact Hd.
Qed.

Lemma singleton_qeq_deriv_empty : forall (A : PointSet) (q : Q),
  (forall x : Q, A x <-> x == q) ->
  forall x : Q, ~ CB_deriv A x.
Proof.
  intros A q Hsing x [Hx Hacc].
  pose proof (proj1 (Hsing x) Hx) as Hxq.
  destruct (Hacc 1 ltac:(lra)) as [y [Hy [Hne _]]].
  pose proof (proj1 (Hsing y) Hy) as Hyq.
  apply Hne. lra.
Qed.

Theorem S_rank2_exact_rank_two_0ax :
  CB_ord S_rank2 (nat_to_ord 1) 0 /\
  (forall x : Q, CB_ord S_rank2 (nat_to_ord 1) x <-> x == 0) /\
  (forall x : Q, ~ CB_ord S_rank2 (nat_to_ord 2) x).
Proof.
  split; [ | split ].
  - simpl. exact S_rank2_zero_acc.
  - intro x. simpl. exact (S_rank2_first_deriv_is_singleton_zero x).
  - intro x. simpl.
    exact (singleton_qeq_deriv_empty (CB_deriv S_rank2) 0 S_rank2_first_deriv_is_singleton_zero x).
Qed.

(** Successor-rank stabilization (including alpha = omega -> omega + 1):
    whenever the alpha-th transfinite derivative is a single point {q}, it is non-empty
    and NOT perfect at stage alpha, becomes empty at stage OSucc alpha, and stays empty
    for all ord_add (OSucc alpha) beta! *)
Theorem singleton_limit_stabilizes_at_succ_0ax :
  forall (S : PointSet) (alpha : Ord) (q : Q),
    (forall x : Q, CB_ord S alpha x <-> x == q) ->
    CB_ord S alpha q /\
    ~ is_perfect (CB_ord S alpha) /\
    (forall x : Q, ~ CB_ord S (OSucc alpha) x) /\
    (forall (beta : Ord) (x : Q), ~ CB_ord S (ord_add (OSucc alpha) beta) x).
Proof.
  intros S alpha q Hsing.
  assert (Hq : CB_ord S alpha q) by (apply Hsing; reflexivity).
  assert (Hempty : forall x : Q, ~ CB_ord S (OSucc alpha) x).
  { simpl. exact (singleton_qeq_deriv_empty (CB_ord S alpha) q Hsing). }
  split; [ exact Hq | split; [ | split; [ exact Hempty | ] ] ].
  - intro Hperf. exact (Hempty q (Hperf q Hq)).
  - intros beta x Hx.
    apply Hempty with (x := x).
    exact (CB_ord_add_monotone_0ax S (OSucc alpha) beta x Hx).
Qed.

Corollary omega_singleton_stabilizes_at_omega_plus_1_0ax :
  forall (S : PointSet) (q : Q),
    (forall x : Q, CB_omega S x <-> x == q) ->
    CB_ord S omega q /\
    ~ is_perfect (CB_ord S omega) /\
    (forall x : Q, ~ CB_ord S (OSucc omega) x) /\
    (forall (beta : Ord) (x : Q), ~ CB_ord S (ord_add (OSucc omega) beta) x).
Proof.
  intros S q Hom.
  apply singleton_limit_stabilizes_at_succ_0ax.
  intro x. rewrite CB_ord_omega_agrees. exact (Hom x).
Qed.

(* ========================================================================= *)
(** ** Part V: Six-Tier Question-Price Hierarchy Capstone (Ch. XX.1)         *)
(* ========================================================================= *)

Theorem six_tier_question_price_hierarchy_0ax :
  (* Tier 0: Free / finite-margin decidability *)
  rung 0 /\
  (* Tier 1: Relational weak comparison of rated reals <-> LLPO *)
  ((forall (x : nat -> Q) (q : Q), rated x -> rated_le x q \/ rated_ge x q) <-> LLPO) /\
  (* Tier 2: Equality of modulated reals <-> WLPO, and apartness-from-not-zero <-> MP *)
  ((forall (x : ModulatedCauchy) (q : Q), goes_to (mc_seq x) q \/ ~ goes_to (mc_seq x) q) <-> WLPO) /\
  ((forall x : nat -> Q, rated x -> ~ goes_to x 0 -> rated_apart x 0) <-> MP) /\
  (* Tier 3: Zero-or-apartness of rated reals <-> LPO <-> rung 1 *)
  ((forall (x : nat -> Q) (q : Q), rated x -> goes_to x q \/ rated_apart x q) <-> LPO) /\
  (rung 1 <-> LPO) /\
  (* Tier 4: Dichotomy of closed collections / trees -> LPO_omega <-> rung 2 *)
  (dichotomy_of_trees -> LPO_omega) /\
  (rung 2 <-> LPO_omega) /\
  (* Ascending chain: LPO_omega -> LPO -> WLPO -> LLPO *)
  (LPO_omega -> LPO) /\ (LPO -> WLPO) /\ (WLPO -> LLPO) /\
  (* Transfinite Cantor-Bendixson kernel invariance *)
  (forall (S P : PointSet) (alpha : Ord),
    subset P S -> is_perfect P -> subset P (CB_ord S alpha)).
Proof.
  split; [ exact depth_0_is_free | ].
  split; [ exact weak_comparison_of_rated_reals_iff_LLPO | ].
  split; [ exact equality_of_modulated_reals_iff_WLPO | ].
  split; [ exact apartness_from_not_zero_iff_MP | ].
  split; [ exact zero_or_apartness_of_rated_reals_iff_LPO | ].
  split; [ exact depth_1_is_LPO | ].
  split; [ exact dichotomy_of_trees_costs_LPO_omega | ].
  split; [ exact depth_2_is_LPO_omega | ].
  split; [ exact lpo_omega_lpo | ].
  split; [ exact lpo_wlpo | ].
  split; [ exact wlpo_llpo | ].
  exact perfect_survives_all_ordinals_0ax.
Qed.
