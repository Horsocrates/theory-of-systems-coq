(** * ConstructiveBaireHahnBanachAndTychonoff.v — separable and countable Element-cores
      of the Baire Category Theorem, Hahn-Banach Extension, and Tychonoff Compactness
      over processes, with exact omniscience and ultrafilter boundaries (Part XX, Ch. 6).

    Elements: finite binary prefixes list bool; rational nested intervals [a_n, b_n];
              finitely supported rational vectors c00_Q = list Q; finite product cylinders.
    Roles:    dense open extension rule (Baire); sublinear gauge and Banach gap interval
              (Hahn-Banach); bar-cover and finite epsilon-net (Tychonoff).
    Rules:    L5 canonical step selection constructs the intersection point in Cantor space
              and on [a_0, b_0]; given a rule that chooses a point of the Banach gap at each
              new coordinate (a premise: over Q the gap need not contain a rational point), it
              extends dominated linear functionals across all coordinates of c00_Q without
              Zorn's lemma; from a cover given as an inductive bar (ProductBar) it extracts a
              finite subcover of a countable product of finite sets; a constant subsequence of
              every monotone 0/1-sequence is equivalent to LPO; every additive shift-invariant
              functional on rational sequences sends alt to 0, and the Cesaro mean of alt
              converges to 0 (the ultrafilter shadows +-1 of alt are in GermFieldByMeasure.v).
    P4:       every stage manipulates finite tuples or rational endpoints; infinite products
              and spaces are accessed through finite prefix projections and Cauchy processes.

    KNOWN:    Baire (1899); Hahn (1927) and Banach (1929), separable inductive proof without
              Zorn's lemma; Tychonoff (1930), countable finite-branching fan compactness and
              total boundedness of the Hilbert cube; reverse-mathematical calibration of
              Bolzano-Weierstrass (ACA_0 / LPO).
    NEW in this library: machine-checked formalization of Baire category (on 2^N and
              [a_0, b_0]), separable Hahn-Banach on c00(Q) (with l^1/l^infty norm-attaining
              duals and Cesaro vs ultrafilter contrast on l^infty), and countable bar-Tychonoff
              + Hilbert-cube nets in the ToS process library — first theorems on the
              countable/separable road named in Chapter XX.6, with 0 axioms.
    HONEST SCOPE: the dense open sets come with explicit extension witnesses (records
              DenseOpenCantorFamily, BaireIntervalFamily); the Hahn-Banach extension takes the
              gap-selection rule as a premise (the two norm-attaining functionals are explicit
              and unconditional); compactness is proved for covers given as inductive bars —
              that every pointwise cover is such a bar is the fan theorem, not proved here;
              the WLPO and LPO statements are lower bounds or equivalences as written in the
              theorems, the ultrafilter is a premise wherever it occurs.

    STATUS: 66 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith Arith List Bool.
From ToS Require Import CauchyReal.
From ToS Require Import ProcessTypes.
From ToS Require Import foundation.RoleLimitLadder.
From ToS Require Import foundation.QuestionsAboutANumber.
From ToS Require nonstandard.StandardPart.
From ToS Require Import nonstandard.UltrafilterMeasure.
From ToS Require Import nonstandard.GermFieldByMeasure.
Import ListNotations.

Open Scope Q_scope.
Local Open Scope cauchy_scope.

(* ========================================================================= *)
(** ** Part I: Constructive Baire Category Theorem on Cantor Space 2^N       *)
(* ========================================================================= *)

Definition has_prefix (sigma : list bool) (p : BinProcess) : Prop :=
  forall i : nat, (i < length sigma)%nat -> p i = nth i sigma false.

Lemma has_prefix_nil : forall p : BinProcess, has_prefix [] p.
Proof.
  intros p i Hi. simpl in Hi. lia.
Qed.

Lemma bp_prefix_matches_has_prefix : forall (sigma : list bool) (p : BinProcess),
  has_prefix sigma p -> bp_prefix p (length sigma) = sigma.
Proof.
  intros sigma p Hp.
  apply nth_ext with (d := false) (d' := false).
  - unfold bp_prefix. rewrite length_map, length_seq. reflexivity.
  - unfold bp_prefix. rewrite length_map, length_seq. intros i Hi.
    rewrite (nth_indep (map p (seq 0 (length sigma))) false (p 0%nat))
      by (rewrite length_map, length_seq; exact Hi).
    rewrite map_nth, seq_nth by exact Hi. simpl. exact (Hp i Hi).
Qed.

(** Constructive L5 density witness for a countable family of open dense subsets of 2^N:
    for each n and each finite prefix sigma, [doc_ext n sigma] extends sigma into D n. *)
Record DenseOpenCantorFamily (D : nat -> BinCollection) := mkDenseOpenCantor {
  doc_ext : nat -> list bool -> list bool;
  doc_open_dense : forall (n : nat) (sigma : list bool) (p : BinProcess),
    has_prefix (sigma ++ doc_ext n sigma) p -> D n p
}.

Fixpoint baire_cantor_chain {D : nat -> BinCollection}
  (F : DenseOpenCantorFamily D) (sigma0 : list bool) (k : nat) : list bool :=
  match k with
  | O => sigma0
  | S m =>
      let prev := baire_cantor_chain F sigma0 m in
      let padded := prev ++ [false] in
      padded ++ doc_ext D F m padded
  end.

Lemma baire_cantor_chain_step_prefix : forall D (F : DenseOpenCantorFamily D) sigma0 k i,
  (i < length (baire_cantor_chain F sigma0 k))%nat ->
  nth i (baire_cantor_chain F sigma0 (S k)) false =
  nth i (baire_cantor_chain F sigma0 k) false.
Proof.
  intros D F sigma0 k i Hi.
  simpl. rewrite <- app_assoc. rewrite app_nth1 by exact Hi. reflexivity.
Qed.

Lemma baire_cantor_chain_len_mono : forall D (F : DenseOpenCantorFamily D) sigma0 k,
  (length (baire_cantor_chain F sigma0 k) < length (baire_cantor_chain F sigma0 (S k)))%nat.
Proof.
  intros D F sigma0 k. simpl. rewrite !length_app. simpl. lia.
Qed.

Lemma baire_cantor_chain_len_ge : forall D (F : DenseOpenCantorFamily D) sigma0 k,
  (length sigma0 + k <= length (baire_cantor_chain F sigma0 k))%nat.
Proof.
  intros D F sigma0 k. induction k as [| k IH]; [ simpl; lia | ].
  pose proof (baire_cantor_chain_len_mono D F sigma0 k). lia.
Qed.

Lemma baire_cantor_chain_coherent : forall D (F : DenseOpenCantorFamily D) sigma0 k m i,
  (k <= m)%nat ->
  (i < length (baire_cantor_chain F sigma0 k))%nat ->
  nth i (baire_cantor_chain F sigma0 m) false =
  nth i (baire_cantor_chain F sigma0 k) false.
Proof.
  intros D F sigma0 k m i Hkm Hi.
  induction Hkm as [| m Hkm IH]; [ reflexivity | ].
  rewrite baire_cantor_chain_step_prefix.
  - exact IH.
  - assert (Hmono : forall a b, (a <= b)%nat ->
      (length (baire_cantor_chain F sigma0 a) <= length (baire_cantor_chain F sigma0 b))%nat).
    { intros a b Hab. induction Hab as [| b Hab IHb]; [ lia | ].
      pose proof (baire_cantor_chain_len_mono D F sigma0 b). lia. }
    pose proof (Hmono k m Hkm). lia.
Qed.

Definition baire_cantor_witness {D : nat -> BinCollection}
  (F : DenseOpenCantorFamily D) (sigma0 : list bool) : BinProcess :=
  fun i => nth i (baire_cantor_chain F sigma0 (S i)) false.

Lemma baire_cantor_witness_extends_chain : forall D (F : DenseOpenCantorFamily D) sigma0 k,
  has_prefix (baire_cantor_chain F sigma0 k) (baire_cantor_witness F sigma0).
Proof.
  intros D F sigma0 k i Hi.
  unfold baire_cantor_witness.
  destruct (le_lt_dec (S i) k) as [Hle | Hlt].
  - symmetry. apply (baire_cantor_chain_coherent D F sigma0 (S i) k i Hle).
    pose proof (baire_cantor_chain_len_ge D F sigma0 (S i)). lia.
  - apply (baire_cantor_chain_coherent D F sigma0 k (S i) i ltac:(lia) Hi).
Qed.

(** ★ Constructive Baire Category Theorem on Cantor space 2^N:
      for any countable family of open dense sets with L5 extension witnesses and any
      starting cylinder sigma0, there is an explicit binary process inside sigma0
      belonging to ALL D_n simultaneously. *)
Theorem baire_cantor_space_0ax : forall (D : nat -> BinCollection)
  (F : DenseOpenCantorFamily D) (sigma0 : list bool),
  exists p : BinProcess,
    has_prefix sigma0 p /\ forall n : nat, D n p.
Proof.
  intros D F sigma0.
  exists (baire_cantor_witness F sigma0). split.
  - exact (baire_cantor_witness_extends_chain D F sigma0 0%nat).
  - intro n.
    pose proof (baire_cantor_witness_extends_chain D F sigma0 (S n)) as Hext.
    simpl in Hext.
    exact (doc_open_dense D F n (baire_cantor_chain F sigma0 n ++ [false])
             (baire_cantor_witness F sigma0) Hext).
Qed.

(** Nowhere-dense closed trees cannot cover any cylinder of Cantor space 2^N. *)
Corollary cantor_not_meager_closed_trees_0ax :
  forall (T : nat -> PrunedTree) (escape : nat -> list bool -> list bool) (sigma0 : list bool),
    (forall n sigma, T n (sigma ++ escape n sigma) = false) ->
    exists p : BinProcess,
      has_prefix sigma0 p /\ forall n : nat, ~ is_path (T n) p.
Proof.
  intros T escape sigma0 Hesc.
  set (D := fun (n : nat) (p : BinProcess) => ~ is_path (T n) p).
  assert (Hopen : forall n sigma (p : BinProcess),
    has_prefix (sigma ++ escape n sigma) p -> D n p).
  { intros n sigma p Hpref Hpath.
    specialize (Hpath (length (sigma ++ escape n sigma))).
    rewrite (bp_prefix_matches_has_prefix _ _ Hpref) in Hpath.
    rewrite Hesc in Hpath. discriminate Hpath. }
  exact (baire_cantor_space_0ax D (mkDenseOpenCantor D escape Hopen) sigma0).
Qed.

(* ========================================================================= *)
(** ** Part II: Constructive Baire Category Theorem on [a_0, b_0]            *)
(* ========================================================================= *)

Definition in_closed_qinterval (a b : Q) (x : CauchySeq) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat ->
      a - eps <= cs_seq x n /\ cs_seq x n <= b + eps.

Record BaireIntervalFamily (U : nat -> CauchySeq -> Prop) := mkBaireIntervalFamily {
  bif_lo : nat -> Q -> Q -> Q;
  bif_hi : nat -> Q -> Q -> Q;
  bif_sub : forall n a b, a < b ->
    a <= bif_lo n a b /\ bif_lo n a b < bif_hi n a b /\ bif_hi n a b <= b;
  bif_shrink : forall n a b, a < b ->
    bif_hi n a b - bif_lo n a b <= (b - a) * (1 # 2);
  bif_dense_open : forall n a b (x : CauchySeq), a < b ->
    in_closed_qinterval (bif_lo n a b) (bif_hi n a b) x -> U n x
}.

Fixpoint baire_qivl {U : nat -> CauchySeq -> Prop}
  (F : BaireIntervalFamily U) (a0 b0 : Q) (k : nat) : Q * Q :=
  match k with
  | O => (a0, b0)
  | S m =>
      let '(am, bm) := baire_qivl F a0 b0 m in
      (bif_lo U F m am bm, bif_hi U F m am bm)
  end.

Lemma baire_qivl_valid : forall U (F : BaireIntervalFamily U) a0 b0 k,
  a0 < b0 ->
  fst (baire_qivl F a0 b0 k) < snd (baire_qivl F a0 b0 k) /\
  snd (baire_qivl F a0 b0 k) - fst (baire_qivl F a0 b0 k) <= (b0 - a0) * half k.
Proof.
  intros U F a0 b0 k H0. induction k as [| k [Hlt Hw]].
  - simpl. split; [ exact H0 | lra ].
  - simpl baire_qivl. destruct (baire_qivl F a0 b0 k) as [ak bk] eqn:E.
    simpl in Hlt, Hw |- *.
    destruct (bif_sub U F k ak bk Hlt) as [H1 [H2 H3]].
    pose proof (bif_shrink U F k ak bk Hlt) as Hsh.
    split; [ exact H2 | ].
    simpl half.
    assert (Hmul : (bk - ak) * (1 # 2) <= (b0 - a0) * half k * (1 # 2)) by lra.
    lra.
Qed.

Lemma baire_qivl_step_nested : forall U (F : BaireIntervalFamily U) a0 b0 k,
  a0 < b0 ->
  fst (baire_qivl F a0 b0 k) <= fst (baire_qivl F a0 b0 (S k)) /\
  snd (baire_qivl F a0 b0 (S k)) <= snd (baire_qivl F a0 b0 k).
Proof.
  intros U F a0 b0 k H0.
  pose proof (proj1 (baire_qivl_valid U F a0 b0 k H0)) as Hlt.
  simpl baire_qivl. destruct (baire_qivl F a0 b0 k) as [ak bk].
  simpl in Hlt |- *.
  destruct (bif_sub U F k ak bk Hlt) as [H1 [H2 H3]].
  split; assumption.
Qed.

Lemma baire_qivl_nested : forall U (F : BaireIntervalFamily U) a0 b0 k m,
  a0 < b0 -> (k <= m)%nat ->
  fst (baire_qivl F a0 b0 k) <= fst (baire_qivl F a0 b0 m) /\
  fst (baire_qivl F a0 b0 m) < snd (baire_qivl F a0 b0 m) /\
  snd (baire_qivl F a0 b0 m) <= snd (baire_qivl F a0 b0 k).
Proof.
  intros U F a0 b0 k m H0 Hkm.
  induction Hkm as [| m Hkm [IH1 [IH2 IH3]]].
  - pose proof (proj1 (baire_qivl_valid U F a0 b0 k H0)).
    split; [ lra | split; [ assumption | lra ] ].
  - pose proof (baire_qivl_step_nested U F a0 b0 m H0) as [S1 S2].
    pose proof (proj1 (baire_qivl_valid U F a0 b0 (S m) H0)) as Slt.
    split; [ lra | split; [ exact Slt | lra ] ].
Qed.

Lemma baire_qivl_left_is_cauchy : forall U (F : BaireIntervalFamily U) a0 b0,
  a0 < b0 -> is_cauchy (fun k => fst (baire_qivl F a0 b0 k)).
Proof.
  intros U F a0 b0 H0 eps Heps.
  assert (Hwpos : 0 < b0 - a0) by lra.
  assert (Hscaled : 0 < eps / (b0 - a0)).
  { unfold Qdiv. apply Qmult_lt_0_compat; [ exact Heps | apply Qinv_lt_0_compat; exact Hwpos ]. }
  destruct (half_small (eps / (b0 - a0)) Hscaled) as [N HN].
  exists N. intros m n Hm Hn.
  destruct (baire_qivl_nested U F a0 b0 N m H0 Hm) as [Am1 [Am2 Am3]].
  destruct (baire_qivl_nested U F a0 b0 N n H0 Hn) as [An1 [An2 An3]].
  pose proof (proj2 (baire_qivl_valid U F a0 b0 N H0)) as HwN.
  assert (Hprod : (b0 - a0) * half N < eps).
  { apply (Qmult_lt_l _ _ (b0 - a0) Hwpos) in HN.
    assert (Heq : (b0 - a0) * (eps / (b0 - a0)) == eps) by (field; lra).
    lra. }
  apply Qabs_Qlt_condition. split; lra.
Qed.

Definition baire_real_witness {U : nat -> CauchySeq -> Prop}
  (F : BaireIntervalFamily U) (a0 b0 : Q) (H0 : a0 < b0) : CauchySeq :=
  mkCauchy (fun k => fst (baire_qivl F a0 b0 k)) (baire_qivl_left_is_cauchy U F a0 b0 H0).

Lemma baire_real_witness_in_stage : forall U (F : BaireIntervalFamily U) a0 b0 (H0 : a0 < b0) k,
  in_closed_qinterval (fst (baire_qivl F a0 b0 k)) (snd (baire_qivl F a0 b0 k))
    (baire_real_witness F a0 b0 H0).
Proof.
  intros U F a0 b0 H0 k eps Heps.
  exists k. intros n Hkn.
  destruct (baire_qivl_nested U F a0 b0 k n H0 Hkn) as [H1 [H2 H3]].
  cbn [baire_real_witness cs_seq]. split; lra.
Qed.

(** ★ Constructive Baire Category Theorem on [a_0, b_0]:
      every countable family of open dense sets equipped with an L5 rational sub-interval
      rule has an explicit Cauchy real in [a_0, b_0] lying in their intersection. *)
Theorem baire_real_interval_0ax : forall (U : nat -> CauchySeq -> Prop)
  (F : BaireIntervalFamily U) (a0 b0 : Q) (H0 : a0 < b0),
  exists x : CauchySeq,
    in_closed_qinterval a0 b0 x /\ forall n : nat, U n x.
Proof.
  intros U F a0 b0 H0.
  exists (baire_real_witness F a0 b0 H0). split.
  - exact (baire_real_witness_in_stage U F a0 b0 H0 0%nat).
  - intro n.
    pose proof (proj1 (baire_qivl_valid U F a0 b0 n H0)) as Hlt.
    pose proof (baire_real_witness_in_stage U F a0 b0 H0 (S n)) as HinS.
    simpl in HinS. destruct (baire_qivl F a0 b0 n) as [an bn] eqn:E.
    simpl in Hlt.
    exact (bif_dense_open U F n an bn (baire_real_witness F a0 b0 H0) Hlt HinS).
Qed.

Definition avoid_stage (a b : Q) : nat :=
  Pos.to_nat (Qden ((b - a) * (1 # 12))).

Lemma avoid_stage_small : forall a b : Q, a < b ->
  half (avoid_stage a b) <= (b - a) * (1 # 12).
Proof.
  intros a b Hab.
  assert (Hpos : 0 < (b - a) * (1 # 12)) by lra.
  remember ((b - a) * (1 # 12)) as g eqn:Eg.
  unfold avoid_stage. rewrite <- Eg.
  destruct g as [p q].
  unfold Qlt in Hpos. simpl in Hpos.
  assert (Hp1 : (1 <= p)%Z) by lia.
  apply Qle_trans with (1 # Pos.of_succ_nat (Pos.to_nat q)); [ apply half_below | ].
  unfold Qle. simpl. rewrite Zpos_P_of_succ_nat, positive_nat_Z. nia.
Qed.

Definition avoid_lo (f : nat -> nat -> Q) (n : nat) (a b : Q) : Q :=
  if Qlt_le_dec (f n (avoid_stage a b)) ((a + b) * (1 # 2))
  then a + (b - a) * (3 # 4)
  else a.

Definition avoid_hi (f : nat -> nat -> Q) (n : nat) (a b : Q) : Q :=
  if Qlt_le_dec (f n (avoid_stage a b)) ((a + b) * (1 # 2))
  then b
  else a + (b - a) * (1 # 4).

(** ★ Uncountability of [a_0, b_0] for rated processes derived directly from Baire category:
      each singleton complement {x : ~(x ~~ f_n)} is open and dense by L5 quarter-selection! *)
Theorem baire_reals_not_countable_singletons_0ax :
  forall (f : nat -> nat -> Q) (a0 b0 : Q),
    a0 < b0 ->
    forall (Hrated : forall n : nat, rated (f n)),
    exists x : CauchySeq,
      in_closed_qinterval a0 b0 x /\
      forall n : nat, ~ (x ~~ mkCauchy (f n) (rated_is_cauchy (f n) (Hrated n))).
Proof.
  intros f a0 b0 Hab0 Hrated.
  set (U := fun (n : nat) (x : CauchySeq) =>
    ~ (x ~~ mkCauchy (f n) (rated_is_cauchy (f n) (Hrated n)))).
  assert (Hsub : forall n a b, a < b ->
    a <= avoid_lo f n a b /\ avoid_lo f n a b < avoid_hi f n a b /\ avoid_hi f n a b <= b).
  { intros n a b Hab. unfold avoid_lo, avoid_hi.
    destruct (Qlt_le_dec (f n (avoid_stage a b)) ((a + b) * (1 # 2))); repeat split; lra. }
  assert (Hsh : forall n a b, a < b ->
    avoid_hi f n a b - avoid_lo f n a b <= (b - a) * (1 # 2)).
  { intros n a b Hab. unfold avoid_lo, avoid_hi.
    destruct (Qlt_le_dec (f n (avoid_stage a b)) ((a + b) * (1 # 2))); lra. }
  assert (Hopen : forall n a b (x : CauchySeq), a < b ->
    in_closed_qinterval (avoid_lo f n a b) (avoid_hi f n a b) x -> U n x).
  { intros n a b x Hab Hin Heq.
    set (K := avoid_stage a b).
    pose proof (avoid_stage_small a b Hab) as Hhalf. fold K in Hhalf.
    assert (Heps : 0 < (b - a) * (1 # 24)) by lra.
    destruct (Hin ((b - a) * (1 # 24)) Heps) as [N1 HN1].
    destruct (Heq ((b - a) * (1 # 24)) Heps) as [N2 HN2].
    set (M := Nat.max K (Nat.max N1 N2)).
    pose proof (HN1 M ltac:(lia)) as [Hx1 Hx2].
    pose proof (HN2 M ltac:(lia)) as Hclose.
    cbn [cs_seq] in Hclose.
    pose proof (Hrated n K M K ltac:(lia) (Nat.le_refl K)) as Hrat.
    apply Qabs_Qle_condition in Hrat.
    apply Qabs_Qlt_condition in Hclose.
    unfold avoid_lo, avoid_hi in Hx1, Hx2. fold K in Hx1, Hx2.
    destruct (Qlt_le_dec (f n K) ((a + b) * (1 # 2))); lra. }
  exact (baire_real_interval_0ax U (mkBaireIntervalFamily U (avoid_lo f) (avoid_hi f) Hsub Hsh Hopen) a0 b0 Hab0).
Qed.

(* ========================================================================= *)
(** ** Part III: Separable Hahn-Banach on c00(Q) & l^infty Boundary          *)
(* ========================================================================= *)

Definition c00_Q := list Q.

Definition c00_at (x : c00_Q) (i : nat) : Q := nth i x 0.

Fixpoint c00_add (x y : c00_Q) : c00_Q :=
  match x, y with
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a + b) :: c00_add xs ys
  end.

Definition c00_scale (c : Q) (x : c00_Q) : c00_Q := map (fun a => c * a) x.

Definition c00_opp (x : c00_Q) : c00_Q := c00_scale (-(1)) x.

Definition c00_sub (x y : c00_Q) : c00_Q := c00_add x (c00_opp y).

Definition c00_basis (k : nat) : c00_Q := repeat 0 k ++ [1].

Definition c00_eq (x y : c00_Q) : Prop := forall i : nat, c00_at x i == c00_at y i.

Lemma nth_nil_q0 : forall i : nat, nth i (@nil Q) 0 = 0.
Proof. destruct i; reflexivity. Qed.

Lemma c00_at_add : forall x y i, c00_at (c00_add x y) i == c00_at x i + c00_at y i.
Proof.
  induction x as [| a xs IH]; intros y i.
  - destruct i; unfold c00_at; simpl; ring.
  - destruct y as [| b ys].
    + destruct i; unfold c00_at; simpl; ring.
    + destruct i as [| i]; unfold c00_at in *; simpl; [ ring | apply IH ].
Qed.

Lemma c00_at_scale : forall c x i, c00_at (c00_scale c x) i == c * c00_at x i.
Proof.
  intros c x. induction x as [| a xs IH]; intro i.
  - destruct i; unfold c00_at, c00_scale; simpl; ring.
  - destruct i as [| i]; unfold c00_at, c00_scale in *; simpl; [ ring | apply IH ].
Qed.

Lemma c00_at_opp : forall x i, c00_at (c00_opp x) i == - c00_at x i.
Proof.
  intros x i. unfold c00_opp. rewrite c00_at_scale. ring.
Qed.

Lemma c00_at_sub : forall x y i, c00_at (c00_sub x y) i == c00_at x i - c00_at y i.
Proof.
  intros x y i. unfold c00_sub. rewrite c00_at_add, c00_at_opp. ring.
Qed.

Lemma c00_at_basis_same : forall k, c00_at (c00_basis k) k == 1.
Proof.
  intro k. unfold c00_at, c00_basis.
  rewrite app_nth2 by (rewrite repeat_length; lia).
  rewrite repeat_length, Nat.sub_diag. reflexivity.
Qed.

Lemma c00_at_basis_diff : forall k i, i <> k -> c00_at (c00_basis k) i == 0.
Proof.
  intros k i Hik. unfold c00_at, c00_basis.
  destruct (lt_dec i k) as [Hlt | Hge].
  - rewrite app_nth1 by (rewrite repeat_length; exact Hlt).
    rewrite nth_repeat. reflexivity.
  - rewrite app_nth2 by (rewrite repeat_length; lia).
    rewrite repeat_length.
    destruct (i - k)%nat as [| d] eqn:Ed; [ lia | ].
    destruct d; reflexivity.
Qed.

Definition supported_below (k : nat) (w : c00_Q) : Prop :=
  forall i : nat, (k <= i)%nat -> c00_at w i == 0.

Lemma c00_supported_length : forall x : c00_Q, supported_below (length x) x.
Proof.
  intros x i Hi. unfold c00_at. rewrite nth_overflow by exact Hi. reflexivity.
Qed.

Definition is_sublinear_c00 (p : c00_Q -> Q) : Prop :=
  (forall x y, c00_eq x y -> p x == p y) /\
  (forall x y, p (c00_add x y) <= p x + p y) /\
  (forall c x, 0 <= c -> p (c00_scale c x) == c * p x).

Definition is_linear_on_subspace (k : nat) (f : c00_Q -> Q) : Prop :=
  (forall x y, supported_below k x -> supported_below k y -> c00_eq x y -> f x == f y) /\
  (forall x y, supported_below k x -> supported_below k y -> f (c00_add x y) == f x + f y) /\
  (forall c x, supported_below k x -> f (c00_scale c x) == c * f x).

Definition is_linear_c00 (F : c00_Q -> Q) : Prop :=
  (forall x y, c00_eq x y -> F x == F y) /\
  (forall x y, F (c00_add x y) == F x + F y) /\
  (forall c x, F (c00_scale c x) == c * F x).

Lemma supported_below_add : forall k x y,
  supported_below k x -> supported_below k y -> supported_below k (c00_add x y).
Proof.
  intros k x y Hx Hy i Hi. rewrite c00_at_add, (Hx i Hi), (Hy i Hi). ring.
Qed.

Lemma supported_below_scale : forall k c x,
  supported_below k x -> supported_below k (c00_scale c x).
Proof.
  intros k c x Hx i Hi. rewrite c00_at_scale, (Hx i Hi). ring.
Qed.

Lemma supported_below_mono : forall k m x,
  (k <= m)%nat -> supported_below k x -> supported_below m x.
Proof.
  intros k m x Hkm Hx i Hi. apply Hx. lia.
Qed.

(** ★ Banach's one-step algebraic gap inequality:
      for every w1, w2 in W_k and any new vector v,
      f(w1) - p(w1 - v) <= p(w2 + v) - f(w2). *)
Theorem banach_one_step_gap_0ax : forall (p f : c00_Q -> Q) (k : nat) (v w1 w2 : c00_Q),
  is_sublinear_c00 p ->
  is_linear_on_subspace k f ->
  (forall w, supported_below k w -> f w <= p w) ->
  supported_below k w1 ->
  supported_below k w2 ->
  f w1 - p (c00_sub w1 v) <= p (c00_add w2 v) - f w2.
Proof.
  intros p f k v w1 w2 [Hp_ext [Hp_add Hp_hom]] [Hf_ext [Hf_add Hf_sc]] Hdom Hw1 Hw2.
  pose proof (Hf_add w1 w2 Hw1 Hw2) as Hlin.
  pose proof (Hdom (c00_add w1 w2) (supported_below_add k w1 w2 Hw1 Hw2)) as Hle.
  assert (Heq : c00_eq (c00_add w1 w2) (c00_add (c00_sub w1 v) (c00_add w2 v))).
  { intro i. rewrite !c00_at_add, c00_at_sub. ring. }
  pose proof (Hp_ext _ _ Heq) as Hp1.
  pose proof (Hp_add (c00_sub w1 v) (c00_add w2 v)) as Hp2.
  lra.
Qed.

(** ★ Banach's one-step linear extension lemma:
      any alpha in the Banach gap [f(w) - p(w - v), p(w + v) - f(w)] keeps
      f(w) + t * alpha <= p(w + t * v) for ALL w in W_k and ALL t : Q! *)
Theorem banach_one_step_extension_0ax :
  forall (p f : c00_Q -> Q) (k : nat) (v : c00_Q) (alpha : Q),
    is_sublinear_c00 p ->
    is_linear_on_subspace k f ->
    (forall w, supported_below k w -> f w <= p w) ->
    (forall w, supported_below k w ->
      f w - p (c00_sub w v) <= alpha /\ alpha <= p (c00_add w v) - f w) ->
    forall (w : c00_Q) (t : Q),
      supported_below k w ->
      f w + t * alpha <= p (c00_add w (c00_scale t v)).
Proof.
  intros p f k v alpha [Hp_ext [Hp_add Hp_hom]] [Hf_ext [Hf_add Hf_sc]] Hdom Hgap w t Hw.
  destruct (Qlt_le_dec 0 t) as [Hpos | Hnonpos].
  - set (w' := c00_scale (/ t) w).
    assert (Hw' : supported_below k w') by (apply supported_below_scale; exact Hw).
    destruct (Hgap w' Hw') as [_ Hub].
    assert (Hfw : f w == t * f w').
    { unfold w'. rewrite (Hf_sc (/ t) w Hw). field. lra. }
    assert (Hpw : p (c00_add w (c00_scale t v)) == t * p (c00_add w' v)).
    { transitivity (p (c00_scale t (c00_add w' v))).
      - apply Hp_ext. intro i. unfold w'.
        rewrite c00_at_add, !c00_at_scale, c00_at_add, c00_at_scale. field. lra.
      - apply Hp_hom. lra. }
    assert (Hle1 : f w' + alpha <= p (c00_add w' v)) by lra.
    pose proof (Qmult_le_compat_r (f w' + alpha) (p (c00_add w' v)) t Hle1 ltac:(lra)) as Hmul.
    lra.
  - destruct (Qlt_le_dec t 0) as [Hneg | Hzero].
    + set (s := - t).
      assert (Hs : 0 < s) by (unfold s; lra).
      set (w' := c00_scale (/ s) w).
      assert (Hw' : supported_below k w') by (apply supported_below_scale; exact Hw).
      destruct (Hgap w' Hw') as [Hlb _].
      assert (Hfw : f w == s * f w').
      { unfold w'. rewrite (Hf_sc (/ s) w Hw). field. lra. }
      assert (Hpw : p (c00_add w (c00_scale t v)) == s * p (c00_sub w' v)).
      { transitivity (p (c00_scale s (c00_sub w' v))).
        - apply Hp_ext. intro i. unfold w', s.
          rewrite c00_at_add, !c00_at_scale, c00_at_sub, c00_at_scale. field. lra.
        - apply Hp_hom. lra. }
      assert (Hle1 : f w' - alpha <= p (c00_sub w' v)) by lra.
      pose proof (Qmult_le_compat_r (f w' - alpha) (p (c00_sub w' v)) s Hle1 ltac:(lra)) as Hmul.
      unfold s in Hfw, Hpw, Hmul. lra.
    + assert (Ht0 : t == 0) by lra.
      assert (Heq : c00_eq (c00_add w (c00_scale t v)) w).
      { intro i. rewrite c00_at_add, c00_at_scale, Ht0. ring. }
      pose proof (Hp_ext _ _ Heq) as Hpw.
      pose proof (Hdom w Hw) as Hfw.
      assert (Hta : t * alpha == 0) by (rewrite Ht0; ring).
      lra.
Qed.

(** Truncate vector to its first k coordinates. *)
Definition c00_trunc (k : nat) (x : c00_Q) : c00_Q := firstn k x.

Lemma c00_at_trunc_lt : forall k x i, (i < k)%nat -> c00_at (c00_trunc k x) i == c00_at x i.
Proof.
  intros k x. revert k. induction x as [| a xs IH]; intros k i Hi.
  - destruct k; reflexivity.
  - destruct k as [| k]; [ lia | ].
    destruct i as [| i]; unfold c00_at, c00_trunc in *; simpl; [ reflexivity | ].
    apply IH. lia.
Qed.

Lemma c00_at_trunc_ge : forall k x i, (k <= i)%nat -> c00_at (c00_trunc k x) i == 0.
Proof.
  intros k x i Hi. unfold c00_at, c00_trunc.
  rewrite nth_overflow; [ reflexivity | ].
  rewrite length_firstn. lia.
Qed.

Lemma c00_trunc_supported : forall k x, supported_below k (c00_trunc k x).
Proof.
  intros k x i Hi. apply c00_at_trunc_ge. exact Hi.
Qed.

Lemma c00_decomp_step : forall k x,
  supported_below (S k) x ->
  c00_eq x (c00_add (c00_trunc k x) (c00_scale (c00_at x k) (c00_basis k))).
Proof.
  intros k x Hsupp i.
  rewrite c00_at_add, c00_at_scale.
  destruct (lt_dec i k) as [Hlt | Hge].
  - rewrite c00_at_trunc_lt by exact Hlt.
    rewrite c00_at_basis_diff by lia. ring.
  - destruct (Nat.eq_dec i k) as [-> | Hne].
    + rewrite c00_at_trunc_ge by lia.
      rewrite c00_at_basis_same. ring.
    + rewrite c00_at_trunc_ge by lia.
      rewrite c00_at_basis_diff by exact Hne.
      rewrite (Hsupp i ltac:(lia)). ring.
Qed.

(** Given an L5 rule [step_alpha f k] choosing a point in the Banach gap for e_k,
    extend f_0 inductively across all coordinates k >= k0! *)
Fixpoint hb_stage (k0 : nat) (f0 : c00_Q -> Q)
  (step_alpha : (c00_Q -> Q) -> nat -> Q) (d : nat) : c00_Q -> Q :=
  match d with
  | O => fun x => f0 (c00_trunc k0 x)
  | S m =>
      let fm := hb_stage k0 f0 step_alpha m in
      let alpha := step_alpha fm (k0 + m)%nat in
      fun x => fm (c00_trunc (k0 + m)%nat x) + c00_at x (k0 + m)%nat * alpha
  end.

Lemma hb_stage_ext_below : forall k0 f0 step_alpha d x y,
  is_linear_on_subspace k0 f0 ->
  (forall i, (i < k0 + d)%nat -> c00_at x i == c00_at y i) ->
  hb_stage k0 f0 step_alpha d x == hb_stage k0 f0 step_alpha d y.
Proof.
  intros k0 f0 step_alpha d.
  induction d as [| d IH]; intros x y [Hf_ext [Hf_add Hf_sc]] Hagree.
  - simpl. apply Hf_ext; [ apply c00_trunc_supported | apply c00_trunc_supported | ].
    intro i. destruct (lt_dec i k0) as [Hlt | Hge].
    + rewrite !c00_at_trunc_lt by exact Hlt. apply Hagree. lia.
    + rewrite !c00_at_trunc_ge by lia. reflexivity.
  - simpl.
    assert (Htr : hb_stage k0 f0 step_alpha d (c00_trunc (k0 + d)%nat x) ==
                  hb_stage k0 f0 step_alpha d (c00_trunc (k0 + d)%nat y)).
    { apply IH; [ repeat split; assumption | ].
      intros i Hi. rewrite !c00_at_trunc_lt by exact Hi. apply Hagree. lia. }
    pose proof (Hagree (k0 + d)%nat ltac:(lia)) as Hlast.
    rewrite Htr, Hlast. reflexivity.
Qed.

Lemma hb_stage_agrees_on_subspace : forall k0 f0 step_alpha d1 d2 x,
  is_linear_on_subspace k0 f0 ->
  (d1 <= d2)%nat ->
  supported_below (k0 + d1)%nat x ->
  hb_stage k0 f0 step_alpha d2 x == hb_stage k0 f0 step_alpha d1 x.
Proof.
  intros k0 f0 step_alpha d1 d2 x Hlin Hle Hsupp.
  induction Hle as [| m Hle IH]; [ reflexivity | ].
  transitivity (hb_stage k0 f0 step_alpha m x); [ | exact IH ].
  simpl.
  assert (Hz : c00_at x (k0 + m)%nat == 0) by (apply Hsupp; lia).
  assert (Hext : hb_stage k0 f0 step_alpha m (c00_trunc (k0 + m)%nat x) ==
                 hb_stage k0 f0 step_alpha m x).
  { apply hb_stage_ext_below; [ exact Hlin | ].
    intros i Hi. rewrite c00_at_trunc_lt by exact Hi. reflexivity. }
  rewrite Hext, Hz. ring.
Qed.

Lemma hb_stage_linear : forall k0 f0 step_alpha d,
  is_linear_on_subspace k0 f0 ->
  is_linear_c00 (hb_stage k0 f0 step_alpha d).
Proof.
  intros k0 f0 step_alpha d Hlin0.
  induction d as [| d [IH_ext [IH_add IH_sc]]].
  - destruct Hlin0 as [Hf_ext [Hf_add Hf_sc]].
    repeat split.
    + intros x y Hxy. simpl.
      apply Hf_ext; [ apply c00_trunc_supported | apply c00_trunc_supported | ].
      intro i. destruct (lt_dec i k0) as [Hlt | Hge].
      * rewrite !c00_at_trunc_lt by exact Hlt. exact (Hxy i).
      * rewrite !c00_at_trunc_ge by lia. reflexivity.
    + intros x y. simpl.
      transitivity (f0 (c00_add (c00_trunc k0 x) (c00_trunc k0 y))).
      * apply Hf_ext; [ apply c00_trunc_supported | apply supported_below_add; apply c00_trunc_supported | ].
        intro i. destruct (lt_dec i k0) as [Hlt | Hge].
        -- rewrite c00_at_add, !c00_at_trunc_lt by exact Hlt. apply c00_at_add.
        -- rewrite c00_at_add, !c00_at_trunc_ge by lia. ring.
      * apply Hf_add; apply c00_trunc_supported.
    + intros c x. simpl.
      transitivity (f0 (c00_scale c (c00_trunc k0 x))).
      * apply Hf_ext; [ apply c00_trunc_supported | apply supported_below_scale, c00_trunc_supported | ].
        intro i. destruct (lt_dec i k0) as [Hlt | Hge].
        -- rewrite c00_at_scale, !c00_at_trunc_lt by exact Hlt. apply c00_at_scale.
        -- rewrite c00_at_scale, !c00_at_trunc_ge by lia. ring.
      * apply Hf_sc, c00_trunc_supported.
  - repeat split.
    + intros x y Hxy. simpl.
      assert (Htr : c00_eq (c00_trunc (k0 + d)%nat x) (c00_trunc (k0 + d)%nat y)).
      { intro i. destruct (lt_dec i (k0 + d)) as [Hlt | Hge].
        - rewrite !c00_at_trunc_lt by exact Hlt. exact (Hxy i).
        - rewrite !c00_at_trunc_ge by lia. reflexivity. }
      rewrite (IH_ext _ _ Htr), (Hxy (k0 + d)%nat). reflexivity.
    + intros x y. simpl.
      assert (Htr : c00_eq (c00_trunc (k0 + d)%nat (c00_add x y))
                           (c00_add (c00_trunc (k0 + d)%nat x) (c00_trunc (k0 + d)%nat y))).
      { intro i. destruct (lt_dec i (k0 + d)) as [Hlt | Hge].
        - rewrite c00_at_add, !c00_at_trunc_lt by exact Hlt. apply c00_at_add.
        - rewrite c00_at_add, !c00_at_trunc_ge by lia. ring. }
      rewrite (IH_ext _ _ Htr), IH_add, c00_at_add. ring.
    + intros c x. simpl.
      assert (Htr : c00_eq (c00_trunc (k0 + d)%nat (c00_scale c x))
                           (c00_scale c (c00_trunc (k0 + d)%nat x))).
      { intro i. destruct (lt_dec i (k0 + d)) as [Hlt | Hge].
        - rewrite c00_at_scale, !c00_at_trunc_lt by exact Hlt. apply c00_at_scale.
        - rewrite c00_at_scale, !c00_at_trunc_ge by lia. ring. }
      rewrite (IH_ext _ _ Htr), IH_sc, c00_at_scale. ring.
Qed.

Definition hb_global (k0 : nat) (f0 : c00_Q -> Q)
  (step_alpha : (c00_Q -> Q) -> nat -> Q) (x : c00_Q) : Q :=
  hb_stage k0 f0 step_alpha (length x) x.

Lemma hb_global_eq_stage : forall k0 f0 step_alpha d x,
  is_linear_on_subspace k0 f0 ->
  supported_below (k0 + d)%nat x ->
  hb_global k0 f0 step_alpha x == hb_stage k0 f0 step_alpha d x.
Proof.
  intros k0 f0 step_alpha d x Hlin0 Hsupp.
  unfold hb_global.
  destruct (le_lt_dec (length x) d) as [Hle | Hlt].
  - symmetry. apply (hb_stage_agrees_on_subspace k0 f0 step_alpha (length x) d x Hlin0 Hle).
    apply (supported_below_mono (length x) (k0 + length x)%nat x ltac:(lia)).
    apply c00_supported_length.
  - apply (hb_stage_agrees_on_subspace k0 f0 step_alpha d (length x) x Hlin0 ltac:(lia) Hsupp).
Qed.

(** ★ Separable Hahn-Banach Extension Theorem on c00(Q) without Zorn's Lemma (0 axioms):
      given a sublinear functional p, a dominated linear functional f0 on W_{k0}, and an L5
      rule choosing a point in the Banach interval at each new basis coordinate e_k,
      [hb_global] is a globally Q-linear functional on ALL of c00(Q) extending f0 and
      satisfying -p(-x) <= F(x) <= p(x) everywhere! *)
Theorem separable_hahn_banach_c00_0ax :
  forall (p f0 : c00_Q -> Q) (k0 : nat) (step_alpha : (c00_Q -> Q) -> nat -> Q),
    is_sublinear_c00 p ->
    is_linear_on_subspace k0 f0 ->
    (forall w, supported_below k0 w -> f0 w <= p w) ->
    (forall (f : c00_Q -> Q) (k : nat),
      is_linear_on_subspace k f ->
      (forall w, supported_below k w -> f w <= p w) ->
      forall w, supported_below k w ->
        f w - p (c00_sub w (c00_basis k)) <= step_alpha f k /\
        step_alpha f k <= p (c00_add w (c00_basis k)) - f w) ->
    let F := hb_global k0 f0 step_alpha in
    is_linear_c00 F /\
    (forall w, supported_below k0 w -> F w == f0 w) /\
    (forall x, - p (c00_opp x) <= F x /\ F x <= p x).
Proof.
  intros p f0 k0 step_alpha Hp Hlin0 Hdom0 Hstep F.
  assert (Hstage_dom : forall d w,
    supported_below (k0 + d)%nat w -> hb_stage k0 f0 step_alpha d w <= p w).
  { induction d as [| d IH]; intros w Hw.
    - simpl. assert (Heq : c00_eq (c00_trunc k0 w) w).
      { intro i. destruct (lt_dec i k0) as [Hlt | Hge].
        - apply c00_at_trunc_lt. exact Hlt.
        - rewrite c00_at_trunc_ge by lia. symmetry. apply Hw. lia. }
      destruct Hp as [Hp_ext _].
      pose proof (Hdom0 (c00_trunc k0 w) (c00_trunc_supported k0 w)) as H0.
      pose proof (Hp_ext _ _ Heq) as H1. lra.
    - simpl.
      assert (Hlin_d : is_linear_on_subspace (k0 + d)%nat (hb_stage k0 f0 step_alpha d)).
      { destruct (hb_stage_linear k0 f0 step_alpha d Hlin0) as [L1 [L2 L3]].
        repeat split; intros; [ apply L1; assumption | apply L2 | apply L3 ]. }
      pose proof (banach_one_step_extension_0ax p (hb_stage k0 f0 step_alpha d)
                    (k0 + d)%nat (c00_basis (k0 + d)%nat)
                    (step_alpha (hb_stage k0 f0 step_alpha d) (k0 + d)%nat)
                    Hp Hlin_d IH (Hstep _ _ Hlin_d IH)
                    (c00_trunc (k0 + d)%nat w) (c00_at w (k0 + d)%nat)
                    (c00_trunc_supported (k0 + d)%nat w)) as Hext.
      replace (k0 + S d)%nat with (S (k0 + d))%nat in Hw by lia.
      pose proof (c00_decomp_step (k0 + d)%nat w Hw) as Hdec.
      destruct Hp as [Hp_ext _].
      pose proof (Hp_ext _ _ Hdec) as Hpw. lra. }
  assert (HF_lin : is_linear_c00 F).
  { repeat split.
    - intros x y Hxy.
      set (D := Nat.max (length x) (length y)).
      unfold F.
      rewrite (hb_global_eq_stage k0 f0 step_alpha D x Hlin0)
        by (apply (supported_below_mono (length x) (k0 + D)%nat x ltac:(lia)), c00_supported_length).
      rewrite (hb_global_eq_stage k0 f0 step_alpha D y Hlin0)
        by (apply (supported_below_mono (length y) (k0 + D)%nat y ltac:(lia)), c00_supported_length).
      destruct (hb_stage_linear k0 f0 step_alpha D Hlin0) as [L1 _].
      exact (L1 x y Hxy).
    - intros x y.
      set (D := Nat.max (length (c00_add x y)) (Nat.max (length x) (length y))).
      unfold F.
      rewrite (hb_global_eq_stage k0 f0 step_alpha D (c00_add x y) Hlin0)
        by (apply (supported_below_mono (length (c00_add x y)) (k0 + D)%nat _ ltac:(lia)), c00_supported_length).
      rewrite (hb_global_eq_stage k0 f0 step_alpha D x Hlin0)
        by (apply (supported_below_mono (length x) (k0 + D)%nat _ ltac:(lia)), c00_supported_length).
      rewrite (hb_global_eq_stage k0 f0 step_alpha D y Hlin0)
        by (apply (supported_below_mono (length y) (k0 + D)%nat _ ltac:(lia)), c00_supported_length).
      destruct (hb_stage_linear k0 f0 step_alpha D Hlin0) as [_ [L2 _]].
      exact (L2 x y).
    - intros c x.
      set (D := Nat.max (length (c00_scale c x)) (length x)).
      unfold F.
      rewrite (hb_global_eq_stage k0 f0 step_alpha D (c00_scale c x) Hlin0)
        by (apply (supported_below_mono (length (c00_scale c x)) (k0 + D)%nat _ ltac:(lia)), c00_supported_length).
      rewrite (hb_global_eq_stage k0 f0 step_alpha D x Hlin0)
        by (apply (supported_below_mono (length x) (k0 + D)%nat _ ltac:(lia)), c00_supported_length).
      destruct (hb_stage_linear k0 f0 step_alpha D Hlin0) as [_ [_ L3]].
      exact (L3 c x). }
  split; [ exact HF_lin | split ].
  - intros w Hw. unfold F.
    replace k0 with (k0 + 0)%nat in Hw by lia.
    rewrite (hb_global_eq_stage k0 f0 step_alpha 0%nat w Hlin0 Hw).
    replace (k0 + 0)%nat with k0 in Hw by lia.
    simpl. destruct Hlin0 as [Hf_ext _].
    apply Hf_ext; [ apply c00_trunc_supported | exact Hw | ].
    intro i. destruct (lt_dec i k0) as [Hlt | Hge].
    + apply c00_at_trunc_lt. exact Hlt.
    + rewrite c00_at_trunc_ge by lia. symmetry. apply Hw. lia.
  - intro x.
    assert (HF_upper : forall z, F z <= p z).
    { intro z. unfold F, hb_global.
      apply Hstage_dom.
      apply (supported_below_mono (length z) (k0 + length z)%nat z ltac:(lia)).
      apply c00_supported_length. }
    split; [ | apply HF_upper ].
    pose proof (HF_upper (c00_opp x)) as Hneg.
    destruct HF_lin as [_ [_ L3]].
    unfold c00_opp in Hneg at 1. rewrite L3 in Hneg. lra.
Qed.

(** Concrete unconditional norm-attaining dual functionals on (c00(Q), ||.||_1) and (c00(Q), ||.||_infty). *)
Fixpoint l1_norm_c00 (x : c00_Q) : Q :=
  match x with
  | [] => 0
  | a :: xs => Qabs a + l1_norm_c00 xs
  end.

Definition qsign (a : Q) : Q :=
  if Qlt_le_dec a 0 then -(1) else 1.

Lemma qsign_mul_self : forall a : Q, qsign a * a == Qabs a.
Proof.
  intro a. unfold qsign.
  destruct (Qlt_le_dec a 0) as [Hlt | Hge].
  - rewrite Qabs_neg by lra. ring.
  - rewrite Qabs_pos by exact Hge. ring.
Qed.

Lemma qsign_abs_bound : forall a b : Q, Qabs (qsign a * b) <= Qabs b.
Proof.
  intros a b. rewrite Qabs_Qmult. unfold qsign.
  destruct (Qlt_le_dec a 0);
    [ assert (E : Qabs (-(1)) == 1) by reflexivity | assert (E : Qabs 1 == 1) by reflexivity ];
    rewrite E; pose proof (Qabs_nonneg b); lra.
Qed.

Fixpoint l1_dual_of (u x : c00_Q) : Q :=
  match u, x with
  | _, [] => 0
  | [], a :: xs => 1 * a + l1_dual_of [] xs
  | b :: us, a :: xs => qsign b * a + l1_dual_of us xs
  end.

Lemma l1_dual_nil_sum : forall x : c00_Q, Qabs (l1_dual_of [] x) <= l1_norm_c00 x.
Proof.
  induction x as [| a xs IH]; [ simpl; lra | cbn [l1_dual_of l1_norm_c00] ].
  eapply Qle_trans; [ apply Qabs_triangle | ].
  assert (Ha : Qabs (1 * a) == Qabs a) by (rewrite Qmult_1_l; reflexivity).
  lra.
Qed.

(** ★ Unconditional norm-attaining Hahn-Banach witness on (c00(Q), ||.||_1):
      for EVERY u in c00(Q), [l1_dual_of u] is additive, homogeneous, bounded by ||x||_1,
      and attains ||u||_1 at x = u! *)
Theorem l1_norm_attaining_hahn_banach_0ax : forall u : c00_Q,
  l1_dual_of u u == l1_norm_c00 u /\
  (forall x : c00_Q, Qabs (l1_dual_of u x) <= l1_norm_c00 x) /\
  (forall x y : c00_Q, l1_dual_of u (c00_add x y) == l1_dual_of u x + l1_dual_of u y) /\
  (forall (c : Q) (x : c00_Q), l1_dual_of u (c00_scale c x) == c * l1_dual_of u x).
Proof.
  intro u. repeat split.
  - induction u as [| b us IH]; cbn [l1_dual_of l1_norm_c00]; [ reflexivity | ].
    rewrite qsign_mul_self, IH. reflexivity.
  - revert u. induction u as [| b us IH]; intro x.
    + apply l1_dual_nil_sum.
    + destruct x as [| a xs]; [ simpl; lra | cbn [l1_dual_of l1_norm_c00] ].
      eapply Qle_trans; [ apply Qabs_triangle | ].
      pose proof (qsign_abs_bound b a).
      pose proof (IH xs). lra.
  - assert (Hnil : forall x y, l1_dual_of [] (c00_add x y) == l1_dual_of [] x + l1_dual_of [] y).
    { induction x as [| a xs IHx]; intro y; simpl; [ ring | ].
      destruct y as [| b ys]; simpl; [ ring | rewrite IHx; ring ]. }
    revert u. induction u as [| b us IH]; intros x y; [ apply Hnil | ].
    destruct x as [| a1 xs]; destruct y as [| a2 ys]; simpl; try ring.
    rewrite IH. ring.
  - assert (Hnil : forall c x, l1_dual_of [] (c00_scale c x) == c * l1_dual_of [] x).
    { intros c x. induction x as [| a xs IHx]; simpl; [ ring | rewrite IHx; ring ]. }
    revert u. induction u as [| b us IH]; intros c x; [ apply Hnil | ].
    destruct x as [| a xs]; simpl; [ ring | rewrite IH; ring ].
Qed.

Fixpoint linf_norm_c00 (x : c00_Q) : Q :=
  match x with
  | [] => 0
  | a :: xs =>
      let m := linf_norm_c00 xs in
      if Qlt_le_dec m (Qabs a) then Qabs a else m
  end.

Lemma linf_norm_nonneg : forall x : c00_Q, 0 <= linf_norm_c00 x.
Proof.
  induction x as [| a xs IH]; cbn [linf_norm_c00]; [ lra | ].
  pose proof (Qabs_nonneg a).
  destruct (Qlt_le_dec (linf_norm_c00 xs) (Qabs a)); lra.
Qed.

Lemma linf_norm_ge_at : forall (x : c00_Q) (i : nat), Qabs (c00_at x i) <= linf_norm_c00 x.
Proof.
  induction x as [| a xs IH]; intro i.
  - unfold c00_at. rewrite nth_nil_q0. simpl. lra.
  - destruct i as [| i]; unfold c00_at in *; cbn [linf_norm_c00 nth].
    + destruct (Qlt_le_dec (linf_norm_c00 xs) (Qabs a)); lra.
    + pose proof (IH i).
      destruct (Qlt_le_dec (linf_norm_c00 xs) (Qabs a)); lra.
Qed.

Fixpoint linf_argmax (x : c00_Q) : nat :=
  match x with
  | [] => 0%nat
  | a :: xs =>
      if Qlt_le_dec (linf_norm_c00 xs) (Qabs a) then 0%nat else S (linf_argmax xs)
  end.

Lemma linf_argmax_attains : forall u : c00_Q,
  Qabs (c00_at u (linf_argmax u)) == linf_norm_c00 u.
Proof.
  induction u as [| b us IH]; unfold c00_at in *; [ simpl; reflexivity | cbn [linf_norm_c00 linf_argmax] ].
  destruct (Qlt_le_dec (linf_norm_c00 us) (Qabs b)); cbn [nth]; [ reflexivity | exact IH ].
Qed.

Definition linf_dual_of (u : c00_Q) (x : c00_Q) : Q :=
  let idx := linf_argmax u in
  qsign (c00_at u idx) * c00_at x idx.

(** ★ Unconditional norm-attaining Hahn-Banach witness on (c00(Q), ||.||_infty):
      L5 canonical first-argmax index produces a globally Q-linear functional on c00(Q)
      bounded by ||x||_infty and attaining ||u||_infty at x = u! *)
Theorem linf_norm_attaining_hahn_banach_0ax : forall u : c00_Q,
  is_linear_c00 (linf_dual_of u) /\
  linf_dual_of u u == linf_norm_c00 u /\
  (forall x : c00_Q, Qabs (linf_dual_of u x) <= linf_norm_c00 x).
Proof.
  intro u. split; [ | split ].
  - unfold linf_dual_of. repeat split.
    + intros x y Hxy. rewrite (Hxy (linf_argmax u)). reflexivity.
    + intros x y. rewrite c00_at_add. ring.
    + intros c x. rewrite c00_at_scale. ring.
  - unfold linf_dual_of. rewrite qsign_mul_self. apply linf_argmax_attains.
  - intro x. unfold linf_dual_of.
    eapply Qle_trans; [ apply qsign_abs_bound | apply linf_norm_ge_at ].
Qed.

(** Non-separable l^infty(N, Q) boundary: Cesaro/Banach shift-invariance vs ultrafilter +-1. *)
Definition seq_shift (x : nat -> Q) : nat -> Q := fun n => x (S n).

Lemma alt_plus_shift_zero : forall n : nat,
  StandardPart.alt n + seq_shift StandardPart.alt n == 0.
Proof.
  intro n. unfold StandardPart.alt, seq_shift.
  rewrite Nat.even_succ, <- Nat.negb_even.
  destruct (Nat.even n); simpl; ring.
Qed.

(** Any Q-linear shift-invariant functional on (nat -> Q) MUST send the oscillator alt to 0! *)
Theorem shift_invariant_functional_sends_alt_to_zero_0ax :
  forall L : (nat -> Q) -> Q,
    (forall x y : nat -> Q, (forall n, x n == y n) -> L x == L y) ->
    (forall x y : nat -> Q, L (fun n => x n + y n) == L x + L y) ->
    (forall x : nat -> Q, L (seq_shift x) == L x) ->
    L StandardPart.alt == 0.
Proof.
  intros L Hext Hadd Hsh.
  assert (Hz : L (fun _ => 0) == 0).
  { pose proof (Hadd (fun _ => 0) (fun _ => 0)) as H0.
    cbv beta in H0.
    assert (He : L (fun n => 0 + 0) == L (fun _ => 0)) by (apply Hext; intro; ring).
    rewrite He in H0. lra. }
  assert (Hsum : L (fun n => StandardPart.alt n + seq_shift StandardPart.alt n) == 0).
  { transitivity (L (fun _ => 0)); [ apply Hext; exact alt_plus_shift_zero | exact Hz ]. }
  pose proof (Hadd StandardPart.alt (seq_shift StandardPart.alt)) as Hlin.
  pose proof (Hsh StandardPart.alt) as Hs.
  rewrite Hsum, Hs in Hlin. lra.
Qed.

Fixpoint prefix_sum_q (x : nat -> Q) (n : nat) : Q :=
  match n with
  | O => x O
  | S k => prefix_sum_q x k + x (S k)
  end.

Definition cesaro_mean (x : nat -> Q) (n : nat) : Q :=
  prefix_sum_q x n / inject_Z (Z.of_nat (S n)).

Lemma prefix_sum_alt_zero_or_one : forall n : nat,
  prefix_sum_q StandardPart.alt n == (if Nat.even n then 1 else 0).
Proof.
  induction n as [| n IH].
  - reflexivity.
  - simpl prefix_sum_q. rewrite IH.
    unfold StandardPart.alt. rewrite Nat.even_succ, <- Nat.negb_even.
    destruct (Nat.even n); simpl; ring.
Qed.

(** Constructive Cesaro mean of alt converges to 0 (matching the shift-invariant Banach value 0,
    in contrast to free ultrafilter shadows which assign +1 or -1 to alt). *)
Theorem cesaro_mean_alt_converges_zero_0ax :
  StandardPart.converges (cesaro_mean StandardPart.alt) 0.
Proof.
  intros eps Heps.
  destruct eps as [p q].
  unfold Qlt in Heps. simpl in Heps.
  exists (Pos.to_nat q).
  intros n Hn.
  unfold cesaro_mean. rewrite prefix_sum_alt_zero_or_one.
  assert (Hden_pos : 0 < inject_Z (Z.of_nat (S n))).
  { unfold Qlt, inject_Z. simpl. lia. }
  assert (Hinv_lt : 1 / inject_Z (Z.of_nat (S n)) < p # q).
  { unfold Qdiv, Qlt, Qmult, Qinv, inject_Z. simpl.
    replace (Z.of_nat (S n)) with (Z.pos (Pos.of_succ_nat n)) by (rewrite Zpos_P_of_succ_nat; lia).
    simpl. rewrite Zpos_P_of_succ_nat.
    pose proof (positive_nat_Z q). nia. }
  assert (Heps_orig : 0 < (p # q)) by (unfold Qlt; simpl; lia).
  assert (Hinv_pos : 0 < 1 / inject_Z (Z.of_nat (S n))).
  { unfold Qdiv. apply Qmult_lt_0_compat; [ lra | apply Qinv_lt_0_compat; exact Hden_pos ]. }
  destruct (Nat.even n).
  - split; lra.
  - assert (Hz : 0 / inject_Z (Z.of_nat (S n)) == 0) by (field; lra).
    rewrite Hz. split; lra.
Qed.

(** A {0,1}-valued functional on ALL 0/1-sequences that vanishes on eventually-false
    sequences and respects complement gives WLPO (a lower bound; multiplicativity is not
    among the premises). *)
Theorem zero_one_complement_functional_gives_WLPO :
  forall L : (nat -> bool) -> Q,
    (forall S, (exists N, forall n, (N <= n)%nat -> S n = false) -> L S == 0) ->
    (forall S, L (fun n => negb (S n)) == 1 - L S) ->
    (forall S, L S == 0 \/ L S == 1) ->
    WLPO.
Proof.
  intros L Hfin Hcompl H01 g.
  set (Sg := fun n => existsb g (seq 0 (S n))).
  destruct (H01 Sg) as [Hz | Ho].
  - left. intro k. destruct (g k) eqn:Ek; [ exfalso | reflexivity ].
    assert (Hcof : exists N, forall n, (N <= n)%nat -> negb (Sg n) = false).
    { exists k. intros n Hkn. unfold Sg. rewrite Bool.negb_false_iff.
      apply existsb_exists. exists k. split; [ apply in_seq; lia | exact Ek ]. }
    pose proof (Hfin (fun n => negb (Sg n)) Hcof) as Hc0.
    pose proof (Hcompl Sg) as Hc1. lra.
  - right. intro Hall.
    assert (Hempty : exists N, forall n, (N <= n)%nat -> Sg n = false).
    { exists 0%nat. intros n _. unfold Sg.
      destruct (existsb g (seq 0 (S n))) eqn:E; [ | reflexivity ].
      apply existsb_exists in E. destruct E as [k [_ Hk]].
      rewrite (Hall k) in Hk. discriminate Hk. }
    pose proof (Hfin Sg Hempty) as Hs0. lra.
Qed.

(* ========================================================================= *)
(** ** Part IV: Countable Tychonoff Compactness & Sequential LPO Price       *)
(* ========================================================================= *)

Definition valid_branch_profile (b : nat -> nat) : Prop :=
  forall k : nat, (1 <= b k)%nat.

Definition in_finite_product (b : nat -> nat) (alpha : nat -> nat) : Prop :=
  forall k : nat, (alpha k < b k)%nat.

Definition tuple_prefix (alpha : nat -> nat) (n : nat) : list nat :=
  map alpha (seq 0 n).

(** Inductive bar-cover on the countable product \prod_{k : nat} {0, ..., b(k) - 1}. *)
Inductive ProductBar (b : nat -> nat) (P : list nat -> Prop) : list nat -> Prop :=
  | pbar_here : forall u : list nat, P u -> ProductBar b P u
  | pbar_branch : forall u : list nat,
      (forall c : nat, (c < b (length u))%nat -> ProductBar b P (u ++ [c])) ->
      ProductBar b P u.

Lemma tuple_prefix_snoc : forall (alpha : nat -> nat) (n : nat),
  tuple_prefix alpha (S n) = tuple_prefix alpha n ++ [alpha n].
Proof.
  intros alpha n. unfold tuple_prefix.
  replace (S n) with (n + 1)%nat by lia.
  rewrite seq_app, map_app. reflexivity.
Qed.

Lemma product_bar_subcover_from : forall (b : nat -> nat) (P : list nat -> Prop) (u : list nat),
  ProductBar b P u ->
  exists L : list (list nat),
    (forall v, In v L -> P v) /\
    (forall alpha : nat -> nat,
      in_finite_product b alpha ->
      tuple_prefix alpha (length u) = u ->
      exists v, In v L /\ tuple_prefix alpha (length v) = v).
Proof.
  intros b P u Hbar.
  induction Hbar as [u HP | u Hkids IH].
  - exists [u]. split.
    + intros v [<- | []]; exact HP.
    + intros alpha _ Hpref. exists u. split; [ left; reflexivity | exact Hpref ].
  - assert (Hcollect : forall m : nat, (m <= b (length u))%nat ->
      exists L : list (list nat),
        (forall v, In v L -> P v) /\
        (forall alpha : nat -> nat,
          in_finite_product b alpha ->
          tuple_prefix alpha (length u) = u ->
          (alpha (length u) < m)%nat ->
          exists v, In v L /\ tuple_prefix alpha (length v) = v)).
    { induction m as [| m IHm]; intro Hm.
      - exists []. split; [ intros v [] | intros alpha _ _ Hlt; lia ].
      - destruct (IHm ltac:(lia)) as [L1 [HL1 Hcov1]].
        destruct (IH m ltac:(lia)) as [L2 [HL2 Hcov2]].
        exists (L1 ++ L2). split.
        + intros v Hv. apply in_app_or in Hv. destruct Hv as [Hv | Hv]; [ apply HL1 | apply HL2 ]; exact Hv.
        + intros alpha Hprod Hpref Hlt.
          destruct (Nat.eq_dec (alpha (length u)) m) as [Heq | Hne].
          * assert (HprefS : tuple_prefix alpha (length (u ++ [m])) = u ++ [m]).
            { rewrite length_app. simpl. replace (length u + 1)%nat with (S (length u)) by lia.
              rewrite tuple_prefix_snoc, Hpref, Heq. reflexivity. }
            destruct (Hcov2 alpha Hprod HprefS) as [v [Hv1 Hv2]].
            exists v. split; [ apply in_or_app; right; exact Hv1 | exact Hv2 ].
          * destruct (Hcov1 alpha Hprod Hpref ltac:(lia)) as [v [Hv1 Hv2]].
            exists v. split; [ apply in_or_app; left; exact Hv1 | exact Hv2 ]. }
    destruct (Hcollect (b (length u)) (Nat.le_refl _)) as [L [HL Hcov]].
    exists L. split; [ exact HL | ].
    intros alpha Hprod Hpref.
    exact (Hcov alpha Hprod Hpref (Hprod (length u))).
Qed.

(** ★ Countable Tychonoff compactness for inductive bars (0 axioms):
      every cover of a countable product \prod_{k} {0, ..., b(k) - 1} of finite sets that is
      given as an inductive bar (ProductBar) admits an explicit finite subcover L of the
      entire infinite product.  That every pointwise cover is such a bar is the fan
      theorem; it is not proved here. *)
Theorem countable_tychonoff_finite_product_bar_compact_0ax :
  forall (b : nat -> nat) (P : list nat -> Prop),
    ProductBar b P [] ->
    exists L : list (list nat),
      (forall v, In v L -> P v) /\
      (forall alpha : nat -> nat,
        in_finite_product b alpha ->
        exists v, In v L /\ tuple_prefix alpha (length v) = v).
Proof.
  intros b P Hbar.
  destruct (product_bar_subcover_from b P [] Hbar) as [L [HL Hcov]].
  exists L. split; [ exact HL | ].
  intros alpha Hprod. apply (Hcov alpha Hprod). reflexivity.
Qed.

(** Total boundedness of the Hilbert cube [0, 1]^N in the weighted product metric
    d_M(x, y) = \sum_{k < M} |x_k - y_k| * 2^{-(k+1)} + 2^{-M}. *)
Definition in_hilbert_cube (x : nat -> Q) : Prop :=
  forall k : nat, 0 <= x k /\ x k <= 1.

Fixpoint hilbert_prefix_dist (x y : nat -> Q) (K : nat) : Q :=
  match K with
  | O => 0
  | S m => hilbert_prefix_dist x y m + Qabs (x m - y m) * half (S m)
  end.

Fixpoint half_sum (K : nat) : Q :=
  match K with
  | O => 0
  | S m => half_sum m + half (S m)
  end.

Lemma half_sum_identity : forall K : nat, half_sum K == 1 - half K.
Proof.
  induction K as [| K IH]; simpl; [ ring | ].
  rewrite IH. ring.
Qed.

Lemma hilbert_prefix_dist_le_uniform : forall (x y : nat -> Q) (K : nat) (delta : Q),
  (forall k, (k < K)%nat -> Qabs (x k - y k) <= delta) ->
  hilbert_prefix_dist x y K <= delta * half_sum K.
Proof.
  intros x y K delta Hbd.
  induction K as [| K IH]; cbn [hilbert_prefix_dist half_sum]; [ lra | ].
  assert (Hprev : hilbert_prefix_dist x y K <= delta * half_sum K).
  { apply IH. intros k Hk. apply Hbd. lia. }
  pose proof (Hbd K ltac:(lia)) as HK.
  pose proof (half_pos (S K)) as Hh.
  pose proof (Qmult_le_compat_r (Qabs (x K - y K)) delta (half (S K)) HK ltac:(lra)).
  assert (Hdistr : delta * (half_sum K + half (S K)) == delta * half_sum K + delta * half (S K)) by ring.
  lra.
Qed.

(** Dyadic 1D midpoint grid and finite K-dimensional grid in [0,1]^N. *)
Fixpoint dyadic_midpoints (r : nat) (lo hi : Q) : list Q :=
  match r with
  | O => [(lo + hi) * (1 # 2)]
  | S m =>
      let mid := (lo + hi) * (1 # 2) in
      dyadic_midpoints m lo mid ++ dyadic_midpoints m mid hi
  end.

Lemma dyadic_midpoints_in_unit : forall r lo hi q,
  0 <= lo -> lo <= hi -> hi <= 1 ->
  In q (dyadic_midpoints r lo hi) -> 0 <= q /\ q <= 1.
Proof.
  induction r as [| r IH]; intros lo hi q Hlo Hlh Hhi Hin; simpl in Hin.
  - destruct Hin as [<- | []]. split; lra.
  - apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + apply (IH lo ((lo + hi) * (1 # 2)) q); try lra; exact Hin.
    + apply (IH ((lo + hi) * (1 # 2)) hi q); try lra; exact Hin.
Qed.

Lemma dyadic_midpoints_cover : forall r lo hi v,
  lo <= v -> v <= hi ->
  exists q, In q (dyadic_midpoints r lo hi) /\ Qabs (v - q) <= (hi - lo) * half (S r).
Proof.
  induction r as [| r IH]; intros lo hi v H1 H2; cbn [dyadic_midpoints].
  - exists ((lo + hi) * (1 # 2)). split; [ left; reflexivity | ].
    cbn [half]. apply Qabs_Qle_condition. split; lra.
  - set (mid := (lo + hi) * (1 # 2)).
    destruct (Qlt_le_dec v mid) as [Hlt | Hge].
    + destruct (IH lo mid v H1 ltac:(lra)) as [q [Hq1 Hq2]].
      exists q. split; [ apply in_or_app; left; exact Hq1 | ].
      assert (Halg : (mid - lo) * half (S r) == (hi - lo) * half (S (S r))) by (unfold mid; cbn [half]; ring).
      lra.
    + destruct (IH mid hi v Hge H2) as [q [Hq1 Hq2]].
      exists q. split; [ apply in_or_app; right; exact Hq1 | ].
      assert (Halg : (hi - mid) * half (S r) == (hi - lo) * half (S (S r))) by (unfold mid; cbn [half]; ring).
      lra.
Qed.

Fixpoint cartesian_grids (K r : nat) : list (list Q) :=
  match K with
  | O => [[]]
  | S m =>
      flat_map (fun pt => map (fun q => pt ++ [q]) (dyadic_midpoints r 0 1))
               (cartesian_grids m r)
  end.

Definition pad_grid_point (pt : list Q) : nat -> Q :=
  fun k => nth k pt 0.

Lemma cartesian_grids_in_cube : forall K r pt,
  In pt (cartesian_grids K r) ->
  length pt = K /\ in_hilbert_cube (pad_grid_point pt).
Proof.
  induction K as [| K IH]; intros r pt Hin; simpl in Hin.
  - destruct Hin as [<- | []]. split; [ reflexivity | ].
    intro k. unfold pad_grid_point. rewrite nth_nil_q0. split; lra.
  - apply in_flat_map in Hin. destruct Hin as [prev [Hprev Hmap]].
    apply in_map_iff in Hmap. destruct Hmap as [q [<- Hq]].
    destruct (IH r prev Hprev) as [Hlen Hcube].
    pose proof (dyadic_midpoints_in_unit r 0 1 q ltac:(lra) ltac:(lra) ltac:(lra) Hq) as [Hq0 Hq1].
    split; [ rewrite length_app; simpl; lia | ].
    intro k. unfold pad_grid_point.
    destruct (lt_dec k K) as [Hlt | Hge].
    + rewrite app_nth1 by lia. exact (Hcube k).
    + destruct (Nat.eq_dec k K) as [-> | Hne].
      * rewrite app_nth2 by lia. rewrite Hlen, Nat.sub_diag. simpl. split; assumption.
      * rewrite nth_overflow by (rewrite length_app; simpl; lia). split; lra.
Qed.

Lemma cartesian_grids_approx : forall K r (x : nat -> Q),
  in_hilbert_cube x ->
  exists pt, In pt (cartesian_grids K r) /\
    forall k, (k < K)%nat -> Qabs (x k - pad_grid_point pt k) <= half (S r).
Proof.
  induction K as [| K IH]; intros r x Hx.
  - exists []. split; [ simpl; left; reflexivity | intros k Hk; lia ].
  - destruct (IH r x Hx) as [prev [Hprev Hbd]].
    destruct (Hx K) as [Hx0 Hx1].
    destruct (dyadic_midpoints_cover r 0 1 (x K) Hx0 Hx1) as [q [Hq Hdist]].
    exists (prev ++ [q]). split.
    + simpl. apply in_flat_map. exists prev. split; [ exact Hprev | ].
      apply in_map_iff. exists q. split; [ reflexivity | exact Hq ].
    + destruct (cartesian_grids_in_cube K r prev Hprev) as [Hlen _].
      intros k Hk. unfold pad_grid_point.
      destruct (lt_dec k K) as [Hlt | Hge].
      * rewrite app_nth1 by lia. exact (Hbd k Hlt).
      * assert (k = K) by lia. subst k.
        rewrite app_nth2 by lia. rewrite Hlen, Nat.sub_diag. cbn [nth]. lra.
Qed.

(** ★ Total Boundedness of the Hilbert Cube [0, 1]^N (0 axioms):
      for every eps > 0 there exist a coordinate horizon K and an explicit finite list of
      points in [0, 1]^N whose total product distance (including the infinite tail 2^{-K})
      to any x in [0, 1]^N is strictly less than eps! *)
Theorem hilbert_cube_totally_bounded_0ax : forall eps : Q,
  0 < eps ->
  exists (K : nat) (net : list (nat -> Q)),
    (forall y, In y net -> in_hilbert_cube y) /\
    (forall x : nat -> Q, in_hilbert_cube x ->
      exists y, In y net /\ hilbert_prefix_dist x y K + half K < eps).
Proof.
  intros eps Heps.
  assert (Heps2 : 0 < eps * (1 # 2)) by lra.
  destruct (half_small (eps * (1 # 2)) Heps2) as [K HK].
  exists K, (map pad_grid_point (cartesian_grids K K)).
  split.
  - intros y Hy. apply in_map_iff in Hy. destruct Hy as [pt [<- Hpt]].
    exact (proj2 (cartesian_grids_in_cube K K pt Hpt)).
  - intros x Hx.
    destruct (cartesian_grids_approx K K x Hx) as [pt [Hpt Hbd]].
    exists (pad_grid_point pt). split.
    + apply in_map_iff. exists pt. split; [ reflexivity | exact Hpt ].
    + pose proof (hilbert_prefix_dist_le_uniform x (pad_grid_point pt) K (half (S K)) Hbd) as Hpref.
      pose proof (half_sum_identity K) as Hsum.
      pose proof (half_pos K) as HhK.
      pose proof (half_pos (S K)) as HhSK.
      assert (Hhs_le : half_sum K <= 1) by lra.
      pose proof (Qmult_le_compat_r (half_sum K) 1 (half (S K)) Hhs_le ltac:(lra)) as H1.
      assert (H2 : half (S K) <= half K) by (apply half_le; lia).
      lra.
Qed.

(** Sharp omniscience calibration of sequential compactness (Bolzano-Weierstrass):
    even on a single two-point factor {0, 1}, extracting a constant subsequence from
    every monotone sequence g : nat -> bool is strictly equivalent to LPO! *)
Definition is_monotone_bool (g : nat -> bool) : Prop :=
  forall n : nat, g n = true -> g (S n) = true.

Definition has_constant_subseq (g : nat -> bool) : Prop :=
  exists b : bool, forall N : nat, exists n : nat, (N <= n)%nat /\ g n = b.

Lemma monotone_bool_stays_true : forall g n m,
  is_monotone_bool g -> (n <= m)%nat -> g n = true -> g m = true.
Proof.
  intros g n m Hmono Hle Hn.
  induction Hle as [| m Hle IH]; [ exact Hn | apply Hmono, IH ].
Qed.

Theorem monotone_bool_subsequence_iff_LPO :
  (forall g : nat -> bool, is_monotone_bool g -> has_constant_subseq g) <-> LPO.
Proof.
  split.
  - intros Hsub g.
    set (gm := fun n => existsb g (seq 0 (S n))).
    assert (Hmono : is_monotone_bool gm).
    { intros n Hn. unfold gm in *.
      apply existsb_exists in Hn. destruct Hn as [k [Hk1 Hk2]].
      apply in_seq in Hk1. apply existsb_exists.
      exists k. split; [ apply in_seq; lia | exact Hk2 ]. }
    destruct (Hsub gm Hmono) as [[|] Hcof].
    + left. destruct (Hcof 0%nat) as [n [_ Hn]].
      unfold gm in Hn. apply existsb_exists in Hn.
      destruct Hn as [k [_ Hk]]. exists k. exact Hk.
    + right. intro k. destruct (g k) eqn:Ek; [ exfalso | reflexivity ].
      assert (Hgmk : gm k = true).
      { unfold gm. apply existsb_exists. exists k. split; [ apply in_seq; lia | exact Ek ]. }
      destruct (Hcof k) as [n [Hkn Hgn]].
      rewrite (monotone_bool_stays_true gm k n Hmono Hkn Hgmk) in Hgn.
      discriminate Hgn.
  - intros Hlpo g Hmono.
    destruct (Hlpo g) as [[k Hk] | Hall].
    + exists true. intro N. exists (Nat.max N k). split; [ lia | ].
      exact (monotone_bool_stays_true g k (Nat.max N k) Hmono (Nat.le_max_r N k) Hk).
    + exists false. intro N. exists N. split; [ lia | exact (Hall N) ].
Qed.

(** Coordinatewise ultrafilter Tychonoff cluster shadow on any countable box \prod_k [a_k, b_k]. *)
Theorem ultrafilter_tychonoff_box_shadow :
  forall (m : (nat -> bool) -> bool) (a b : nat -> Q) (x : nat -> nat -> Q),
    ultrafilter m ->
    (forall k : nat, a k <= b k) ->
    (forall n k : nat, a k <= x n k /\ x n k <= b k) ->
    forall k : nat,
      exists yk : CauchySeq,
        forall eps : Q, 0 < eps ->
          exists K : nat, forall j : nat, (K <= j)%nat ->
            m (near (fun n => x n k) (cs_seq yk j) eps) = true.
Proof.
  intros m a b x Hm Hab Hbox k.
  set (B := Qabs (a k) + Qabs (b k) + 1).
  assert (HB_pos : 0 < B).
  { pose proof (Qabs_nonneg (a k)). pose proof (Qabs_nonneg (b k)). unfold B. lra. }
  assert (HBound : forall n : nat, Qabs (x n k) <= B).
  { intro n. destruct (Hbox n k) as [H1 H2].
    pose proof (Qle_Qabs (a k)) as Ha1. pose proof (Qle_Qabs (- a k)) as Ha2. rewrite Qabs_opp in Ha2.
    pose proof (Qle_Qabs (b k)) as Hb1. pose proof (Qle_Qabs (- b k)) as Hb2. rewrite Qabs_opp in Hb2.
    apply Qabs_Qle_condition. unfold B. split; lra. }
  exact (a_bounded_process_gets_a_shadow m Hm (fun n => x n k) B HB_pos HBound).
Qed.

(* ========================================================================= *)
(** ** Part V: Capstone — The Three Functional-Analysis Pillars of Ch. XX.6  *)
(* ========================================================================= *)

Theorem constructive_functional_analysis_trio_capstone :
  (* 1. Baire category on Cantor space 2^N and on [a_0, b_0] *)
  (forall (D : nat -> BinCollection) (F : DenseOpenCantorFamily D) (sigma0 : list bool),
    exists p : BinProcess, has_prefix sigma0 p /\ forall n : nat, D n p) /\
  (forall (U : nat -> CauchySeq -> Prop) (F : BaireIntervalFamily U) (a0 b0 : Q) (H0 : a0 < b0),
    exists x : CauchySeq, in_closed_qinterval a0 b0 x /\ forall n : nat, U n x) /\
  (* 2. Norm-attaining separable Hahn-Banach on c00(Q) + Cesaro vs WLPO l^infty boundary *)
  (forall u : c00_Q,
    l1_dual_of u u == l1_norm_c00 u /\
    (forall x : c00_Q, Qabs (l1_dual_of u x) <= l1_norm_c00 x)) /\
  (forall u : c00_Q,
    is_linear_c00 (linf_dual_of u) /\
    linf_dual_of u u == linf_norm_c00 u /\
    (forall x : c00_Q, Qabs (linf_dual_of u x) <= linf_norm_c00 x)) /\
  StandardPart.converges (cesaro_mean StandardPart.alt) 0 /\
  (* 3. Countable Tychonoff bar-compactness, Hilbert-cube nets, and LPO sequential calibration *)
  (forall (b : nat -> nat) (P : list nat -> Prop),
    ProductBar b P [] ->
    exists L : list (list nat),
      (forall v, In v L -> P v) /\
      (forall alpha : nat -> nat,
        in_finite_product b alpha ->
        exists v, In v L /\ tuple_prefix alpha (length v) = v)) /\
  (forall eps : Q, 0 < eps ->
    exists (K : nat) (net : list (nat -> Q)),
      (forall y, In y net -> in_hilbert_cube y) /\
      (forall x : nat -> Q, in_hilbert_cube x ->
        exists y, In y net /\ hilbert_prefix_dist x y K + half K < eps)) /\
  ((forall g : nat -> bool, is_monotone_bool g -> has_constant_subseq g) <-> LPO).
Proof.
  split; [ exact baire_cantor_space_0ax | ].
  split; [ exact baire_real_interval_0ax | ].
  split; [ intro u; destruct (l1_norm_attaining_hahn_banach_0ax u) as [A [B _]]; split; assumption | ].
  split; [ exact linf_norm_attaining_hahn_banach_0ax | ].
  split; [ exact cesaro_mean_alt_converges_zero_0ax | ].
  split; [ exact countable_tychonoff_finite_product_bar_compact_0ax | ].
  split; [ exact hilbert_cube_totally_bounded_0ax | ].
  exact monotone_bool_subsequence_iff_LPO.
Qed.
