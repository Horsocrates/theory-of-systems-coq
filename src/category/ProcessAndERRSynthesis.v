(** * ProcessAndERRSynthesis.v — Genuine Category instances for Cauchy
      processes, categorical colimit universal property of the chain diagonal,
      and full non-abelian S3 automorphism symmetry of err_uniform 3 in ERRCat

    Theory of Systems — Part XIV (Category of Systems), layer src/category/

    Elements: metric process spaces (Q_ps, unit_ps, prod_ps); Cauchy real
              processes {R : RealProcess | is_Cauchy R}; monotone coherent
              chains with transition arrows; uniform-role E/R/R objects
              err_uniform n and their endomorphisms/automorphisms in ERRCat.
    Roles:    ProcSpaceCat     -> category of Cauchy process spaces and
                                  Cauchy-preserving, equivalence-respecting
                                  process maps;
              CauchyProcessCat -> category of individual Cauchy real processes
                                  with asymptotic order morphisms proc_le;
              chain_diagonal   -> categorical colimit (universal cocone) of a
                                  coherent monotone directed chain;
              err_uniform 3    -> 3-element single-role E/R/R object carrying
                                  full S3 symmetry, contrasting rigid err_ternary.
    Rules:    (1) in ProcSpaceCat, unit_ps is terminal, prod_ps X Y is the
                  categorical binary product, and a pair process P : nat -> Q * Q
                  is Cauchy in prod_ps Q_ps Q_ps iff both projections are
                  is_Cauchy (closing XIV-P1 and XIV-P5);
              (2) in CauchyProcessCat, categorical isomorphism is_iso coincides
                  with process_equiv (R1 ~~ R2), and for any coherent monotone
                  chain P_0 -> P_1 -> P_2 -> ..., chain_diagonal is a universal
                  cocone (categorical colimit, unique up to process_equiv —
                  closing the explicit horizon of Chapter 14.6 line 71);
              (3) in ERRCat, while err_ternary (size 3, 3 distinct roles) has
                  only 1 automorphism, err_uniform 3 (size 3, 1 shared role)
                  has EXACTLY 6 automorphisms (an exhaustive list, pairwise
                  distinct); the two adjacent swaps do not commute, and their
                  products are the two 3-cycles.  The name S3 is the reading:
                  no isomorphism with an abstract group is stated.
    Status:   closes the process-category gap (XIV-P1) and directed-colimit
              horizon of Chapter 14.6, and completes the role-symmetry side of
              Chapter 14.7 with an exhaustive 6-element non-abelian group S3.

    P4 diagnostic (could it be otherwise?): no completed real limit is formed;
    both objects and colimits of CauchyProcessCat are stage-indexed rational
    processes nat -> Q, and universal factorization holds asymptotically up to
    arbitrary rational precision eps > 0.  On finite E/R/R carriers, role
    labels act as symmetry-breaking rules: 1 role on 3 elements permits all
    3! = 6 permutations, whereas 3 distinct roles reduce Aut to {id}.

    Builds on: stdlib/Category.v, category/AdjunctionCompleteness.v,
               category/ERRCategoryRecord.v, foundation/ERRCategory.v,
               process/ProcessCore.v, process/ProcessLimitColimit.v,
               process/ProcessChainLimit.v.

    STATUS: 26 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith QArith.Qabs Lqa Lia PeanoNat Bool List.
Import ListNotations.

From ToS Require Import stdlib.Category.
From ToS Require Import stdlib.Functor.
From ToS Require Import category.EquivalenceOfCategories.
From ToS Require Import foundation.ERRCategory.
From ToS Require Import category.ERRCategoryRecord.
From ToS Require Import category.AdjunctionCompleteness.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessLimitColimit.
From ToS Require Import process.ProcessChainLimit.

Local Open Scope Q_scope.

(* ================================================================= *)
(*  PART I: Metric process spaces & ProcSpaceCat : Category          *)
(* ================================================================= *)

Record ProcSpace := mkProcSpace {
  ps_stage : Type;
  ps_dist : ps_stage -> ps_stage -> Q;
  ps_dist_nonneg : forall x y, 0 <= ps_dist x y;
  ps_dist_self : forall x, ps_dist x x == 0;
  ps_dist_sym : forall x y, ps_dist x y == ps_dist y x;
  ps_dist_tri : forall x y z, ps_dist x z <= ps_dist x y + ps_dist y z;
}.

Definition is_ps_cauchy (X : ProcSpace) (R : nat -> ps_stage X) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall m n : nat,
      (N <= m)%nat -> (N <= n)%nat -> ps_dist X (R m) (R n) < eps.

Definition ps_equiv (X : ProcSpace) (R1 R2 : nat -> ps_stage X) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat,
      (N <= n)%nat -> ps_dist X (R1 n) (R2 n) < eps.

Lemma ps_equiv_refl : forall (X : ProcSpace) (R : nat -> ps_stage X),
  ps_equiv X R R.
Proof.
  intros X R eps Heps. exists 0%nat. intros n _.
  rewrite (ps_dist_self X (R n)). exact Heps.
Qed.

Lemma ps_equiv_sym : forall (X : ProcSpace) (R1 R2 : nat -> ps_stage X),
  ps_equiv X R1 R2 -> ps_equiv X R2 R1.
Proof.
  intros X R1 R2 H eps Heps. destruct (H eps Heps) as [N HN].
  exists N. intros n Hn.
  rewrite (ps_dist_sym X (R2 n) (R1 n)). exact (HN n Hn).
Qed.

Lemma ps_equiv_trans : forall (X : ProcSpace) (R1 R2 R3 : nat -> ps_stage X),
  ps_equiv X R1 R2 -> ps_equiv X R2 R3 -> ps_equiv X R1 R3.
Proof.
  intros X R1 R2 R3 H12 H23 eps Heps.
  assert (Heps2 : 0 < eps * (1#2)) by lra.
  destruct (H12 (eps * (1#2)) Heps2) as [N1 HN1].
  destruct (H23 (eps * (1#2)) Heps2) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  assert (A : ps_dist X (R1 n) (R2 n) < eps * (1#2)) by (apply HN1; lia).
  assert (B : ps_dist X (R2 n) (R3 n) < eps * (1#2)) by (apply HN2; lia).
  pose proof (ps_dist_tri X (R1 n) (R2 n) (R3 n)) as T.
  lra.
Qed.

(** Morphism between metric process spaces: a map of processes that preserves
    the Cauchy condition and respects asymptotic process equivalence. *)
Record ProcSpaceMor (X Y : ProcSpace) := mkProcSpaceMor {
  psm_map : (nat -> ps_stage X) -> (nat -> ps_stage Y);
  psm_preserves_cauchy : forall R,
    is_ps_cauchy X R -> is_ps_cauchy Y (psm_map R);
  psm_respects_equiv : forall R1 R2,
    is_ps_cauchy X R1 -> is_ps_cauchy X R2 ->
    ps_equiv X R1 R2 -> ps_equiv Y (psm_map R1) (psm_map R2);
}.

Arguments psm_map {X Y} _ _ _.

(** Two process-space morphisms are equal when they agree up to ps_equiv
    on every Cauchy input process. *)
Definition psm_eq (X Y : ProcSpace) (F G : ProcSpaceMor X Y) : Prop :=
  forall R : nat -> ps_stage X,
    is_ps_cauchy X R -> ps_equiv Y (psm_map F R) (psm_map G R).

Definition psm_id (X : ProcSpace) : ProcSpaceMor X X :=
  mkProcSpaceMor X X (fun R => R)
    (fun _ HR => HR)
    (fun _ _ _ _ Heq => Heq).

Definition psm_comp (X Y Z : ProcSpace)
  (G : ProcSpaceMor Y Z) (F : ProcSpaceMor X Y) : ProcSpaceMor X Z :=
  mkProcSpaceMor X Z (fun R => psm_map G (psm_map F R))
    (fun R HR => psm_preserves_cauchy Y Z G _ (psm_preserves_cauchy X Y F R HR))
    (fun R1 R2 HR1 HR2 Heq =>
       psm_respects_equiv Y Z G _ _
         (psm_preserves_cauchy X Y F R1 HR1)
         (psm_preserves_cauchy X Y F R2 HR2)
         (psm_respects_equiv X Y F R1 R2 HR1 HR2 Heq)).

(** ★ Closing XIV-P1: A genuine Record Category of Cauchy process spaces! *)
Definition ProcSpaceCat : Category.
Proof.
  refine (mkCategory ProcSpace ProcSpaceMor psm_eq psm_id psm_comp
            _ _ _ _ _ _ _).
  - intros X Y F R _. apply ps_equiv_refl.
  - intros X Y F G HFG R HR. apply ps_equiv_sym. exact (HFG R HR).
  - intros X Y F G H HFG HGH R HR.
    exact (ps_equiv_trans Y _ _ _ (HFG R HR) (HGH R HR)).
  - intros X Y Z G G' F F' HG HF R HR. simpl.
    apply (ps_equiv_trans Z _ (psm_map G (psm_map F' R)) _).
    + apply (psm_respects_equiv Y Z G).
      * exact (psm_preserves_cauchy X Y F R HR).
      * exact (psm_preserves_cauchy X Y F' R HR).
      * exact (HF R HR).
    + exact (HG (psm_map F' R) (psm_preserves_cauchy X Y F' R HR)).
  - intros W X Y Z F G H R _. simpl. apply ps_equiv_refl.
  - intros X Y F R _. simpl. apply ps_equiv_refl.
  - intros X Y F R _. simpl. apply ps_equiv_refl.
Defined.

(** Concrete process spaces: unit_ps, Q_ps (RealProcess), and prod_ps X Y. *)
Definition unit_ps : ProcSpace.
Proof.
  refine (mkProcSpace unit (fun _ _ => 0) _ _ _ _); intros; lra.
Defined.

Definition Q_ps : ProcSpace.
Proof.
  refine (mkProcSpace Q (fun a b => Qabs (a - b)) _ _ _ _).
  - intros x y. apply Qabs_nonneg.
  - intro x. assert (H0 : x - x == 0) by ring. rewrite H0.
    rewrite Qabs_pos; lra.
  - intros x y. exact (Qabs_dist_sym x y).
  - intros x y z. exact (Qabs_dist_triangle x y z).
Defined.

Definition prod_ps (X Y : ProcSpace) : ProcSpace.
Proof.
  refine (mkProcSpace (ps_stage X * ps_stage Y)
    (fun p q => ps_dist X (fst p) (fst q) + ps_dist Y (snd p) (snd q))
    _ _ _ _).
  - intros p q.
    pose proof (ps_dist_nonneg X (fst p) (fst q)).
    pose proof (ps_dist_nonneg Y (snd p) (snd q)). lra.
  - intro p. rewrite (ps_dist_self X (fst p)), (ps_dist_self Y (snd p)). lra.
  - intros p q. rewrite (ps_dist_sym X (fst p) (fst q)),
                        (ps_dist_sym Y (snd p) (snd q)). lra.
  - intros p q r.
    pose proof (ps_dist_tri X (fst p) (fst q) (fst r)).
    pose proof (ps_dist_tri Y (snd p) (snd q) (snd r)). lra.
Defined.

(** Q_ps matches ProcessCore.is_Cauchy and ProcessCore.process_equiv. *)
Lemma Q_ps_cauchy_iff : forall R : RealProcess,
  is_ps_cauchy Q_ps R <-> is_Cauchy R.
Proof. intro R. split; intro H; exact H. Qed.

(** ★ Closing XIV-P5: Genuine Cauchy condition on pair processes nat -> Q * Q
    holds IF AND ONLY IF both projections are is_Cauchy! *)
Theorem pair_process_cauchy_iff_components : forall P : nat -> Q * Q,
  is_ps_cauchy (prod_ps Q_ps Q_ps) P <->
  (is_Cauchy (process_fst P) /\ is_Cauchy (process_snd P)).
Proof.
  intro P. split.
  - intro HP. split; intros eps Heps; destruct (HP eps Heps) as [N HN];
      exists N; intros m n Hm Hn; specialize (HN m n Hm Hn);
      cbv [prod_ps Q_ps ps_dist ps_stage process_fst process_snd] in HN |- *.
    + pose proof (Qabs_nonneg (snd (P m) - snd (P n))). lra.
    + pose proof (Qabs_nonneg (fst (P m) - fst (P n))). lra.
  - intros [H1 H2] eps Heps.
    assert (Heps2 : 0 < eps * (1#2)) by lra.
    destruct (H1 (eps * (1#2)) Heps2) as [N1 HN1].
    destruct (H2 (eps * (1#2)) Heps2) as [N2 HN2].
    exists (Nat.max N1 N2). intros m n Hm Hn.
    assert (A : Qabs (process_fst P m - process_fst P n) < eps * (1#2))
      by (apply HN1; lia).
    assert (B : Qabs (process_snd P m - process_snd P n) < eps * (1#2))
      by (apply HN2; lia).
    cbv [prod_ps Q_ps ps_dist ps_stage process_fst process_snd] in A, B |- *.
    lra.
Qed.

(** unit_ps is terminal and prod_ps X Y is the categorical binary product in ProcSpaceCat. *)
Lemma proc_space_unit_terminal : is_terminal ProcSpaceCat unit_ps.
Proof.
  intro X.
  refine (ex_intro _
    (mkProcSpaceMor X unit_ps (fun _ _ => tt)
      (fun _ _ eps Heps => ex_intro _ 0%nat (fun _ _ _ _ => Heps))
      (fun _ _ _ _ _ eps Heps => ex_intro _ 0%nat (fun _ _ => Heps)))
    _).
  intros G R _ eps Heps. exists 0%nat. intros n _. simpl. exact Heps.
Qed.

Definition psm_fst (X Y : ProcSpace) : ProcSpaceMor (prod_ps X Y) X.
Proof.
  refine (mkProcSpaceMor (prod_ps X Y) X (fun P n => fst (P n)) _ _).
  - intros P HP eps Heps. destruct (HP eps Heps) as [N HN].
    exists N. intros m n Hm Hn. specialize (HN m n Hm Hn). simpl in HN.
    pose proof (ps_dist_nonneg Y (snd (P m)) (snd (P n))). lra.
  - intros P1 P2 _ _ Heq eps Heps. destruct (Heq eps Heps) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn). simpl in HN.
    pose proof (ps_dist_nonneg Y (snd (P1 n)) (snd (P2 n))). lra.
Defined.

Definition psm_snd (X Y : ProcSpace) : ProcSpaceMor (prod_ps X Y) Y.
Proof.
  refine (mkProcSpaceMor (prod_ps X Y) Y (fun P n => snd (P n)) _ _).
  - intros P HP eps Heps. destruct (HP eps Heps) as [N HN].
    exists N. intros m n Hm Hn. specialize (HN m n Hm Hn). simpl in HN.
    pose proof (ps_dist_nonneg X (fst (P m)) (fst (P n))). lra.
  - intros P1 P2 _ _ Heq eps Heps. destruct (Heq eps Heps) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn). simpl in HN.
    pose proof (ps_dist_nonneg X (fst (P1 n)) (fst (P2 n))). lra.
Defined.

Definition psm_pair (Z X Y : ProcSpace)
  (F : ProcSpaceMor Z X) (G : ProcSpaceMor Z Y) :
  ProcSpaceMor Z (prod_ps X Y).
Proof.
  refine (mkProcSpaceMor Z (prod_ps X Y)
    (fun R n => (psm_map F R n, psm_map G R n)) _ _).
  - intros R HR eps Heps.
    assert (Heps2 : 0 < eps * (1#2)) by lra.
    destruct (psm_preserves_cauchy Z X F R HR (eps * (1#2)) Heps2) as [N1 HN1].
    destruct (psm_preserves_cauchy Z Y G R HR (eps * (1#2)) Heps2) as [N2 HN2].
    exists (Nat.max N1 N2). intros m n Hm Hn. simpl.
    assert (A : ps_dist X (psm_map F R m) (psm_map F R n) < eps * (1#2))
      by (apply HN1; lia).
    assert (B : ps_dist Y (psm_map G R m) (psm_map G R n) < eps * (1#2))
      by (apply HN2; lia).
    lra.
  - intros R1 R2 HR1 HR2 Heq eps Heps.
    assert (Heps2 : 0 < eps * (1#2)) by lra.
    destruct (psm_respects_equiv Z X F R1 R2 HR1 HR2 Heq (eps * (1#2)) Heps2) as [N1 HN1].
    destruct (psm_respects_equiv Z Y G R1 R2 HR1 HR2 Heq (eps * (1#2)) Heps2) as [N2 HN2].
    exists (Nat.max N1 N2). intros n Hn. simpl.
    assert (A : ps_dist X (psm_map F R1 n) (psm_map F R2 n) < eps * (1#2))
      by (apply HN1; lia).
    assert (B : ps_dist Y (psm_map G R1 n) (psm_map G R2 n) < eps * (1#2))
      by (apply HN2; lia).
    lra.
Defined.

Theorem proc_space_has_binary_products : forall (X Y : ProcSpace),
  is_binary_product ProcSpaceCat X Y (prod_ps X Y)
    (psm_fst X Y) (psm_snd X Y).
Proof.
  intros X Y Z F G.
  exists (psm_pair Z X Y F G).
  split; [ intros R _; apply ps_equiv_refl | split; [ intros R _; apply ps_equiv_refl | ] ].
  intros M HM1 HM2 R HR eps Heps.
  assert (Heps2 : 0 < eps * (1#2)) by lra.
  destruct (HM1 R HR (eps * (1#2)) Heps2) as [N1 HN1].
  destruct (HM2 R HR (eps * (1#2)) Heps2) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn. simpl in *.
  assert (A : ps_dist X (fst (psm_map M R n)) (psm_map F R n) < eps * (1#2))
    by (apply HN1; lia).
  assert (B : ps_dist Y (snd (psm_map M R n)) (psm_map G R n) < eps * (1#2))
    by (apply HN2; lia).
  lra.
Qed.

(* ================================================================= *)
(*  PART II: CauchyProcessCat & categorical colimit of a chain       *)
(* ================================================================= *)

(** Individual Cauchy processes as objects of a category, with asymptotic
    order arrows R1 -> R2: eventually R1(n) <= R2(n) + eps for every eps > 0. *)
Definition CauchyObj : Type := { R : RealProcess | is_Cauchy R }.

Definition proc_le (R1 R2 : RealProcess) : Prop :=
  forall eps : Q, 0 < eps ->
    exists N : nat, forall n : nat, (N <= n)%nat -> R1 n <= R2 n + eps.

Lemma proc_le_refl : forall R : RealProcess, proc_le R R.
Proof.
  intros R eps Heps. exists 0%nat. intros n _. lra.
Qed.

Lemma proc_le_trans : forall R1 R2 R3 : RealProcess,
  proc_le R1 R2 -> proc_le R2 R3 -> proc_le R1 R3.
Proof.
  intros R1 R2 R3 H12 H23 eps Heps.
  assert (Heps2 : 0 < eps * (1#2)) by lra.
  destruct (H12 (eps * (1#2)) Heps2) as [N1 HN1].
  destruct (H23 (eps * (1#2)) Heps2) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  assert (A : R1 n <= R2 n + eps * (1#2)) by (apply HN1; lia).
  assert (B : R2 n <= R3 n + eps * (1#2)) by (apply HN2; lia).
  lra.
Qed.

Definition CauchyProcessCat : Category :=
  mkCategory
    CauchyObj
    (fun A B => proc_le (proj1_sig A) (proj1_sig B))
    (fun A B (_ _ : proc_le (proj1_sig A) (proj1_sig B)) =>
       proc_le (proj1_sig A) (proj1_sig B))
    (fun A => proc_le_refl (proj1_sig A))
    (fun A B C Hbc Hab => proc_le_trans (proj1_sig A) (proj1_sig B) (proj1_sig C) Hab Hbc)
    (fun _ _ f => f)
    (fun _ _ _ _ H => H)
    (fun _ _ _ _ _ H1 _ => H1)
    (fun A B C _ _ _ _ Hf Hg =>
       proc_le_trans (proj1_sig A) (proj1_sig B) (proj1_sig C) Hg Hf)
    (fun A B C D f g h =>
       proc_le_trans (proj1_sig A) (proj1_sig B) (proj1_sig D) f
         (proc_le_trans (proj1_sig B) (proj1_sig C) (proj1_sig D) g h))
    (fun _ _ f => f)
    (fun _ _ f => f).

(** Categorical isomorphism in CauchyProcessCat is literally process_equiv! *)
Theorem cauchy_cat_iso_iff_process_equiv :
  forall (A B : CauchyObj) (f : cat_mor CauchyProcessCat A B),
    is_iso CauchyProcessCat A B f <-> (proj1_sig A ~~ proj1_sig B).
Proof.
  intros [R1 HR1] [R2 HR2] H12. simpl in *. split.
  - intros [H21 _] eps Heps.
    assert (Heps2 : 0 < eps * (1#2)) by lra.
    destruct (H12 (eps * (1#2)) Heps2) as [N1 HN1].
    destruct (H21 (eps * (1#2)) Heps2) as [N2 HN2].
    exists (Nat.max N1 N2). intros n Hn.
    assert (A : R1 n <= R2 n + eps * (1#2)) by (apply HN1; lia).
    assert (B : R2 n <= R1 n + eps * (1#2)) by (apply HN2; lia).
    apply Qabs_case; intro Hsgn; lra.
  - intro Heq.
    assert (H21 : proc_le R2 R1).
    { intros eps Heps. destruct (Heq eps Heps) as [N HN].
      exists N. intros n Hn. specialize (HN n Hn).
      pose proof (Qle_Qabs (R2 n - R1 n)) as Habs.
      rewrite (Qabs_dist_sym (R2 n) (R1 n)) in Habs. lra. }
    exists H21. split; [ exact (proc_le_refl R1) | exact (proc_le_refl R2) ].
Qed.

(** A directed chain diagram in CauchyProcessCat: a sequence of Cauchy objects
    P_0 -> P_1 -> P_2 -> ... with transition morphisms between adjacent members. *)
Record DirectedProcessDiagram := mkDirectedDiagram {
  dpd_obj : nat -> CauchyObj;
  dpd_step : forall k : nat,
    cat_mor CauchyProcessCat (dpd_obj k) (dpd_obj (S k));
}.

(** A cocone over D with apex Q: legs iota_k : P_k -> Q such that
    iota_{k+1} . step_k == iota_k (which commutes automatically in CauchyProcessCat). *)
Record ProcessCocone (D : DirectedProcessDiagram) (Q : CauchyObj) := mkProcessCocone {
  pc_leg : forall k : nat, cat_mor CauchyProcessCat (dpd_obj D k) Q;
  pc_comm : forall k : nat,
    cat_mor_eq CauchyProcessCat (dpd_obj D k) Q
      (cat_comp CauchyProcessCat (dpd_obj D k) (dpd_obj D (S k)) Q
        (pc_leg (S k)) (dpd_step D k))
      (pc_leg k);
}.

(** Universal cocone (categorical colimit) of a directed process diagram D. *)
Definition is_directed_colimit (D : DirectedProcessDiagram)
  (L : CauchyObj) (colim_cocone : ProcessCocone D L) : Prop :=
  forall (Q : CauchyObj) (cc : ProcessCocone D Q),
    exists med : cat_mor CauchyProcessCat L Q,
      (forall k : nat,
        cat_mor_eq CauchyProcessCat (dpd_obj D k) Q
          (cat_comp CauchyProcessCat (dpd_obj D k) L Q med (pc_leg D L colim_cocone k))
          (pc_leg D Q cc k)) /\
      forall med' : cat_mor CauchyProcessCat L Q,
        cat_mor_eq CauchyProcessCat L Q med' med.

Definition raw_chain_of_diagram (D : DirectedProcessDiagram) : nat -> RealProcess :=
  fun k => proj1_sig (dpd_obj D k).

(** Stagewise monotone diagram: P_k(n) <= P_{k+1}(n) at all stages n. *)
Definition stagewise_monotone (chain : nat -> RealProcess) : Prop :=
  forall k n : nat, chain k n <= chain (S k) n.

Lemma stagewise_monotone_le : forall (chain : nat -> RealProcess),
  stagewise_monotone chain ->
  forall j k n : nat, (j <= k)%nat -> chain j n <= chain k n.
Proof.
  intros chain Hmono j k n Hjk.
  induction Hjk as [| k' Hjk' IH].
  - lra.
  - pose proof (Hmono k' n). lra.
Qed.

(** Every stagewise monotone family gives canonical transition arrows in CauchyProcessCat. *)
Lemma stagewise_monotone_gives_step : forall (chain : nat -> RealProcess),
  stagewise_monotone chain ->
  forall k : nat, proc_le (chain k) (chain (S k)).
Proof.
  intros chain Hmono k eps Heps.
  exists 0%nat. intros n _.
  pose proof (Hmono k n). lra.
Qed.

(** ★ Closing the horizon of Chapter 14.6 line 71:
    For any coherent, stagewise-monotone directed diagram D in CauchyProcessCat,
    chain_diagonal is a Cauchy object, forms a cocone over D, and satisfies the
    genuine categorical colimit universal property! *)
Definition diagonal_cauchy_obj (D : DirectedProcessDiagram)
  (Hcoh : coherent_chain (raw_chain_of_diagram D)) : CauchyObj :=
  exist _ (chain_diagonal (raw_chain_of_diagram D))
    (coherent_diagonal_cauchy (raw_chain_of_diagram D) Hcoh).

Lemma diagonal_cocone_leg : forall (D : DirectedProcessDiagram)
  (Hcoh : coherent_chain (raw_chain_of_diagram D))
  (Hmono : stagewise_monotone (raw_chain_of_diagram D))
  (k : nat),
  cat_mor CauchyProcessCat (dpd_obj D k) (diagonal_cauchy_obj D Hcoh).
Proof.
  intros D Hcoh Hmono k eps Heps.
  exists k. intros n Hkn. simpl. unfold chain_diagonal, raw_chain_of_diagram.
  pose proof (stagewise_monotone_le (raw_chain_of_diagram D) Hmono k n n Hkn) as Hle.
  unfold raw_chain_of_diagram in Hle. lra.
Qed.

Definition diagonal_cocone (D : DirectedProcessDiagram)
  (Hcoh : coherent_chain (raw_chain_of_diagram D))
  (Hmono : stagewise_monotone (raw_chain_of_diagram D)) :
  ProcessCocone D (diagonal_cauchy_obj D Hcoh) :=
  mkProcessCocone D (diagonal_cauchy_obj D Hcoh)
    (diagonal_cocone_leg D Hcoh Hmono)
    (fun k => diagonal_cocone_leg D Hcoh Hmono k).

Theorem coherent_monotone_diagonal_is_categorical_colimit :
  forall (D : DirectedProcessDiagram)
    (Hcoh : coherent_chain (raw_chain_of_diagram D))
    (Hmono : stagewise_monotone (raw_chain_of_diagram D)),
    is_directed_colimit D
      (diagonal_cauchy_obj D Hcoh)
      (diagonal_cocone D Hcoh Hmono).
Proof.
  intros D Hcoh Hmono [Q HQ] cc.
  assert (Hmed : proc_le (chain_diagonal (raw_chain_of_diagram D)) Q).
  { intros eps Heps.
    assert (Heps2 : 0 < eps * (1#2)) by lra.
    destruct (coherent_members_near_diagonal (raw_chain_of_diagram D) Hcoh
                (eps * (1#2)) Heps2) as [K HK].
    destruct (pc_leg D (exist _ Q HQ) cc K (eps * (1#2)) Heps2) as [N2 HN2].
    exists (Nat.max K N2). intros n Hn.
    assert (Hdist : Qabs (raw_chain_of_diagram D K n -
                          chain_diagonal (raw_chain_of_diagram D) n) < eps * (1#2))
      by (apply HK; lia).
    assert (Hleg : raw_chain_of_diagram D K n <= Q n + eps * (1#2))
      by (apply HN2; lia).
    pose proof (Qle_Qabs (chain_diagonal (raw_chain_of_diagram D) n -
                          raw_chain_of_diagram D K n)) as Habs.
    rewrite (Qabs_dist_sym (chain_diagonal (raw_chain_of_diagram D) n)
                           (raw_chain_of_diagram D K n)) in Habs.
    lra. }
  exists Hmed.
  split.
  - intro k. exact (pc_leg D (exist _ Q HQ) cc k).
  - intro med'. exact Hmed.
Qed.

(** Any two categorical colimits of the same diagram are process_equiv! *)
Theorem directed_colimit_unique_up_to_process_equiv :
  forall (D : DirectedProcessDiagram)
    (L1 L2 : CauchyObj)
    (cc1 : ProcessCocone D L1) (cc2 : ProcessCocone D L2),
    is_directed_colimit D L1 cc1 ->
    is_directed_colimit D L2 cc2 ->
    proj1_sig L1 ~~ proj1_sig L2.
Proof.
  intros D L1 L2 cc1 cc2 Hcol1 Hcol2.
  destruct (Hcol1 L2 cc2) as [m12 _].
  destruct (Hcol2 L1 cc1) as [m21 _].
  apply (proj1 (cauchy_cat_iso_iff_process_equiv L1 L2 m12)).
  exists m21. split;
    [ exact (proc_le_refl (proj1_sig L1))
    | exact (proc_le_refl (proj1_sig L2)) ].
Qed.

(* ================================================================= *)
(*  PART III: Full non-abelian S3 symmetry of err_uniform 3 in ERRCat *)
(* ================================================================= *)

(** General characterization: an arrow on err_uniform n is an isomorphism in
    ERRCat iff it has a bounded two-sided inverse on {0, ..., n - 1}. *)
Theorem uniform_iso_iff_bounded_bijection :
  forall (n : nat) (f : ERRArrow (err_uniform n) (err_uniform n)),
    is_iso ERRCat (err_uniform n) (err_uniform n) f <->
    exists g : nat -> nat,
      (forall i, (i < n)%nat -> (g i < n)%nat) /\
      (forall i, (i < n)%nat -> g (ar_map f i) = i) /\
      (forall i, (i < n)%nat -> ar_map f (g i) = i).
Proof.
  intros n f. split.
  - intros [g_arr [Hgf Hfg]].
    exists (ar_map g_arr).
    split; [ exact (ar_bounded g_arr) | split; [ exact Hgf | exact Hfg ] ].
  - intros [g [Hb [Hgf Hfg]]].
    assert (Hg_role : forall i, (i < eo_size (err_uniform n))%nat ->
      eo_role (err_uniform n) (g i) = eo_role (err_uniform n) i)
      by (intros; reflexivity).
    assert (Hg_rule : forall i j,
      (i < eo_size (err_uniform n))%nat -> (j < eo_size (err_uniform n))%nat ->
      eo_rule (err_uniform n) i j = true ->
      eo_rule (err_uniform n) (g i) (g j) = true)
      by (intros; reflexivity).
    exists (mkERRArrow (err_uniform n) (err_uniform n) g Hb Hg_role Hg_rule).
    split; [ exact Hgf | exact Hfg ].
Qed.

(** Every isomorphism of err_uniform n is injective on {0, ..., n - 1}. *)
Lemma uniform_iso_injective :
  forall (n : nat) (f : ERRArrow (err_uniform n) (err_uniform n)),
    is_iso ERRCat (err_uniform n) (err_uniform n) f ->
    forall i j : nat, (i < n)%nat -> (j < n)%nat ->
      ar_map f i = ar_map f j -> i = j.
Proof.
  intros n f [g [Hgf _]] i j Hi Hj Heq.
  pose proof (Hgf i Hi) as Ei.
  pose proof (Hgf j Hj) as Ej.
  simpl in Ei, Ej.
  rewrite <- Ei, <- Ej.
  f_equal. exact Heq.
Qed.

(** Construct all 6 automorphisms of err_uniform 3 = S3! *)
Definition mk_u3_arrow (m0 m1 m2 : nat)
  (H0 : (m0 < 3)%nat) (H1 : (m1 < 3)%nat) (H2 : (m2 < 3)%nat) :
  ERRArrow (err_uniform 3) (err_uniform 3).
Proof.
  refine (mkERRArrow (err_uniform 3) (err_uniform 3)
    (fun i => match i with 0%nat => m0 | 1%nat => m1 | 2%nat => m2 | _ => i end)
    _ _ _).
  - intros [| [| [| i]]] Hi; simpl in *; lia.
  - intros i Hi. reflexivity.
  - intros i j Hi Hj _. reflexivity.
Defined.

Local Lemma lt03 : (0 < 3)%nat. Proof. lia. Qed.
Local Lemma lt13 : (1 < 3)%nat. Proof. lia. Qed.
Local Lemma lt23 : (2 < 3)%nat. Proof. lia. Qed.

Definition s3_id       := mk_u3_arrow 0 1 2 lt03 lt13 lt23.
Definition s3_swap01   := mk_u3_arrow 1 0 2 lt13 lt03 lt23.
Definition s3_swap12   := mk_u3_arrow 0 2 1 lt03 lt23 lt13.
Definition s3_swap02   := mk_u3_arrow 2 1 0 lt23 lt13 lt03.
Definition s3_cycle012 := mk_u3_arrow 1 2 0 lt13 lt23 lt03.
Definition s3_cycle021 := mk_u3_arrow 2 0 1 lt23 lt03 lt13.

(** All 6 elements of S3 are isomorphisms of err_uniform 3 in ERRCat. *)
Theorem s3_all_six_are_isos :
  is_iso ERRCat (err_uniform 3) (err_uniform 3) s3_id /\
  is_iso ERRCat (err_uniform 3) (err_uniform 3) s3_swap01 /\
  is_iso ERRCat (err_uniform 3) (err_uniform 3) s3_swap12 /\
  is_iso ERRCat (err_uniform 3) (err_uniform 3) s3_swap02 /\
  is_iso ERRCat (err_uniform 3) (err_uniform 3) s3_cycle012 /\
  is_iso ERRCat (err_uniform 3) (err_uniform 3) s3_cycle021.
Proof.
  split; [ exists s3_id | split; [ exists s3_swap01 | split; [ exists s3_swap12
        | split; [ exists s3_swap02 | split; [ exists s3_cycle021 | exists s3_cycle012 ] ] ] ] ];
    (split; intros [| [| [| i]]] Hi; simpl in *; try reflexivity; lia).
Qed.

(** The adjacent transpositions generate the 3-cycles and DO NOT COMMUTE:
    Aut(err_uniform 3) is non-abelian! *)
Theorem err_uniform_3_aut_nonabelian :
  arrow_eq (arrow_comp s3_swap01 s3_swap12) s3_cycle012 /\
  arrow_eq (arrow_comp s3_swap12 s3_swap01) s3_cycle021 /\
  ~ arrow_eq (arrow_comp s3_swap01 s3_swap12)
             (arrow_comp s3_swap12 s3_swap01).
Proof.
  split; [ | split ].
  - intros [| [| [| i]]] Hi; simpl in *; try reflexivity; lia.
  - intros [| [| [| i]]] Hi; simpl in *; try reflexivity; lia.
  - intro H. specialize (H 0%nat lt03). simpl in H. discriminate H.
Qed.

(** ★ Exhaustive classification: EVERY automorphism of err_uniform 3 in ERRCat
    is arrow_eq to one of the 6 permutations of S3!
    Contrast err_ternary (size 3, 3 distinct roles): |Aut(err_ternary)| = 1,
    versus err_uniform 3 (size 3, 1 shared role): |Aut(err_uniform 3)| = 6. *)
Theorem err_uniform_3_aut_exactly_six :
  forall f : ERRArrow (err_uniform 3) (err_uniform 3),
    is_iso ERRCat (err_uniform 3) (err_uniform 3) f ->
    arrow_eq f s3_id \/
    arrow_eq f s3_swap01 \/
    arrow_eq f s3_swap12 \/
    arrow_eq f s3_swap02 \/
    arrow_eq f s3_cycle012 \/
    arrow_eq f s3_cycle021.
Proof.
  intros f Hiso.
  pose proof (uniform_iso_injective 3 f Hiso) as Hinj.
  pose proof (ar_bounded f 0%nat lt03) as B0.
  pose proof (ar_bounded f 1%nat lt13) as B1.
  pose proof (ar_bounded f 2%nat lt23) as B2.
  simpl in B0, B1, B2.
  assert (N01 : ar_map f 0%nat <> ar_map f 1%nat)
    by (intro E; specialize (Hinj 0%nat 1%nat lt03 lt13 E); lia).
  assert (N02 : ar_map f 0%nat <> ar_map f 2%nat)
    by (intro E; specialize (Hinj 0%nat 2%nat lt03 lt23 E); lia).
  assert (N12 : ar_map f 1%nat <> ar_map f 2%nat)
    by (intro E; specialize (Hinj 1%nat 2%nat lt13 lt23 E); lia).
  destruct (ar_map f 0%nat) as [| [| [| y0]]] eqn:E0; try lia;
  destruct (ar_map f 1%nat) as [| [| [| y1]]] eqn:E1; try lia;
  destruct (ar_map f 2%nat) as [| [| [| y2]]] eqn:E2; try lia.
  - (* 0, 1, 2 -> s3_id *)
    left. intros [| [| [| i]]] Hi; simpl in *; try assumption; lia.
  - (* 0, 2, 1 -> s3_swap12 *)
    right; right; left. intros [| [| [| i]]] Hi; simpl in *; try assumption; lia.
  - (* 1, 0, 2 -> s3_swap01 *)
    right; left. intros [| [| [| i]]] Hi; simpl in *; try assumption; lia.
  - (* 1, 2, 0 -> s3_cycle012 *)
    right; right; right; right; left.
    intros [| [| [| i]]] Hi; simpl in *; try assumption; lia.
  - (* 2, 0, 1 -> s3_cycle021 *)
    right; right; right; right; right.
    intros [| [| [| i]]] Hi; simpl in *; try assumption; lia.
  - (* 2, 1, 0 -> s3_swap02 *)
    right; right; right; left.
    intros [| [| [| i]]] Hi; simpl in *; try assumption; lia.
Qed.

(** The 6 automorphisms of err_uniform 3 are pairwise distinct under arrow_eq. *)
Theorem s3_six_pairwise_distinct :
  ~ arrow_eq s3_id s3_swap01 /\
  ~ arrow_eq s3_id s3_swap12 /\
  ~ arrow_eq s3_id s3_swap02 /\
  ~ arrow_eq s3_id s3_cycle012 /\
  ~ arrow_eq s3_id s3_cycle021 /\
  ~ arrow_eq s3_swap01 s3_swap12 /\
  ~ arrow_eq s3_swap01 s3_swap02 /\
  ~ arrow_eq s3_swap01 s3_cycle012 /\
  ~ arrow_eq s3_swap01 s3_cycle021 /\
  ~ arrow_eq s3_swap12 s3_swap02 /\
  ~ arrow_eq s3_swap12 s3_cycle012 /\
  ~ arrow_eq s3_swap12 s3_cycle021 /\
  ~ arrow_eq s3_swap02 s3_cycle012 /\
  ~ arrow_eq s3_swap02 s3_cycle021 /\
  ~ arrow_eq s3_cycle012 s3_cycle021.
Proof.
  repeat split; intro H;
    pose proof (H 0%nat lt03) as H0;
    pose proof (H 1%nat lt13) as H1;
    simpl in H0, H1;
    (discriminate H0 || discriminate H1).
Qed.

(* ================================================================= *)
(*  PART IV: Functorial embedding of finite unlabeled sets -> ERRCat *)
(* ================================================================= *)

(** Finite ordinals {0, ..., n - 1} with bounded maps form a Category FinOrdCat,
    and n |-> err_uniform n is a FULL and FAITHFUL Functor FinOrdCat -> ERRCat! *)
Record FinOrdMor (m n : nat) := mkFinOrdMor {
  fom_map : nat -> nat;
  fom_bounded : forall i : nat, (i < m)%nat -> (fom_map i < n)%nat;
}.

Definition fom_eq (m n : nat) (f g : FinOrdMor m n) : Prop :=
  forall i : nat, (i < m)%nat -> fom_map m n f i = fom_map m n g i.

Definition FinOrdCat : Category.
Proof.
  refine (mkCategory nat FinOrdMor fom_eq
    (fun n => mkFinOrdMor n n (fun i => i) (fun i Hi => Hi))
    (fun a b c g f =>
      mkFinOrdMor a c (fun i => fom_map b c g (fom_map a b f i))
        (fun i Hi => fom_bounded b c g _ (fom_bounded a b f i Hi)))
    _ _ _ _ _ _ _).
  - intros a b f i _. reflexivity.
  - intros a b f g H i Hi. symmetry. exact (H i Hi).
  - intros a b f g h H1 H2 i Hi. rewrite (H1 i Hi). exact (H2 i Hi).
  - intros a b c g g' f f' Hg Hf i Hi. simpl.
    rewrite (Hf i Hi). apply Hg. exact (fom_bounded a b f' i Hi).
  - intros a b c d f g h i _. reflexivity.
  - intros a b f i _. reflexivity.
  - intros a b f i _. reflexivity.
Defined.

Definition UniformERRFunctor : Functor FinOrdCat ERRCat.
Proof.
  refine (mkFunctor FinOrdCat ERRCat
    err_uniform
    (fun m n f =>
      mkERRArrow (err_uniform m) (err_uniform n)
        (fom_map m n f)
        (fom_bounded m n f)
        (fun _ _ => eq_refl)
        (fun _ _ _ _ _ => eq_refl))
    _ _ _).
  - intros a b f g H i Hi. exact (H i Hi).
  - intros a i _. reflexivity.
  - intros a b c f g i _. reflexivity.
Defined.

Theorem uniform_err_functor_full_and_faithful :
  is_full FinOrdCat ERRCat UniformERRFunctor /\
  is_faithful FinOrdCat ERRCat UniformERRFunctor.
Proof.
  split.
  - intros m n h.
    exists (mkFinOrdMor m n (ar_map h) (ar_bounded h)).
    intros i _. reflexivity.
  - intros m n f g H i Hi. exact (H i Hi).
Qed.

(* ================================================================= *)
(*  PART V: Summary synthesis                                        *)
(* ================================================================= *)

Theorem process_and_err_synthesis :
  (* (1) ProcSpaceCat has terminal object and binary products *)
  is_terminal ProcSpaceCat unit_ps /\
  (forall X Y : ProcSpace,
     is_binary_product ProcSpaceCat X Y (prod_ps X Y) (psm_fst X Y) (psm_snd X Y)) /\
  (* (2) Coherent monotone directed chains in CauchyProcessCat have
         chain_diagonal as categorical colimit *)
  (forall (D : DirectedProcessDiagram)
     (Hcoh : coherent_chain (raw_chain_of_diagram D))
     (Hmono : stagewise_monotone (raw_chain_of_diagram D)),
     is_directed_colimit D (diagonal_cauchy_obj D Hcoh)
       (diagonal_cocone D Hcoh Hmono)) /\
  (* (3) Role symmetry contrast at size 3: err_ternary is rigid (1 auto),
         while err_uniform 3 has full non-abelian S3 symmetry (6 autos) *)
  (~ arrow_eq (arrow_comp s3_swap01 s3_swap12)
              (arrow_comp s3_swap12 s3_swap01)) /\
  (forall f : ERRArrow (err_uniform 3) (err_uniform 3),
     is_iso ERRCat (err_uniform 3) (err_uniform 3) f ->
     arrow_eq f s3_id \/ arrow_eq f s3_swap01 \/ arrow_eq f s3_swap12 \/
     arrow_eq f s3_swap02 \/ arrow_eq f s3_cycle012 \/ arrow_eq f s3_cycle021).
Proof.
  split; [ exact proc_space_unit_terminal | split; [ exact proc_space_has_binary_products
        | split; [ exact coherent_monotone_diagonal_is_categorical_colimit | split ] ] ].
  - exact (proj2 (proj2 err_uniform_3_aut_nonabelian)).
  - exact err_uniform_3_aut_exactly_six.
Qed.
