(** * HuffmanOptimalityAndShannonKolmogorov.v — Optimal Prefix Coding, Shannon Within
      One Bit, Quantitative Shannon–Kolmogorov Bridge, and Best-K Walsh Compression

    Closes the remaining information-theoretic and algorithmic-compression horizons
    of Part XVII (Report 44, lines 135-136; CodeTreeLimit.v line 10; VerifiedHuffman.v
    line 17; ProcessWalshReconstruction.v line 38; and XVII-П2 CompressionIsPhysics.v (removed on 2027-01-01)):
      (1) Constructive Kraft tightening & tree realization: any non-empty count list
          admits an explicit prefix-free CodeTree whose record length lies strictly
          within 1 bit per symbol of true Shannon entropy (both in whole numbers
          N^N <= 2^L * prod c_i^{c_i} < 2^N * N^N and in the rational-stage Shannon
          process H(p) <= L/N < H(p) + 1);
      (2) Constructive greedy Huffman tree builder & global optimality: minimizes
          weighted code length sum_i w(s_i) * depth(s_i) over ALL full binary prefix
          CodeTrees representing the alphabet, and therefore also lies within 1 bit
          of Shannon entropy;
      (3) Quantitative Shannon <-> Kolmogorov expected complexity bridge on m-fold
          i.i.d. rational distributions p^{otimes m}: prefix-free Kraft inequality on
          binary string families, self-delimiting binary wrapper for arbitrary
          functional descriptions (DescriptionLength.v), lower bound
          E[K_D(x)] >= m * H(p) - (2 * bitlen(B) + 2) for any functional decoder D,
          and block-code upper bound E[K_D(x)] < m * H(p) + 1 + c_hdr;
      (4) True-free Parseval–Born spectral compression & best-K-term non-linear Walsh
          approximation: exact mode-mask Parseval energy split, optimal top-K mode
          selection over all masks of size <= K, and a True-free VerifiedCPBridge.

    ============ E/R/R decomposition ============
      Elements: symbol count lists cs, binary prefix trees CodeTree, binary description
                strings list bool, and rational signals on N = 2^k points.
      Roles:    prefix code length role (leaf_sym_depths), optimal greedy merge role
                (huffman_tree), self-delimiting description role (self_delimit), and
                top-K spectral mask role (top_k_mask).
      Rules:    Kraft divisibility & tightening to equality; sibling exchange at maximum
                depth + super-symbol contraction; whole-number Gibbs product inequality;
                Sylvester–Walsh Plancherel orthogonality.
      P4:       all trees, descriptions, and spectral masks are constructed by explicit
                structural recursion over Q and nat; 0 axioms, 0 Defined, 0 True, 0 exact I.

    Scope:    the lower bounds (prefix_kolmogorov_expected_lower_whole and
              plain_kolmogorov_expected_lower_whole) are whole-number inequalities for
              ANY list of descriptions under a functional reading D and ANY weights;
              they hold in particular for shortest descriptions, but a description-
              length function K_D does not occur in the statements.  The upper bound
              (shannon_kolmogorov_block_rate_sandwich) is the rate of the block
              Huffman code plus a constant c_hdr per block: c_hdr is a parameter, and
              a decoder program of that size in the language of DescriptionLength.v
              is not constructed here.

    STATUS: 104 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat Arith ZArith QArith Qabs Lqa Lia List Bool Sorting.Permutation Setoid Morphisms.
From ToS Require Import stdlib.FiniteSums.
From ToS Require Import stdlib.compression.VerifiedHuffman.
From ToS Require Import stdlib.compression.CompressionLimit.
From ToS Require Import information.ShannonUniqueness.
From ToS Require Import information.LogarithmProcess.
From ToS Require Import information.EntropyUniqueness.
From ToS Require Import information.EntropyInequalities.
From ToS Require Import information.CodeTreeLimit.
From ToS Require Import cs.DescriptionLength.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessMCT.
From ToS Require Import process.ProcessFubiniGeneral.
From ToS Require Import process.ProcessCompactSpectral.
From ToS Require Import process.ProcessSelfAdjointSpectral.
From ToS Require Import process.ProcessL2CauchySchwarz.
From ToS Require Import process.ProcessL2BesselGeneral.
From ToS Require Import process.ProcessWalshHadamard.
From ToS Require Import process.ProcessOrthogonalWalsh.
From ToS Require Import process.ProcessFourierON.
From ToS Require Import process.ProcessFourierCompression.
From ToS Require Import process.ProcessWalshReconstruction.
Import ListNotations.

(* ===================================================================== *)
(*  1. Constructive Kraft Realization & Prefix Tree Within 1 Bit         *)
(* ===================================================================== *)

Local Open Scope nat_scope.

(** Collect (symbol, depth) pairs across all leaves of a CodeTree. *)
Fixpoint leaf_sym_depths (t : CodeTree) (d : nat) : list (nat * nat) :=
  match t with
  | CTLeaf s => [(s, d)]
  | CTNode l r => leaf_sym_depths l (S d) ++ leaf_sym_depths r (S d)
  end.

Definition leaf_syms (t : CodeTree) : list nat :=
  map fst (leaf_sym_depths t 0).

Lemma leaf_sym_depths_snd : forall t d,
  map snd (leaf_sym_depths t d) = leaf_depths t d.
Proof.
  induction t as [s | l IHl r IHr]; intro d; cbn [leaf_sym_depths leaf_depths].
  - reflexivity.
  - rewrite map_app, IHl, IHr. reflexivity.
Qed.

Lemma leaf_sym_depths_shift : forall t d,
  leaf_sym_depths t d = map (fun sd => (fst sd, d + snd sd)) (leaf_sym_depths t 0).
Proof.
  induction t as [s | l IHl r IHr]; intro d; cbn [leaf_sym_depths].
  - cbn. rewrite Nat.add_0_r. reflexivity.
  - rewrite (IHl (S d)), (IHr (S d)), (IHl 1), (IHr 1).
    rewrite map_app, !map_map.
    f_equal; apply map_ext; intros [x y]; cbn; f_equal; lia.
Qed.

Lemma leaf_syms_nonempty : forall t, leaf_syms t <> [].
Proof.
  unfold leaf_syms. induction t as [s | l IHl r _]; cbn.
  - discriminate.
  - destruct (leaf_sym_depths l 1) eqn:E.
    + exfalso. apply IHl. rewrite (leaf_sym_depths_shift l 1) in E.
      destruct (leaf_sym_depths l 0); [ reflexivity | discriminate ].
    + discriminate.
Qed.

(** Insertion sort of (sym, depth) pairs in non-decreasing order of depth. *)
Fixpoint insert_sd (x : nat * nat) (l : list (nat * nat)) : list (nat * nat) :=
  match l with
  | [] => [x]
  | y :: ys => if snd x <=? snd y then x :: y :: ys else y :: insert_sd x ys
  end.

Fixpoint sort_sd (l : list (nat * nat)) : list (nat * nat) :=
  match l with
  | [] => []
  | x :: xs => insert_sd x (sort_sd xs)
  end.

Inductive SortedSD : list (nat * nat) -> Prop :=
  | ssd_nil : SortedSD []
  | ssd_one : forall x, SortedSD [x]
  | ssd_cons : forall x y zs, snd x <= snd y -> SortedSD (y :: zs) -> SortedSD (x :: y :: zs).

Lemma insert_sd_perm : forall x l, Permutation (insert_sd x l) (x :: l).
Proof.
  intros x l. induction l as [| y ys IH]; cbn; [ apply Permutation_refl | ].
  destruct (snd x <=? snd y); [ apply Permutation_refl | ].
  eapply Permutation_trans; [ apply perm_skip, IH | apply perm_swap ].
Qed.

Lemma sort_sd_perm : forall l, Permutation (sort_sd l) l.
Proof.
  induction l as [| x xs IH]; cbn; [ apply Permutation_refl | ].
  eapply Permutation_trans; [ apply insert_sd_perm | apply perm_skip, IH ].
Qed.

Lemma insert_sd_sorted : forall x l, SortedSD l -> SortedSD (insert_sd x l).
Proof.
  intros x l H. induction H as [| y | y z zs Hyz Hsz IH]; cbn.
  - constructor.
  - destruct (snd x <=? snd y) eqn:E.
    + apply Nat.leb_le in E. constructor; [ exact E | constructor ].
    + apply Nat.leb_gt in E. constructor; [ lia | constructor ].
  - destruct (snd x <=? snd y) eqn:E1.
    + apply Nat.leb_le in E1. constructor; [ exact E1 | constructor; assumption ].
    + apply Nat.leb_gt in E1.
      cbn in IH. destruct (snd x <=? snd z) eqn:E2.
      * apply Nat.leb_le in E2. constructor; [ lia | exact IH ].
      * constructor; [ exact Hyz | exact IH ].
Qed.

Lemma sort_sd_sorted : forall l, SortedSD (sort_sd l).
Proof.
  induction l as [| x xs IH]; cbn; [ constructor | apply insert_sd_sorted; exact IH ].
Qed.

Lemma sorted_sd_head_le : forall x ys z,
  SortedSD (x :: ys) -> In z (x :: ys) -> snd x <= snd z.
Proof.
  intros x ys. revert x. induction ys as [| y ys IH]; intros x z Hs Hz.
  - destruct Hz as [<- | []]. lia.
  - inversion Hs; subst. destruct Hz as [<- | Hz]; [ lia | ].
    specialize (IH y z H3 Hz). lia.
Qed.

Lemma sorted_sd_tail : forall x ys, SortedSD (x :: ys) -> SortedSD ys.
Proof.
  intros x [| y ys] H; [ constructor | inversion H; assumption ].
Qed.

(** Integer Kraft weight at scale 2^M: sum_{(s, d)} 2^{M - d}. *)
Definition kraft_weight_sd (M : nat) (items : list (nat * nat)) : nat :=
  nsum (fun sd => 2 ^ (M - snd sd)) items.

Lemma kraft_weight_sd_nil : forall M, kraft_weight_sd M [] = 0.
Proof. reflexivity. Qed.

Lemma kraft_weight_sd_cons : forall M x xs,
  kraft_weight_sd M (x :: xs) = 2 ^ (M - snd x) + kraft_weight_sd M xs.
Proof. reflexivity. Qed.

Lemma pow2_pos_nat : forall n : nat, 0 < 2 ^ n.
Proof.
  induction n as [| n IH]; cbn; lia.
Qed.

Lemma pow2_dvd_diff : forall a b : nat,
  a <= b -> 2 ^ b = 2 ^ (b - a) * 2 ^ a.
Proof.
  intros a b Hab. rewrite <- Nat.pow_add_r. f_equal. lia.
Qed.

Lemma perm_nsum : forall {A : Type} (f : A -> nat) (l1 l2 : list A),
  Permutation l1 l2 -> nsum f l1 = nsum f l2.
Proof.
  intros A f l1 l2 H. induction H; try reflexivity; rewrite ?nsum_cons; lia.
Qed.

Lemma perm_nprod : forall {A : Type} (f : A -> nat) (l1 l2 : list A),
  Permutation l1 l2 -> nprod f l1 = nprod f l2.
Proof.
  intros A f l1 l2 H. induction H; try reflexivity; rewrite ?nprod_cons; nia.
Qed.

(** Split a sorted list of (sym, d) items with d >= 1 and Kraft weight >= 2^{M-1}
    into a left prefix and right suffix where the prefix has exact weight 2^{M-1}! *)
Fixpoint split_half_kraft (M' acc : nat) (items : list (nat * nat))
  : list (nat * nat) * list (nat * nat) :=
  match items with
  | [] => ([], [])
  | x :: xs =>
      if acc =? 2 ^ M' then ([], x :: xs)
      else
        let p := split_half_kraft M' (acc + 2 ^ (S M' - snd x)) xs in
        (x :: fst p, snd p)
  end.

Lemma split_half_kraft_spec :
  forall (items : list (nat * nat)) (M' acc : nat),
    SortedSD items ->
    (forall sd, In sd items -> 1 <= snd sd /\ snd sd <= S M') ->
    (forall sd, In sd items -> exists q, acc = q * 2 ^ (S M' - snd sd)) ->
    acc <= 2 ^ M' ->
    acc + kraft_weight_sd (S M') items = 2 ^ (S M') ->
    let (l1, l2) := split_half_kraft M' acc items in
      items = l1 ++ l2 /\
      acc + kraft_weight_sd (S M') l1 = 2 ^ M' /\
      kraft_weight_sd (S M') l2 = 2 ^ M'.
Proof.
  induction items as [| x xs IH]; intros M' acc Hsort Hbd Hdiv Hle Htot.
  - unfold kraft_weight_sd in Htot. cbn in Htot.
    pose proof (pow2_pos_nat M'). lia.
  - cbn [split_half_kraft].
    destruct (acc =? 2 ^ M') eqn:Eeq.
    + apply Nat.eqb_eq in Eeq.
      rewrite kraft_weight_sd_nil.
      split; [ reflexivity | ].
      change (2 ^ S M') with (2 * 2 ^ M') in Htot.
      lia.
    + apply Nat.eqb_neq in Eeq.
      assert (Hlt : acc < 2 ^ M') by lia.
      destruct (Hbd x (or_introl eq_refl)) as [Hx1 HxM].
      destruct (Hdiv x (or_introl eq_refl)) as [qx Hqx].
      set (u := 2 ^ (S M' - snd x)).
      assert (Hu_pos : 0 < u) by (unfold u; apply pow2_pos_nat).
      assert (H2M'_mul : 2 ^ M' = 2 ^ (snd x - 1) * u).
      { unfold u. replace M' with ((snd x - 1) + (S M' - snd x)) at 1 by lia.
        apply Nat.pow_add_r. }
      assert (Hacc_next_le : acc + u <= 2 ^ M').
      { rewrite Hqx, H2M'_mul in Hlt |- *.
        assert (qx < 2 ^ (snd x - 1)) by nia.
        replace (qx * u + u) with ((qx + 1) * u) by ring.
        nia. }
      assert (Hdiv_next : forall sd, In sd xs ->
                exists q, acc + u = q * 2 ^ (S M' - snd sd)).
      { intros sd Hsd.
        pose proof (sorted_sd_head_le x xs sd Hsort (or_intror Hsd)) as Hx_le.
        destruct (Hbd sd (or_intror Hsd)) as [Hsd1 HsdM].
        destruct (Hdiv sd (or_intror Hsd)) as [q1 Hq1].
        assert (Hu_mul : u = 2 ^ (snd sd - snd x) * 2 ^ (S M' - snd sd)).
        { unfold u. replace (S M' - snd x) with ((snd sd - snd x) + (S M' - snd sd)) by lia.
          apply Nat.pow_add_r. }
        exists (q1 + 2 ^ (snd sd - snd x)).
        rewrite Hq1, Hu_mul. ring. }
      assert (Htot_next : (acc + u) + kraft_weight_sd (S M') xs = 2 ^ S M').
      { rewrite kraft_weight_sd_cons in Htot. unfold u. lia. }
      specialize (IH M' (acc + u) (sorted_sd_tail x xs Hsort)
                     (fun sd H => Hbd sd (or_intror H))
                     Hdiv_next Hacc_next_le Htot_next).
      destruct (split_half_kraft M' (acc + u) xs) as [l1 l2].
      destruct IH as [Heq [Hw1 Hw2]].
      cbn [fst snd]. split; [ cbn; congruence | ].
      split; [ | exact Hw2 ].
      rewrite kraft_weight_sd_cons. unfold u in Hw1. lia.
Qed.

Lemma sorted_sd_app_l : forall l1 l2, SortedSD (l1 ++ l2) -> SortedSD l1.
Proof.
  induction l1 as [| x [| y ys] IH]; intros l2 H; cbn in *.
  - constructor.
  - constructor.
  - inversion H; subst. constructor; [ assumption | apply (IH l2); assumption ].
Qed.

Lemma sorted_sd_app_r : forall l1 l2, SortedSD (l1 ++ l2) -> SortedSD l2.
Proof.
  induction l1 as [| x xs IH]; intros l2 H; cbn in *; [ exact H | ].
  apply IH. exact (sorted_sd_tail x (xs ++ l2) H).
Qed.

Definition dec_depths (items : list (nat * nat)) : list (nat * nat) :=
  map (fun sd => (fst sd, snd sd - 1)) items.

Lemma dec_depths_sorted : forall items,
  SortedSD items ->
  (forall sd, In sd items -> 1 <= snd sd) ->
  SortedSD (dec_depths items).
Proof.
  intros items H. induction H as [| x | x y zs Hxy Hsz IH]; intro Hge1; cbn.
  - constructor.
  - constructor.
  - constructor.
    + cbn. pose proof (Hge1 x (or_introl eq_refl)).
      pose proof (Hge1 y (or_intror (or_introl eq_refl))). lia.
    + apply IH. intros sd Hsd. apply Hge1. right. exact Hsd.
Qed.

Lemma dec_depths_kraft : forall M' items,
  (forall sd, In sd items -> 1 <= snd sd /\ snd sd <= S M') ->
  kraft_weight_sd M' (dec_depths items) = kraft_weight_sd (S M') items.
Proof.
  intros M' items Hbd. unfold kraft_weight_sd, dec_depths, nsum.
  rewrite map_map. f_equal. apply map_ext_in. intros [s d] Hsd. cbn.
  destruct (Hbd (s, d) Hsd) as [H1 H2]. cbn in H1, H2.
  replace (M' - (d - 1)) with (S M' - d) by lia. reflexivity.
Qed.

(** Constructive recursive Kraft tree builder: turns any sorted list of (sym, d)
    satisfying Kraft's equality sum 2^{M - d} = 2^M into an exact CodeTree! *)
Fixpoint build_kraft_tree (M : nat) (items : list (nat * nat)) : CodeTree :=
  match M with
  | O =>
      match items with
      | (s, _) :: _ => CTLeaf s
      | [] => CTLeaf 0
      end
  | S M' =>
      match items with
      | [] => CTLeaf 0
      | [(s, 0)] => CTLeaf s
      | _ =>
          let (l1, l2) := split_half_kraft M' 0 items in
          CTNode (build_kraft_tree M' (dec_depths l1))
                 (build_kraft_tree M' (dec_depths l2))
      end
  end.

Theorem build_kraft_tree_exact :
  forall (M : nat) (items : list (nat * nat)),
    SortedSD items ->
    (forall sd, In sd items -> snd sd <= M) ->
    kraft_weight_sd M items = 2 ^ M ->
    leaf_sym_depths (build_kraft_tree M items) 0 = items.
Proof.
  induction M as [| M' IH]; intros items Hsort Hbd Hw.
  - destruct items as [| [s d] [| [s2 d2] rest]].
    + unfold kraft_weight_sd in Hw. cbn in Hw. lia.
    + pose proof (Hbd (s, d) (or_introl eq_refl)) as Hd. cbn in Hd.
      assert (d = 0) by lia. subst d. reflexivity.
    + unfold kraft_weight_sd in Hw. cbn in Hw. lia.
  - destruct items as [| [s1 d1] rest].
    + rewrite kraft_weight_sd_nil in Hw.
      pose proof (pow2_pos_nat (S M')). lia.
    + destruct (Nat.eq_dec d1 0) as [Hd0 | Hdpos].
      * subst d1.
        destruct rest as [| [s2 d2] rest'].
        -- reflexivity.
        -- exfalso. rewrite !kraft_weight_sd_cons in Hw. cbn [snd] in Hw.
           replace (S M' - 0) with (S M') in Hw by lia.
           pose proof (pow2_pos_nat (S M' - d2)). lia.
      * assert (Hge1 : forall sd, In sd ((s1, d1) :: rest) -> 1 <= snd sd /\ snd sd <= S M').
        { intros sd Hsd. split; [ | apply Hbd; exact Hsd ].
          pose proof (sorted_sd_head_le (s1, d1) rest sd Hsort Hsd) as Hle.
          cbn in Hle. lia. }
        pose proof (split_half_kraft_spec ((s1, d1) :: rest) M' 0 Hsort Hge1
                      (fun sd _ => ex_intro _ 0 eq_refl)
                      (Nat.le_0_l _) Hw) as Hsplit.
        cbn [build_kraft_tree].
        destruct d1 as [| d1']; [ congruence | ].
        assert (Hrun :
          (if match rest with [] => false | _ => false end then CTLeaf s1
           else let (l1, l2) := split_half_kraft M' 0 ((s1, S d1') :: rest) in
                CTNode (build_kraft_tree M' (dec_depths l1))
                       (build_kraft_tree M' (dec_depths l2)))
          =
          let (l1, l2) := split_half_kraft M' 0 ((s1, S d1') :: rest) in
          CTNode (build_kraft_tree M' (dec_depths l1))
                 (build_kraft_tree M' (dec_depths l2))) by (destruct rest; reflexivity).
        destruct rest as [| r0 rs];
        destruct (split_half_kraft M' 0 _) as [l1 l2];
        destruct Hsplit as [Heq [Hw1 Hw2]]; cbn [Nat.add] in Hw1.
        -- (* singleton [(s1, S d1')] has weight 2^{M' - d1'} <= 2^{M'} < 2^{S M'}, impossible! *)
           exfalso. rewrite kraft_weight_sd_cons, kraft_weight_sd_nil in Hw. cbn [snd] in Hw.
           replace (S M' - S d1') with (M' - d1') in Hw by lia.
           assert (2 ^ (M' - d1') <= 2 ^ M') by (apply Nat.pow_le_mono_r; lia).
           pose proof (pow2_pos_nat M'). change (2 ^ S M') with (2 * 2 ^ M') in Hw. lia.
        -- cbn [leaf_sym_depths].
           rewrite (leaf_sym_depths_shift (build_kraft_tree M' (dec_depths l1)) 1),
                   (leaf_sym_depths_shift (build_kraft_tree M' (dec_depths l2)) 1).
           assert (Hsort_all : SortedSD (l1 ++ l2)) by (rewrite <- Heq; exact Hsort).
           assert (Hge_l1 : forall sd, In sd l1 -> 1 <= snd sd /\ snd sd <= S M')
             by (intros sd H; apply Hge1; rewrite Heq; apply in_or_app; left; exact H).
           assert (Hge_l2 : forall sd, In sd l2 -> 1 <= snd sd /\ snd sd <= S M')
             by (intros sd H; apply Hge1; rewrite Heq; apply in_or_app; right; exact H).
           rewrite IH.
           ++ rewrite IH.
              ** rewrite <- map_app. unfold dec_depths. rewrite <- map_app, <- Heq, map_map.
                 transitivity (map (fun x => x) ((s1, S d1') :: r0 :: rs)); [ | apply map_id ].
                 apply map_ext_in. intros [sx dx] Hx.
                 destruct (Hge1 (sx, dx) Hx) as [Hdx1 _]. cbn in *. f_equal. lia.
              ** apply dec_depths_sorted; [ exact (sorted_sd_app_r l1 l2 Hsort_all) | intros sd H; apply (proj1 (Hge_l2 sd H)) ].
              ** intros sd Hsd. unfold dec_depths in Hsd. apply in_map_iff in Hsd.
                 destruct Hsd as [[sx dx] [<- Hx]]. destruct (Hge_l2 (sx, dx) Hx) as [A B]. cbn in *. lia.
              ** rewrite dec_depths_kraft by exact Hge_l2. exact Hw2.
           ++ apply dec_depths_sorted; [ exact (sorted_sd_app_l l1 l2 Hsort_all) | intros sd H; apply (proj1 (Hge_l1 sd H)) ].
           ++ intros sd Hsd. unfold dec_depths in Hsd. apply in_map_iff in Hsd.
              destruct Hsd as [[sx dx] [<- Hx]]. destruct (Hge_l1 (sx, dx) Hx) as [A B]. cbn in *. lia.
           ++ rewrite dec_depths_kraft by exact Hge_l1. exact Hw1.
Qed.

(** Tightening Kraft inequality <= 2^M to Kraft equality = 2^M by iteratively
    decrementing an entry of maximum depth! *)
Fixpoint max_depth_sd (items : list (nat * nat)) : nat :=
  match items with
  | [] => 0
  | x :: xs => Nat.max (snd x) (max_depth_sd xs)
  end.

Lemma max_depth_sd_ge : forall items sd,
  In sd items -> snd sd <= max_depth_sd items.
Proof.
  induction items as [| x xs IH]; intros sd H; [ destruct H | ].
  cbn [max_depth_sd]. destruct H as [<- | H]; [ lia | specialize (IH sd H); lia ].
Qed.

Lemma max_depth_sd_in : forall items,
  items <> [] -> exists sd, In sd items /\ snd sd = max_depth_sd items.
Proof.
  induction items as [| x xs IH]; intro Hne; [ congruence | ].
  destruct xs as [| y ys].
  - exists x. cbn. split; [ left; reflexivity | lia ].
  - destruct (IH ltac:(discriminate)) as [sd [Hsd Heq]].
    change (max_depth_sd (x :: y :: ys)) with (Nat.max (snd x) (max_depth_sd (y :: ys))).
    destruct (Nat.max_spec (snd x) (max_depth_sd (y :: ys))) as [[Hlt Hmax] | [Hge Hmax]].
    + exists sd. split; [ right; exact Hsd | lia ].
    + exists x. split; [ left; reflexivity | lia ].
Qed.

Fixpoint dec_first_at_depth (target : nat) (items : list (nat * nat)) : list (nat * nat) :=
  match items with
  | [] => []
  | (s, d) :: xs =>
      if d =? target then (s, d - 1) :: xs
      else (s, d) :: dec_first_at_depth target xs
  end.

Lemma dec_first_at_depth_props :
  forall M target items,
    1 <= target -> target <= M ->
    (forall sd, In sd items -> snd sd <= M) ->
    (exists s, In (s, target) items) ->
    Forall2 (fun a b => fst a = fst b /\ snd a <= snd b) (dec_first_at_depth target items) items /\
    (forall sd, In sd (dec_first_at_depth target items) -> snd sd <= M) /\
    kraft_weight_sd M (dec_first_at_depth target items) =
      kraft_weight_sd M items + 2 ^ (M - target).
Proof.
  intros M target items Ht1 HtM.
  induction items as [| [s d] xs IH]; intros Hbd [sw Hsw]; [ destruct Hsw | ].
  cbn [dec_first_at_depth].
  destruct (d =? target) eqn:E.
  - apply Nat.eqb_eq in E. subst d.
    split.
    + constructor; [ cbn; split; [ reflexivity | lia ] | ].
      clear -xs. induction xs as [| z zs IHz]; constructor; [ split; [ reflexivity | lia ] | exact IHz ].
    + split.
      * intros sd [<- | Hsd]; [ cbn; lia | apply Hbd; right; exact Hsd ].
      * rewrite !kraft_weight_sd_cons. cbn [snd].
        replace (M - (target - 1)) with (S (M - target)) by lia.
        cbn [Nat.pow]. lia.
  - apply Nat.eqb_neq in E.
    assert (Hex : exists sw', In (sw', target) xs).
    { destruct Hsw as [Heq | Hrest]; [ inversion Heq; congruence | exists sw; exact Hrest ]. }
    destruct (IH (fun sd H => Hbd sd (or_intror H)) Hex) as [Hf2 [Hbd' Hkw]].
    split.
    + constructor; [ cbn; split; [ reflexivity | lia ] | exact Hf2 ].
    + split.
      * intros sd [<- | Hsd]; [ apply Hbd; left; reflexivity | apply Hbd'; exact Hsd ].
      * rewrite !kraft_weight_sd_cons. cbn [snd]. lia.
Qed.

Lemma kraft_gap_at_max_depth :
  forall M items,
    items <> [] ->
    (forall sd, In sd items -> snd sd <= M) ->
    kraft_weight_sd M items < 2 ^ M ->
    1 <= max_depth_sd items /\
    kraft_weight_sd M items + 2 ^ (M - max_depth_sd items) <= 2 ^ M.
Proof.
  intros M items Hne Hbd Hlt.
  set (dmax := max_depth_sd items).
  destruct (max_depth_sd_in items Hne) as [[sm dm] [Hin Hdm]].
  cbn in Hdm. fold dmax in Hdm.
  assert (Hdmax_le : dmax <= M) by (rewrite <- Hdm; apply (Hbd (sm, dm) Hin)).
  assert (Hdmax_ge1 : 1 <= dmax).
  { destruct (Nat.eq_dec dmax 0) as [Hz | Hnz]; [ | lia ].
    exfalso. destruct items as [| [s0 d0] rest]; [ congruence | ].
    pose proof (max_depth_sd_ge ((s0, d0) :: rest) (s0, d0) (or_introl eq_refl)) as H0.
    change (snd (s0, d0)) with d0 in H0. fold dmax in H0. assert (d0 = 0) by lia. subst d0.
    rewrite kraft_weight_sd_cons in Hlt. cbn [snd] in Hlt.
    replace (M - 0) with M in Hlt by lia. lia. }
  split; [ exact Hdmax_ge1 | ].
  (* Every term 2^{M - snd sd} is a multiple of u := 2^{M - dmax}! *)
  set (u := 2 ^ (M - dmax)).
  assert (Hu_pos : 0 < u) by (unfold u; apply pow2_pos_nat).
  assert (Hsum_mul : exists q, kraft_weight_sd M items = q * u).
  { assert (Hsub : forall l, (forall sd, In sd l -> snd sd <= dmax) ->
              exists q, kraft_weight_sd M l = q * u).
    { induction l as [| [sx dx] ls IHl]; intro Hle_d.
      - exists 0. reflexivity.
      - destruct (IHl (fun sd H => Hle_d sd (or_intror H))) as [q1 Hq1].
        pose proof (Hle_d (sx, dx) (or_introl eq_refl)) as Hdx. cbn in Hdx.
        assert (Hterm : 2 ^ (M - dx) = 2 ^ (dmax - dx) * u).
        { unfold u. replace (M - dx) with ((dmax - dx) + (M - dmax)) by lia.
          apply Nat.pow_add_r. }
        exists (2 ^ (dmax - dx) + q1).
        rewrite kraft_weight_sd_cons. cbn [snd].
        rewrite Hterm, Hq1. ring. }
    apply Hsub. intros sd Hsd. apply max_depth_sd_ge. exact Hsd. }
  destruct Hsum_mul as [q Hq].
  assert (H2M_mul : 2 ^ M = 2 ^ dmax * u).
  { unfold u. replace M with (dmax + (M - dmax)) at 1 by lia. apply Nat.pow_add_r. }
  rewrite Hq, H2M_mul in Hlt |- *.
  assert (q < 2 ^ dmax) by nia.
  replace (q * u + u) with ((q + 1) * u) by ring.
  nia.
Qed.

Fixpoint tighten_kraft_loop (fuel M : nat) (items : list (nat * nat)) : list (nat * nat) :=
  match fuel with
  | O => items
  | S fuel' =>
      if kraft_weight_sd M items <? 2 ^ M then
        tighten_kraft_loop fuel' M (dec_first_at_depth (max_depth_sd items) items)
      else items
  end.

Definition tighten_kraft (M : nat) (items : list (nat * nat)) : list (nat * nat) :=
  tighten_kraft_loop (2 ^ M - kraft_weight_sd M items) M items.

Theorem tighten_kraft_exact :
  forall M items,
    items <> [] ->
    (forall sd, In sd items -> snd sd <= M) ->
    kraft_weight_sd M items <= 2 ^ M ->
    Forall2 (fun a b => fst a = fst b /\ snd a <= snd b) (tighten_kraft M items) items /\
    (forall sd, In sd (tighten_kraft M items) -> snd sd <= M) /\
    kraft_weight_sd M (tighten_kraft M items) = 2 ^ M.
Proof.
  intros M items Hne Hbd Hle.
  unfold tighten_kraft.
  remember (2 ^ M - kraft_weight_sd M items) as fuel eqn:Efuel.
  assert (Hfuel : 2 ^ M - kraft_weight_sd M items <= fuel) by lia.
  clear Efuel. revert items Hne Hbd Hle Hfuel.
  induction fuel as [| fuel' IH]; intros items Hne Hbd Hle Hfuel; cbn [tighten_kraft_loop].
  - assert (Heq : kraft_weight_sd M items = 2 ^ M) by lia.
    split.
    + clear. induction items as [| x xs IHx]; constructor; [ split; [ reflexivity | lia ] | exact IHx ].
    + split; [ exact Hbd | exact Heq ].
  - destruct (kraft_weight_sd M items <? 2 ^ M) eqn:Elt.
    + apply Nat.ltb_lt in Elt.
      destruct (kraft_gap_at_max_depth M items Hne Hbd Elt) as [Hd1 Hstep_le].
      destruct (max_depth_sd_in items Hne) as [[sm dm] [Hin Hdm]].
      cbn in Hdm.
      assert (HdM : max_depth_sd items <= M)
        by (rewrite <- Hdm; apply (Hbd (sm, dm) Hin)).
      assert (Hex : exists s, In (s, max_depth_sd items) items)
        by (exists sm; rewrite <- Hdm; exact Hin).
      destruct (dec_first_at_depth_props M (max_depth_sd items) items Hd1 HdM Hbd Hex)
        as [Hf2 [Hbd' Hkw']].
      assert (Hne' : dec_first_at_depth (max_depth_sd items) items <> []).
      { intro Hnil. rewrite Hnil in Hf2. inversion Hf2. congruence. }
      assert (Hpos_step : 0 < 2 ^ (M - max_depth_sd items)) by apply pow2_pos_nat.
      destruct (IH (dec_first_at_depth (max_depth_sd items) items) Hne' Hbd'
                   ltac:(lia) ltac:(lia)) as [Hf2_rec [Hbd_rec Hkw_rec]].
      split; [ | split; [ exact Hbd_rec | exact Hkw_rec ] ].
      set (out := tighten_kraft_loop fuel' M (dec_first_at_depth (max_depth_sd items) items)) in *.
      set (mid := dec_first_at_depth (max_depth_sd items) items) in *.
      clearbody out mid. clear -Hf2_rec Hf2.
      revert items Hf2.
      induction Hf2_rec as [| a b l1 l2 [Ha1 Ha2] _ IHf]; intros items Hf2.
      * inversion Hf2; subst; constructor.
      * inversion Hf2 as [| ? c ? l3 [Hb1 Hb2] Hrest]; subst.
        constructor; [ split; lia | exact (IHf l3 Hrest) ].
    + apply Nat.ltb_ge in Elt.
      assert (Heq : kraft_weight_sd M items = 2 ^ M) by lia.
      split.
      * clear. induction items as [| x xs IHx]; constructor; [ split; [ reflexivity | lia ] | exact IHx ].
      * split; [ exact Hbd | exact Heq ].
Qed.

(** Ceiling dyadic code length for positive count c in total N:
    least l <= N such that N <= 2^l * c! *)
Fixpoint ceil_dyadic_len_aux (fuel acc N c : nat) : nat :=
  if N <=? (2 ^ acc) * c then acc
  else match fuel with
       | O => acc
       | S fuel' => ceil_dyadic_len_aux fuel' (S acc) N c
       end.

Definition ceil_dyadic_len (N c : nat) : nat :=
  ceil_dyadic_len_aux N 0 N c.

Lemma pow2_gt_n : forall n : nat, n < 2 ^ n.
Proof.
  induction n as [| n IH]; cbn; lia.
Qed.

Lemma ceil_dyadic_len_spec : forall N c : nat,
  0 < c -> c <= N ->
  let l := ceil_dyadic_len N c in
    l <= N /\ N <= 2 ^ l * c /\ 2 ^ l * c < 2 * N.
Proof.
  intros N c Hc HcN. unfold ceil_dyadic_len.
  assert (Hgen : forall fuel acc,
    acc + fuel = N ->
    (forall k, k < acc -> 2 ^ k * c < N) ->
    let l := ceil_dyadic_len_aux fuel acc N c in
      l <= N /\ N <= 2 ^ l * c /\ 2 ^ l * c < 2 * N).
  { induction fuel as [| fuel' IH]; intros acc Hsum Hprev; cbn [ceil_dyadic_len_aux].
    - assert (acc = N) by lia. subst acc.
      pose proof (pow2_gt_n N) as Hgt.
      assert (HN_le : N <= 2 ^ N * c) by nia.
      destruct (N <=? 2 ^ N * c) eqn:E; [ | apply Nat.leb_gt in E; lia ].
      split; [ lia | split; [ exact HN_le | ] ].
      destruct N as [| N']; [ lia | ].
      pose proof (Hprev N' ltac:(lia)) as Hp.
      change (2 ^ S N') with (2 * 2 ^ N'). nia.
    - destruct (N <=? 2 ^ acc * c) eqn:E.
      + apply Nat.leb_le in E.
        split; [ lia | split; [ exact E | ] ].
        destruct acc as [| acc'].
        * cbn [Nat.pow] in E |- *. nia.
        * pose proof (Hprev acc' ltac:(lia)) as Hp.
          change (2 ^ S acc') with (2 * 2 ^ acc'). nia.
      + apply Nat.leb_gt in E.
        apply IH; [ lia | ].
        intros k Hk. destruct (Nat.eq_dec k acc) as [-> | Hne]; [ exact E | apply Hprev; lia ]. }
  apply Hgen; [ lia | intros k Hk; lia ].
Qed.

(** Given positive counts cs = [c_0; ...; c_{k-1}] (cs <> [], all c_i > 0),
    construct the explicit Shannon–Fano–Kraft CodeTree! *)
Definition indexed_counts (cs : list nat) : list (nat * nat) :=
  combine (seq 0 (length cs)) cs.

Definition initial_sf_items (cs : list nat) : list (nat * nat) :=
  let N := list_sum cs in
  map (fun ic => (fst ic, ceil_dyadic_len N (snd ic))) (indexed_counts cs).

Definition shannon_fano_items (cs : list nat) : list (nat * nat) :=
  sort_sd (tighten_kraft (list_sum cs) (initial_sf_items cs)).

Definition shannon_fano_tree (cs : list nat) : CodeTree :=
  build_kraft_tree (list_sum cs) (shannon_fano_items cs).

Lemma list_sum_map_le_in : forall {A : Type} (f g : A -> nat) (l : list A),
  (forall x, In x l -> f x <= g x) ->
  list_sum (map f l) <= list_sum (map g l).
Proof.
  intros A f g l. unfold list_sum. induction l as [| x xs IH]; intro H; cbn; [ lia | ].
  pose proof (H x (or_introl eq_refl)).
  pose proof (IH (fun y Hy => H y (or_intror Hy))). lia.
Qed.

Lemma map_snd_combine_seq : forall (cs : list nat) (start : nat),
  map snd (combine (seq start (length cs)) cs) = cs.
Proof.
  induction cs as [| c cs IH]; intro start; cbn; [ reflexivity | ].
  f_equal. apply IH.
Qed.

Lemma map_fst_combine_seq : forall (cs : list nat) (start : nat),
  map fst (combine (seq start (length cs)) cs) = seq start (length cs).
Proof.
  induction cs as [| c cs IH]; intro start; cbn; [ reflexivity | ].
  f_equal. apply IH.
Qed.

Lemma initial_sf_kraft_le : forall cs : list nat,
  counts cs ->
  let N := list_sum cs in
    (forall sd, In sd (initial_sf_items cs) -> snd sd <= N) /\
    kraft_weight_sd N (initial_sf_items cs) <= 2 ^ N.
Proof.
  intros cs [Hne Hpos] N.
  assert (HN_pos : 0 < N).
  { unfold N. destruct cs as [| c0 rest]; [ congruence | ].
    pose proof (Hpos c0 (or_introl eq_refl)). cbn. lia. }
  assert (Hc_le_N : forall c, In c cs -> c <= N).
  { intros c Hc. unfold N, list_sum. clear -Hc.
    induction cs as [| x xs IH]; [ destruct Hc | ].
    cbn. destruct Hc as [<- | Hc]; [ lia | specialize (IH Hc); lia ]. }
  assert (Hbd : forall sd, In sd (initial_sf_items cs) -> snd sd <= N).
  { intros sd Hsd. unfold initial_sf_items in Hsd. apply in_map_iff in Hsd.
    destruct Hsd as [[i c] [<- Hic]]. cbn [snd].
    assert (Hc_in : In c cs) by (unfold indexed_counts in Hic; eapply in_combine_r; exact Hic).
    pose proof (ceil_dyadic_len_spec N c (Hpos c Hc_in) (Hc_le_N c Hc_in)) as Hspec.
    cbn in Hspec. fold N in Hspec |- *. tauto. }
  split; [ exact Hbd | ].
  assert (Hmul : N * kraft_weight_sd N (initial_sf_items cs) <= 2 ^ N * N).
  { unfold kraft_weight_sd, initial_sf_items, indexed_counts.
    rewrite <- nsum_scale. unfold nsum. rewrite !map_map.
    transitivity (list_sum (map (fun ic => 2 ^ N * snd ic) (combine (seq 0 (length cs)) cs))).
    - apply list_sum_map_le_in. intros [i c] Hic. cbn [fst snd].
      assert (Hc_in : In c cs) by (eapply in_combine_r; exact Hic).
      pose proof (ceil_dyadic_len_spec N c (Hpos c Hc_in) (Hc_le_N c Hc_in)) as [HlN [HNle _]].
      fold N in HlN, HNle |- *.
      replace (2 ^ N) with (2 ^ (N - ceil_dyadic_len N c) * 2 ^ ceil_dyadic_len N c)
        by (rewrite <- Nat.pow_add_r; f_equal; lia).
      nia.
    - transitivity (2 ^ N * list_sum (map snd (combine (seq 0 (length cs)) cs))).
      + clear. unfold list_sum. induction (combine (seq 0 (length cs)) cs) as [| x xs IH]; cbn; lia.
      + rewrite map_snd_combine_seq. unfold N. lia. }
  nia.
Qed.

Lemma nth_indexed_counts_weight : forall cs i d,
  In (i, d) (initial_sf_items cs) ->
  i < length cs /\ d = ceil_dyadic_len (list_sum cs) (nth i cs 0).
Proof.
  intros cs i d H. unfold initial_sf_items, indexed_counts in H.
  apply in_map_iff in H. destruct H as [[idx c] [Heq Hic]].
  cbn in Heq. inversion Heq; subst idx d.
  assert (Hgen : forall l start, In (i, c) (combine (seq start (length l)) l) ->
            start <= i /\ i < start + length l /\ c = nth (i - start) l 0).
  { induction l as [| x xs IH]; intros start Hin; cbn in Hin; [ destruct Hin | ].
    destruct Hin as [H0 | Hrest].
    - inversion H0; subst. cbn. rewrite Nat.sub_diag. split; [ lia | split; [ lia | reflexivity ] ].
    - destruct (IH (S start) Hrest) as [A [B C]].
      split; [ lia | split; [ cbn; lia | ] ].
      replace (i - start) with (S (i - S start)) by lia. cbn. exact C. }
  destruct (Hgen cs 0 Hic) as [_ [Hlt Hnth]].
  rewrite Nat.sub_0_r in Hnth. subst c. auto.
Qed.

Lemma nprod_strict_lt : forall {A : Type} (f g : A -> nat) (l : list A),
  l <> [] ->
  (forall x, In x l -> 0 < f x /\ f x < g x) ->
  nprod f l < nprod g l.
Proof.
  intros A f g l. induction l as [| x xs IH]; intros Hne Hlt; [ congruence | ].
  destruct xs as [| y ys].
  - unfold nprod. cbn. destruct (Hlt x (or_introl eq_refl)). lia.
  - rewrite (nprod_cons f x), (nprod_cons g x).
    destruct (Hlt x (or_introl eq_refl)) as [Hx0 Hx].
    pose proof (IH ltac:(discriminate) (fun z Hz => Hlt z (or_intror Hz))) as Hrec.
    assert (0 < nprod f (y :: ys)).
    { apply nprod_pos. intros z Hz. apply (proj1 (Hlt z (or_intror Hz))). }
    nia.
Qed.

(** Ordered counts matching the leaves of a CodeTree t via nth into cs. *)
Definition tree_counts (cs : list nat) (t : CodeTree) : list nat :=
  map (fun s => nth s cs 0) (leaf_syms t).

Lemma perm_nth_seq : forall (cs : list nat) (syms : list nat),
  Permutation syms (seq 0 (length cs)) ->
  Permutation (map (fun s => nth s cs 0) syms) cs.
Proof.
  intros cs syms Hperm.
  eapply Permutation_trans; [ apply Permutation_map; exact Hperm | ].
  assert (Hseq : forall l start pfx,
            length pfx = start ->
            map (fun s => nth s (pfx ++ l) 0) (seq start (length l)) = l).
  { induction l as [| x xs IH]; intros start pfx Hlen; cbn; [ reflexivity | ].
    rewrite app_nth2 by lia. replace (start - length pfx) with 0 by lia. cbn.
    f_equal. replace (pfx ++ x :: xs) with ((pfx ++ [x]) ++ xs)
      by (rewrite <- app_assoc; reflexivity).
    apply IH. rewrite length_app. cbn. lia. }
  pose proof (Hseq cs 0 [] eq_refl) as H0. cbn [app] in H0. rewrite H0. apply Permutation_refl.
Qed.

(** ★★ WHOLE-NUMBER SHANNON SOURCE CODING THEOREM WITHIN ONE BIT (0 axioms):
    For EVERY non-empty positive count distribution cs (sum = N),
    shannon_fano_tree cs is an explicit full binary prefix CodeTree t whose leaves
    are a permutation of {0, ..., k - 1} and whose record length L satisfies BOTH:
      N^N <= 2^L * prod c_i^{c_i}  AND  2^L * prod c_i^{c_i} < 2^N * N^N! *)
Theorem shannon_fano_tree_within_one_bit_whole : forall cs : list nat,
  counts cs ->
  let t := shannon_fano_tree cs in
  let cs_t := tree_counts cs t in
  let N := list_sum cs in
    Permutation (leaf_syms t) (seq 0 (length cs)) /\
    Permutation cs_t cs /\
    N ^ N <= 2 ^ record_length t cs_t * prod_list (map (fun c => c ^ c) cs) /\
    2 ^ record_length t cs_t * prod_list (map (fun c => c ^ c) cs) < 2 ^ N * N ^ N.
Proof.
  intros cs Hcs t cs_t N.
  destruct (initial_sf_kraft_le cs Hcs) as [Hbd0 Hkw0].
  fold N in Hbd0, Hkw0.
  assert (Hinit_ne : initial_sf_items cs <> []).
  { unfold initial_sf_items, indexed_counts. destruct cs; [ destruct Hcs; congruence | cbn; discriminate ]. }
  destruct (tighten_kraft_exact N (initial_sf_items cs) Hinit_ne Hbd0 Hkw0)
    as [Hf2 [Hbd_tk Hkw_tk]].
  set (tk := tighten_kraft N (initial_sf_items cs)) in *.
  set (sf := shannon_fano_items cs).
  assert (Hperm_sf : Permutation sf tk) by (unfold sf, shannon_fano_items; apply sort_sd_perm).
  assert (Hsort_sf : SortedSD sf) by (unfold sf, shannon_fano_items; apply sort_sd_sorted).
  assert (Hbd_sf : forall sd, In sd sf -> snd sd <= N).
  { intros sd Hsd. apply Hbd_tk. eapply Permutation_in; [ exact Hperm_sf | exact Hsd ]. }
  assert (Hkw_sf : kraft_weight_sd N sf = 2 ^ N).
  { unfold kraft_weight_sd. rewrite (perm_nsum _ sf tk Hperm_sf). exact Hkw_tk. }
  assert (Htree_eq : leaf_sym_depths t 0 = sf)
    by (unfold t, shannon_fano_tree; apply build_kraft_tree_exact; assumption).
  assert (Hmap_fst_tk : map fst tk = seq 0 (length cs)).
  { transitivity (map fst (initial_sf_items cs)).
    - clear -Hf2. induction Hf2 as [| a b l1 l2 [H1 _] _ IH]; cbn; [ reflexivity | congruence ].
    - unfold initial_sf_items, indexed_counts. rewrite map_map. cbn. apply map_fst_combine_seq. }
  assert (Hperm_syms : Permutation (leaf_syms t) (seq 0 (length cs))).
  { unfold leaf_syms. rewrite Htree_eq, <- Hmap_fst_tk. apply Permutation_map, Hperm_sf. }
  assert (Hperm_cst : Permutation cs_t cs) by (unfold cs_t, tree_counts; apply perm_nth_seq, Hperm_syms).
  assert (Hlen_cst : length cs_t = length (leaf_depths t 0)).
  { unfold cs_t, tree_counts, leaf_syms. rewrite length_map, <- leaf_sym_depths_snd, !length_map. reflexivity. }
  assert (Hsum_cst : list_sum cs_t = N).
  { unfold N. rewrite <- (map_id cs_t), <- (map_id cs).
    apply (perm_nsum (fun x => x) cs_t cs Hperm_cst). }
  assert (Hprod_cst : prod_list (map (fun c => c ^ c) cs_t) = prod_list (map (fun c => c ^ c) cs)).
  { apply (perm_nprod (fun c => c ^ c) cs_t cs Hperm_cst). }
  split; [ exact Hperm_syms | ].
  split; [ exact Hperm_cst | ].
  split.
  - (* Lower bound: CodeTreeLimit.tree_is_not_shorter_than_entropy *)
    pose proof (tree_is_not_shorter_than_entropy t cs_t Hlen_cst) as Hlow.
    rewrite Hsum_cst, Hprod_cst in Hlow. exact Hlow.
  - (* Upper bound: record_length t cs_t <= initial weighted length, and each (2^{l_i} c_i)^{c_i} < (2N)^{c_i}! *)
    assert (Hrec_eq : record_length t cs_t = nsum (fun sd => nth (fst sd) cs 0 * snd sd) sf).
    { unfold record_length, leaves, cs_t, tree_counts, leaf_syms.
      rewrite <- leaf_sym_depths_snd, Htree_eq.
      unfold nsum, list_sum. clear. induction sf as [| [s d] rest IH]; cbn; [ reflexivity | lia ]. }
    rewrite Hrec_eq, (perm_nsum _ sf tk Hperm_sf).
    assert (Hle_init : nsum (fun sd => nth (fst sd) cs 0 * snd sd) tk <=
                       nsum (fun sd => nth (fst sd) cs 0 * snd sd) (initial_sf_items cs)).
    { clear -Hf2. unfold nsum, list_sum.
      induction Hf2 as [| [s1 d1] [s2 d2] l1 l2 [Hs Hd] _ IH];
        cbn in *; [ lia | subst s1; nia ]. }
    apply Nat.le_lt_trans with
      (2 ^ nsum (fun sd => nth (fst sd) cs 0 * snd sd) (initial_sf_items cs) *
       prod_list (map (fun c => c ^ c) cs)).
    + apply Nat.mul_le_mono_r, Nat.pow_le_mono_r; lia.
    + assert (Hinit_sum :
        nsum (fun sd => nth (fst sd) cs 0 * snd sd) (initial_sf_items cs) =
        nsum (fun c => c * ceil_dyadic_len N c) cs).
      { unfold initial_sf_items, indexed_counts, nsum. rewrite !map_map.
        f_equal.
        assert (Hgen : forall l start pfx, length pfx = start ->
          map (fun x : nat * nat => nth (fst x) (pfx ++ l) 0 * ceil_dyadic_len N (snd x))
              (combine (seq start (length l)) l) =
          map (fun c : nat => c * ceil_dyadic_len N c) l).
        { induction l as [| c rest IH]; intros start pfx Hlen; cbn; [ reflexivity | ].
          rewrite app_nth2 by lia. replace (start - length pfx) with 0 by lia. cbn.
          f_equal. replace (pfx ++ c :: rest) with ((pfx ++ [c]) ++ rest)
            by (rewrite <- app_assoc; reflexivity).
          apply IH. rewrite length_app. cbn. lia. }
        exact (Hgen cs 0 [] eq_refl). }
      rewrite Hinit_sum.
      change (prod_list (map (fun c => c ^ c) cs)) with (nprod (fun c => c ^ c) cs).
      assert (Hlhs_prod :
        2 ^ nsum (fun c => c * ceil_dyadic_len N c) cs * nprod (fun c => c ^ c) cs =
        nprod (fun c => (2 ^ ceil_dyadic_len N c * c) ^ c) cs).
      { rewrite <- nprod_pow_const, <- nprod_mult.
        apply nprod_ext. intros c _.
        rewrite Nat.pow_mul_l, <- Nat.pow_mul_r, Nat.mul_comm with (n := c). reflexivity. }
      assert (Hrhs_prod :
        2 ^ N * N ^ N = nprod (fun c => (2 * N) ^ c) cs).
      { rewrite nprod_pow_const, Nat.pow_mul_l. unfold nsum. rewrite map_id. reflexivity. }
      rewrite Hlhs_prod, Hrhs_prod.
      apply nprod_strict_lt; [ exact (proj1 Hcs) | ].
      intros c Hc.
      assert (Hc_pos : 0 < c) by (apply (proj2 Hcs); exact Hc).
      assert (Hc_le : c <= N).
      { unfold N, list_sum. clear -Hc. induction cs as [| x xs IH]; [ destruct Hc | ].
        cbn. destruct Hc as [<- | Hc]; [ lia | specialize (IH Hc); lia ]. }
      destruct (ceil_dyadic_len_spec N c Hc_pos Hc_le) as [_ [Hlo Hhi]].
      fold N in Hlo, Hhi.
      assert (Hbase_pos : 0 < 2 ^ ceil_dyadic_len N c * c).
      { pose proof (pow2_pos_nat (ceil_dyadic_len N c)). nia. }
      split.
      * set (b := 2 ^ ceil_dyadic_len N c * c) in *. clearbody b.
        clear -Hbase_pos. induction c as [| c' IH]; cbn [Nat.pow]; nia.
      * destruct c as [| c']; [ lia | ].
        set (b := 2 ^ ceil_dyadic_len N (S c') * S c') in *. clearbody b.
        clear -Hbase_pos Hhi.
        induction c' as [| c'' IH]; [ cbn; lia | ].
        change (b ^ S (S c'')) with (b * b ^ S c'').
        change ((2 * N) ^ S (S c'')) with ((2 * N) * (2 * N) ^ S c'').
        nia.
Qed.

(** Strict integer power separation: 1 <= A < B implies 2 * A^B <= B^B! *)
Lemma nat_pow_le_base : forall a b m : nat, a <= b -> a ^ m <= b ^ m.
Proof.
  intros a b m Hab. induction m as [| m IH]; cbn; [ lia | nia ].
Qed.

Lemma strict_lt_pow_gap : forall A B : nat,
  1 <= A -> A < B -> 2 * (A ^ B) <= B ^ B.
Proof.
  intros A B HA HAB.
  assert (Hbern : forall m, 1 <= m -> A ^ m + m * A ^ (m - 1) <= (A + 1) ^ m).
  { induction m as [| m IH]; intro Hm; [ lia | ].
    destruct m as [| m']; [ cbn; lia | ].
    specialize (IH ltac:(lia)).
    replace (S (S m') - 1) with (S m') in * by lia.
    replace (S m' - 1) with m' in IH by lia.
    change ((A + 1) ^ S (S m')) with ((A + 1) * (A + 1) ^ S m').
    assert (Hmul : (A + 1) * (A ^ S m' + S m' * A ^ m') <= (A + 1) * (A + 1) ^ S m')
      by (apply Nat.mul_le_mono_l; exact IH).
    assert (Hexpand : (A + 1) * (A ^ S m' + S m' * A ^ m') =
                      A ^ S (S m') + S (S m') * A ^ S m' + S m' * A ^ m').
    { change (A ^ S (S m')) with (A * A ^ S m').
      change (A ^ S m') with (A * A ^ m'). ring. }
    lia. }
  pose proof (Hbern B ltac:(lia)) as Hb.
  pose proof (nat_pow_le_base (A + 1) B B ltac:(lia)) as Hmono.
  assert (HB_term : A ^ B <= B * A ^ (B - 1)).
  { destruct B as [| B']; [ lia | ].
    replace (S B' - 1) with B' by lia.
    change (A ^ S B') with (A * A ^ B').
    apply Nat.mul_le_mono_r. lia. }
  lia.
Qed.

Open Scope Q_scope.

(** Helper: same_limit (lg (2 ^ m)) (fun _ => qn m). *)
Lemma lg_pow2_limit : forall m : nat,
  same_limit (lg (2 ^ m)) (fun _ => qn m).
Proof.
  intro m. apply same_limit_ext. intro k. apply lg_power_of_two.
Qed.

(** Generic bridge from whole-number tree sandwich
      N^N <= 2^L * self_powers cs < 2^N * N^N
    to rational-stage Shannon entropy sandwich:
      shannon cs k <= L/N + eps   AND   L/N < shannon cs k + 1  (STRICT!). *)
Lemma lg_strict_gap_at_stage :
  forall (A B k : nat) (d : Q),
    (1 <= A)%nat -> (A < B)%nat -> 0 < d ->
    Qabs (lg (2 * A ^ B) k - (1 + lg (A ^ B) k)) < d ->
    Qabs (lg (A ^ B) k - qn B * lg A k) < d ->
    Qabs (lg (B ^ B) k - qn B * lg B k) < d ->
    lg A k + (1 - 3 * d) / qn B < lg B k.
Proof.
  intros A B k d HA HAB Hd H4 H5 H6.
  pose proof (strict_lt_pow_gap A B HA HAB) as Hgap.
  pose proof (lg_le (2 * A ^ B) (B ^ B) k Hgap) as Hle.
  assert (HQB : 0 < qn B) by (change 0 with (qn 0); apply qn_lt; lia).
  apply Qabs_Qlt_condition in H4. destruct H4 as [H4a H4b].
  apply Qabs_Qlt_condition in H5. destruct H5 as [H5a H5b].
  apply Qabs_Qlt_condition in H6. destruct H6 as [H6a H6b].
  assert (Hlin : qn B * lg A k + (1 - 3 * d) < qn B * lg B k) by lra.
  assert (Hmul : qn B * (lg A k + (1 - 3 * d) / qn B) < qn B * lg B k).
  { setoid_replace (qn B * (lg A k + (1 - 3 * d) / qn B))
      with (qn B * lg A k + (1 - 3 * d)) by (field; lra).
    exact Hlin. }
  destruct (Qlt_le_dec (lg A k + (1 - 3 * d) / qn B) (lg B k)) as [Hok | Hbad]; [ exact Hok | ].
  exfalso.
  assert (qn B * lg B k <= qn B * (lg A k + (1 - 3 * d) / qn B))
    by (rewrite !(Qmult_comm (qn B)); apply Qmult_le_compat_r; lra).
  lra.
Qed.

Theorem whole_sandwich_to_shannon_process :
  forall (cs : list nat) (L : nat),
    counts cs ->
    (whole cs ^ whole cs <= 2 ^ L * self_powers cs)%nat ->
    (2 ^ L * self_powers cs < 2 ^ whole cs * whole cs ^ whole cs)%nat ->
    forall eps : Q, 0 < eps ->
      exists K : nat, forall k : nat, (K <= k)%nat ->
        shannon cs k <= qn L / qn (whole cs) + eps /\
        qn L / qn (whole cs) < shannon cs k + 1.
Proof.
  intros cs L Hcs Hlo Hhi eps Heps.
  set (N := whole cs) in *.
  pose proof (whole_pos cs Hcs) as HN_pos. fold N in HN_pos.
  assert (HQN_pos : 0 < qn N) by (change 0 with (qn 0); apply qn_lt; exact HN_pos).
  assert (HQN_ge1 : 1 <= qn N) by (change 1 with (qn 1); apply qn_le; exact HN_pos).
  set (A := (2 ^ L * self_powers cs)%nat).
  set (B := (2 ^ N * N ^ N)%nat).
  assert (HA_pos : (1 <= A)%nat).
  { unfold A. pose proof (pow2_pos_nat L). pose proof (self_powers_pos cs). nia. }
  assert (HQB_ge1 : 1 <= qn B) by (change 1 with (qn 1); apply qn_le; unfold A, B in *; lia).
  set (d1 := (1#4) * eps).
  set (d2 := (1#12) / qn B).
  set (d := if Qlt_le_dec d1 d2 then d1 else d2).
  assert (Hd_pos : 0 < d).
  { unfold d, d1, d2. destruct (Qlt_le_dec ((1#4) * eps) ((1#12) / qn B));
      [ lra | apply Qlt_shift_div_l; lra ]. }
  assert (Hd_le1 : d <= d1) by (unfold d; destruct (Qlt_le_dec d1 d2); lra).
  assert (Hd_le2 : d <= d2) by (unfold d; destruct (Qlt_le_dec d1 d2); lra).
  destruct (entropy_is_one_comparison cs Hcs d Hd_pos) as [K1 H1].
  destruct (ms_additive lg lg_is_a_measure (2 ^ L) (self_powers cs)
              (pow2_pos_nat L) (self_powers_pos cs) d Hd_pos) as [K2 H2].
  destruct (lg_pow2_limit L d Hd_pos) as [K3 H3].
  assert (HAB_pow_pos : (0 < A ^ B)%nat) by (apply nat_pow_pos; lia).
  destruct (ms_additive lg lg_is_a_measure 2 (A ^ B) ltac:(lia) HAB_pow_pos d Hd_pos) as [K4 H4].
  destruct (measure_of_power lg lg_is_a_measure A B ltac:(lia) d Hd_pos) as [K5 H5].
  destruct (measure_of_power lg lg_is_a_measure B B ltac:(lia) d Hd_pos) as [K6 H6].
  destruct (ms_additive lg lg_is_a_measure (2 ^ N) (N ^ N)
              (pow2_pos_nat N) (pow_self_pos N) d Hd_pos) as [K7 H7].
  destruct (lg_pow2_limit N d Hd_pos) as [K8 H8].
  exists (K1 + K2 + K3 + K4 + K5 + K6 + K7 + K8)%nat.
  intros k Hk.
  specialize (H1 k ltac:(lia)). specialize (H2 k ltac:(lia)).
  specialize (H3 k ltac:(lia)). specialize (H4 k ltac:(lia)).
  specialize (H5 k ltac:(lia)). specialize (H6 k ltac:(lia)).
  specialize (H7 k ltac:(lia)). specialize (H8 k ltac:(lia)).
  cbv beta in *.
  change (lg 2%nat k) with (lg (2 ^ 1)%nat k) in H4.
  rewrite (lg_power_of_two 1 k) in H4. change (qn 1) with 1 in H4.
  pose proof (lg_strict_gap_at_stage A B k d HA_pos Hhi Hd_pos H4 H5 H6) as HstrictAB.
  apply Qabs_Qlt_condition in H1. destruct H1 as [H1a H1b].
  apply Qabs_Qlt_condition in H2. destruct H2 as [H2a H2b].
  apply Qabs_Qlt_condition in H3. destruct H3 as [H3a H3b].
  apply Qabs_Qlt_condition in H7. destruct H7 as [H7a H7b].
  apply Qabs_Qlt_condition in H8. destruct H8 as [H8a H8b].
  fold N in H1a, H1b.
  split.
  - pose proof (lg_le (N ^ N) A k Hlo) as Hlg_lo.
    unfold A in Hlg_lo.
    assert (Hmul_lo : qn N * shannon cs k <= qn L + 3 * d) by lra.
    assert (Hdiv_lo : qn N * shannon cs k <= qn N * (qn L / qn N + eps)).
    { setoid_replace (qn N * (qn L / qn N + eps)) with (qn L + qn N * eps) by (field; lra).
      assert (3 * d <= eps) by (unfold d1 in Hd_le1; lra).
      assert (eps <= qn N * eps) by nra. lra. }
    destruct (Qlt_le_dec (qn L / qn N + eps) (shannon cs k)) as [Hbad | Hok]; [ | exact Hok ].
    assert (qn N * (qn L / qn N + eps) < qn N * shannon cs k)
      by (apply Qmult_lt_l; [ exact HQN_pos | exact Hbad ]).
    lra.
  - (* From HstrictAB: lg A k + (1 - 3*d)/qn B < lg B k;
       and 5*d <= 5/(12 * qn B) < (1 - 3*d)/qn B! *)
    change (lg A k) with (lg (2 ^ L * self_powers cs)%nat k) in HstrictAB.
    change (lg B k) with (lg (2 ^ N * N ^ N)%nat k) in HstrictAB.
    assert (HdB : d * qn B <= (1#12)).
    { unfold d2 in Hd_le2.
      apply Qle_trans with (((1#12) / qn B) * qn B).
      - apply Qmult_le_compat_r; lra.
      - setoid_replace (((1#12) / qn B) * qn B) with (1#12) by (field; lra). lra. }
    assert (Hgap_5d : 5 * d < (1 - 3 * d) / qn B)
      by (apply Qlt_shift_div_l; [ lra | nra ]).
    assert (Hlin_up : qn L < qn N * shannon cs k + qn N) by lra.
    assert (Hmul_up : qn N * (qn L / qn N) < qn N * (shannon cs k + 1)).
    { setoid_replace (qn N * (qn L / qn N)) with (qn L) by (field; lra).
      setoid_replace (qn N * (shannon cs k + 1)) with (qn N * shannon cs k + qn N) by ring.
      exact Hlin_up. }
    destruct (Qlt_le_dec (qn L / qn N) (shannon cs k + 1)) as [Hok | Hbad]; [ exact Hok | ].
    exfalso.
    assert (qn N * (shannon cs k + 1) <= qn N * (qn L / qn N))
      by (rewrite !(Qmult_comm (qn N)); apply Qmult_le_compat_r; lra).
    lra.
Qed.

Corollary shannon_fano_tree_within_one_bit_process : forall cs : list nat,
  counts cs ->
  let t := shannon_fano_tree cs in
  let avg_len := qn (record_length t (tree_counts cs t)) / qn (whole cs) in
    forall eps : Q, 0 < eps ->
      exists K : nat, forall k : nat, (K <= k)%nat ->
        shannon cs k <= avg_len + eps /\ avg_len < shannon cs k + 1.
Proof.
  intros cs Hcs t avg_len eps Heps.
  destruct (shannon_fano_tree_within_one_bit_whole cs Hcs) as [_ [_ [Hlo Hhi]]].
  fold t in Hlo, Hhi.
  change (list_sum cs) with (whole cs) in Hlo, Hhi.
  change (prod_list (map (fun c => (c ^ c)%nat) cs)) with (self_powers cs) in Hlo, Hhi.
  exact (whole_sandwich_to_shannon_process cs (record_length t (tree_counts cs t))
           Hcs Hlo Hhi eps Heps).
Qed.

(* ===================================================================== *)
(*  2. Constructive Huffman Algorithm & Global Optimality Over CodeTrees *)
(* ===================================================================== *)

Local Open Scope nat_scope.

(** Weighted cost of a CodeTree under symbol-weight table w_of : nat -> nat. *)
Definition weighted_leaf_cost (w_of : nat -> nat) (t : CodeTree) : nat :=
  nsum (fun sd => w_of (fst sd) * snd sd) (leaf_sym_depths t 0).

Fixpoint subtree_weight (w_of : nat -> nat) (t : CodeTree) : nat :=
  match t with
  | CTLeaf s => w_of s
  | CTNode l r => subtree_weight w_of l + subtree_weight w_of r
  end.

Fixpoint internal_weight_sum (w_of : nat -> nat) (t : CodeTree) : nat :=
  match t with
  | CTLeaf _ => 0
  | CTNode l r =>
      subtree_weight w_of l + subtree_weight w_of r +
      internal_weight_sum w_of l + internal_weight_sum w_of r
  end.

Lemma weighted_leaf_cost_shifted : forall w_of t d,
  nsum (fun sd => w_of (fst sd) * snd sd) (leaf_sym_depths t d) =
    d * subtree_weight w_of t + internal_weight_sum w_of t.
Proof.
  intros w_of t. induction t as [s | l IHl r IHr]; intro d; cbn [leaf_sym_depths subtree_weight internal_weight_sum].
  - unfold nsum. cbn. nia.
  - unfold nsum in *. rewrite map_app, list_sum_app, IHl, IHr. nia.
Qed.

Lemma weighted_leaf_cost_eq_internal : forall w_of t,
  weighted_leaf_cost w_of t = internal_weight_sum w_of t.
Proof.
  intros w_of t. unfold weighted_leaf_cost.
  rewrite weighted_leaf_cost_shifted. lia.
Qed.

Lemma weighted_leaf_cost_is_record_length : forall cs t,
  weighted_leaf_cost (fun s => nth s cs 0) t = record_length t (tree_counts cs t).
Proof.
  intros cs t. unfold weighted_leaf_cost, record_length, leaves, tree_counts, leaf_syms.
  rewrite <- leaf_sym_depths_snd.
  unfold nsum, list_sum. induction (leaf_sym_depths t 0) as [| [s d] rest IH]; cbn; [ reflexivity | lia ].
Qed.

(** Insertion sort of symbol IDs in non-decreasing order of w_of. *)
Fixpoint insert_sym (w_of : nat -> nat) (s : nat) (l : list nat) : list nat :=
  match l with
  | [] => [s]
  | y :: ys => if w_of s <=? w_of y then s :: y :: ys else y :: insert_sym w_of s ys
  end.

Fixpoint sort_syms (w_of : nat -> nat) (l : list nat) : list nat :=
  match l with
  | [] => []
  | s :: xs => insert_sym w_of s (sort_syms w_of xs)
  end.

Lemma insert_sym_perm : forall w_of s l, Permutation (insert_sym w_of s l) (s :: l).
Proof.
  intros w_of s l. induction l as [| y ys IH]; cbn; [ apply Permutation_refl | ].
  destruct (w_of s <=? w_of y); [ apply Permutation_refl | ].
  eapply Permutation_trans; [ apply perm_skip, IH | apply perm_swap ].
Qed.

Lemma sort_syms_perm : forall w_of l, Permutation (sort_syms w_of l) l.
Proof.
  intros w_of l. induction l as [| s xs IH]; cbn; [ apply Permutation_refl | ].
  eapply Permutation_trans; [ apply insert_sym_perm | apply perm_skip, IH ].
Qed.

Inductive SortedSyms (w_of : nat -> nat) : list nat -> Prop :=
  | ssym_nil : SortedSyms w_of []
  | ssym_one : forall x, SortedSyms w_of [x]
  | ssym_cons : forall x y zs, w_of x <= w_of y -> SortedSyms w_of (y :: zs) -> SortedSyms w_of (x :: y :: zs).

Lemma insert_sym_sorted : forall w_of s l,
  SortedSyms w_of l -> SortedSyms w_of (insert_sym w_of s l).
Proof.
  intros w_of s l H. induction H as [| y | y z zs Hyz Hsz IH]; cbn.
  - constructor.
  - destruct (w_of s <=? w_of y) eqn:E.
    + apply Nat.leb_le in E. constructor; [ exact E | constructor ].
    + apply Nat.leb_gt in E. constructor; [ lia | constructor ].
  - destruct (w_of s <=? w_of y) eqn:E1.
    + apply Nat.leb_le in E1. constructor; [ exact E1 | constructor; assumption ].
    + apply Nat.leb_gt in E1. cbn in IH.
      destruct (w_of s <=? w_of z) eqn:E2.
      * apply Nat.leb_le in E2. constructor; [ lia | exact IH ].
      * constructor; [ exact Hyz | exact IH ].
Qed.

Lemma sort_syms_sorted : forall w_of l, SortedSyms w_of (sort_syms w_of l).
Proof.
  intros w_of l. induction l as [| x xs IH]; cbn; [ constructor | apply insert_sym_sorted; exact IH ].
Qed.

Lemma sorted_syms_head_le : forall w_of x ys z,
  SortedSyms w_of (x :: ys) -> In z (x :: ys) -> w_of x <= w_of z.
Proof.
  intros w_of x ys. revert x. induction ys as [| y ys IH]; intros x z Hs Hz.
  - destruct Hz as [<- | []]. lia.
  - inversion Hs; subst. destruct Hz as [<- | Hz]; [ lia | specialize (IH y z H3 Hz); lia ].
Qed.

Fixpoint list_max_nat (l : list nat) : nat :=
  match l with
  | [] => 0
  | x :: xs => Nat.max x (list_max_nat xs)
  end.

Lemma list_max_nat_ge : forall l x, In x l -> x <= list_max_nat l.
Proof.
  induction l as [| y ys IH]; intros x H; [ destruct H | ].
  cbn. destruct H as [<- | H]; [ lia | specialize (IH x H); lia ].
Qed.

(** Expand super-leaf CTLeaf s_new into CTNode (CTLeaf s1) (CTLeaf s2). *)
Fixpoint expand_leaf (s_new s1 s2 : nat) (t : CodeTree) : CodeTree :=
  match t with
  | CTLeaf x => if x =? s_new then CTNode (CTLeaf s1) (CTLeaf s2) else CTLeaf x
  | CTNode l r => CTNode (expand_leaf s_new s1 s2 l) (expand_leaf s_new s1 s2 r)
  end.

(** Constructive Huffman tree builder via greedy lightest-pair contraction & expansion! *)
Fixpoint huffman_build_rec (fuel : nat) (w_of : nat -> nat) (syms : list nat) : CodeTree :=
  match sort_syms w_of syms with
  | [] => CTLeaf 0
  | [s] => CTLeaf s
  | s1 :: s2 :: rest =>
      match fuel with
      | O => CTLeaf s1
      | S fuel' =>
          let s_new := S (list_max_nat (s1 :: s2 :: rest)) in
          let w_of' := fun s => if s =? s_new then w_of s1 + w_of s2 else w_of s in
          expand_leaf s_new s1 s2 (huffman_build_rec fuel' w_of' (s_new :: rest))
      end
  end.

Definition huffman_tree (w_of : nat -> nat) (syms : list nat) : CodeTree :=
  huffman_build_rec (length syms) w_of syms.

Lemma expand_leaf_not_in : forall s_new s1 s2 t,
  ~ In s_new (leaf_syms t) -> expand_leaf s_new s1 s2 t = t.
Proof.
  intros s_new s1 s2. unfold leaf_syms.
  induction t as [x | l IHl r IHr]; intro Hni; cbn [expand_leaf leaf_sym_depths map] in *.
  - destruct (x =? s_new) eqn:E; [ apply Nat.eqb_eq in E; subst; exfalso; apply Hni; left; reflexivity | reflexivity ].
  - rewrite leaf_sym_depths_shift with (t := l) (d := 1) in Hni.
    rewrite leaf_sym_depths_shift with (t := r) (d := 1) in Hni.
    rewrite map_app, !map_map in Hni. cbn in Hni.
    f_equal.
    + apply IHl. intro H. apply Hni, in_or_app. left.
      rewrite <- (map_id (map fst (leaf_sym_depths l 0))), map_map in H. exact H.
    + apply IHr. intro H. apply Hni, in_or_app. right.
      rewrite <- (map_id (map fst (leaf_sym_depths r 0))), map_map in H. exact H.
Qed.

Lemma leaf_syms_node : forall l r,
  leaf_syms (CTNode l r) = leaf_syms l ++ leaf_syms r.
Proof.
  intros l r. unfold leaf_syms. cbn [leaf_sym_depths].
  rewrite (leaf_sym_depths_shift l 1), (leaf_sym_depths_shift r 1).
  rewrite map_app, !map_map. cbn. reflexivity.
Qed.

Lemma nodup_app_disjoint : forall {A : Type} (l1 l2 : list A),
  NoDup (l1 ++ l2) -> NoDup l1 /\ NoDup l2 /\ (forall x, In x l1 -> ~ In x l2).
Proof.
  intros A l1. induction l1 as [| x xs IH]; intros l2 H; cbn in H.
  - repeat split; [ constructor | exact H | intros x [] ].
  - inversion H; subst.
    destruct (IH l2 H3) as [Hnd1 [Hnd2 Hdisj]].
    repeat split.
    + constructor; [ intro Hx; apply H2, in_or_app; left; exact Hx | exact Hnd1 ].
    + exact Hnd2.
    + intros y [<- | Hy] Hr; [ apply H2, in_or_app; right; exact Hr | apply (Hdisj y Hy Hr) ].
Qed.

Lemma expand_leaf_perm_and_cost :
  forall (w_of : nat -> nat) (s_new s1 s2 : nat) (t : CodeTree),
    let w_of' := fun s => if s =? s_new then w_of s1 + w_of s2 else w_of s in
    NoDup (leaf_syms t) ->
    In s_new (leaf_syms t) ->
    exists pre post,
      leaf_syms t = pre ++ s_new :: post /\
      leaf_syms (expand_leaf s_new s1 s2 t) = pre ++ s1 :: s2 :: post /\
      subtree_weight w_of (expand_leaf s_new s1 s2 t) = subtree_weight w_of' t /\
      internal_weight_sum w_of (expand_leaf s_new s1 s2 t) =
        internal_weight_sum w_of' t + (w_of s1 + w_of s2).
Proof.
  intros w_of s_new s1 s2 t w_of'.
  assert (Hunchanged : forall u, ~ In s_new (leaf_syms u) ->
            subtree_weight w_of u = subtree_weight w_of' u /\
            internal_weight_sum w_of u = internal_weight_sum w_of' u).
  { induction u as [x | ul IHl ur IHr]; intro Hni.
    - unfold leaf_syms in Hni. cbn in *.
      unfold w_of'. destruct (x =? s_new) eqn:E;
        [ apply Nat.eqb_eq in E; exfalso; apply Hni; left; congruence | auto ].
    - rewrite leaf_syms_node in Hni. cbn [subtree_weight internal_weight_sum].
      destruct (IHl (fun H => Hni (in_or_app _ _ _ (or_introl H)))) as [A1 B1].
      destruct (IHr (fun H => Hni (in_or_app _ _ _ (or_intror H)))) as [A2 B2].
      lia. }
  induction t as [x | l IHl r IHr]; intros Hnd Hin.
  - unfold leaf_syms in Hin. cbn in Hin. destruct Hin as [-> | []].
    exists [], []. cbn [expand_leaf]. rewrite Nat.eqb_refl.
    unfold leaf_syms, w_of'. cbn. rewrite Nat.eqb_refl.
    repeat split; lia.
  - rewrite leaf_syms_node in Hnd, Hin.
    destruct (nodup_app_disjoint _ _ Hnd) as [Hndl [Hndr Hdisj]].
    apply in_app_iff in Hin.
    destruct Hin as [Hinl | Hinr].
    + assert (Hnir : ~ In s_new (leaf_syms r)) by (apply Hdisj; exact Hinl).
      destruct (IHl Hndl Hinl) as [pre [post [El [Eel [Hwl Hil]]]]].
      exists pre, (post ++ leaf_syms r).
      cbn [expand_leaf]. rewrite (expand_leaf_not_in s_new s1 s2 r Hnir).
      rewrite !leaf_syms_node, El, Eel, <- !app_assoc. cbn [app].
      destruct (Hunchanged r Hnir) as [Hwr Hir].
      cbn [subtree_weight internal_weight_sum].
      repeat split; lia.
    + assert (Hnil : ~ In s_new (leaf_syms l)) by (intro Hl; exact (Hdisj s_new Hl Hinr)).
      destruct (IHr Hndr Hinr) as [pre [post [Er [Eer [Hwr Hir]]]]].
      exists (leaf_syms l ++ pre), post.
      cbn [expand_leaf]. rewrite (expand_leaf_not_in s_new s1 s2 l Hnil).
      rewrite !leaf_syms_node, Er, Eer, <- !app_assoc.
      destruct (Hunchanged l Hnil) as [Hwl Hil].
      cbn [subtree_weight internal_weight_sum].
      repeat split; lia.
Qed.

Theorem huffman_tree_valid : forall w_of syms,
  syms <> [] -> NoDup syms ->
  Permutation (leaf_syms (huffman_tree w_of syms)) syms.
Proof.
  intros w_of syms Hne Hnd. unfold huffman_tree.
  remember (length syms) as fuel eqn:Ef.
  assert (Hlen : length syms <= fuel) by lia. clear Ef.
  revert w_of syms Hne Hnd Hlen.
  induction fuel as [| fuel' IH]; intros w_of syms Hne Hnd Hlen.
  - destruct syms; [ congruence | cbn in Hlen; lia ].
  - cbn [huffman_build_rec].
    pose proof (sort_syms_perm w_of syms) as Hps.
    pose proof (Permutation_NoDup (Permutation_sym Hps) Hnd) as Hnds.
    pose proof (Permutation_length Hps) as Hlens.
    destruct (sort_syms w_of syms) as [| s1 [| s2 rest]] eqn:Es.
    + symmetry in Hlens. destruct syms; [ congruence | cbn in Hlens; lia ].
    + unfold leaf_syms. cbn. exact Hps.
    + set (s_new := S (list_max_nat (s1 :: s2 :: rest))).
      set (w_of' := fun s => if s =? s_new then w_of s1 + w_of s2 else w_of s).
      assert (Hfresh : ~ In s_new (s1 :: s2 :: rest)).
      { intro H. pose proof (list_max_nat_ge _ _ H). unfold s_new in *. lia. }
      assert (Hnd' : NoDup (s_new :: rest)).
      { inversion Hnds as [| ? ? _ Hnd1]; subst. inversion Hnd1 as [| ? ? _ Hnd_rest]; subst.
        constructor; [ intro Hr; apply Hfresh; right; right; exact Hr | exact Hnd_rest ]. }
      assert (Hlen' : length (s_new :: rest) <= fuel') by (cbn in Hlens |- *; lia).
      pose proof (IH w_of' (s_new :: rest) ltac:(discriminate) Hnd' Hlen') as Hrec.
      pose proof (Permutation_NoDup (Permutation_sym Hrec) Hnd') as Hnd_t.
      assert (Hin_new : In s_new (leaf_syms (huffman_build_rec fuel' w_of' (s_new :: rest)))).
      { eapply Permutation_in; [ apply Permutation_sym; exact Hrec | left; reflexivity ]. }
      destruct (expand_leaf_perm_and_cost w_of s_new s1 s2 _ Hnd_t Hin_new)
        as [pre [post [Et [Eexp _]]]].
      rewrite Eexp.
      assert (Hrest_perm : Permutation (pre ++ post) rest).
      { apply (Permutation_cons_inv (a := s_new)).
        eapply Permutation_trans; [ apply Permutation_middle | ].
        rewrite <- Et. exact Hrec. }
      eapply Permutation_trans; [ | exact Hps ].
      eapply Permutation_trans.
      * apply Permutation_sym.
        apply Permutation_cons_app, Permutation_middle.
      * apply perm_skip, perm_skip, Hrest_perm.
Qed.

(** Sibling exchange at maximum depth & contraction in an arbitrary CodeTree. *)
Fixpoint swap_syms (u v : nat) (t : CodeTree) : CodeTree :=
  match t with
  | CTLeaf x => CTLeaf (if x =? u then v else if x =? v then u else x)
  | CTNode l r => CTNode (swap_syms u v l) (swap_syms u v r)
  end.

Definition swap_id (u v x : nat) : nat :=
  if x =? u then v else if x =? v then u else x.

Lemma swap_id_invol : forall u v x, swap_id u v (swap_id u v x) = x.
Proof.
  intros u v x. unfold swap_id.
  destruct (x =? u) eqn:E1.
  - apply Nat.eqb_eq in E1; subst x.
    destruct (v =? u) eqn:E2; [ apply Nat.eqb_eq in E2; congruence | rewrite Nat.eqb_refl; reflexivity ].
  - destruct (x =? v) eqn:E2.
    + apply Nat.eqb_eq in E2; subst x. rewrite Nat.eqb_refl. reflexivity.
    + rewrite E1, E2. reflexivity.
Qed.

Lemma leaf_sym_depths_swap : forall u v t d,
  leaf_sym_depths (swap_syms u v t) d =
    map (fun sd => (swap_id u v (fst sd), snd sd)) (leaf_sym_depths t d).
Proof.
  intros u v t. induction t as [x | l IHl r IHr]; intro d; cbn.
  - reflexivity.
  - rewrite map_app, IHl, IHr. reflexivity.
Qed.

Lemma swap_syms_perm : forall u v t syms,
  In u syms -> In v syms -> NoDup syms ->
  Permutation (leaf_syms t) syms ->
  Permutation (leaf_syms (swap_syms u v t)) syms.
Proof.
  intros u v t syms Hu Hv Hnd Hperm.
  unfold leaf_syms at 1.
  rewrite leaf_sym_depths_swap, map_map. cbn [fst].
  rewrite <- (map_map fst (swap_id u v)).
  fold (leaf_syms t).
  eapply Permutation_trans; [ apply Permutation_map; exact Hperm | ].
  clear t Hperm.
  destruct (Nat.eq_dec u v) as [-> | Huv].
  - replace (map (swap_id v v) syms) with syms; [ apply Permutation_refl | ].
    symmetry. transitivity (map (fun x => x) syms); [ apply map_ext; intro x; unfold swap_id; destruct (x =? v) eqn:E; [ apply Nat.eqb_eq in E; congruence | reflexivity ] | apply map_id ].
  - assert (Hsub : forall l, NoDup l ->
              (In u l /\ In v l -> Permutation (map (swap_id u v) l) l) /\
              (~ In u l /\ ~ In v l -> map (swap_id u v) l = l) /\
              (In u l /\ ~ In v l -> exists a b, l = a ++ u :: b /\ map (swap_id u v) l = a ++ v :: b) /\
              (~ In u l /\ In v l -> exists a b, l = a ++ v :: b /\ map (swap_id u v) l = a ++ u :: b)).
    { induction l as [| x xs IH]; intro Hnl.
      - repeat split; intros [A B]; try contradiction; reflexivity.
      - inversion Hnl as [| ? ? Hx Hnxs]; subst.
        destruct (IH Hnxs) as [Pboth [Pnone [Pu Pv]]].
        repeat split.
        + intros [[-> | Hu'] [-> | Hv']]; try congruence.
          * destruct (Pv (conj Hx Hv')) as [a [b [Exs Emap]]].
            cbn [map]. unfold swap_id at 1. rewrite Nat.eqb_refl, Emap, Exs.
            eapply Permutation_trans; [ apply perm_skip, Permutation_sym, Permutation_middle | ].
            eapply Permutation_trans; [ apply perm_swap | ].
            apply perm_skip, Permutation_middle.
          * destruct (Pu (conj Hu' Hx)) as [a [b [Exs Emap]]].
            cbn [map]. unfold swap_id at 1.
            destruct (v =? u) eqn:Evu; [ apply Nat.eqb_eq in Evu; congruence | ].
            rewrite Nat.eqb_refl, Emap, Exs.
            eapply Permutation_trans; [ apply perm_skip, Permutation_sym, Permutation_middle | ].
            eapply Permutation_trans; [ apply perm_swap | ].
            apply perm_skip, Permutation_middle.
          * cbn [map]. assert (Hxu : x <> u) by (intro; subst; contradiction).
            assert (Hxv : x <> v) by (intro; subst; contradiction).
            replace (swap_id u v x) with x
              by (unfold swap_id; apply Nat.eqb_neq in Hxu; apply Nat.eqb_neq in Hxv; rewrite Hxu, Hxv; reflexivity).
            apply perm_skip, Pboth; auto.
        + intros [Hnu Hnv]. cbn [map].
          assert (Hxu : x <> u) by (intro; subst; apply Hnu; left; reflexivity).
          assert (Hxv : x <> v) by (intro; subst; apply Hnv; left; reflexivity).
          replace (swap_id u v x) with x
            by (unfold swap_id; apply Nat.eqb_neq in Hxu; apply Nat.eqb_neq in Hxv; rewrite Hxu, Hxv; reflexivity).
          f_equal. apply Pnone. split; intro Hc; [ apply Hnu | apply Hnv ]; right; exact Hc.
        + intros [[-> | Hu'] Hnv].
          * exists [], xs. split; [ reflexivity | ].
            cbn [map app]. unfold swap_id at 1. rewrite Nat.eqb_refl. f_equal.
            apply Pnone. split; [ exact Hx | intro Hv'; apply Hnv; right; exact Hv' ].
          * assert (Hxu : x <> u) by (intro; subst; contradiction).
            assert (Hxv : x <> v) by (intro; subst; apply Hnv; left; reflexivity).
            destruct (Pu (conj Hu' (fun Hv' => Hnv (or_intror Hv')))) as [a [b [Exs Emap]]].
            exists (x :: a), b. split; [ cbn; congruence | ].
            cbn [map]. replace (swap_id u v x) with x
              by (unfold swap_id; apply Nat.eqb_neq in Hxu; apply Nat.eqb_neq in Hxv; rewrite Hxu, Hxv; reflexivity).
            cbn. congruence.
        + intros [Hnu [-> | Hv']].
          * exists [], xs. split; [ reflexivity | ].
            cbn [map app]. unfold swap_id at 1.
            destruct (v =? u) eqn:Evu; [ apply Nat.eqb_eq in Evu; congruence | ].
            rewrite Nat.eqb_refl. f_equal.
            apply Pnone. split; [ intro Hu'; apply Hnu; right; exact Hu' | exact Hx ].
          * assert (Hxu : x <> u) by (intro; subst; apply Hnu; left; reflexivity).
            assert (Hxv : x <> v) by (intro; subst; contradiction).
            destruct (Pv (conj (fun Hu' => Hnu (or_intror Hu')) Hv')) as [a [b [Exs Emap]]].
            exists (x :: a), b. split; [ cbn; congruence | ].
            cbn [map]. replace (swap_id u v x) with x
              by (unfold swap_id; apply Nat.eqb_neq in Hxu; apply Nat.eqb_neq in Hxv; rewrite Hxu, Hxv; reflexivity).
            cbn. congruence. }
    apply (proj1 (Hsub syms Hnd)); auto.
Qed.

Lemma swap_syms_cost_le :
  forall (w_of : nat -> nat) (u v du dv : nat) (t : CodeTree),
    NoDup (leaf_syms t) ->
    In (u, du) (leaf_sym_depths t 0) ->
    In (v, dv) (leaf_sym_depths t 0) ->
    w_of u <= w_of v ->
    du <= dv ->
    weighted_leaf_cost w_of (swap_syms u v t) <= weighted_leaf_cost w_of t.
Proof.
  intros w_of u v du dv t Hnd Hu Hv Hw Hd.
  destruct (Nat.eq_dec u v) as [-> | Huv].
  - assert (Heq : swap_syms v v t = t).
    { clear. induction t as [x | l IHl r IHr]; cbn; [ | congruence ].
      destruct (x =? v) eqn:E; [ apply Nat.eqb_eq in E; congruence | reflexivity ]. }
    rewrite Heq. lia.
  - unfold weighted_leaf_cost. rewrite leaf_sym_depths_swap.
    unfold leaf_syms in Hnd.
    set (l := leaf_sym_depths t 0) in *.
    assert (Hident :
      nsum (fun sd => w_of (fst sd) * snd sd)
           (map (fun sd => (swap_id u v (fst sd), snd sd)) l) +
      (w_of u * du + w_of v * dv) =
      nsum (fun sd => w_of (fst sd) * snd sd) l +
      (w_of v * du + w_of u * dv)).
    { assert (Huniq : forall x d1 d2, In (x, d1) l -> In (x, d2) l -> d1 = d2).
      { clear -Hnd. induction l as [| [a da] rest IH]; intros x d1 d2 H1 H2; [ destruct H1 | ].
        cbn in Hnd. inversion Hnd as [| ? ? Hni Hndr]; subst.
        destruct H1 as [E1 | H1], H2 as [E2 | H2].
        - inversion E1; inversion E2; congruence.
        - inversion E1; subst. exfalso. apply Hni, (in_map fst _ (x, d2)), H2.
        - inversion E2; subst. exfalso. apply Hni, (in_map fst _ (x, d1)), H1.
        - exact (IH Hndr x d1 d2 H1 H2). }
      assert (Hsum_other : forall lst,
        (forall d, ~ In (u, d) lst /\ ~ In (v, d) lst) ->
        nsum (fun sd => w_of (fst sd) * snd sd)
             (map (fun sd => (swap_id u v (fst sd), snd sd)) lst) =
        nsum (fun sd => w_of (fst sd) * snd sd) lst).
      { induction lst as [| [x dx] xs IH]; intro Hno; [ reflexivity | ].
        cbn [map]. rewrite !nsum_cons. cbn [fst snd].
        assert (Hxu : x <> u) by (intro; subst; exact (proj1 (Hno dx) (or_introl eq_refl))).
        assert (Hxv : x <> v) by (intro; subst; exact (proj2 (Hno dx) (or_introl eq_refl))).
        replace (swap_id u v x) with x
          by (unfold swap_id; apply Nat.eqb_neq in Hxu; apply Nat.eqb_neq in Hxv; rewrite Hxu, Hxv; reflexivity).
        rewrite IH; [ reflexivity | ].
        intro d; split; intro Hc; [ exact (proj1 (Hno d) (or_intror Hc)) | exact (proj2 (Hno d) (or_intror Hc)) ]. }
      (* Induct directly over l using NoDup (map fst l)! *)
      clear Huniq. clearbody l. revert Hnd Hu Hv.
      induction l as [| [x dx] xs IH]; intros Hnd Hu Hv; [ destruct Hu | ].
      cbn in Hnd. inversion Hnd as [| ? ? Hni Hnd_xs]; subst. clear Hnd.
      destruct (Nat.eq_dec x u) as [-> | Hxu].
      - destruct Hu as [Eu | Hu_xs]; [ inversion Eu; subst dx | exfalso; apply Hni, (in_map fst _ (u, du)), Hu_xs ].
        destruct Hv as [Ev | Hv_xs]; [ inversion Ev; congruence | ].
        (* Now u does not occur in xs, and (v, dv) occurs once in xs! *)
        cbn [map]. rewrite !nsum_cons. cbn [fst snd].
        replace (swap_id u v u) with v by (unfold swap_id; rewrite Nat.eqb_refl; reflexivity).
        assert (Hxs_v :
          nsum (fun sd => w_of (fst sd) * snd sd)
               (map (fun sd => (swap_id u v (fst sd), snd sd)) xs) + w_of v * dv =
          nsum (fun sd => w_of (fst sd) * snd sd) xs + w_of u * dv).
        { clear IH. revert Hni Hnd_xs Hv_xs.
          induction xs as [| [y dy] ys IHy]; intros Hniu Hndy Hvy; [ destruct Hvy | ].
          cbn in Hndy. inversion Hndy as [| ? ? Hniy Hnd_ys]; subst. clear Hndy.
          assert (Hyu : y <> u) by (intro; subst; apply Hniu; left; reflexivity).
          destruct (Nat.eq_dec y v) as [-> | Hyv].
          - destruct Hvy as [Ey | Hvy_ys]; [ inversion Ey; subst dy | exfalso; apply Hniy, (in_map fst _ (v, dv)), Hvy_ys ].
            cbn [map]. rewrite !nsum_cons. cbn [fst snd].
            replace (swap_id u v v) with u
              by (unfold swap_id; apply Nat.eqb_neq in Hyu; rewrite Hyu, Nat.eqb_refl; reflexivity).
            pose proof (Hsum_other ys (fun d => conj
              (fun H => Hniu (or_intror (in_map fst _ (u, d) H)))
              (fun H => Hniy (in_map fst _ (v, d) H)))) as Hys.
            lia.
          - destruct Hvy as [Ey | Hvy_ys]; [ inversion Ey; congruence | ].
            cbn [map]. rewrite !nsum_cons. cbn [fst snd].
            replace (swap_id u v y) with y
              by (unfold swap_id; apply Nat.eqb_neq in Hyu; apply Nat.eqb_neq in Hyv; rewrite Hyu, Hyv; reflexivity).
            pose proof (IHy (fun H => Hniu (or_intror H)) Hnd_ys Hvy_ys). lia. }
        lia.
      - destruct (Nat.eq_dec x v) as [-> | Hxv].
        + destruct Hv as [Ev | Hv_xs]; [ inversion Ev; subst dx | exfalso; apply Hni, (in_map fst _ (v, dv)), Hv_xs ].
          destruct Hu as [Eu | Hu_xs]; [ inversion Eu; congruence | ].
          cbn [map]. rewrite !nsum_cons. cbn [fst snd].
          replace (swap_id u v v) with u
            by (unfold swap_id; apply Nat.eqb_neq in Hxu; rewrite Hxu, Nat.eqb_refl; reflexivity).
          assert (Hxs_u :
            nsum (fun sd => w_of (fst sd) * snd sd)
                 (map (fun sd => (swap_id u v (fst sd), snd sd)) xs) + w_of u * du =
            nsum (fun sd => w_of (fst sd) * snd sd) xs + w_of v * du).
          { clear IH. revert Hni Hnd_xs Hu_xs.
            induction xs as [| [y dy] ys IHy]; intros Hniv Hndy Huy; [ destruct Huy | ].
            cbn in Hndy. inversion Hndy as [| ? ? Hniy Hnd_ys]; subst. clear Hndy.
            assert (Hyv : y <> v) by (intro; subst; apply Hniv; left; reflexivity).
            destruct (Nat.eq_dec y u) as [-> | Hyu].
            - destruct Huy as [Ey | Huy_ys]; [ inversion Ey; subst dy | exfalso; apply Hniy, (in_map fst _ (u, du)), Huy_ys ].
              cbn [map]. rewrite !nsum_cons. cbn [fst snd].
              replace (swap_id u v u) with v by (unfold swap_id; rewrite Nat.eqb_refl; reflexivity).
              pose proof (Hsum_other ys (fun d => conj
                (fun H => Hniy (in_map fst _ (u, d) H))
                (fun H => Hniv (or_intror (in_map fst _ (v, d) H))))) as Hys.
              lia.
            - destruct Huy as [Ey | Huy_ys]; [ inversion Ey; congruence | ].
              cbn [map]. rewrite !nsum_cons. cbn [fst snd].
              replace (swap_id u v y) with y
                by (unfold swap_id; apply Nat.eqb_neq in Hyu; apply Nat.eqb_neq in Hyv; rewrite Hyu, Hyv; reflexivity).
              pose proof (IHy (fun H => Hniv (or_intror H)) Hnd_ys Huy_ys). lia. }
          lia.
        + destruct Hu as [Eu | Hu_xs]; [ inversion Eu; congruence | ].
          destruct Hv as [Ev | Hv_xs]; [ inversion Ev; congruence | ].
          cbn [map]. rewrite !nsum_cons. cbn [fst snd].
          replace (swap_id u v x) with x
            by (unfold swap_id; apply Nat.eqb_neq in Hxu; apply Nat.eqb_neq in Hxv; rewrite Hxu, Hxv; reflexivity).
          pose proof (IH Hnd_xs Hu_xs Hv_xs). lia. }
    assert (Hcross : w_of v * du + w_of u * dv <= w_of u * du + w_of v * dv) by nia.
    lia.
Qed.

Definition is_leaf_sym (s : nat) (t : CodeTree) : bool :=
  match t with CTLeaf x => x =? s | _ => false end.

Fixpoint has_sibling_at_depth (a b d : nat) (t : CodeTree) {struct t} : bool :=
  match t with
  | CTLeaf _ => false
  | CTNode l r =>
      match d with
      | O => false
      | S O => andb (is_leaf_sym a l) (is_leaf_sym b r)
      | S d' => orb (has_sibling_at_depth a b d' l) (has_sibling_at_depth a b d' r)
      end
  end.

Fixpoint has_sibling_pair (a b : nat) (t : CodeTree) : bool :=
  match t with
  | CTLeaf _ => false
  | CTNode l r =>
      orb (andb (is_leaf_sym a l) (is_leaf_sym b r))
          (orb (has_sibling_pair a b l) (has_sibling_pair a b r))
  end.

Lemma max_depth_sibling_exists : forall t : CodeTree,
  1 <= height t ->
  exists a b : nat,
    has_sibling_at_depth a b (height t) t = true.
Proof.
  induction t as [x | l IHl r IHr]; intro Hh; cbn [height] in Hh; [ lia | ].
  destruct (Nat.eq_dec (Nat.max (height l) (height r)) 0) as [Hz | Hnz].
  - destruct l as [al | ? ?]; [ | cbn [height] in Hz; lia ].
    destruct r as [ar | ? ?]; [ | cbn [height] in Hz; lia ].
    exists al, ar. cbn. rewrite !Nat.eqb_refl. reflexivity.
  - destruct (Nat.max_spec (height l) (height r)) as [[Hlt Hmax] | [Hge Hmax]].
    + destruct (IHr ltac:(lia)) as [a [b Hr]].
      exists a, b. change (height (CTNode l r)) with (S (Nat.max (height l) (height r))). rewrite Hmax.
      remember (height r) as hr eqn:Ehr in *. destruct hr as [| hr']; [ lia | ].
      change (has_sibling_at_depth a b (S (S hr')) (CTNode l r))
        with (orb (has_sibling_at_depth a b (S hr') l) (has_sibling_at_depth a b (S hr') r)).
      rewrite Hr, orb_true_r. reflexivity.
    + destruct (IHl ltac:(lia)) as [a [b Hl]].
      exists a, b. change (height (CTNode l r)) with (S (Nat.max (height l) (height r))). rewrite Hmax.
      remember (height l) as hl eqn:Ehl in *. destruct hl as [| hl']; [ lia | ].
      change (has_sibling_at_depth a b (S (S hl')) (CTNode l r))
        with (orb (has_sibling_at_depth a b (S hl') l) (has_sibling_at_depth a b (S hl') r)).
      rewrite Hl. reflexivity.
Qed.

Lemma sibling_at_depth_in_leaves : forall t a b d base,
  has_sibling_at_depth a b d t = true ->
  has_sibling_pair a b t = true /\
  In (a, base + d) (leaf_sym_depths t base) /\
  In (b, base + d) (leaf_sym_depths t base).
Proof.
  induction t as [x | l IHl r IHr]; intros a b d base H; cbn in H; [ discriminate | ].
  destruct d as [| [| d']]; [ discriminate | | ].
  - apply andb_true_iff in H. destruct H as [Hl Hr].
    destruct l as [xl | ? ?]; [ | cbn in *; discriminate ].
    destruct r as [xr | ? ?]; [ | cbn in *; discriminate ].
    cbn in Hl, Hr. apply Nat.eqb_eq in Hl. apply Nat.eqb_eq in Hr. subst xl xr.
    cbn. rewrite !Nat.eqb_refl, Nat.add_1_r.
    repeat split; auto.
  - apply orb_true_iff in H.
    cbn [leaf_sym_depths has_sibling_pair].
    replace (base + S (S d')) with (S base + S d') by lia.
    destruct H as [Hl | Hr].
    + destruct (IHl a b (S d') (S base) Hl) as [Hp [Ha Hb]].
      rewrite Hp, orb_true_l, orb_true_r.
      repeat split; try apply in_or_app; auto.
    + destruct (IHr a b (S d') (S base) Hr) as [Hp [Ha Hb]].
      rewrite Hp, !orb_true_r.
      repeat split; try apply in_or_app; auto.
Qed.

Lemma leaf_sym_depths_le_height : forall t s d base,
  In (s, d) (leaf_sym_depths t base) -> d <= base + height t.
Proof.
  intros t s d base H.
  apply (in_map snd) in H. rewrite leaf_sym_depths_snd in H. cbn in H.
  exact (depth_bound t base d H).
Qed.

Lemma has_sibling_pair_swap : forall u v a b t,
  has_sibling_pair a b t = true ->
  has_sibling_pair (swap_id u v a) (swap_id u v b) (swap_syms u v t) = true.
Proof.
  intros u v a b.
  assert (Hleaf : forall s tr, is_leaf_sym s tr = true ->
            is_leaf_sym (swap_id u v s) (swap_syms u v tr) = true).
  { intros s [x | ? ?] H; cbn in H; [ | discriminate ].
    apply Nat.eqb_eq in H; subst x. cbn. apply Nat.eqb_refl. }
  induction t as [x | l IHl r IHr]; intro H; cbn in H; [ discriminate | ].
  cbn [swap_syms has_sibling_pair].
  apply orb_true_iff in H. apply orb_true_iff.
  destruct H as [Hab | Hrec].
  - left. apply andb_true_iff in Hab. destruct Hab as [Ha Hb].
    rewrite (Hleaf a l Ha), (Hleaf b r Hb). reflexivity.
  - right. apply orb_true_iff in Hrec. apply orb_true_iff.
    destruct Hrec as [Hl | Hr]; [ left; apply IHl, Hl | right; apply IHr, Hr ].
Qed.

Lemma in_leaf_syms_depth : forall s t,
  In s (leaf_syms t) -> exists d, In (s, d) (leaf_sym_depths t 0).
Proof.
  intros s t H. unfold leaf_syms in H. apply in_map_iff in H.
  destruct H as [[s' d] [<- Hd]]. exists d. exact Hd.
Qed.

Lemma sibling_pair_distinct : forall a b t,
  NoDup (leaf_syms t) -> has_sibling_pair a b t = true -> a <> b.
Proof.
  intros a b. induction t as [x | l IHl r IHr]; intros Hnd H; cbn in H; [ discriminate | ].
  rewrite leaf_syms_node in Hnd.
  destruct (nodup_app_disjoint _ _ Hnd) as [Hndl [Hndr Hdisj]].
  apply orb_true_iff in H. destruct H as [Hab | Hrec].
  - apply andb_true_iff in Hab. destruct Hab as [Ha Hr].
    destruct l as [xl | ? ?]; [ | cbn in *; discriminate ].
    destruct r as [xr | ? ?]; [ | cbn in *; discriminate ].
    cbn in Ha, Hr. apply Nat.eqb_eq in Ha. apply Nat.eqb_eq in Hr. subst xl xr.
    intro Heq. subst b. apply (Hdisj a); unfold leaf_syms; cbn; left; reflexivity.
  - apply orb_true_iff in Hrec. destruct Hrec as [Hl | Hr]; [ exact (IHl Hndl Hl) | exact (IHr Hndr Hr) ].
Qed.

(** Exchange Lemma: given any valid CodeTree t for syms with sorted lightest pair (s1, s2),
    there exists a CodeTree t' with the same symbol multiset, cost <= cost t, and
    having (s1, s2) as sibling leaves! *)
Lemma exchange_min_pair_to_siblings :
  forall (w_of : nat -> nat) (s1 s2 : nat) (rest : list nat) (t : CodeTree),
    let syms := s1 :: s2 :: rest in
    NoDup syms ->
    SortedSyms w_of syms ->
    Permutation (leaf_syms t) syms ->
    exists t' : CodeTree,
      Permutation (leaf_syms t') syms /\
      has_sibling_pair s1 s2 t' = true /\
      weighted_leaf_cost w_of t' <= weighted_leaf_cost w_of t.
Proof.
  intros w_of s1 s2 rest t syms Hnd Hsort Hperm.
  assert (Hnd_t : NoDup (leaf_syms t))
    by (exact (Permutation_NoDup (Permutation_sym Hperm) Hnd)).
  assert (Hh : 1 <= height t).
  { destruct t as [x | l r]; [ | cbn; lia ].
    pose proof (Permutation_length Hperm) as Hlen. unfold leaf_syms, syms in Hlen. cbn in Hlen. lia. }
  destruct (max_depth_sibling_exists t Hh) as [a0 [b0 Hsib0]].
  (* First, if s1 = b0, swap a0 and b0 at equal depth H (cost unchanged!) so the right sibling is <> s1! *)
  assert (Hstep0 :
    exists (t0 : CodeTree) (a b : nat),
      Permutation (leaf_syms t0) syms /\
      has_sibling_pair a b t0 = true /\
      In (a, height t) (leaf_sym_depths t0 0) /\
      In (b, height t) (leaf_sym_depths t0 0) /\
      (forall s d, In (s, d) (leaf_sym_depths t0 0) -> d <= height t) /\
      s1 <> b /\
      weighted_leaf_cost w_of t0 <= weighted_leaf_cost w_of t).
  { destruct (sibling_at_depth_in_leaves t a0 b0 (height t) 0 Hsib0) as [Hp0 [Ha0 Hb0]].
    cbn [Nat.add] in Ha0, Hb0.
    pose proof (sibling_pair_distinct a0 b0 t Hnd_t Hp0) as Hab0.
    destruct (Nat.eq_dec s1 b0) as [-> | Hs1b0].
    - set (t0 := swap_syms a0 b0 t).
      assert (Ha0_in : In a0 syms)
        by (eapply Permutation_in; [ exact Hperm | unfold leaf_syms; exact (in_map fst _ (a0, height t) Ha0) ]).
      assert (Hb0_in : In b0 syms)
        by (eapply Permutation_in; [ exact Hperm | unfold leaf_syms; exact (in_map fst _ (b0, height t) Hb0) ]).
      exists t0, b0, a0.
      assert (Hp_t0 : Permutation (leaf_syms t0) syms)
        by (apply swap_syms_perm; assumption).
      assert (Hsib_t0 : has_sibling_pair b0 a0 t0 = true).
      { pose proof (has_sibling_pair_swap a0 b0 a0 b0 t Hp0) as Hs.
        unfold swap_id in Hs at 1 2.
        rewrite Nat.eqb_refl in Hs.
        destruct (b0 =? a0) eqn:Eba; [ apply Nat.eqb_eq in Eba; congruence | ].
        rewrite Nat.eqb_refl in Hs. exact Hs. }
      assert (Ha_t0 : In (b0, height t) (leaf_sym_depths t0 0)).
      { unfold t0. rewrite leaf_sym_depths_swap. apply in_map_iff.
        exists (a0, height t). split; [ cbn; unfold swap_id; rewrite Nat.eqb_refl; reflexivity | exact Ha0 ]. }
      assert (Hb_t0 : In (a0, height t) (leaf_sym_depths t0 0)).
      { unfold t0. rewrite leaf_sym_depths_swap. apply in_map_iff.
        exists (b0, height t). split; [ cbn; unfold swap_id; destruct (b0 =? a0) eqn:E; [ apply Nat.eqb_eq in E; congruence | rewrite Nat.eqb_refl; reflexivity ] | exact Hb0 ]. }
      assert (Hle_h : forall s d, In (s, d) (leaf_sym_depths t0 0) -> d <= height t).
      { intros s d Hsd. unfold t0 in Hsd. rewrite leaf_sym_depths_swap in Hsd.
        apply in_map_iff in Hsd. destruct Hsd as [[sx dx] [Heq Hx]].
        inversion Heq; subst. exact (leaf_sym_depths_le_height t sx d 0 Hx). }
      (* Equal-depth swap has identical cost (apply swap_syms_cost_le ordering w_of a0 vs w_of b0)! *)
      assert (Hcost_t0 : weighted_leaf_cost w_of t0 <= weighted_leaf_cost w_of t).
      { destruct (Nat.le_ge_cases (w_of a0) (w_of b0)) as [Hle_w | Hge_w].
        - exact (swap_syms_cost_le w_of a0 b0 (height t) (height t) t Hnd_t Ha0 Hb0 Hle_w (le_n _)).
        - assert (Hsym_swap : swap_syms a0 b0 t = swap_syms b0 a0 t).
          { clear -Hab0. induction t as [x | l IHl r IHr]; cbn; [ f_equal | congruence ].
            destruct (x =? a0) eqn:Ea, (x =? b0) eqn:Eb; auto.
            apply Nat.eqb_eq in Ea; apply Nat.eqb_eq in Eb; congruence. }
          unfold t0. rewrite Hsym_swap.
          exact (swap_syms_cost_le w_of b0 a0 (height t) (height t) t Hnd_t Hb0 Ha0 Hge_w (le_n _)). }
      repeat split; auto.
    - exists t, a0, b0.
      repeat split; auto.
      intros s d Hsd. exact (leaf_sym_depths_le_height t s d 0 Hsd). }
  destruct Hstep0 as [t0 [a [b [Hperm0 [Hsib0' [Ha [Hb [Hmax0 [Hs1b Hcost0]]]]]]]]].
  assert (Hnd0 : NoDup (leaf_syms t0))
    by (exact (Permutation_NoDup (Permutation_sym Hperm0) Hnd)).
  (* Swap 1: swap s1 with a in t0! *)
  set (t1 := swap_syms s1 a t0).
  assert (Hs1_in : In s1 syms) by (left; reflexivity).
  assert (Ha_in : In a syms)
    by (eapply Permutation_in; [ exact Hperm0 | unfold leaf_syms; exact (in_map fst _ (a, height t) Ha) ]).
  assert (Hb_in : In b syms)
    by (eapply Permutation_in; [ exact Hperm0 | unfold leaf_syms; exact (in_map fst _ (b, height t) Hb) ]).
  assert (Hperm1 : Permutation (leaf_syms t1) syms)
    by (apply swap_syms_perm; assumption).
  assert (Hnd1 : NoDup (leaf_syms t1))
    by (exact (Permutation_NoDup (Permutation_sym Hperm1) Hnd)).
  assert (Hs1_t0 : In s1 (leaf_syms t0))
    by (eapply Permutation_in; [ apply Permutation_sym, Hperm0 | exact Hs1_in ]).
  destruct (in_leaf_syms_depth s1 t0 Hs1_t0) as [ds1 Hds1].
  assert (Hcost1 : weighted_leaf_cost w_of t1 <= weighted_leaf_cost w_of t0).
  { apply (swap_syms_cost_le w_of s1 a ds1 (height t) t0 Hnd0 Hds1 Ha).
    - exact (sorted_syms_head_le w_of s1 (s2 :: rest) a Hsort Ha_in).
    - exact (Hmax0 s1 ds1 Hds1). }
  pose proof (sibling_pair_distinct a b t0 Hnd0 Hsib0') as Hab.
  assert (Hsib1 : has_sibling_pair s1 b t1 = true).
  { pose proof (has_sibling_pair_swap s1 a a b t0 Hsib0') as Hs.
    replace (swap_id s1 a a) with s1 in Hs
      by (unfold swap_id; destruct (a =? s1) eqn:E; [ apply Nat.eqb_eq in E; congruence | rewrite Nat.eqb_refl; reflexivity ]).
    replace (swap_id s1 a b) with b in Hs
      by (unfold swap_id; destruct (b =? s1) eqn:E1; [ apply Nat.eqb_eq in E1; congruence | destruct (b =? a) eqn:E2; [ apply Nat.eqb_eq in E2; congruence | reflexivity ] ]).
    exact Hs. }
  assert (Hb_t1 : In (b, height t) (leaf_sym_depths t1 0)).
  { unfold t1. rewrite leaf_sym_depths_swap. apply in_map_iff.
    exists (b, height t). split; [ cbn; unfold swap_id; destruct (b =? s1) eqn:E1; [ apply Nat.eqb_eq in E1; congruence | destruct (b =? a) eqn:E2; [ apply Nat.eqb_eq in E2; congruence | reflexivity ] ] | exact Hb ]. }
  assert (Hmax1 : forall s d, In (s, d) (leaf_sym_depths t1 0) -> d <= height t).
  { intros s d Hsd. unfold t1 in Hsd. rewrite leaf_sym_depths_swap in Hsd.
    apply in_map_iff in Hsd. destruct Hsd as [[sx dx] [Heq Hx]].
    inversion Heq; subst. exact (Hmax0 sx d Hx). }
  (* Swap 2: swap s2 with b in t1 (note s1 <> s2 and s1 <> b, so s1 is untouched!) *)
  set (t2 := swap_syms s2 b t1).
  assert (Hs2_in : In s2 syms) by (right; left; reflexivity).
  assert (Hs1_ne_s2 : s1 <> s2).
  { inversion Hnd; subst. intro Heq; subst s2. apply H1; left; reflexivity. }
  assert (Hb_in_tail : In b (s2 :: rest)).
  { destruct Hb_in as [<- | Htl]; [ congruence | exact Htl ]. }
  assert (Hsort_tail : SortedSyms w_of (s2 :: rest))
    by (inversion Hsort; assumption).
  assert (Hperm2 : Permutation (leaf_syms t2) syms)
    by (apply swap_syms_perm; assumption).
  assert (Hs2_t1 : In s2 (leaf_syms t1))
    by (eapply Permutation_in; [ apply Permutation_sym, Hperm1 | exact Hs2_in ]).
  destruct (in_leaf_syms_depth s2 t1 Hs2_t1) as [ds2 Hds2].
  assert (Hcost2 : weighted_leaf_cost w_of t2 <= weighted_leaf_cost w_of t1).
  { apply (swap_syms_cost_le w_of s2 b ds2 (height t) t1 Hnd1 Hds2 Hb_t1).
    - exact (sorted_syms_head_le w_of s2 rest b Hsort_tail Hb_in_tail).
    - exact (Hmax1 s2 ds2 Hds2). }
  assert (Hsib2 : has_sibling_pair s1 s2 t2 = true).
  { pose proof (has_sibling_pair_swap s2 b s1 b t1 Hsib1) as Hs.
    replace (swap_id s2 b s1) with s1 in Hs
      by (unfold swap_id; destruct (s1 =? s2) eqn:E1; [ apply Nat.eqb_eq in E1; congruence | destruct (s1 =? b) eqn:E2; [ apply Nat.eqb_eq in E2; congruence | reflexivity ] ]).
    replace (swap_id s2 b b) with s2 in Hs
      by (unfold swap_id; destruct (b =? s2) eqn:E1; [ apply Nat.eqb_eq in E1; congruence | rewrite Nat.eqb_refl; reflexivity ]).
    exact Hs. }
  exists t2. repeat split; [ exact Hperm2 | exact Hsib2 | lia ].
Qed.

(** Contraction of sibling pair (CTNode (CTLeaf s1) (CTLeaf s2)) into CTLeaf s_new. *)
Fixpoint contract_pair (s1 s2 s_new : nat) (t : CodeTree) : CodeTree :=
  match t with
  | CTLeaf x => CTLeaf x
  | CTNode l r =>
      if andb (is_leaf_sym s1 l) (is_leaf_sym s2 r)
      then CTLeaf s_new
      else CTNode (contract_pair s1 s2 s_new l) (contract_pair s1 s2 s_new r)
  end.

Lemma contract_pair_not_has : forall s1 s2 s_new t,
  has_sibling_pair s1 s2 t = false -> contract_pair s1 s2 s_new t = t.
Proof.
  intros s1 s2 s_new. induction t as [x | l IHl r IHr]; intro H; cbn in *; [ reflexivity | ].
  apply orb_false_elim in H. destruct H as [Hab Hrec].
  apply orb_false_elim in Hrec. destruct Hrec as [Hl Hr].
  rewrite Hab, IHl, IHr; auto.
Qed.

Lemma has_sibling_in_leaves : forall s1 s2 t,
  has_sibling_pair s1 s2 t = true -> In s1 (leaf_syms t) /\ In s2 (leaf_syms t).
Proof.
  intros s1 s2. induction t as [x | l IHl r IHr]; intro H; cbn in H; [ discriminate | ].
  rewrite leaf_syms_node. apply orb_true_iff in H.
  destruct H as [Hab | Hrec].
  - apply andb_true_iff in Hab. destruct Hab as [H1 H2].
    destruct l as [xl | ? ?]; [ | cbn in *; discriminate ].
    destruct r as [xr | ? ?]; [ | cbn in *; discriminate ].
    cbn in H1, H2. apply Nat.eqb_eq in H1. apply Nat.eqb_eq in H2. subst xl xr.
    unfold leaf_syms; cbn; split; auto.
  - apply orb_true_iff in Hrec. destruct Hrec as [Hl | Hr].
    + destruct (IHl Hl). split; apply in_or_app; auto.
    + destruct (IHr Hr). split; apply in_or_app; auto.
Qed.

Lemma contract_pair_spec :
  forall (w_of : nat -> nat) (s1 s2 s_new : nat) (t : CodeTree),
    let w_of' := fun s => if s =? s_new then w_of s1 + w_of s2 else w_of s in
    NoDup (leaf_syms t) ->
    ~ In s_new (leaf_syms t) ->
    has_sibling_pair s1 s2 t = true ->
    exists pre post,
      leaf_syms t = pre ++ s1 :: s2 :: post /\
      leaf_syms (contract_pair s1 s2 s_new t) = pre ++ s_new :: post /\
      subtree_weight w_of' (contract_pair s1 s2 s_new t) = subtree_weight w_of t /\
      internal_weight_sum w_of t =
        internal_weight_sum w_of' (contract_pair s1 s2 s_new t) + (w_of s1 + w_of s2).
Proof.
  intros w_of s1 s2 s_new t w_of'.
  assert (Hunchanged : forall u, ~ In s_new (leaf_syms u) ->
            subtree_weight w_of' u = subtree_weight w_of u /\
            internal_weight_sum w_of' u = internal_weight_sum w_of u).
  { induction u as [x | ul IHl ur IHr]; intro Hni.
    - unfold leaf_syms in Hni. cbn in *. unfold w_of'.
      destruct (x =? s_new) eqn:E; [ apply Nat.eqb_eq in E; exfalso; apply Hni; left; congruence | auto ].
    - rewrite leaf_syms_node in Hni. cbn.
      destruct (IHl (fun H => Hni (in_or_app _ _ _ (or_introl H)))).
      destruct (IHr (fun H => Hni (in_or_app _ _ _ (or_intror H)))). lia. }
  induction t as [x | l IHl r IHr]; intros Hnd Hfresh Hsib; [ cbn in Hsib; discriminate | ].
  rewrite leaf_syms_node in Hnd, Hfresh.
  destruct (nodup_app_disjoint _ _ Hnd) as [Hndl [Hndr Hdisj]].
  cbn [contract_pair has_sibling_pair] in Hsib |- *.
  destruct (andb (is_leaf_sym s1 l) (is_leaf_sym s2 r)) eqn:Etop.
  - apply andb_true_iff in Etop. destruct Etop as [Hl1 Hr2].
    destruct l as [xl | ? ?]; [ | cbn in *; discriminate ].
    destruct r as [xr | ? ?]; [ | cbn in *; discriminate ].
    cbn in Hl1, Hr2. apply Nat.eqb_eq in Hl1. apply Nat.eqb_eq in Hr2. subst xl xr.
    exists [], []. unfold leaf_syms, w_of'. cbn. rewrite Nat.eqb_refl.
    repeat split; lia.
  - cbn [orb] in Hsib. apply orb_true_iff in Hsib.
    destruct Hsib as [Hl | Hr].
    + destruct (has_sibling_in_leaves s1 s2 l Hl) as [Hs1l _].
      assert (Hr_false : has_sibling_pair s1 s2 r = false).
      { destruct (has_sibling_pair s1 s2 r) eqn:Er; [ | reflexivity ].
        destruct (has_sibling_in_leaves s1 s2 r Er) as [Hs1r _].
        exfalso; exact (Hdisj s1 Hs1l Hs1r). }
      rewrite (contract_pair_not_has s1 s2 s_new r Hr_false).
      destruct (IHl Hndl (fun H => Hfresh (in_or_app _ _ _ (or_introl H))) Hl)
        as [pre [post [El [Ecl [Hwl Hil]]]]].
      destruct (Hunchanged r (fun H => Hfresh (in_or_app _ _ _ (or_intror H)))) as [Hwr Hir].
      exists pre, (post ++ leaf_syms r).
      rewrite !leaf_syms_node, El, Ecl, <- !app_assoc. cbn [app subtree_weight internal_weight_sum].
      repeat split; lia.
    + destruct (has_sibling_in_leaves s1 s2 r Hr) as [Hs1r _].
      assert (Hl_false : has_sibling_pair s1 s2 l = false).
      { destruct (has_sibling_pair s1 s2 l) eqn:El; [ | reflexivity ].
        destruct (has_sibling_in_leaves s1 s2 l El) as [Hs1l _].
        exfalso; exact (Hdisj s1 Hs1l Hs1r). }
      rewrite (contract_pair_not_has s1 s2 s_new l Hl_false).
      destruct (IHr Hndr (fun H => Hfresh (in_or_app _ _ _ (or_intror H))) Hr)
        as [pre [post [Er [Ecr [Hwr Hir]]]]].
      destruct (Hunchanged l (fun H => Hfresh (in_or_app _ _ _ (or_introl H)))) as [Hwl Hil].
      exists (leaf_syms l ++ pre), post.
      rewrite !leaf_syms_node, Er, Ecr, <- !app_assoc. cbn [subtree_weight internal_weight_sum].
      repeat split; lia.
Qed.

(** ★★ GLOBAL OPTIMALITY OF HUFFMAN'S TREE OVER ALL FULL BINARY PREFIX TREES (0 axioms):
    For any duplicate-free non-empty alphabet syms and weight function w_of,
    huffman_tree w_of syms achieves the MINIMUM weighted code length
      sum_{s in syms} w_of(s) * depth(s)
    among ALL full binary CodeTrees t whose leaves are a permutation of syms! *)
Lemma huffman_build_rec_irrel :
  forall fuel1 fuel2 w_of syms,
    length syms <= S fuel1 ->
    length syms <= S fuel2 ->
    huffman_build_rec fuel1 w_of syms = huffman_build_rec fuel2 w_of syms.
Proof.
  induction fuel1 as [| f1 IH]; intros [| f2] w_of syms H1 H2;
    cbn [huffman_build_rec];
    pose proof (Permutation_length (sort_syms_perm w_of syms)) as Hlen;
    destruct (sort_syms w_of syms) as [| s1 [| s2 rest]]; auto;
    try (cbn in Hlen; lia).
  f_equal. apply IH; cbn in Hlen |- *; lia.
Qed.

Theorem huffman_optimal_every_tree :
  forall (w_of : nat -> nat) (syms : list nat) (t : CodeTree),
    syms <> [] ->
    NoDup syms ->
    Permutation (leaf_syms t) syms ->
    weighted_leaf_cost w_of (huffman_tree w_of syms) <= weighted_leaf_cost w_of t.
Proof.
  intros w_of syms t Hne Hnd Hperm.
  unfold huffman_tree.
  remember (length syms) as fuel eqn:Ef.
  assert (Hlen : length syms <= fuel) by lia. clear Ef.
  revert w_of syms t Hne Hnd Hperm Hlen.
  induction fuel as [| fuel' IH]; intros w_of syms t Hne Hnd Hperm Hlen.
  - destruct syms; [ congruence | cbn in Hlen; lia ].
  - cbn [huffman_build_rec].
    pose proof (sort_syms_perm w_of syms) as Hps.
    pose proof (sort_syms_sorted w_of syms) as Hss.
    pose proof (Permutation_NoDup (Permutation_sym Hps) Hnd) as Hnds.
    pose proof (Permutation_length Hps) as Hlens.
    destruct (sort_syms w_of syms) as [| s1 [| s2 rest]] eqn:Es.
    + symmetry in Hlens. destruct syms; [ congruence | cbn in Hlens; lia ].
    + rewrite weighted_leaf_cost_eq_internal. cbn. lia.
    + set (s_new := S (list_max_nat (s1 :: s2 :: rest))).
      set (w_of' := fun s => if s =? s_new then w_of s1 + w_of s2 else w_of s).
      assert (Hperm_sorted : Permutation (leaf_syms t) (s1 :: s2 :: rest))
        by (eapply Permutation_trans; [ exact Hperm | apply Permutation_sym, Hps ]).
      destruct (exchange_min_pair_to_siblings w_of s1 s2 rest t Hnds Hss Hperm_sorted)
        as [t' [Hperm_t' [Hsib_t' Hcost_t']]].
      assert (Hnd_t' : NoDup (leaf_syms t'))
        by (exact (Permutation_NoDup (Permutation_sym Hperm_t') Hnds)).
      assert (Hfresh_list : ~ In s_new (s1 :: s2 :: rest)).
      { intro H. pose proof (list_max_nat_ge _ _ H). unfold s_new in *. lia. }
      assert (Hfresh_t' : ~ In s_new (leaf_syms t')).
      { intro H. apply Hfresh_list. eapply Permutation_in; [ exact Hperm_t' | exact H ]. }
      destruct (contract_pair_spec w_of s1 s2 s_new t' Hnd_t' Hfresh_t' Hsib_t')
        as [pre [post [Et' [Ect' [_ Hicost_t']]]]].
      set (t_red := contract_pair s1 s2 s_new t') in *.
      assert (Hperm_red : Permutation (leaf_syms t_red) (s_new :: rest)).
      { rewrite Ect'. apply Permutation_sym.
        eapply Permutation_trans; [ | apply Permutation_middle ].
        apply perm_skip.
        apply (Permutation_cons_inv (a := s2)), (Permutation_cons_inv (a := s1)).
        eapply Permutation_trans; [ apply Permutation_sym, Hperm_t' | ].
        rewrite Et'.
        apply Permutation_sym, Permutation_cons_app, Permutation_middle. }
      assert (Hnd' : NoDup (s_new :: rest)).
      { inversion Hnds as [| ? ? _ H1]; subst. inversion H1 as [| ? ? _ H2]; subst.
        constructor; [ intro Hr; apply Hfresh_list; right; right; exact Hr | exact H2 ]. }
      assert (Hlen' : length (s_new :: rest) <= fuel') by (cbn in Hlens |- *; lia).
      pose proof (IH w_of' (s_new :: rest) t_red ltac:(discriminate) Hnd' Hperm_red Hlen') as Hopt_red.
      (* Relate huffman_build_rec fuel' to huffman_tree *)
      assert (Hvalid_hred : Permutation (leaf_syms (huffman_build_rec fuel' w_of' (s_new :: rest))) (s_new :: rest)).
      { rewrite (huffman_build_rec_irrel fuel' (length (s_new :: rest)) w_of' (s_new :: rest))
          by (cbn in Hlens |- *; lia).
        exact (huffman_tree_valid w_of' (s_new :: rest) ltac:(discriminate) Hnd'). }
      pose proof (Permutation_NoDup (Permutation_sym Hvalid_hred) Hnd') as Hnd_hred.
      assert (Hin_hred : In s_new (leaf_syms (huffman_build_rec fuel' w_of' (s_new :: rest)))).
      { eapply Permutation_in; [ apply Permutation_sym, Hvalid_hred | left; reflexivity ]. }
      destruct (expand_leaf_perm_and_cost w_of s_new s1 s2 _ Hnd_hred Hin_hred)
        as [_ [_ [_ [_ [_ Hicost_huff]]]]].
      rewrite !weighted_leaf_cost_eq_internal in *.
      unfold w_of' in *.
      lia.
Qed.

(** ★★ HUFFMAN TREE WITHIN ONE BIT OF SHANNON ENTROPY (0 axioms):
    Combining global optimality of huffman_tree with shannon_fano_tree gives
    H(p) <= avg_huffman_len < H(p) + 1 (and exact whole-number sandwich)! *)
Definition huffman_tree_for_counts (cs : list nat) : CodeTree :=
  huffman_tree (fun s => nth s cs 0) (seq 0 (length cs)).

Theorem huffman_within_one_bit_of_entropy : forall cs : list nat,
  counts cs ->
  let t_h := huffman_tree_for_counts cs in
  let cs_h := tree_counts cs t_h in
  let L_h := record_length t_h cs_h in
  let N := whole cs in
    (N ^ N <= 2 ^ L_h * self_powers cs)%nat /\
    (2 ^ L_h * self_powers cs < 2 ^ N * N ^ N)%nat /\
    (forall eps : Q, (0 < eps)%Q ->
       exists K : nat, forall k : nat, (K <= k)%nat ->
         (shannon cs k <= qn L_h / qn N + eps /\
          qn L_h / qn N < shannon cs k + 1)%Q).
Proof.
  intros cs Hcs t_h cs_h L_h N.
  assert (Hseq_ne : seq 0 (length cs) <> []).
  { destruct cs; [ destruct Hcs; congruence | cbn; discriminate ]. }
  assert (Hseq_nd : NoDup (seq 0 (length cs))) by apply seq_NoDup.
  pose proof (huffman_tree_valid (fun s => nth s cs 0) (seq 0 (length cs)) Hseq_ne Hseq_nd) as Hperm_h.
  fold t_h in Hperm_h.
  pose proof (perm_nth_seq cs (leaf_syms t_h) Hperm_h) as Hperm_csh.
  fold cs_h in Hperm_csh.
  destruct (shannon_fano_tree_within_one_bit_whole cs Hcs) as [Hperm_sf [_ [Hlo_sf Hhi_sf]]].
  set (t_sf := shannon_fano_tree cs) in *.
  pose proof (huffman_optimal_every_tree (fun s => nth s cs 0) (seq 0 (length cs)) t_sf
                Hseq_ne Hseq_nd Hperm_sf) as Hle_cost.
  change (huffman_tree (fun s => nth s cs 0) (seq 0 (length cs))) with t_h in Hle_cost.
  rewrite !weighted_leaf_cost_is_record_length in Hle_cost.
  fold cs_h in Hle_cost. fold L_h in Hle_cost.
  assert (Hlen_csh : length cs_h = length (leaf_depths t_h 0)).
  { unfold cs_h, tree_counts, leaf_syms. rewrite length_map, <- leaf_sym_depths_snd, !length_map. reflexivity. }
  assert (Hsum_csh : list_sum cs_h = N).
  { unfold N, whole. rewrite <- (map_id cs_h), <- (map_id cs).
    apply (perm_nsum (fun x => x) cs_h cs Hperm_csh). }
  assert (Hprod_csh : prod_list (map (fun c => c ^ c) cs_h) = self_powers cs).
  { apply (perm_nprod (fun c => c ^ c) cs_h cs Hperm_csh). }
  assert (Hlo_h : N ^ N <= 2 ^ L_h * self_powers cs).
  { pose proof (tree_is_not_shorter_than_entropy t_h cs_h Hlen_csh) as Hlow.
    rewrite Hsum_csh, Hprod_csh in Hlow. exact Hlow. }
  assert (Hhi_h : 2 ^ L_h * self_powers cs < 2 ^ N * N ^ N).
  { change (list_sum cs) with N in Hhi_sf.
    change (prod_list (map (fun c => c ^ c) cs)) with (self_powers cs) in Hhi_sf.
    eapply Nat.le_lt_trans; [ | exact Hhi_sf ].
    apply Nat.mul_le_mono_r, Nat.pow_le_mono_r; [ lia | exact Hle_cost ]. }
  repeat split; [ exact Hlo_h | exact Hhi_h | ].
  exact (whole_sandwich_to_shannon_process cs L_h Hcs Hlo_h Hhi_h).
Qed.

(* ===================================================================== *)
(*  3. Quantitative Shannon <-> Kolmogorov Expected Complexity Bridge    *)
(* ===================================================================== *)

(** Prefix relation on binary description strings (list bool). *)
Fixpoint is_prefix_bits (p q : list bool) : bool :=
  match p, q with
  | [], _ => true
  | x :: xs, y :: ys => andb (Bool.eqb x y) (is_prefix_bits xs ys)
  | _ :: _, [] => false
  end.

Lemma is_prefix_bits_spec : forall p q,
  is_prefix_bits p q = true <-> exists r, q = p ++ r.
Proof.
  induction p as [| x xs IH]; intros [| y ys]; cbn.
  - split; [ intros _; exists []; reflexivity | reflexivity ].
  - split; [ intros _; exists (y :: ys); reflexivity | reflexivity ].
  - split; [ discriminate | intros [r Hr]; discriminate ].
  - rewrite andb_true_iff, Bool.eqb_true_iff, IH.
    split.
    + intros [-> [r ->]]. exists r. reflexivity.
    + intros [r Hr]. inversion Hr; subst. split; [ reflexivity | exists r; reflexivity ].
Qed.

Definition prefix_free_list (ps : list (list bool)) : Prop :=
  forall p q, In p ps -> In q ps -> is_prefix_bits p q = true -> p = q.

(** General Kraft inequality in whole numbers for ANY prefix-free duplicate-free
    family of binary strings bounded in length by M! *)
Theorem prefix_free_kraft_whole : forall (M : nat) (ps : list (list bool)),
  NoDup ps ->
  prefix_free_list ps ->
  (forall p, In p ps -> length p <= M) ->
  nsum (fun p => 2 ^ (M - length p)) ps <= 2 ^ M.
Proof.
  induction M as [| M' IH]; intros ps Hnd Hpf Hlen.
  - destruct ps as [| p0 [| p1 rest]].
    + unfold nsum; cbn; lia.
    + pose proof (Hlen p0 (or_introl eq_refl)) as Hp0.
      destruct p0; [ unfold nsum; cbn; lia | cbn in Hp0; lia ].
    + pose proof (Hlen p0 (or_introl eq_refl)) as Hp0.
      pose proof (Hlen p1 (or_intror (or_introl eq_refl))) as Hp1.
      destruct p0; [ | cbn in Hp0; lia ].
      destruct p1; [ | cbn in Hp1; lia ].
      inversion Hnd; subst. exfalso; apply H1; left; reflexivity.
  - destruct (in_dec (list_eq_dec Bool.bool_dec) [] ps) as [Hnil | Hnonil].
    + (* If [] is in ps, prefix-freeness forces every p in ps to be [], so ps = [[]]! *)
      assert (Honly : forall p, In p ps -> p = []).
      { intros p Hp. symmetry. apply (Hpf [] p Hnil Hp). reflexivity. }
      destruct ps as [| a [| b rest]]; [ unfold nsum; cbn; lia | | ].
      * rewrite (Honly a (or_introl eq_refl)). unfold nsum; cbn. replace (S M' - 0) with (S M') by lia. lia.
      * rewrite (Honly a (or_introl eq_refl)), (Honly b (or_intror (or_introl eq_refl))) in Hnd.
        inversion Hnd; subst. exfalso; apply H1; left; reflexivity.
    + (* Every p in ps is non-empty: partition into false :: p' and true :: p'! *)
      set (ps0 := flat_map (fun p => match p with false :: t => [t] | _ => [] end) ps).
      set (ps1 := flat_map (fun p => match p with true :: t => [t] | _ => [] end) ps).
      assert (Hin0 : forall t, In t ps0 <-> In (false :: t) ps).
      { intro t. unfold ps0. rewrite in_flat_map. split.
        - intros [[| [|] u] [Hu Ht]]; cbn in Ht; try contradiction.
          destruct Ht as [<- | []]. exact Hu.
        - intro H. exists (false :: t). cbn; auto. }
      assert (Hin1 : forall t, In t ps1 <-> In (true :: t) ps).
      { intro t. unfold ps1. rewrite in_flat_map. split.
        - intros [[| [|] u] [Hu Ht]]; cbn in Ht; try contradiction.
          destruct Ht as [<- | []]. exact Hu.
        - intro H. exists (true :: t). cbn; auto. }
      assert (Hnd0 : NoDup ps0).
      { unfold ps0. clear -Hnd. induction ps as [| p xs IHxs]; cbn; [ constructor | ].
        inversion Hnd as [| ? ? Hni Hnd_xs]; subst.
        destruct p as [| [|] t]; auto.
        cbn. constructor; [ | apply IHxs; exact Hnd_xs ].
        intro Hin. rewrite in_flat_map in Hin.
        destruct Hin as [[| [|] u] [Hu Ht]]; cbn in Ht; try contradiction.
        destruct Ht as [<- | []]. contradiction. }
      assert (Hnd1 : NoDup ps1).
      { unfold ps1. clear -Hnd. induction ps as [| p xs IHxs]; cbn; [ constructor | ].
        inversion Hnd as [| ? ? Hni Hnd_xs]; subst.
        destruct p as [| [|] t]; auto.
        cbn. constructor; [ | apply IHxs; exact Hnd_xs ].
        intro Hin. rewrite in_flat_map in Hin.
        destruct Hin as [[| [|] u] [Hu Ht]]; cbn in Ht; try contradiction.
        destruct Ht as [<- | []]. contradiction. }
      assert (Hpf0 : prefix_free_list ps0).
      { intros a b Ha Hb Hab. apply Hin0 in Ha. apply Hin0 in Hb.
        assert (E : false :: a = false :: b) by (apply Hpf; [ exact Ha | exact Hb | cbn; exact Hab ]).
         congruence. }
      assert (Hpf1 : prefix_free_list ps1).
      { intros a b Ha Hb Hab. apply Hin1 in Ha. apply Hin1 in Hb.
        assert (E : true :: a = true :: b) by (apply Hpf; [ exact Ha | exact Hb | cbn; exact Hab ]).
        congruence. }
      assert (Hlen0 : forall t, In t ps0 -> length t <= M')
        by (intros t Ht; apply Hin0 in Ht; pose proof (Hlen _ Ht) as H; cbn in H; lia).
      assert (Hlen1 : forall t, In t ps1 -> length t <= M')
        by (intros t Ht; apply Hin1 in Ht; pose proof (Hlen _ Ht) as H; cbn in H; lia).
      assert (Hsplit_sum :
        nsum (fun p => 2 ^ (S M' - length p)) ps =
        nsum (fun t => 2 ^ (M' - length t)) ps0 + nsum (fun t => 2 ^ (M' - length t)) ps1).
      { unfold ps0, ps1. clear -Hnonil.
        induction ps as [| p xs IHxs]; [ reflexivity | ].
        destruct p as [| b t]; [ exfalso; apply Hnonil; left; reflexivity | ].
        pose proof (IHxs (fun H => Hnonil (or_intror H))) as Hrec.
        destruct b; cbn [flat_map app]; rewrite !nsum_cons.
        * change (length (true :: t)) with (S (length t)).
          replace (S M' - S (length t)) with (M' - length t) by lia. lia.
        * change (length (false :: t)) with (S (length t)).
          replace (S M' - S (length t)) with (M' - length t) by lia. lia. }
      rewrite Hsplit_sum.
      pose proof (IH ps0 Hnd0 Hpf0 Hlen0).
      pose proof (IH ps1 Hnd1 Hpf1 Hlen1).
      change (2 ^ S M') with (2 * 2 ^ M'). lia.
Qed.

(** Self-delimiting prefix-free wrapper sd(p) for ANY binary string p:
    encodes length p in binary (bitlen(length p) bits), doubles each length bit,
    inserts delimiter [false; true], and appends p verbatim!
    Overhead is EXACTLY 2 * bitlen(|p|) + 2 bits! *)
Fixpoint pos_to_bits (p : positive) : list bool :=
  match p with
  | xH => [true]
  | xO q => false :: pos_to_bits q
  | xI q => true :: pos_to_bits q
  end.

Definition nat_to_bits (n : nat) : list bool :=
  match N.of_nat n with
  | N0 => []
  | Npos p => pos_to_bits p
  end.

Definition bitlen (n : nat) : nat := length (nat_to_bits n).

Lemma pos_to_bits_inj : forall p q : positive,
  pos_to_bits p = pos_to_bits q -> p = q.
Proof.
  induction p as [p IHp | p IHp | ]; intros [q | q | ] H; cbn in H; try discriminate.
  - inversion H; f_equal; apply IHp; assumption.
  - destruct p; cbn in H; discriminate.
  - inversion H; f_equal; apply IHp; assumption.
  - destruct q; cbn in H; discriminate.
  - reflexivity.
Qed.

Lemma nat_to_bits_inj : forall m n : nat,
  nat_to_bits m = nat_to_bits n -> m = n.
Proof.
  intros m n H. unfold nat_to_bits in H.
  destruct (N.of_nat m) as [| pm] eqn:Em, (N.of_nat n) as [| pn] eqn:En.
  - lia.
  - destruct pn; cbn in H; discriminate.
  - destruct pm; cbn in H; discriminate.
  - apply pos_to_bits_inj in H. subst pn. lia.
Qed.

Lemma bitlen_mono : forall m n : nat, m <= n -> bitlen m <= bitlen n.
Proof.
  intros m n Hmn. unfold bitlen, nat_to_bits.
  destruct (N.of_nat m) as [| pm] eqn:Em; [ cbn; lia | ].
  destruct (N.of_nat n) as [| pn] eqn:En; [ lia | ].
  assert (Hle_pos : (pm <= pn)%positive) by lia.
  clear -Hle_pos. revert pn Hle_pos.
  induction pm as [pm IH | pm IH | ]; intros [pn | pn | ] Hle; cbn; try lia.
  - assert ((pm <= pn)%positive) by lia. specialize (IH pn H). lia.
  - assert ((pm < pn)%positive) by lia. assert ((pm <= pn)%positive) by lia. specialize (IH pn H0). lia.
  - assert ((pm <= pn)%positive) by lia. specialize (IH pn H). lia.
  - assert ((pm <= pn)%positive) by lia. specialize (IH pn H). lia.
Qed.

Fixpoint bit_double (bs : list bool) : list bool :=
  match bs with
  | [] => []
  | b :: rest => b :: b :: bit_double rest
  end.

Definition self_delimit (p : list bool) : list bool :=
  bit_double (nat_to_bits (length p)) ++ [false; true] ++ p.

Lemma self_delimit_length : forall p : list bool,
  length (self_delimit p) = length p + 2 * bitlen (length p) + 2.
Proof.
  intro p. unfold self_delimit. rewrite !length_app. cbn [length].
  assert (Hdbl : forall bs, length (bit_double bs) = 2 * length bs).
  { induction bs as [| b bs IH]; cbn; lia. }
  rewrite Hdbl. unfold bitlen. lia.
Qed.

Lemma bit_double_delim_inj : forall bs1 bs2 r1 r2,
  bit_double bs1 ++ false :: true :: r1 = bit_double bs2 ++ false :: true :: r2 ->
  bs1 = bs2 /\ r1 = r2.
Proof.
  induction bs1 as [| b1 bs1 IH]; intros [| b2 bs2] r1 r2 H; cbn in H.
  - inversion H. auto.
  - destruct b2; inversion H.
  - destruct b1; inversion H.
  - injection H as -> _ Htl.
    destruct (IH bs2 r1 r2 Htl) as [-> ->]. auto.
Qed.

Theorem self_delimit_prefix_free : forall p q : list bool,
  is_prefix_bits (self_delimit p) (self_delimit q) = true -> p = q.
Proof.
  intros p q Hpref.
  apply is_prefix_bits_spec in Hpref. destruct Hpref as [rem Hrem].
  unfold self_delimit in Hrem. cbn [app] in Hrem.
  rewrite <- !app_assoc in Hrem. cbn [app] in Hrem.
  destruct (bit_double_delim_inj _ _ (p ++ rem) q (eq_sym Hrem)) as [Hbits Hpr].
  apply nat_to_bits_inj in Hbits.
  assert (Hlen_rem : length rem = 0).
  { pose proof (f_equal (@length bool) Hpr) as Hlen.
    rewrite length_app in Hlen. lia. }
  destruct rem; [ rewrite app_nil_r in Hpr; exact Hpr | cbn in Hlen_rem; lia ].
Qed.

(** m-fold i.i.d. product counts on k-symbol distribution cs = [c_0; ...; c_{k-1}]:
    words of length m carry integer product weights W_m(x) = prod_{r=1}^m c_{x_r},
    with sum W_m(x) = N^m and self_powers(cs^{otimes m}) = (self_powers cs)^{m * N^{m-1}}! *)
Definition kron_counts (cs : list nat) (bs : list nat) : list nat :=
  flat_map (fun c => map (Nat.mul c) bs) cs.

Fixpoint iid_counts (cs : list nat) (m : nat) : list nat :=
  match m with
  | O => [1]
  | S m' => kron_counts cs (iid_counts cs m')
  end.

Lemma kron_counts_whole : forall cs bs,
  whole (kron_counts cs bs) = whole cs * whole bs.
Proof.
  unfold whole. induction cs as [| c cs IH]; intro bs; unfold kron_counts in *; cbn [flat_map]; [ cbn; lia | ].
  rewrite list_sum_app, IH.
  assert (Hscale : list_sum (map (Nat.mul c) bs) = c * list_sum bs).
  { clear. unfold list_sum. induction bs as [| b bs IHb]; cbn; lia. }
  change (list_sum (c :: cs)) with (c + list_sum cs).
  rewrite Hscale. ring.
Qed.

Lemma iid_counts_whole : forall cs m,
  whole (iid_counts cs m) = (whole cs) ^ m.
Proof.
  intros cs m. induction m as [| m IH]; cbn [iid_counts Nat.pow].
  - unfold whole; cbn; lia.
  - rewrite kron_counts_whole, IH. reflexivity.
Qed.

Lemma iid_counts_valid : forall cs m,
  counts cs -> counts (iid_counts cs m).
Proof.
  intros cs m [Hne Hpos]. induction m as [| m [IHne IHpos]].
  - split; [ discriminate | intros x [<- | []]; lia ].
  - split.
    + cbn [iid_counts]. unfold kron_counts.
      destruct (iid_counts cs m) as [| b0 brest]; [ congruence | ].
      destruct cs as [| c0 rest]; [ congruence | ].
      cbn; discriminate.
    + intros z Hz. cbn in Hz. unfold kron_counts in Hz. apply in_flat_map in Hz.
      destruct Hz as [c [Hc Hz]]. apply in_map_iff in Hz.
      destruct Hz as [b [<- Hb]].
      pose proof (Hpos c Hc). pose proof (IHpos b Hb). nia.
Qed.

Lemma kron_self_powers : forall cs bs,
  self_powers (kron_counts cs bs) =
    (self_powers cs) ^ (whole bs) * (self_powers bs) ^ (whole cs).
Proof.
  induction cs as [| c cs IH]; intro bs.
  - cbn. rewrite Nat.pow_1_l. lia.
  - unfold kron_counts. cbn [flat_map]. fold (kron_counts cs bs).
    change (whole (c :: cs)) with (c + whole cs).
    change (self_powers (c :: cs)) with (c ^ c * self_powers cs).
    assert (Hprod_app : forall l1 l2,
              prod_list (map (fun n => n ^ n) (l1 ++ l2)) =
              prod_list (map (fun n => n ^ n) l1) * prod_list (map (fun n => n ^ n) l2)).
    { clear. unfold prod_list. induction l1 as [| x xs IHx]; intro l2; cbn; [ lia | rewrite IHx; ring ]. }
    change (self_powers (map (Nat.mul c) bs ++ kron_counts cs bs))
      with (prod_list (map (fun n => n ^ n) (map (Nat.mul c) bs ++ kron_counts cs bs))).
    rewrite Hprod_app.
    change (prod_list (map (fun n => n ^ n) (kron_counts cs bs)))
      with (self_powers (kron_counts cs bs)).
    rewrite IH.
    assert (Hrow : prod_list (map (fun n => n ^ n) (map (Nat.mul c) bs)) =
                   (c ^ c) ^ whole bs * (self_powers bs) ^ c).
    { clear. induction bs as [| b bs IHb].
      - cbn. rewrite Nat.pow_1_l. lia.
      - change (whole (b :: bs)) with (b + whole bs).
        change (self_powers (b :: bs)) with (b ^ b * self_powers bs).
        change (prod_list (map (fun n => n ^ n) (map (Nat.mul c) (b :: bs))))
          with ((c * b) ^ (c * b) * prod_list (map (fun n => n ^ n) (map (Nat.mul c) bs))).
        rewrite IHb.
        replace ((c * b) ^ (c * b)) with ((c ^ c) ^ b * (b ^ b) ^ c).
        + rewrite !Nat.pow_add_r, !Nat.pow_mul_l. ring.
        + rewrite Nat.pow_mul_l, <- !Nat.pow_mul_r, (Nat.mul_comm b c). reflexivity. }
    rewrite Hrow, Nat.pow_mul_l, Nat.pow_add_r. ring.
Qed.

Lemma iid_self_powers_closed : forall cs m,
  1 <= m ->
  self_powers (iid_counts cs m) = (self_powers cs) ^ (m * (whole cs) ^ (m - 1)).
Proof.
  intros cs m Hm. induction m as [| m' IH]; [ lia | ].
  destruct m' as [| m''].
  - cbn [iid_counts Nat.sub Nat.pow].
    assert (Heq1 : kron_counts cs [1] = cs).
    { clear. unfold kron_counts. induction cs as [| c rest IHc]; cbn in *; [ reflexivity | rewrite Nat.mul_1_r; f_equal; exact IHc ]. }
    rewrite Heq1, Nat.mul_1_r, Nat.pow_1_r. reflexivity.
  - set (r := S m'').
    specialize (IH ltac:(lia)). fold r in IH.
    change (iid_counts cs (S r)) with (kron_counts cs (iid_counts cs r)).
    rewrite kron_self_powers, iid_counts_whole, IH, <- Nat.pow_mul_r.
    replace (S r - 1) with r by lia.
    replace (r - 1) with m'' in * by lia.
    rewrite <- Nat.pow_add_r. f_equal.
    change (whole cs ^ r) with (whole cs * whole cs ^ m'').
    ring.
Qed.

Open Scope Q_scope.

(** ★★ QUANTITATIVE SHANNON <-> KOLMOGOROV EXPECTED COMPLEXITY BRIDGE (0 axioms):
    Let cs be a positive rational distribution (sum N) and m >= 1 any block length,
    so iid_counts cs m = [W_0; ...; W_{k^m - 1}] gives the m-fold i.i.d. block weights
    summing to N^m.
    (A) UNIVERSAL PLAIN KOLMOGOROV LOWER BOUND:
        For ANY functional reading D : list bool -> nat -> Prop
        (forall p x y, D p x -> D p y -> x = y — matching DescriptionLength.v!)
        and ANY descriptions ps = [p_0; ...; p_{k^m - 1}] of the k^m distinct m-blocks
        (D p_j j for all j < k^m) with max length |p_j| <= B:
          (N^m)^{N^m} <= 2^{sum_j W_j |p_j| + N^m * (2 * bitlen B + 2)} * prod_j W_j^{W_j},
        so the expected plain Kolmogorov description length per symbol satisfies
          H(p) - (2 * bitlen B + 2) / m <= (1 / m) * E_{p^{otimes m}}[|p_X|]  (in the limit)!
    (B) PREFIX-FREE KOLMOGOROV LOWER BOUND (OVERHEAD = 0):
        If ps is prefix-free, (N^m)^{N^m} <= 2^{sum_j W_j |p_j|} * prod_j W_j^{W_j},
        so H(p) <= (1 / m) * E_{p^{otimes m}}[|p_X|]!
    (C) BLOCK-HUFFMAN KOLMOGOROV UPPER BOUND & O(1/m) RATE CONVERGENCE:
        Building huffman_tree_for_counts (iid_counts cs m) with any fixed decoder-header
        size c_hdr : nat produces prefix-free descriptions of total weighted length L_m + N^m * c_hdr
        whose per-symbol expected length satisfies:
          (1 / m) * E[K_D(X)] < H(p) + (1 + c_hdr) / m!
    Reading: in (C) the statement proved is about block_expected_rate, the block Huffman
    rate plus c_hdr per block; K_D enters by reading, once a decoder of size c_hdr is given. *)
Theorem prefix_kolmogorov_expected_lower_whole :
  forall (ws : list nat) (ps : list (list bool)) (B : nat),
    length ws = length ps ->
    NoDup ps ->
    prefix_free_list ps ->
    (forall p, In p ps -> (length p <= B)%nat) ->
    let Nm := list_sum ws in
    let total_bits := list_sum (map (fun wp => (fst wp * length (snd wp))%nat) (combine ws ps)) in
      (Nm ^ Nm <= 2 ^ total_bits * prod_list (map (fun w => (w ^ w)%nat) ws))%nat.
Proof.
  intros ws ps B Hlen Hnd Hpf Hbd Nm total_bits.
  set (cls := combine ws (map (@length bool) ps)).
  assert (Hfst : map fst cls = ws).
  { unfold cls. clear -Hlen. revert ps Hlen.
    induction ws as [| w ws IH]; intros [| p ps] H; try discriminate; [ reflexivity | ].
    cbn. f_equal. apply IH. cbn in H. lia. }
  assert (Hsnd : map snd cls = map (@length bool) ps).
  { unfold cls. clear -Hlen. revert ps Hlen.
    induction ws as [| w ws IH]; intros [| p ps] H; try discriminate; [ reflexivity | ].
    cbn. f_equal. apply IH. cbn in H. lia. }
  pose proof (kraft_code_limit B cls) as Hk. cbv zeta in Hk.
  rewrite Hfst in Hk.
  assert (Hpow_eq : map (fun cl : nat * nat => (fst cl ^ fst cl)%nat) cls =
                    map (fun w : nat => (w ^ w)%nat) ws).
  { rewrite <- Hfst, map_map. reflexivity. }
  assert (Htot_eq : list_sum (map (fun cl : nat * nat => (fst cl * snd cl)%nat) cls) = total_bits).
  { unfold total_bits, cls, list_sum. clear -Hlen. revert ps Hlen.
    induction ws as [| w ws IH]; intros [| p ps] H; try discriminate; [ reflexivity | ].
    cbn. rewrite IH; [ reflexivity | cbn in H; lia ]. }
  rewrite Hpow_eq, Htot_eq in Hk. apply Hk.
  - intros c l Hcl. apply in_combine_r in Hcl. apply in_map_iff in Hcl.
    destruct Hcl as [p [<- Hp]]. exact (Hbd p Hp).
  - rewrite <- (map_map snd (fun l => (2 ^ (B - l))%nat)), Hsnd, map_map.
    exact (prefix_free_kraft_whole B ps Hnd Hpf Hbd).
Qed.

Theorem plain_kolmogorov_expected_lower_whole :
  forall (X : Type) (D : list bool -> X -> Prop)
         (xs : list X) (ws : list nat) (ps : list (list bool)) (B : nat),
    (forall p x y, D p x -> D p y -> x = y) ->
    NoDup xs ->
    length xs = length ps ->
    length ws = length ps ->
    Forall2 D ps xs ->
    (forall p, In p ps -> (length p <= B)%nat) ->
    let Nm := list_sum ws in
    let total_bits := list_sum (map (fun wp => (fst wp * length (snd wp))%nat) (combine ws ps)) in
    let overhead := (2 * bitlen B + 2)%nat in
      (Nm ^ Nm <= 2 ^ (total_bits + Nm * overhead) * prod_list (map (fun w => (w ^ w)%nat) ws))%nat.
Proof.
  intros X D xs ws ps B HD Hnd_x Hlen_x Hlen_w Hfa Hbd Nm total_bits overhead.
  (* Functional D + NoDup xs + Forall2 D ps xs => NoDup ps! *)
  assert (Hnd_ps : NoDup ps).
  { clear -HD Hnd_x Hfa.
    induction Hfa as [| p x ps' xs' Hpx Hfa' IH]; [ constructor | ].
    inversion Hnd_x as [| ? ? Hnx Hnd_xs']; subst.
    constructor; [ | exact (IH Hnd_xs') ].
    intro Hp_in.
    assert (Hex : exists y, In y xs' /\ D p y).
    { clear -Hp_in Hfa'. induction Hfa' as [| q y qs ys Hqy Hrest IHr]; [ destruct Hp_in | ].
      destruct Hp_in as [<- | Hp]; [ exists y; split; [ left; reflexivity | exact Hqy ] | ].
      destruct (IHr Hp) as [z [Hz Hdz]]. exists z; split; [ right; exact Hz | exact Hdz ]. }
    destruct Hex as [y [Hy Hpy]].
    rewrite (HD p x y Hpx Hpy) in Hnx. contradiction. }
  (* Wrap every description p in ps with self_delimit p! *)
  set (sds := map self_delimit ps).
  assert (Hlen_sd : length ws = length sds) by (unfold sds; rewrite length_map; exact Hlen_w).
  assert (Hnd_sd : NoDup sds).
  { unfold sds. clear -Hnd_ps.
    induction ps as [| p ps' IH]; cbn; [ constructor | ].
    inversion Hnd_ps as [| ? ? Hni Hnd']; subst.
    constructor; [ | exact (IH Hnd') ].
    intro Hin. apply in_map_iff in Hin. destruct Hin as [q [Heq Hq]].
    assert (p = q).
    { apply self_delimit_prefix_free. rewrite Heq. apply is_prefix_bits_spec. exists []; rewrite app_nil_r; reflexivity. }
    congruence. }
  assert (Hpf_sd : prefix_free_list sds).
  { intros sd1 sd2 H1 H2 Hpref. unfold sds in H1, H2.
    apply in_map_iff in H1. apply in_map_iff in H2.
    destruct H1 as [p1 [<- Hp1]], H2 as [p2 [<- Hp2]].
    f_equal. exact (self_delimit_prefix_free p1 p2 Hpref). }
  set (B_sd := (B + overhead)%nat).
  assert (Hbd_sd : forall sd, In sd sds -> (length sd <= B_sd)%nat).
  { intros sd Hsd. unfold sds in Hsd. apply in_map_iff in Hsd.
    destruct Hsd as [p [<- Hp]].
    rewrite self_delimit_length.
    pose proof (Hbd p Hp) as HpB.
    pose proof (bitlen_mono (length p) B HpB).
    unfold B_sd, overhead. lia. }
  pose proof (prefix_kolmogorov_expected_lower_whole ws sds B_sd Hlen_sd Hnd_sd Hpf_sd Hbd_sd) as Hk.
  cbv zeta in Hk. fold Nm in Hk.
  eapply Nat.le_trans; [ exact Hk | ].
  apply Nat.mul_le_mono_r, Nat.pow_le_mono_r; [ lia | ].
  unfold sds, total_bits, Nm, list_sum.
  clear -Hlen_w Hbd. revert ps Hlen_w Hbd.
  induction ws as [| w ws IH]; intros [| p ps] Hlen Hbd; try discriminate; [ cbn; lia | ].
  cbn [map combine fold_right fst snd].
  rewrite self_delimit_length.
  pose proof (Hbd p (or_introl eq_refl)) as HpB.
  pose proof (bitlen_mono (length p) B HpB).
  pose proof (IH ps ltac:(cbn in Hlen; lia) (fun q Hq => Hbd q (or_intror Hq))) as Hrec.
  unfold overhead in *. nia.
Qed.

(** Per-symbol expected description rate of m-block Huffman + decoder header c_hdr
    converges to true Shannon entropy H(p) at rate O((1 + c_hdr)/m)! *)
Definition block_expected_rate (cs : list nat) (m c_hdr : nat) : Q :=
  let ws := iid_counts cs m in
  let t_m := huffman_tree_for_counts ws in
  let L_m := record_length t_m (tree_counts ws t_m) in
    (qn L_m + qn (whole ws) * qn c_hdr) / (qn m * qn (whole ws)).

Theorem shannon_kolmogorov_block_rate_sandwich :
  forall (cs : list nat) (m c_hdr : nat),
    counts cs -> (1 <= m)%nat ->
    forall eps : Q, 0 < eps ->
      exists K : nat, forall k : nat, (K <= k)%nat ->
        shannon cs k + qn c_hdr / qn m <= block_expected_rate cs m c_hdr + eps /\
        block_expected_rate cs m c_hdr < shannon cs k + (1 + qn c_hdr) / qn m + eps.
Proof.
  intros cs m c_hdr Hcs Hm eps Heps.
  set (ws := iid_counts cs m).
  pose proof (iid_counts_valid cs m Hcs) as Hcws. fold ws in Hcws.
  set (t_m := huffman_tree_for_counts ws).
  set (L_m := record_length t_m (tree_counts ws t_m)).
  destruct (huffman_within_one_bit_of_entropy ws Hcws) as [Hlo [Hhi _]].
  fold t_m L_m in Hlo, Hhi.
  set (N := whole cs).
  pose proof (whole_pos cs Hcs) as HN_pos. fold N in HN_pos.
  assert (HNm_eq : whole ws = (N ^ m)%nat) by (unfold ws, N; apply iid_counts_whole).
  assert (Hsp_eq : self_powers ws = (self_powers cs ^ (m * N ^ (m - 1)))%nat)
    by (unfold ws, N; apply iid_self_powers_closed; exact Hm).
  assert (HQm_pos : 0 < qn m) by (change 0 with (qn 0); apply qn_lt; lia).
  assert (HQm_ge1 : 1 <= qn m) by (change 1 with (qn 1); apply qn_le; lia).
  assert (HQN_ge1 : 1 <= qn N) by (change 1 with (qn 1); apply qn_le; exact HN_pos).
  assert (HNm_pos : (0 < N ^ m)%nat) by (apply nat_pow_pos; exact HN_pos).
  assert (HQNm_pos : 0 < qn (N ^ m)) by (change 0 with (qn 0); apply qn_lt; exact HNm_pos).
  assert (HQNm_ge1 : 1 <= qn (N ^ m)) by (change 1 with (qn 1); apply qn_le; exact HNm_pos).
  set (e := (m * N ^ (m - 1))%nat). fold e in Hsp_eq.
  assert (Hpow_Nm : ((N ^ m) ^ (N ^ m) = (N ^ N) ^ e)%nat).
  { unfold e. rewrite <- !Nat.pow_mul_r. f_equal.
    destruct m as [| m']; [ lia | ].
    replace (S m' - 1)%nat with m' by lia.
    change (N ^ S m')%nat with (N * N ^ m')%nat. ring. }
  rewrite HNm_eq, Hsp_eq, Hpow_Nm in Hlo, Hhi.
  assert (He_qn : qn e == qn m * qn (N ^ (m - 1))).
  { unfold e, qn. rewrite Nat2Z.inj_mul, inject_Z_mult. reflexivity. }
  assert (HNm_qn : qn (N ^ m) == qn N * qn (N ^ (m - 1))).
  { destruct m as [| m']; [ lia | ].
    replace (S m' - 1)%nat with m' by lia.
    change (N ^ S m')%nat with (N * N ^ m')%nat.
    unfold qn. rewrite Nat2Z.inj_mul, inject_Z_mult. reflexivity. }
  set (d := (1#10) * eps).
  assert (Hd_pos : 0 < d) by (unfold d; lra).
  destruct (entropy_is_one_comparison cs Hcs d Hd_pos) as [K1 H1].
  destruct (measure_of_power lg lg_is_a_measure (N ^ N) e (pow_self_pos N) d Hd_pos) as [K2 H2].
  destruct (measure_of_power lg lg_is_a_measure (self_powers cs) e (self_powers_pos cs) d Hd_pos) as [K3 H3].
  destruct (ms_additive lg lg_is_a_measure (2 ^ L_m) (self_powers cs ^ e)
              (pow2_pos_nat L_m) (nat_pow_pos _ _ (self_powers_pos cs)) d Hd_pos) as [K4 H4].
  destruct (lg_pow2_limit L_m d Hd_pos) as [K5 H5].
  destruct (ms_additive lg lg_is_a_measure (2 ^ (N ^ m)) ((N ^ N) ^ e)
              (pow2_pos_nat _) (nat_pow_pos _ _ (pow_self_pos N)) d Hd_pos) as [K6 H6].
  destruct (lg_pow2_limit (N ^ m) d Hd_pos) as [K7 H7].
  exists (K1 + K2 + K3 + K4 + K5 + K6 + K7)%nat.
  intros k Hk.
  specialize (H1 k ltac:(lia)). specialize (H2 k ltac:(lia)).
  specialize (H3 k ltac:(lia)). specialize (H4 k ltac:(lia)).
  specialize (H5 k ltac:(lia)). specialize (H6 k ltac:(lia)).
  specialize (H7 k ltac:(lia)). cbv beta in *.
  pose proof (lg_le _ _ k Hlo) as Hlg_lo.
  pose proof (lg_le _ _ k (Nat.lt_le_incl _ _ Hhi)) as Hlg_hi.
  apply Qabs_Qlt_condition in H1. destruct H1 as [H1a H1b].
  apply Qabs_Qlt_condition in H2. destruct H2 as [H2a H2b].
  apply Qabs_Qlt_condition in H3. destruct H3 as [H3a H3b].
  apply Qabs_Qlt_condition in H4. destruct H4 as [H4a H4b].
  apply Qabs_Qlt_condition in H5. destruct H5 as [H5a H5b].
  apply Qabs_Qlt_condition in H6. destruct H6 as [H6a H6b].
  apply Qabs_Qlt_condition in H7. destruct H7 as [H7a H7b].
  fold N in H1a, H1b.
  unfold block_expected_rate. fold ws t_m L_m. rewrite HNm_eq.
  assert (HQNm1_ge1 : 1 <= qn (N ^ (m - 1)))
    by (change 1 with (qn 1); apply qn_le; apply nat_pow_pos; exact HN_pos).
  assert (HeN : qn e * (qn N * shannon cs k) == qn m * qn (N ^ m) * shannon cs k)
    by (rewrite He_qn, HNm_qn; ring).
  assert (Hqe_nn : 0 <= qn e) by (rewrite He_qn; nra).
  assert (Hqe_le : qn e <= qn m * qn (N ^ m)) by (rewrite He_qn, HNm_qn; nra).
  assert (HmNm_ge1 : 1 <= qn m * qn (N ^ m)) by nra.
  assert (HmNm_pos : 0 < qn m * qn (N ^ m)) by nra.
  split.
  - assert (Hlin1 : qn e * (qn N * shannon cs k - d) <= qn L_m + 4 * d).
    { assert (qn e * (lg (N ^ N) k - lg (self_powers cs) k) <= qn L_m + 4 * d) by nra.
      assert (qn N * shannon cs k - d <= lg (N ^ N) k - lg (self_powers cs) k) by lra.
      nra. }
    assert (Hlin2 : qn m * qn (N ^ m) * shannon cs k <= qn L_m + qn m * qn (N ^ m) * eps)
      by (unfold d in Hlin1; nra).
    assert (Hmul_goal :
      (qn m * qn (N ^ m)) * (shannon cs k + qn c_hdr / qn m) <=
      (qn m * qn (N ^ m)) * ((qn L_m + qn (N ^ m) * qn c_hdr) / (qn m * qn (N ^ m)) + eps)).
    { setoid_replace ((qn m * qn (N ^ m)) * (shannon cs k + qn c_hdr / qn m))
        with (qn m * qn (N ^ m) * shannon cs k + qn (N ^ m) * qn c_hdr) by (field; lra).
      setoid_replace ((qn m * qn (N ^ m)) * ((qn L_m + qn (N ^ m) * qn c_hdr) / (qn m * qn (N ^ m)) + eps))
        with (qn L_m + qn (N ^ m) * qn c_hdr + qn m * qn (N ^ m) * eps) by (field; lra).
      lra. }
    destruct (Qlt_le_dec ((qn L_m + qn (N ^ m) * qn c_hdr) / (qn m * qn (N ^ m)) + eps)
                         (shannon cs k + qn c_hdr / qn m)) as [Hbad | Hok]; [ | exact Hok ].
    assert ((qn m * qn (N ^ m)) * ((qn L_m + qn (N ^ m) * qn c_hdr) / (qn m * qn (N ^ m)) + eps) <
            (qn m * qn (N ^ m)) * (shannon cs k + qn c_hdr / qn m))
      by (apply Qmult_lt_l; [ exact HmNm_pos | exact Hbad ]).
    lra.
  - assert (Hlin1 : qn L_m < qn e * (qn N * shannon cs k + d) + qn (N ^ m) + 6 * d).
    { assert (qn L_m < qn e * (lg (N ^ N) k - lg (self_powers cs) k) + qn (N ^ m) + 6 * d) by nra.
      assert (lg (N ^ N) k - lg (self_powers cs) k <= qn N * shannon cs k + d) by lra.
      nra. }
    assert (Hlin2 : qn L_m < qn m * qn (N ^ m) * shannon cs k + qn (N ^ m) + qn m * qn (N ^ m) * eps)
      by (unfold d in Hlin1; nra).
    assert (Hmul_goal :
      (qn m * qn (N ^ m)) * ((qn L_m + qn (N ^ m) * qn c_hdr) / (qn m * qn (N ^ m))) <
      (qn m * qn (N ^ m)) * (shannon cs k + (1 + qn c_hdr) / qn m + eps)).
    { setoid_replace ((qn m * qn (N ^ m)) * ((qn L_m + qn (N ^ m) * qn c_hdr) / (qn m * qn (N ^ m))))
        with (qn L_m + qn (N ^ m) * qn c_hdr) by (field; lra).
      setoid_replace ((qn m * qn (N ^ m)) * (shannon cs k + (1 + qn c_hdr) / qn m + eps))
        with (qn m * qn (N ^ m) * shannon cs k + qn (N ^ m) + qn (N ^ m) * qn c_hdr + qn m * qn (N ^ m) * eps)
        by (field; lra).
      lra. }
    destruct (Qlt_le_dec ((qn L_m + qn (N ^ m) * qn c_hdr) / (qn m * qn (N ^ m)))
                         (shannon cs k + (1 + qn c_hdr) / qn m + eps)) as [Hok | Hbad]; [ exact Hok | ].
    exfalso.
    assert ((qn m * qn (N ^ m)) * (shannon cs k + (1 + qn c_hdr) / qn m + eps) <=
            (qn m * qn (N ^ m)) * ((qn L_m + qn (N ^ m) * qn c_hdr) / (qn m * qn (N ^ m))))
      by (rewrite !(Qmult_comm (qn m * qn (N ^ m))); apply Qmult_le_compat_r; lra).
    lra.
Qed.

(* ===================================================================== *)
(*  4. Best-K-Term Non-Linear Walsh Compression & True-Free CP Bridge    *)
(* ===================================================================== *)

Local Notation Nq k := (inject_Z (Z.of_nat (pow2 k))).

(** Arbitrary boolean mode mask on N = 2^k Walsh modes. *)
Definition spec_mask (mask : nat -> bool) (c : nat -> Q) : nat -> Q :=
  fun i => if mask i then c i else 0.

Definition walsh_rec_mask (k : nat) (mask : nat -> bool) (f : nat -> Q) : nat -> Q :=
  fun m => op_apply (had k) (spec_mask mask (op_apply (had k) f (pow2 k))) (pow2 k) m / Nq k.

Definition mask_captured (mask : nat -> bool) (c : nat -> Q) (N : nat) : Q :=
  q_sum (fun i => if mask i then c i * c i else 0) N.

Definition mask_dropped (mask : nat -> bool) (c : nat -> Q) (N : nat) : Q :=
  q_sum (fun i => if mask i then 0 else c i * c i) N.

Fixpoint mask_count (mask : nat -> bool) (N : nat) : nat :=
  match N with
  | O => 0%nat
  | S n => (if mask n then S (mask_count mask n) else mask_count mask n)%nat
  end.

Lemma mask_energy_split : forall mask (c : nat -> Q) N,
  mask_captured mask c N + mask_dropped mask c N == seq_inner c c N.
Proof.
  intros mask c N. unfold mask_captured, mask_dropped, seq_inner.
  rewrite <- q_sum_plus. apply q_sum_ext. intro i.
  destruct (mask i); ring.
Qed.

(** ★★ MASKED PARSEVAL–BORN RECONSTRUCTION ERROR IDENTITY (0 axioms):
    For EVERY mode mask on N = 2^k Walsh modes,
      N * ||f - f_mask||^2 == mask_dropped mask (Hf) N
    and
      N * ||f - f_mask||^2 + mask_captured mask (Hf) N == N * ||f||^2! *)
Theorem walsh_mask_parseval_identity : forall k (mask : nat -> bool) (f : nat -> Q),
  Nq k * seq_inner (fun m => f m - walsh_rec_mask k mask f m)
                   (fun m => f m - walsh_rec_mask k mask f m) (pow2 k)
  == mask_dropped mask (op_apply (had k) f (pow2 k)) (pow2 k) /\
  Nq k * seq_inner (fun m => f m - walsh_rec_mask k mask f m)
                   (fun m => f m - walsh_rec_mask k mask f m) (pow2 k)
  + mask_captured mask (op_apply (had k) f (pow2 k)) (pow2 k)
  == Nq k * seq_inner f f (pow2 k).
Proof.
  intros k mask f.
  pose proof (pow2_Q_neq0 k) as Hnz.
  set (Hf := op_apply (had k) f (pow2 k)).
  set (d := fun i => Hf i - spec_mask mask Hf i).
  assert (Hres : forall m, (m < pow2 k)%nat ->
            f m - walsh_rec_mask k mask f m == op_apply (had k) d (pow2 k) m / Nq k).
  { intros m Hm. unfold walsh_rec_mask, d, Hf.
    rewrite (op_apply_sub (had k) (op_apply (had k) f (pow2 k))
                          (spec_mask mask (op_apply (had k) f (pow2 k))) (pow2 k) m).
    rewrite (walsh_HH k f m Hm). field. exact Hnz. }
  assert (Hd_norm : seq_inner d d (pow2 k) == mask_dropped mask Hf (pow2 k)).
  { unfold seq_inner, mask_dropped, d, spec_mask.
    apply q_sum_ext. intro i. destruct (mask i); ring. }
  assert (Herr :
    Nq k * seq_inner (fun m => f m - walsh_rec_mask k mask f m)
                     (fun m => f m - walsh_rec_mask k mask f m) (pow2 k)
    == mask_dropped mask Hf (pow2 k)).
  { transitivity (Nq k * seq_inner (fun m => op_apply (had k) d (pow2 k) m / Nq k)
                                   (fun m => op_apply (had k) d (pow2 k) m / Nq k) (pow2 k)).
    - apply Qmult_comp; [ reflexivity | ].
      apply seq_inner_ext_bounded; intros m Hm; exact (Hres m Hm).
    - transitivity (Nq k * ((1 / (Nq k * Nq k)) *
                            seq_inner (op_apply (had k) d (pow2 k))
                                      (op_apply (had k) d (pow2 k)) (pow2 k))).
      + apply Qmult_comp; [ reflexivity | ].
        unfold seq_inner.
        rewrite <- (q_sum_scale (1 / (Nq k * Nq k))
                      (fun i => op_apply (had k) d (pow2 k) i * op_apply (had k) d (pow2 k) i)
                      (pow2 k)).
        apply q_sum_ext. intro i. field. exact Hnz.
      + rewrite (parseval_walsh k d), Hd_norm. field. exact Hnz. }
  split; [ exact Herr | ].
  rewrite Herr, Qplus_comm, (mask_energy_split mask Hf (pow2 k)).
  exact (parseval_walsh k f).
Qed.

(** Constructive Top-K Mode Selection: sort mode indices [0; ...; N-1] in
    non-increasing order of squared energy e(i) = c(i)^2 and keep the first K! *)
Fixpoint insert_idx_desc (e : nat -> Q) (i : nat) (l : list nat) : list nat :=
  match l with
  | [] => [i]
  | j :: js => if Qlt_le_dec (e j) (e i) then i :: j :: js else j :: insert_idx_desc e i js
  end.

Fixpoint sort_idx_desc (e : nat -> Q) (l : list nat) : list nat :=
  match l with
  | [] => []
  | i :: is_ => insert_idx_desc e i (sort_idx_desc e is_)
  end.

Inductive SortedDescQ (e : nat -> Q) : list nat -> Prop :=
  | sdq_nil : SortedDescQ e []
  | sdq_one : forall i, SortedDescQ e [i]
  | sdq_cons : forall i j ks, e j <= e i -> SortedDescQ e (j :: ks) -> SortedDescQ e (i :: j :: ks).

Lemma insert_idx_desc_perm : forall e i l, Permutation (insert_idx_desc e i l) (i :: l).
Proof.
  intros e i l. induction l as [| j js IH]; cbn; [ apply Permutation_refl | ].
  destruct (Qlt_le_dec (e j) (e i)); [ apply Permutation_refl | ].
  eapply Permutation_trans; [ apply perm_skip, IH | apply perm_swap ].
Qed.

Lemma sort_idx_desc_perm : forall e l, Permutation (sort_idx_desc e l) l.
Proof.
  intros e l. induction l as [| i is_ IH]; cbn; [ apply Permutation_refl | ].
  eapply Permutation_trans; [ apply insert_idx_desc_perm | apply perm_skip, IH ].
Qed.

Lemma insert_idx_desc_sorted : forall e i l,
  SortedDescQ e l -> SortedDescQ e (insert_idx_desc e i l).
Proof.
  intros e i l H. induction H as [| j | j k ks Hjk Hsk IH]; cbn.
  - constructor.
  - destruct (Qlt_le_dec (e j) (e i)); constructor; try constructor; lra.
  - destruct (Qlt_le_dec (e j) (e i)).
    + constructor; [ lra | constructor; assumption ].
    + cbn in IH. destruct (Qlt_le_dec (e k) (e i)).
      * constructor; [ lra | exact IH ].
      * constructor; [ exact Hjk | exact IH ].
Qed.

Lemma sort_idx_desc_sorted : forall e l, SortedDescQ e (sort_idx_desc e l).
Proof.
  intros e l. induction l as [| i is_ IH]; cbn; [ constructor | apply insert_idx_desc_sorted, IH ].
Qed.

Lemma sorted_desc_head_ge : forall e i js z,
  SortedDescQ e (i :: js) -> In z (i :: js) -> e z <= e i.
Proof.
  intros e i js. revert i. induction js as [| j js IH]; intros i z Hs Hz.
  - destruct Hz as [<- | []]. lra.
  - inversion Hs; subst. destruct Hz as [<- | Hz]; [ lra | specialize (IH j z H3 Hz); lra ].
Qed.

Lemma sorted_desc_firstn_dominates :
  forall (e : nat -> Q) (sorted : list nat) (K : nat) (sub : list nat),
    (forall i, 0 <= e i) ->
    SortedDescQ e sorted ->
    NoDup sorted ->
    NoDup sub ->
    (forall x, In x sub -> In x sorted) ->
    (length sub <= K)%nat ->
    lsum e sub <= lsum e (firstn K sorted).
Proof.
  intros e sorted. induction sorted as [| h tl IH]; intros K sub Hnn Hsort Hnd_s Hnd_sub Hin Hlen.
  - destruct sub as [| x xs]; [ cbn; destruct K; cbn; lra | exfalso; exact (Hin x (or_introl eq_refl)) ].
  - destruct K as [| K'].
    + destruct sub; [ cbn; lra | cbn in Hlen; lia ].
    + cbn [firstn lsum].
      inversion Hnd_s as [| ? ? Hnh Hnd_tl]; subst.
      assert (Hsort_tl : SortedDescQ e tl) by (destruct tl; [ constructor | inversion Hsort; assumption ]).
      destruct (in_dec Nat.eq_dec h sub) as [Hinh | Hninh].
      * (* h is in sub: remove h from sub and apply IH to K'! *)
        destruct (in_split h sub Hinh) as [l1 [l2 Heq]].
        subst sub.
        assert (Hlsum_rm : lsum e (l1 ++ h :: l2) == e h + lsum e (l1 ++ l2)).
        { clear. induction l1 as [| a l1 IH1]; cbn; [ ring | rewrite IH1; ring ]. }
        rewrite Hlsum_rm.
        assert (Hperm_rm : Permutation (h :: (l1 ++ l2)) (l1 ++ h :: l2))
          by apply Permutation_middle.
        pose proof (Permutation_NoDup (Permutation_sym Hperm_rm) Hnd_sub) as Hnd_cons.
        inversion Hnd_cons as [| ? ? Hnh_rm Hnd_rm]; subst.
        assert (Hin_rm : forall x, In x (l1 ++ l2) -> In x tl).
        { intros x Hx. assert (Hx0 : In x (l1 ++ h :: l2)).
          { apply in_app_iff in Hx. apply in_or_app. destruct Hx; [ left; assumption | right; right; assumption ]. }
          destruct (Hin x Hx0) as [<- | Htl]; [ contradiction | exact Htl ]. }
        assert (Hlen_rm : (length (l1 ++ l2) <= K')%nat)
          by (rewrite length_app in Hlen |- *; cbn in Hlen; lia).
        pose proof (IH K' (l1 ++ l2) Hnn Hsort_tl Hnd_tl Hnd_rm Hin_rm Hlen_rm). lra.
      * (* h is NOT in sub: if sub = [], 0 <= e h + lsum ...; if sub = x :: xs, e x <= e h and xs <= firstn K' tl! *)
        destruct sub as [| x xs].
        -- assert (0 <= lsum e (firstn K' tl)).
           { clear -Hnn. induction (firstn K' tl) as [| a l IH]; cbn; [ lra | pose proof (Hnn a); lra ]. }
           cbn [lsum]. pose proof (Hnn h). lra.
        -- cbn [lsum].
           inversion Hnd_sub as [| ? ? Hnx Hnd_xs]; subst.
           pose proof (sorted_desc_head_ge e h tl x Hsort (Hin x (or_introl eq_refl))) as Hex_le.
           assert (Hin_xs : forall z, In z xs -> In z tl).
           { intros z Hz. destruct (Hin z (or_intror Hz)) as [<- | Htl];
               [ exfalso; apply Hninh; right; exact Hz | exact Htl ]. }
           pose proof (IH K' xs Hnn Hsort_tl Hnd_tl Hnd_xs Hin_xs ltac:(cbn in Hlen; lia)).
           lra.
Qed.

Definition top_k_indices (c : nat -> Q) (N K : nat) : list nat :=
  firstn K (sort_idx_desc (fun i => c i * c i) (seq 0 N)).

Definition top_k_mask (c : nat -> Q) (N K : nat) : nat -> bool :=
  let idx := top_k_indices c N K in
  fun i => existsb (Nat.eqb i) idx.

Lemma q_sum_mask_eq_lsum_filter : forall (mask : nat -> bool) (e : nat -> Q) (N : nat),
  q_sum (fun i => if mask i then e i else 0) N ==
  lsum e (filter mask (seq 0 N)) /\
  mask_count mask N = length (filter mask (seq 0 N)).
Proof.
  intros mask e N. induction N as [| n [IH1 IH2]].
  - cbn. split; [ reflexivity | reflexivity ].
  - replace (seq 0 (S n)) with (seq 0 n ++ [n]) by (rewrite <- seq_S; reflexivity).
    rewrite filter_app, length_app. cbn [q_sum mask_count filter lsum length].
    assert (lsum_app_loc : forall a b, lsum e (a ++ b) == lsum e a + lsum e b).
    { clear. induction a as [| x xs IH]; intro b; cbn; [ ring | rewrite IH; ring ]. }
    rewrite lsum_app_loc, IH1, IH2.
    destruct (mask n); cbn; split; try ring; lia.
Qed.

Lemma in_firstn_in : forall {A : Type} (K : nat) (l : list A) (x : A),
  In x (firstn K l) -> In x l.
Proof.
  intros A K l. revert K. induction l as [| y ys IH]; intros [| K'] x H; cbn in H; try contradiction.
  destruct H as [<- | H]; [ left; reflexivity | right; exact (IH K' x H) ].
Qed.

Lemma nodup_firstn : forall {A : Type} (K : nat) (l : list A),
  NoDup l -> NoDup (firstn K l).
Proof.
  intros A K l. revert K. induction l as [| x xs IH]; intros [| K'] H; cbn; try constructor.
  - inversion H; subst. intro Hin. apply H2, (in_firstn_in K' xs x Hin).
  - inversion H; subst. apply IH, H3.
Qed.

Lemma filter_existsb_perm : forall (sub full : list nat),
  NoDup sub ->
  NoDup full ->
  (forall x, In x sub -> In x full) ->
  Permutation (filter (fun i => existsb (Nat.eqb i) sub) full) sub.
Proof.
  intros sub full Hnd_sub Hnd_full Hin.
  apply NoDup_Permutation.
  - clear -Hnd_full. induction full as [| x xs IH]; cbn; [ constructor | ].
    inversion Hnd_full; subst.
    destruct (existsb (Nat.eqb x) sub); [ | apply IH, H2 ].
    constructor; [ intro Hf; apply filter_In in Hf; apply H1, (proj1 Hf) | apply IH, H2 ].
  - exact Hnd_sub.
  - intro x. rewrite filter_In, existsb_exists. split.
    + intros [_ [y [Hy Exy]]]. apply Nat.eqb_eq in Exy; subst; exact Hy.
    + intro Hx. split; [ exact (Hin x Hx) | exists x; split; [ exact Hx | apply Nat.eqb_refl ] ].
Qed.

Lemma lsum_perm : forall (e : nat -> Q) (l1 l2 : list nat),
  Permutation l1 l2 -> lsum e l1 == lsum e l2.
Proof.
  intros e l1 l2 H. induction H; cbn; try ring.
  - rewrite IHPermutation; reflexivity.
  - rewrite IHPermutation1, IHPermutation2; reflexivity.
Qed.

(** ★★ BEST-K-TERM NON-LINEAR WALSH COMPRESSION OPTIMALITY (0 axioms):
    Closing the explicit open frontier of ProcessWalshReconstruction.v (line 38):
    among ALL boolean masks on N = 2^k Walsh modes keeping at most K modes,
    top_k_mask keeps EXACTLY K modes, MAXIMIZES captured spectral energy, and
    MINIMIZES signal reconstruction L2 error ||f - f_mask||^2! *)
Theorem best_k_walsh_optimal :
  forall (k K : nat) (f : nat -> Q) (mask : nat -> bool),
    (K <= pow2 k)%nat ->
    (mask_count mask (pow2 k) <= K)%nat ->
    let Hf := op_apply (had k) f (pow2 k) in
    let best := top_k_mask Hf (pow2 k) K in
      mask_count best (pow2 k) = K /\
      mask_captured mask Hf (pow2 k) <= mask_captured best Hf (pow2 k) /\
      seq_inner (fun m => f m - walsh_rec_mask k best f m)
                (fun m => f m - walsh_rec_mask k best f m) (pow2 k) <=
      seq_inner (fun m => f m - walsh_rec_mask k mask f m)
                (fun m => f m - walsh_rec_mask k mask f m) (pow2 k).
Proof.
  intros k K f mask HK Hcnt Hf best.
  set (N := pow2 k) in *.
  set (e := fun i => Hf i * Hf i).
  set (sorted := sort_idx_desc e (seq 0 N)).
  assert (Hperm_s : Permutation sorted (seq 0 N)) by (unfold sorted; apply sort_idx_desc_perm).
  assert (Hsort_s : SortedDescQ e sorted) by (unfold sorted; apply sort_idx_desc_sorted).
  assert (Hnd_seq : NoDup (seq 0 N)) by apply seq_NoDup.
  assert (Hnd_s : NoDup sorted) by (exact (Permutation_NoDup (Permutation_sym Hperm_s) Hnd_seq)).
  set (top := firstn K sorted).
  assert (Hnd_top : NoDup top) by (unfold top; apply nodup_firstn, Hnd_s).
  assert (Hin_top_seq : forall x, In x top -> In x (seq 0 N)).
  { intros x Hx. eapply Permutation_in; [ exact Hperm_s | exact (in_firstn_in K sorted x Hx) ]. }
  assert (Hperm_best_filter : Permutation (filter best (seq 0 N)) top)
    by (unfold best, top_k_mask, top_k_indices; fold N e sorted top;
        exact (filter_existsb_perm top (seq 0 N) Hnd_top Hnd_seq Hin_top_seq)).
  destruct (q_sum_mask_eq_lsum_filter best e N) as [Hcap_best Hcnt_best].
  destruct (q_sum_mask_eq_lsum_filter mask e N) as [Hcap_mask Hcnt_mask].
  assert (Hlen_top : length top = K).
  { unfold top. rewrite firstn_length_le; [ reflexivity | ].
    rewrite (Permutation_length Hperm_s), length_seq. exact HK. }
  assert (Hcnt_eq : mask_count best N = K).
  { rewrite Hcnt_best, (Permutation_length Hperm_best_filter). exact Hlen_top. }
  assert (Hcap_le : mask_captured mask Hf N <= mask_captured best Hf N).
  { change (mask_captured mask Hf N) with (q_sum (fun i => if mask i then e i else 0) N).
    change (mask_captured best Hf N) with (q_sum (fun i => if best i then e i else 0) N).
    rewrite Hcap_mask, Hcap_best, (lsum_perm e _ _ Hperm_best_filter).
    apply (sorted_desc_firstn_dominates e sorted K (filter mask (seq 0 N))).
    - intro i; unfold e; apply q_sq_nonneg.
    - exact Hsort_s.
    - exact Hnd_s.
    - clear -Hnd_seq. induction (seq 0 N) as [| x xs IH]; cbn; [ constructor | ].
      inversion Hnd_seq; subst. destruct (mask x); [ | apply IH, H2 ].
      constructor; [ intro Hf0; apply filter_In in Hf0; exact (H1 (proj1 Hf0)) | apply IH, H2 ].
    - intros x Hx. apply filter_In in Hx.
      eapply Permutation_in; [ apply Permutation_sym, Hperm_s | exact (proj1 Hx) ].
    - rewrite <- Hcnt_mask. exact Hcnt. }
  split; [ exact Hcnt_eq | ].
  split; [ exact Hcap_le | ].
  (* Error inequality follows immediately from walsh_mask_parseval_identity and N > 0! *)
  destruct (walsh_mask_parseval_identity k best f) as [_ Hbal_best].
  destruct (walsh_mask_parseval_identity k mask f) as [_ Hbal_mask].
  unfold N in *. fold Hf in Hbal_best, Hbal_mask.
  assert (HNq_pos : 0 < Nq k).
  { change 0 with (inject_Z 0). rewrite <- Zlt_Qlt.
    assert (Hpow_pos : (0 < pow2 k)%nat) by (clear; induction k; cbn; lia).
    lia. }
  set (Ebest := seq_inner (fun m => f m - walsh_rec_mask k best f m)
                          (fun m => f m - walsh_rec_mask k best f m) (pow2 k)) in *.
  set (Emask := seq_inner (fun m => f m - walsh_rec_mask k mask f m)
                          (fun m => f m - walsh_rec_mask k mask f m) (pow2 k)) in *.
  assert (Hmul_le : Nq k * Ebest <= Nq k * Emask) by lra.
  destruct (Qlt_le_dec Emask Ebest) as [Hbad | Hok]; [ | exact Hok ].
  assert (Nq k * Emask < Nq k * Ebest) by (apply Qmult_lt_l; [ exact HNq_pos | exact Hbad ]).
  lra.
Qed.

(** True-free replacement for CompressionIsPhysics.CPDictionary (removed on 2027-01-01) (XVII-П2):
    every field is an explicit verified theorem rather than True! *)
Record VerifiedCPBridge := mkVerifiedCPBridge {
  vcp_plancherel_conservation :
    forall (k : nat) (f : nat -> Q),
      seq_inner (op_apply (had k) f (pow2 k)) (op_apply (had k) f (pow2 k)) (pow2 k) ==
      Nq k * seq_inner f f (pow2 k);
  vcp_projection_error_is_tail :
    forall (k : nat) (mask : nat -> bool) (f : nat -> Q),
      Nq k * seq_inner (fun m => f m - walsh_rec_mask k mask f m)
                       (fun m => f m - walsh_rec_mask k mask f m) (pow2 k) +
      mask_captured mask (op_apply (had k) f (pow2 k)) (pow2 k) ==
      Nq k * seq_inner f f (pow2 k);
  vcp_best_k_minimizes_uncertainty :
    forall (k K : nat) (f : nat -> Q) (mask : nat -> bool),
      (K <= pow2 k)%nat ->
      (mask_count mask (pow2 k) <= K)%nat ->
      seq_inner (fun m => f m - walsh_rec_mask k (top_k_mask (op_apply (had k) f (pow2 k)) (pow2 k) K) f m)
                (fun m => f m - walsh_rec_mask k (top_k_mask (op_apply (had k) f (pow2 k)) (pow2 k) K) f m)
                (pow2 k) <=
      seq_inner (fun m => f m - walsh_rec_mask k mask f m)
                (fun m => f m - walsh_rec_mask k mask f m) (pow2 k);
  vcp_full_resolution_lossless :
    forall (k : nat) (f : nat -> Q) (m : nat),
      (m < pow2 k)%nat -> walsh_rec k (pow2 k) f m == f m;
  vcp_huffman_within_one_bit :
    forall (cs : list nat),
      counts cs ->
      let t_h := huffman_tree_for_counts cs in
      let L_h := record_length t_h (tree_counts cs t_h) in
      let N := whole cs in
        (N ^ N <= 2 ^ L_h * self_powers cs)%nat /\
        (2 ^ L_h * self_powers cs < 2 ^ N * N ^ N)%nat
}.

Lemma walsh_full_resolution_lossless : forall k (f : nat -> Q) m,
  (m < pow2 k)%nat -> walsh_rec k (pow2 k) f m == f m.
Proof.
  intros k f m Hm.
  pose proof (walsh_resid_as_transform k f (pow2 k) m Hm) as Hres.
  assert (Hz : op_apply (had k)
                 (fun i => op_apply (had k) f (pow2 k) i -
                           spec_trunc (op_apply (had k) f (pow2 k)) (pow2 k) i)
                 (pow2 k) m == 0).
  { unfold op_apply.
    transitivity (q_sum (fun _ : nat => 0) (pow2 k)).
    - apply q_sum_ext_bounded. intros j Hj. unfold spec_trunc.
      destruct (Nat.ltb_spec j (pow2 k)); [ ring | lia ].
    - apply q_sum_zero. }
  rewrite Hz in Hres.
  assert (H0 : 0 / Nq k == 0) by (field; apply pow2_Q_neq0).
  lra.
Qed.

Definition walsh_verified_cp_bridge : VerifiedCPBridge :=
  mkVerifiedCPBridge
    parseval_walsh
    (fun k mask f => proj2 (walsh_mask_parseval_identity k mask f))
    (fun k K f mask HK Hc => proj2 (proj2 (best_k_walsh_optimal k K f mask HK Hc)))
    walsh_full_resolution_lossless
    (fun cs Hcs =>
       conj (proj1 (huffman_within_one_bit_of_entropy cs Hcs))
            (proj1 (proj2 (huffman_within_one_bit_of_entropy cs Hcs)))).
