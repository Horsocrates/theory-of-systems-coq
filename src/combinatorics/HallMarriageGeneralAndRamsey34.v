(** * HallMarriageGeneralAndRamsey34.v — General Hall's Marriage Theorem,
      Exact Ramsey Number R(3, 4) = 9, and Euler Cycle Rank / Tree Equivalence

    Closes the discrete-mathematics and graph-theory horizons of Part XVII
    (HallsMarriage.v line 20 "[HallFull.v]"; FiniteRamsey.v line 98 where
    ramsey_bound 3 4 = 10; and Chapters 17.1-17.2):
      (1) General Hall's Marriage Theorem (<->) & constructive augmenting-path
          witness/obstruction extractor (decide_sdr_or_hall_violator): for ANY
          finite family of finite sets [S_0; ...; S_{n-1}], computes either an
          explicit SDR (is_sdr sets rep) or an explicit Hall-violating index set
          I with |U_{i in I} S_i| < |I|, establishing
            (exists rep, is_sdr sets rep) <-> hall_condition sets
          with 0 axioms and 0 classical choice;
      (2) Handshaking Lemma (sum of degrees = 2 * |E|; no odd-regular graph on an
          odd number of vertices) and Exact Ramsey Number R(3, 4) = 9:
          - R34_upper: constructive degree-parity + R(3,3)=6 proof on K_9
            (avoiding 2^36 brute force by showing 9 * 3 = 27 is odd, so some
            vertex has red-degree >= 4 or blue-degree >= 6, invoking
            RamseyBoundary.R33_upper on 6 blue neighbors);
          - R34_lower: explicit 8-vertex 3-regular Wagner circulant coloring
            c8_wagner with neither red K_3 nor blue K_4;
      (3) Euler Cycle Rank beta_1(G) = |E| + c(G) - |V| >= 0 and Three-Way Tree
          Equivalence on simple undirected graphs over stdlib.Graph:
          - |V| <= |E| + c(G) for every simple undirected graph;
          - undir_acyclic g <-> |E| + c(G) = |V|;
          - three-way equivalence for n >= 1 vertices:
              (connected /\ acyclic) <-> (connected /\ |E| + 1 = |V|)
                                     <-> (acyclic   /\ |E| + 1 = |V|).

    ============ E/R/R decomposition ============
      Elements: finite set families list (list nat), 2-colorings of K_8 and K_9,
                and finite graphs Graph (nodes, undirected edges).
      Roles:    distinct representative role (is_sdr), Hall bottleneck role,
                monochromatic clique role (red K_3 / blue K_4), and bridge vs
                cycle-closing edge role.
      Rules:    Berge–König alternating reachability & unvisited-owner invariant;
                handshaking degree-sum parity + R(3,3)=6 reduction; component-count
                step Δc in {0, -1} under single-edge addition.
      P4:       every witness (SDR, Hall violator, monochromatic clique, spanning
                component count) is computed by finite structural recursion;
                0 axioms, 0 Defined, 0 True, 0 exact I.

    Scope:    undir_acyclic is DEFINED as "every edge is a bridge" (after removing the
              edge its endpoints are not connected); a definition through closed walks
              and its equivalence to this one are not stated here.  R(3, 4) = 9 is the
              pair: every colouring of K_9, and one colouring of K_8.

    STATUS: 57 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat Arith Lia List Bool Sorting.Permutation.
From ToS Require Import combinatorics.HallsMarriage.
From ToS Require Import cs.RamseyBoundary.
From ToS Require Import combinatorics.FiniteRamsey.
From ToS Require Import stdlib.Graph.
From ToS Require Import stdlib.graph.GraphReachability.
Import ListNotations.

Local Open Scope nat_scope.

(* ===================================================================== *)
(*  1. General Hall's Marriage Theorem (<->) & Augmenting-Path Decider   *)
(* ===================================================================== *)

(** Duplicate-free union of sets indexed by I. *)
Fixpoint nodup_nat (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: xs =>
      let r := nodup_nat xs in
      if in_list x r then r else x :: r
  end.

Lemma nodup_nat_in : forall l x, In x (nodup_nat l) <-> In x l.
Proof.
  induction l as [| y ys IH]; intro x; cbn [nodup_nat In].
  - tauto.
  - destruct (in_list y (nodup_nat ys)) eqn:Ey.
    + apply in_list_iff in Ey. rewrite IH in *.
      split; [ intro H; right; exact H | intros [-> | H]; assumption ].
    + cbn [In]. rewrite IH. tauto.
Qed.

Lemma nodup_nat_NoDup : forall l, NoDup (nodup_nat l).
Proof.
  induction l as [| y ys IH]; cbn [nodup_nat]; [ constructor | ].
  destruct (in_list y (nodup_nat ys)) eqn:Ey; [ exact IH | ].
  constructor; [ intro Hy; apply in_list_iff in Hy; congruence | exact IH ].
Qed.

Definition union_over (sets : list (list nat)) (I : list nat) : list nat :=
  nodup_nat (flat_map (fun i => nth i sets []) I).

Lemma union_over_in : forall sets I x,
  In x (union_over sets I) <-> exists i, In i I /\ In x (nth i sets []).
Proof.
  intros sets I x. unfold union_over.
  rewrite nodup_nat_in, in_flat_map. reflexivity.
Qed.

Lemma union_over_NoDup : forall sets I, NoDup (union_over sets I).
Proof.
  intros sets I. unfold union_over. apply nodup_nat_NoDup.
Qed.

(** General Hall's Marriage Condition: |U_{i in I} S_i| >= |I| for all I subseteq [0..n-1]. *)
Definition hall_condition (sets : list (list nat)) : Prop :=
  forall I : list nat,
    NoDup I ->
    (forall i, In i I -> i < length sets) ->
    length I <= length (union_over sets I).

(** Easy direction: existence of an SDR implies Hall's condition. *)
Lemma sdr_implies_hall : forall sets rep,
  is_sdr sets rep -> hall_condition sets.
Proof.
  intros sets rep [Hlen [Hnd_rep Hmem]] I Hnd_I Hbound.
  set (chosen := map (fun i => nth i rep 0) I).
  assert (Hlen_c : length chosen = length I) by (unfold chosen; apply length_map).
  assert (Hnd_c : NoDup chosen).
  { unfold chosen. clear -Hlen Hnd_rep Hnd_I Hbound.
    induction Hnd_I as [| i Is Hi Hnd_Is IH]; cbn; [ constructor | ].
    constructor.
    - intro Hin. apply in_map_iff in Hin. destruct Hin as [j [Heq Hj]].
      assert (Hi_lt : i < length rep) by (rewrite Hlen; apply Hbound; left; reflexivity).
      assert (Hj_lt : j < length rep) by (rewrite Hlen; apply Hbound; right; exact Hj).
      pose proof (proj1 (NoDup_nth rep 0) Hnd_rep i j Hi_lt Hj_lt (eq_sym Heq)) as Hij.
      subst j. contradiction.
    - apply IH. intros j Hj. apply Hbound. right. exact Hj. }
  assert (Hincl : incl chosen (union_over sets I)).
  { intros x Hx. unfold chosen in Hx. apply in_map_iff in Hx.
    destruct Hx as [i [<- Hi]]. apply union_over_in.
    exists i. split; [ exact Hi | apply Hmem, Hbound, Hi ]. }
  rewrite <- Hlen_c.
  exact (NoDup_incl_length Hnd_c Hincl).
Qed.

(** Pointwise list update for alternating-path rotation. *)
Fixpoint set_nth (idx val : nat) (l : list nat) : list nat :=
  match idx, l with
  | _, [] => []
  | O, _ :: xs => val :: xs
  | S idx', x :: xs => x :: set_nth idx' val xs
  end.

Lemma set_nth_length : forall idx val l, length (set_nth idx val l) = length l.
Proof.
  induction idx as [| idx IH]; intros val [| x xs]; cbn; auto.
Qed.

Lemma nth_set_nth_eq : forall idx val l,
  idx < length l -> nth idx (set_nth idx val l) 0 = val.
Proof.
  induction idx as [| idx IH]; intros val [| x xs] Hlt; cbn in *; try lia; auto.
  apply IH; lia.
Qed.

Lemma nth_set_nth_neq : forall idx val l k,
  k <> idx -> nth k (set_nth idx val l) 0 = nth k l 0.
Proof.
  induction idx as [| idx IH]; intros val [| x xs] [| k] Hne; cbn; auto; try congruence.
Qed.

(** Partial SDR on all_sets leaving ONLY index `hole` unmatched, using matched values M. *)
Definition partial_sdr_except (all_sets : list (list nat)) (M : list nat) (hole : nat) (cur : list nat) : Prop :=
  length cur = length all_sets /\
  hole < length all_sets /\
  (forall j, j < length all_sets -> j <> hole ->
     In (nth j cur 0) (nth j all_sets []) /\ In (nth j cur 0) M) /\
  (forall j1 j2, j1 < length all_sets -> j2 < length all_sets ->
     j1 <> hole -> j2 <> hole -> nth j1 cur 0 = nth j2 cur 0 -> j1 = j2).

(** Completing a partial SDR when an unused element x in S_hole \ M is found! *)
Lemma complete_partial_sdr : forall all_sets M hole cur x,
  partial_sdr_except all_sets M hole cur ->
  In x (nth hole all_sets []) ->
  ~ In x M ->
  is_sdr all_sets (set_nth hole x cur).
Proof.
  intros all_sets M hole cur x [Hlen [Hhole [Hmem Hinj]]] Hx_in Hx_unused.
  unfold is_sdr.
  rewrite set_nth_length.
  split; [ exact Hlen | ].
  assert (Hpw : forall j1 j2, j1 < length (set_nth hole x cur) ->
                  j2 < length (set_nth hole x cur) ->
                  nth j1 (set_nth hole x cur) 0 = nth j2 (set_nth hole x cur) 0 ->
                  j1 = j2).
  { rewrite set_nth_length, Hlen.
    intros j1 j2 Hj1 Hj2 Heq.
    destruct (Nat.eq_dec j1 hole) as [-> | H1], (Nat.eq_dec j2 hole) as [-> | H2].
    - reflexivity.
    - rewrite nth_set_nth_eq in Heq by lia.
      rewrite nth_set_nth_neq in Heq by exact H2.
      exfalso. apply Hx_unused. rewrite Heq. exact (proj2 (Hmem j2 Hj2 H2)).
    - rewrite nth_set_nth_neq in Heq by exact H1.
      rewrite nth_set_nth_eq in Heq by lia.
      exfalso. apply Hx_unused. rewrite <- Heq. exact (proj2 (Hmem j1 Hj1 H1)).
    - rewrite !nth_set_nth_neq in Heq by assumption.
      exact (Hinj j1 j2 Hj1 Hj2 H1 H2 Heq). }
  split.
  - apply (proj2 (NoDup_nth (set_nth hole x cur) 0)); exact Hpw.
  - intros i Hi.
    destruct (Nat.eq_dec i hole) as [-> | Hne].
    + rewrite nth_set_nth_eq by lia. exact Hx_in.
    + rewrite nth_set_nth_neq by exact Hne. exact (proj1 (Hmem i Hi Hne)).
Qed.

(** Rotating a partial SDR when x in S_hole is matched at slot j <> hole! *)
Lemma rotate_partial_sdr : forall all_sets M hole cur x j,
  partial_sdr_except all_sets M hole cur ->
  In x (nth hole all_sets []) ->
  j < length all_sets ->
  j <> hole ->
  nth j cur 0 = x ->
  partial_sdr_except all_sets M j (set_nth hole x cur).
Proof.
  intros all_sets M hole cur x j [Hlen [Hhole [Hmem Hinj]]] Hx_in Hj Hjh Hjx.
  assert (Hx_M : In x M) by (rewrite <- Hjx; exact (proj2 (Hmem j Hj Hjh))).
  unfold partial_sdr_except.
  rewrite set_nth_length.
  split; [ exact Hlen | ].
  split; [ exact Hj | ].
  split.
  - intros k Hk Hkj.
    destruct (Nat.eq_dec k hole) as [-> | Hkh].
    + rewrite nth_set_nth_eq by lia. auto.
    + rewrite nth_set_nth_neq by exact Hkh. exact (Hmem k Hk Hkh).
  - intros k1 k2 Hk1 Hk2 Hk1j Hk2j Heq.
    destruct (Nat.eq_dec k1 hole) as [-> | H1], (Nat.eq_dec k2 hole) as [-> | H2].
    + reflexivity.
    + rewrite nth_set_nth_eq in Heq by lia.
      rewrite nth_set_nth_neq in Heq by exact H2.
      exfalso. apply Hk2j. symmetry. apply (Hinj j k2 Hj Hk2 Hjh H2). congruence.
    + rewrite nth_set_nth_neq in Heq by exact H1.
      rewrite nth_set_nth_eq in Heq by lia.
      exfalso. apply Hk1j. symmetry. apply (Hinj j k1 Hj Hk1 Hjh H1). congruence.
    + rewrite !nth_set_nth_neq in Heq by assumption.
      exact (Hinj k1 k2 Hk1 Hk2 H1 H2 Heq).
Qed.

(** Surjectivity of an injective map from n slots into an n-element NoDup list M:
    every x in M appears at some slot j <> hole! *)
Fixpoint find_owner_slot (n hole x : nat) (cur : list nat) : option nat :=
  match n with
  | O => None
  | S j =>
      if (negb (j =? hole)) && (nth j cur 0 =? x) then Some j
      else find_owner_slot j hole x cur
  end.

Lemma find_owner_slot_some : forall m hole x cur,
  (exists j, j < m /\ j <> hole /\ nth j cur 0 = x) ->
  exists j, find_owner_slot m hole x cur = Some j /\ j < m /\ j <> hole /\ nth j cur 0 = x.
Proof.
  induction m as [| m IH]; intros hole x cur [j [Hj [Hjh Hjx]]]; [ lia | ].
  cbn [find_owner_slot].
  destruct ((negb (m =? hole)) && (nth m cur 0 =? x)) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2].
    apply negb_true_iff in E1. apply Nat.eqb_neq in E1. apply Nat.eqb_eq in E2.
    exists m. repeat split; auto.
  - destruct (Nat.eq_dec j m) as [-> | Hjm].
    + apply andb_false_iff in E. destruct E as [E1 | E2].
      * apply negb_false_iff in E1; apply Nat.eqb_eq in E1; congruence.
      * apply Nat.eqb_neq in E2; congruence.
    + assert (Hjm_lt : j < m) by lia.
      destruct (IH hole x cur (ex_intro _ j (conj Hjm_lt (conj Hjh Hjx))))
        as [j' [Hf [Hlt [Hne Heq]]]].
      exists j'. repeat split; try lia; auto.
Qed.

Lemma partial_sdr_hits_every_M : forall all_sets M hole cur x,
  NoDup M ->
  S (length M) = length all_sets ->
  partial_sdr_except all_sets M hole cur ->
  In x M ->
  exists j, find_owner_slot (length all_sets) hole x cur = Some j /\
            j < length all_sets /\ j <> hole /\ nth j cur 0 = x.
Proof.
  intros all_sets M hole cur x Hnd_M HlenM Hps HxM.
  apply find_owner_slot_some.
  destruct Hps as [Hlen [Hhole [Hmem Hinj]]].
  set (slots := remove Nat.eq_dec hole (seq 0 (length all_sets))).
  set (vals := map (fun j => nth j cur 0) slots).
  assert (Hlen_slots : length slots = length M).
  { unfold slots. rewrite remove_NoDup_length.
    - rewrite length_seq. lia.
    - apply seq_NoDup.
    - apply in_seq; lia. }
  assert (Hnd_slots : NoDup slots)
    by (unfold slots; apply remove_NoDup_preserves, seq_NoDup).
  assert (Hnd_vals : NoDup vals).
  { unfold vals. clear -Hnd_slots Hinj.
    assert (Hsub : forall l, NoDup l ->
              (forall j, In j l -> j < length all_sets /\ j <> hole) ->
              NoDup (map (fun j => nth j cur 0) l)).
    { induction l as [| a ls IH]; intros Hnd Hbd; cbn; [ constructor | ].
      inversion Hnd as [| ? ? Hna Hnd_ls]; subst.
      constructor.
      - intro Hin. apply in_map_iff in Hin. destruct Hin as [b [Heq Hb]].
        destruct (Hbd a (or_introl eq_refl)) as [Ha1 Ha2].
        destruct (Hbd b (or_intror Hb)) as [Hb1 Hb2].
        pose proof (Hinj a b Ha1 Hb1 Ha2 Hb2 (eq_sym Heq)) as Eab.
        subst b. contradiction.
      - apply IH; [ exact Hnd_ls | intros z Hz; apply Hbd; right; exact Hz ]. }
    apply Hsub; [ exact Hnd_slots | ].
    intros j Hj. unfold slots in Hj. apply in_remove in Hj.
    destruct Hj as [Hj Hne]. apply in_seq in Hj. lia. }
  destruct (in_dec Nat.eq_dec x vals) as [Hin_v | Hout_v].
  - unfold vals in Hin_v. apply in_map_iff in Hin_v.
    destruct Hin_v as [j [Heq Hj]].
    unfold slots in Hj. apply in_remove in Hj. destruct Hj as [Hj Hne].
    apply in_seq in Hj. exists j. repeat split; lia.
  - (* If x is not in vals, then vals incl (remove x M), which has length |M| - 1 < |vals|! *)
    exfalso.
    assert (Hincl : incl vals (remove Nat.eq_dec x M)).
    { intros y Hy. unfold vals in Hy. apply in_map_iff in Hy.
      destruct Hy as [j [<- Hj]].
      assert (Hne_x : nth j cur 0 <> x).
      { intro Heq. apply Hout_v. unfold vals. apply in_map_iff. exists j; auto. }
      unfold slots in Hj. apply in_remove in Hj. destruct Hj as [Hj Hjh].
      apply in_seq in Hj.
      apply in_in_remove; [ exact Hne_x | exact (proj2 (Hmem j ltac:(lia) Hjh)) ]. }
    pose proof (NoDup_incl_length Hnd_vals Hincl) as Hle.
    unfold vals in Hle. rewrite length_map, Hlen_slots, remove_NoDup_length in Hle by assumption.
    assert (1 <= length M) by (destruct M; [ contradiction | cbn; lia ]).
    lia.
Qed.

(** Executable single-step search from pool:
    Scans entries (hole, cur) in pool and elements x in S_hole:
    - If ~ in_list x M: returns inl (inl (set_nth hole x cur))  [COMPLETE SDR FOUND!]
    - Else if owner j of x in cur is not in map fst pool:
        returns inl (inr (j, set_nth hole x cur))               [NEW FRONTIER STATE!]
    - Else continues; if none found across entire pool, returns inr tt [POOL CLOSED!]. *)
Fixpoint scan_elements_for_hole
  (n1 : nat) (M vis : list nat) (hole : nat) (cur elems : list nat)
  : (list nat + (nat * list nat)) + unit :=
  match elems with
  | [] => inr tt
  | x :: xs =>
      if negb (in_list x M) then inl (inl (set_nth hole x cur))
      else
        match find_owner_slot n1 hole x cur with
        | Some j =>
            if negb (in_list j vis) then inl (inr (j, set_nth hole x cur))
            else scan_elements_for_hole n1 M vis hole cur xs
        | None => scan_elements_for_hole n1 M vis hole cur xs
        end
  end.

Fixpoint step_augment_pool
  (all_sets : list (list nat)) (M vis : list nat) (pool : list (nat * list nat))
  : (list nat + (nat * list nat)) + unit :=
  match pool with
  | [] => inr tt
  | (hole, cur) :: rest =>
      match scan_elements_for_hole (length all_sets) M vis hole cur (nth hole all_sets []) with
      | inl res => inl res
      | inr _ => step_augment_pool all_sets M vis rest
      end
  end.

Fixpoint run_augment_loop
  (fuel : nat) (all_sets : list (list nat)) (M : list nat) (pool : list (nat * list nat))
  : list nat + list nat :=
  let vis := map fst pool in
  match step_augment_pool all_sets M vis pool with
  | inl (inl full_sdr) => inl full_sdr
  | inl (inr next_state) =>
      match fuel with
      | O => inr vis
      | S fuel' => run_augment_loop fuel' all_sets M (next_state :: pool)
      end
  | inr _ => inr vis
  end.

Definition augment_sdr_or_violator (sets : list (list nat)) (rep S_new : list nat)
  : list nat + list nat :=
  let n := length sets in
  let all_sets := sets ++ [S_new] in
  run_augment_loop (S n) all_sets rep [(n, rep ++ [0])].

(** Pool invariant for run_augment_loop! *)
Definition pool_valid
  (sets : list (list nat)) (rep S_new : list nat) (pool : list (nat * list nat)) : Prop :=
  let n := length sets in
  let all_sets := sets ++ [S_new] in
  let vis := map fst pool in
    NoDup vis /\
    In n vis /\
    (forall i, In i vis -> i < S n) /\
    (forall hole cur, In (hole, cur) pool ->
       partial_sdr_except all_sets rep hole cur /\
       (forall j, j < n -> ~ In j vis -> nth j cur 0 = nth j rep 0)).

Lemma scan_elements_for_hole_spec :
  forall all_sets M vis hole cur elems,
    NoDup M ->
    S (length M) = length all_sets ->
    partial_sdr_except all_sets M hole cur ->
    incl elems (nth hole all_sets []) ->
    match scan_elements_for_hole (length all_sets) M vis hole cur elems with
    | inl (inl full_sdr) => is_sdr all_sets full_sdr
    | inl (inr (j, cur')) =>
        ~ In j vis /\ j < length all_sets /\
        partial_sdr_except all_sets M j cur' /\
        (forall k, k <> hole -> nth k cur' 0 = nth k cur 0)
    | inr _ =>
        forall x, In x elems ->
          In x M /\
          forall j, j < length all_sets -> j <> hole -> nth j cur 0 = x -> In j vis
    end.
Proof.
  intros all_sets M vis hole cur elems HndM HlenM Hps.
  induction elems as [| x xs IH]; intro Hincl; cbn [scan_elements_for_hole].
  - intros x [].
  - assert (Hx_in : In x (nth hole all_sets [])) by (apply Hincl; left; reflexivity).
    assert (Hxs_incl : incl xs (nth hole all_sets []))
      by (intros y Hy; apply Hincl; right; exact Hy).
    destruct (negb (in_list x M)) eqn:Eun.
    + apply negb_true_iff in Eun.
      assert (Hx_notM : ~ In x M) by (intro Hc; apply in_list_iff in Hc; congruence).
      exact (complete_partial_sdr all_sets M hole cur x Hps Hx_in Hx_notM).
    + apply negb_false_iff in Eun. apply in_list_iff in Eun.
      destruct (partial_sdr_hits_every_M all_sets M hole cur x HndM HlenM Hps Eun)
        as [j [Hfind [Hj_lt [Hjh Hjx]]]].
      rewrite Hfind.
      destruct (negb (in_list j vis)) eqn:Ejv.
      * apply negb_true_iff in Ejv.
        assert (Hj_nvis : ~ In j vis) by (intro Hc; apply in_list_iff in Hc; congruence).
        split; [ exact Hj_nvis | split; [ exact Hj_lt | split ] ].
        -- exact (rotate_partial_sdr all_sets M hole cur x j Hps Hx_in Hj_lt Hjh Hjx).
        -- intros k Hkh. apply nth_set_nth_neq, Hkh.
      * apply negb_false_iff in Ejv. apply in_list_iff in Ejv.
        specialize (IH Hxs_incl).
        destruct (scan_elements_for_hole (length all_sets) M vis hole cur xs)
          as [[full | [j' cur']] | []]; auto.
        intros y [<- | Hy]; [ | exact (IH y Hy) ].
        split; [ exact Eun | ].
        intros j2 Hj2 Hj2h Hj2x.
        destruct Hps as [_ [_ [_ Hinj]]].
        assert (j2 = j) by (apply (Hinj j2 j Hj2 Hj_lt Hj2h Hjh); congruence).
        subst j2. exact Ejv.
Qed.

Lemma step_augment_pool_spec :
  forall sets rep S_new pool,
    is_sdr sets rep ->
    pool_valid sets rep S_new pool ->
    let all_sets := sets ++ [S_new] in
    let vis := map fst pool in
    match step_augment_pool all_sets rep vis pool with
    | inl (inl full_sdr) => is_sdr all_sets full_sdr
    | inl (inr next_state) => pool_valid sets rep S_new (next_state :: pool)
    | inr _ =>
        NoDup vis /\
        (forall i, In i vis -> i < length all_sets) /\
        length (union_over all_sets vis) < length vis
    end.
Proof.
  intros sets rep S_new pool [Hlen_rep [Hnd_rep Hmem_rep]] Hpv all_sets vis.
  set (n := length sets).
  assert (Hall_len : length all_sets = S n)
    by (unfold all_sets, n; rewrite length_app; cbn; lia).
  assert (HlenM : S (length rep) = length all_sets) by lia.
  destruct Hpv as [Hnd_vis [Hn_vis [Hbd_vis Hentries]]].
  fold n all_sets vis in Hnd_vis, Hn_vis, Hbd_vis, Hentries.
  (* Generalize over suffix subpool of pool *)
  assert (Hscan :
    forall sub,
      (forall hc, In hc sub -> In hc pool) ->
      match step_augment_pool all_sets rep vis sub with
      | inl (inl full_sdr) => is_sdr all_sets full_sdr
      | inl (inr next_state) => pool_valid sets rep S_new (next_state :: pool)
      | inr _ =>
          forall hole cur x,
            In (hole, cur) sub ->
            In x (nth hole all_sets []) ->
            In x rep /\
            forall j, j < length all_sets -> j <> hole -> nth j cur 0 = x -> In j vis
      end).
  { induction sub as [| [hole cur] rest IH]; intro Hsub_in; cbn [step_augment_pool].
    - intros hole cur x [].
    - assert (Hhc_pool : In (hole, cur) pool) by (apply Hsub_in; left; reflexivity).
      destruct (Hentries hole cur Hhc_pool) as [Hps Hunvis].
      pose proof (scan_elements_for_hole_spec all_sets rep vis hole cur (nth hole all_sets [])
                    Hnd_rep HlenM Hps (incl_refl _)) as Hsc.
      destruct (scan_elements_for_hole (length all_sets) rep vis hole cur (nth hole all_sets []))
        as [[full | [j_new cur']] | []].
      + exact Hsc.
      + destruct Hsc as [Hj_nvis [Hj_lt [Hps' Hunch]]].
        unfold pool_valid. fold n all_sets. cbn [map fst]. fold vis.
        split; [ constructor; assumption | ].
        split; [ right; exact Hn_vis | ].
        split; [ intros i [<- | Hi]; [ lia | exact (Hbd_vis i Hi) ] | ].
        intros h2 c2 [Heq | Hrest].
        * inversion Heq; subst h2 c2.
          split; [ exact Hps' | ].
          intros k Hk Hk_nvis.
          assert (Hk_ne_j : k <> j_new) by (intro; subst; apply Hk_nvis; left; reflexivity).
          assert (Hk_not_vis : ~ In k vis) by (intro Hc; apply Hk_nvis; right; exact Hc).
          assert (Hhole_vis : In hole vis)
            by (unfold vis; exact (in_map fst pool (hole, cur) Hhc_pool)).
          assert (Hk_ne_hole : k <> hole) by (intro; subst; contradiction).
          rewrite (Hunch k Hk_ne_hole).
          exact (Hunvis k Hk Hk_not_vis).
        * destruct (Hentries h2 c2 Hrest) as [Hps2 Hunvis2].
          split; [ exact Hps2 | ].
          intros k Hk Hk_nvis. apply Hunvis2; [ exact Hk | intro Hc; apply Hk_nvis; right; exact Hc ].
      + specialize (IH (fun hc H => Hsub_in hc (or_intror H))).
        destruct (step_augment_pool all_sets rep vis rest) as [[full | nxt] | []]; auto.
        intros h2 c2 x [Heq | Hrest] Hx.
        * inversion Heq; subst h2 c2. exact (Hsc x Hx).
        * exact (IH h2 c2 x Hrest Hx). }
  specialize (Hscan pool (fun _ H => H)).
  destruct (step_augment_pool all_sets rep vis pool) as [[full | nxt] | []]; auto.
  (* Pool is closed! Extract strict Hall violator length (union_over all_sets vis) < length vis! *)
  split; [ exact Hnd_vis | ].
  split; [ intros i Hi; rewrite Hall_len; exact (Hbd_vis i Hi) | ].
  set (rem_n := remove Nat.eq_dec n vis).
  assert (Hlen_rem : length rem_n = length vis - 1)
    by (unfold rem_n; apply remove_NoDup_length; assumption).
  assert (Hvis_pos : 1 <= length vis)
    by (destruct vis; [ contradiction | cbn; lia ]).
  assert (Hincl_union : incl (union_over all_sets vis) (map (fun j => nth j rep 0) rem_n)).
  { intros x Hx. apply union_over_in in Hx.
    destruct Hx as [hole [Hhole_vis Hx_in]].
    unfold vis in Hhole_vis. apply in_map_iff in Hhole_vis.
    destruct Hhole_vis as [[h' cur] [Heq Hhc_pool]]. cbn in Heq; subst h'.
    destruct (Hscan hole cur x Hhc_pool Hx_in) as [Hx_rep Hclosed_j].
    destruct (In_nth rep x 0 Hx_rep) as [j0 [Hj0_lt Hj0_eq]].
    assert (Hj0_n : j0 < n) by lia.
    (* By the unvisited-owner invariant, j0 MUST be in vis! *)
    assert (Hj0_vis : In j0 vis).
    { destruct (in_dec Nat.eq_dec j0 vis) as [Hin | Hout]; [ exact Hin | ].
      destruct (Hentries hole cur Hhc_pool) as [_ Hunvis].
      pose proof (Hunvis j0 Hj0_n Hout) as Heq_cur.
      assert (Hj0_ne_hole : j0 <> hole)
        by (intro; subst j0; apply Hout; unfold vis; exact (in_map fst pool (hole, cur) Hhc_pool)).
      exfalso. apply Hout.
      apply (Hclosed_j j0 ltac:(lia) Hj0_ne_hole). congruence. }
    apply in_map_iff. exists j0. split; [ exact Hj0_eq | ].
    unfold rem_n. apply in_in_remove; [ lia | exact Hj0_vis ]. }
  pose proof (NoDup_incl_length (union_over_NoDup all_sets vis) Hincl_union) as Hle.
  rewrite length_map, Hlen_rem in Hle. lia.
Qed.

Lemma augment_sdr_or_violator_spec :
  forall sets rep S_new,
    is_sdr sets rep ->
    let all_sets := sets ++ [S_new] in
    match augment_sdr_or_violator sets rep S_new with
    | inl full_sdr => is_sdr all_sets full_sdr
    | inr viol =>
        NoDup viol /\
        (forall i, In i viol -> i < length all_sets) /\
        length (union_over all_sets viol) < length viol
    end.
Proof.
  intros sets rep S_new Hsdr all_sets.
  unfold augment_sdr_or_violator.
  set (n := length sets).
  (* Prove initial singleton pool [(n, rep ++ [0])] satisfies pool_valid *)
  assert (Hinit : pool_valid sets rep S_new [(n, rep ++ [0])]).
  { destruct Hsdr as [Hlen_rep [Hnd_rep Hmem_rep]].
    unfold pool_valid. fold n all_sets. cbn [map fst].
    split; [ constructor; [ intros [] | constructor ] | ].
    split; [ left; reflexivity | ].
    split; [ intros i [<- | []]; lia | ].
    intros hole cur [Heq | []]. inversion Heq; subst hole cur.
    assert (Hall_len : length all_sets = S n)
      by (unfold all_sets, n; rewrite length_app; cbn; lia).
    split.
    - unfold partial_sdr_except.
      rewrite length_app, Hall_len. cbn [length].
      split; [ lia | ].
      split; [ lia | ].
      split.
      + intros j Hj Hjn. assert (j < n) by lia.
        rewrite app_nth1 by lia.
        unfold all_sets. rewrite app_nth1 by lia.
        split; [ apply Hmem_rep; lia | apply nth_In; lia ].
      + intros j1 j2 Hj1 Hj2 H1n H2n Heq_nth.
        rewrite !app_nth1 in Heq_nth by lia.
        exact (proj1 (NoDup_nth rep 0) Hnd_rep j1 j2 ltac:(lia) ltac:(lia) Heq_nth).
    - intros j Hj _. rewrite app_nth1 by lia. reflexivity. }
  (* Induction on fuel with invariant: length pool + fuel >= S (S n) *)
  assert (Hloop :
    forall fuel pool,
      pool_valid sets rep S_new pool ->
      S (S n) <= length pool + fuel ->
      match run_augment_loop fuel all_sets rep pool with
      | inl full_sdr => is_sdr all_sets full_sdr
      | inr viol =>
          NoDup viol /\
          (forall i, In i viol -> i < length all_sets) /\
          length (union_over all_sets viol) < length viol
      end).
  { induction fuel as [| fuel' IH]; intros pool Hpv Hfuel; cbn [run_augment_loop].
    - pose proof (step_augment_pool_spec sets rep S_new pool Hsdr Hpv) as Hst.
      cbv zeta in Hst. fold all_sets in Hst.
      destruct (step_augment_pool all_sets rep (map fst pool) pool) as [[full | nxt] | []]; auto.
      (* Impossible: nxt :: pool has NoDup (map fst (nxt :: pool)) of length >= S (S n) inside [0..n]! *)
      exfalso.
      destruct Hst as [Hnd_nxt [_ [Hbd_nxt _]]].
      assert (Hincl_seq : incl (map fst (nxt :: pool)) (seq 0 (S n))).
      { intros i Hi. apply in_seq. pose proof (Hbd_nxt i Hi). lia. }
      pose proof (NoDup_incl_length Hnd_nxt Hincl_seq) as Hlen_le.
      rewrite length_seq, length_map in Hlen_le. cbn [length] in Hlen_le. lia.
    - pose proof (step_augment_pool_spec sets rep S_new pool Hsdr Hpv) as Hst.
      cbv zeta in Hst. fold all_sets in Hst.
      destruct (step_augment_pool all_sets rep (map fst pool) pool) as [[full | nxt] | []]; auto.
      apply IH; [ exact Hst | cbn [length]; lia ]. }
  apply Hloop; [ exact Hinit | cbn; lia ].
Qed.

(** Constructive prefix-by-prefix decider for ANY finite family of sets! *)
Fixpoint decide_sdr_or_hall_violator (sets : list (list nat)) : list nat + list nat :=
  match sets with
  | [] => inl []
  | S0 :: rest =>
      (* Build from left to right or right to left: let's fold via snoc or index-shift! *)
      match decide_sdr_or_hall_violator rest with
      | inr I_rest => inr (map S I_rest)
      | inl rep_rest =>
          (* rest ++ [S0], then rotate last element to front! *)
          match augment_sdr_or_violator rest rep_rest S0 with
          | inl full_snoc =>
              inl (nth (length rest) full_snoc 0 :: firstn (length rest) full_snoc)
          | inr I_snoc =>
              inr (map (fun j => if j =? length rest then 0 else S j) I_snoc)
          end
      end
  end.

Theorem decide_sdr_or_hall_violator_spec : forall sets : list (list nat),
  match decide_sdr_or_hall_violator sets with
  | inl rep => is_sdr sets rep
  | inr viol =>
      NoDup viol /\
      (forall i, In i viol -> i < length sets) /\
      length (union_over sets viol) < length viol
  end.
Proof.
  induction sets as [| S0 rest IH]; cbn [decide_sdr_or_hall_violator].
  - unfold is_sdr; cbn; repeat split; [ constructor | intros i Hi; lia ].
  - destruct (decide_sdr_or_hall_violator rest) as [rep_rest | I_rest].
    + pose proof (augment_sdr_or_violator_spec rest rep_rest S0 IH) as Haug.
      cbv zeta in Haug.
      set (n := length rest) in *.
      destruct (augment_sdr_or_violator rest rep_rest S0) as [full | I_snoc].
      * (* Rotate full (SDR for rest ++ [S0]) to S0 :: rest! *)
        destruct full as [| _x _xs];
          [ destruct Haug as [Hlen _]; rewrite length_app in Hlen; cbn in Hlen; lia | ].
        remember (_x :: _xs) as full eqn:Efull; clear _x _xs Efull.
        destruct Haug as [Hlen_f [Hnd_f Hmem_f]].
        rewrite length_app in Hlen_f; cbn [length] in Hlen_f.
        set (rot := nth n full 0 :: firstn n full).
        assert (Hlen_rot : length rot = S n).
        { unfold rot. cbn [length]. rewrite firstn_length_le by lia. lia. }
        assert (Hnth_rot : forall i, i < S n ->
                  nth i rot 0 = nth (if i =? 0 then n else i - 1) full 0).
        { intros [| i'] Hi; unfold rot; cbn [nth Nat.eqb].
          - reflexivity.
          - replace (S i' - 1) with i' by lia.
            assert (Hfn : forall k l, k < length l -> forall m, k < m -> nth k (firstn m l) 0 = nth k l 0).
            { clear. induction k as [| k IHk]; intros [| y ys] Hkl [| m] Hkm; cbn in *; try lia; auto.
              apply IHk; lia. }
            apply Hfn; lia. }
        unfold is_sdr. cbn [length]. fold n.
        split; [ exact Hlen_rot | ].
        split.
        -- apply (proj2 (NoDup_nth rot 0)).
           rewrite Hlen_rot. intros i j Hi Hj Heq.
           rewrite (Hnth_rot i Hi), (Hnth_rot j Hj) in Heq.
           pose proof (proj1 (NoDup_nth full 0) Hnd_f
                         (if i =? 0 then n else i - 1)
                         (if j =? 0 then n else j - 1)
                         ltac:(destruct i; cbn; lia)
                         ltac:(destruct j; cbn; lia) Heq) as Hidx.
           destruct i, j; cbn in Hidx; lia.
        -- intros [| i'] Hi.
           ++ rewrite (Hnth_rot 0 Hi). cbn [Nat.eqb nth].
              pose proof (Hmem_f n ltac:(rewrite length_app; cbn; lia)) as Hn_in.
              rewrite app_nth2, Nat.sub_diag in Hn_in by lia. exact Hn_in.
           ++ rewrite (Hnth_rot (S i') Hi). cbn [Nat.eqb nth].
              replace (S i' - 1) with i' by lia.
              pose proof (Hmem_f i' ltac:(rewrite length_app; cbn; lia)) as Hi_in.
              rewrite app_nth1 in Hi_in by lia. exact Hi_in.
      * (* Map Hall violator I_snoc of rest ++ [S0] to S0 :: rest! *)
        destruct Haug as [Hnd_I [Hbd_I Hlt_I]].
        rewrite length_app in Hbd_I; cbn [length] in Hbd_I.
        set (f := fun j => if j =? n then 0 else S j).
        assert (Hf_inj : forall a b, a < S n -> b < S n -> f a = f b -> a = b).
        { intros a b Ha Hb E. unfold f in E.
          destruct (a =? n) eqn:Ea, (b =? n) eqn:Eb.
          - apply Nat.eqb_eq in Ea; apply Nat.eqb_eq in Eb; congruence.
          - discriminate.
          - discriminate.
          - apply Nat.eqb_neq in Ea; apply Nat.eqb_neq in Eb; lia. }
        split.
        -- clear -Hnd_I Hbd_I Hf_inj.
           induction Hnd_I as [| a Is Ha Hnd_Is IHs]; cbn; [ constructor | ].
           constructor.
           ++ intro Hin. apply in_map_iff in Hin. destruct Hin as [b [Heq Hb]].
              assert (Hb_lt : b < S n) by (pose proof (Hbd_I b (or_intror Hb)); lia).
              assert (Ha_lt : a < S n) by (pose proof (Hbd_I a (or_introl eq_refl)); lia).
              pose proof (Hf_inj b a Hb_lt Ha_lt Heq).
              subst b; contradiction.
           ++ apply IHs; intros z Hz; apply Hbd_I; right; exact Hz.
        -- split.
           ++ intros i Hi. apply in_map_iff in Hi. destruct Hi as [j [<- Hj]].
              pose proof (Hbd_I j Hj). unfold f. cbn [length]. fold n.
              destruct (j =? n) eqn:Ej; [ lia | apply Nat.eqb_neq in Ej; lia ].
           ++ rewrite length_map.
              assert (Heq_u : length (union_over (S0 :: rest) (map f I_snoc)) =
                              length (union_over (rest ++ [S0]) I_snoc)).
              { (* Both are NoDup with identical membership -> equal length via NoDup_incl_length both ways! *)
                assert (Hiff : forall x,
                          In x (union_over (S0 :: rest) (map f I_snoc)) <->
                          In x (union_over (rest ++ [S0]) I_snoc)).
                { intro x. rewrite !union_over_in. split.
                  - intros [i [Hi Hx]]. apply in_map_iff in Hi. destruct Hi as [j [<- Hj]].
                    exists j. split; [ exact Hj | ].
                    pose proof (Hbd_I j Hj) as Hj_lt. unfold f in Hx.
                    destruct (j =? n) eqn:Ej.
                    + apply Nat.eqb_eq in Ej; subst j.
                      rewrite app_nth2, Nat.sub_diag by lia. exact Hx.
                    + apply Nat.eqb_neq in Ej.
                      rewrite app_nth1 by lia. exact Hx.
                  - intros [j [Hj Hx]]. exists (f j).
                    split; [ apply in_map, Hj | ].
                    pose proof (Hbd_I j Hj) as Hj_lt. unfold f.
                    destruct (j =? n) eqn:Ej.
                    + apply Nat.eqb_eq in Ej; subst j.
                      rewrite app_nth2, Nat.sub_diag in Hx by lia. exact Hx.
                    + apply Nat.eqb_neq in Ej.
                      rewrite app_nth1 in Hx by lia. exact Hx. }
                pose proof (NoDup_incl_length (union_over_NoDup (S0 :: rest) (map f I_snoc))
                              (fun x H => proj1 (Hiff x) H)).
                pose proof (NoDup_incl_length (union_over_NoDup (rest ++ [S0]) I_snoc)
                              (fun x H => proj2 (Hiff x) H)).
                lia. }
              lia.
    + (* Shift Hall violator I_rest of rest by S! *)
      destruct IH as [Hnd_I [Hbd_I Hlt_I]].
      split.
      * clear -Hnd_I. induction Hnd_I as [| a Is Ha Hnd_Is IHs]; cbn; [ constructor | ].
        constructor; [ intro Hin; apply in_map_iff in Hin; destruct Hin as [b [E Hb]]; inversion E; subst; contradiction | exact IHs ].
      * split.
        -- intros i Hi. apply in_map_iff in Hi. destruct Hi as [j [<- Hj]].
           pose proof (Hbd_I j Hj). cbn; lia.
        -- rewrite length_map.
           assert (Hiff : forall x,
                     In x (union_over (S0 :: rest) (map S I_rest)) <->
                     In x (union_over rest I_rest)).
           { intro x. rewrite !union_over_in. split.
             - intros [i [Hi Hx]]. apply in_map_iff in Hi. destruct Hi as [j [<- Hj]].
               exists j; auto.
             - intros [j [Hj Hx]]. exists (S j); split; [ apply in_map, Hj | exact Hx ]. }
           pose proof (NoDup_incl_length (union_over_NoDup (S0 :: rest) (map S I_rest))
                         (fun x H => proj1 (Hiff x) H)).
           pose proof (NoDup_incl_length (union_over_NoDup rest I_rest)
                         (fun x H => proj2 (Hiff x) H)).
           lia.
Qed.

(** ★★ GENERAL HALL'S MARRIAGE THEOREM (0 axioms, constructive <->):
    A finite family of finite sets has a System of Distinct Representatives
    if and only if Hall's condition |U_{i in I} S_i| >= |I| holds for every I! *)
Theorem hall_marriage_iff : forall sets : list (list nat),
  (exists rep : list nat, is_sdr sets rep) <-> hall_condition sets.
Proof.
  intro sets. split.
  - intros [rep Hsdr]. exact (sdr_implies_hall sets rep Hsdr).
  - intro Hhall.
    pose proof (decide_sdr_or_hall_violator_spec sets) as Hdec.
    destruct (decide_sdr_or_hall_violator sets) as [rep | viol].
    + exists rep. exact Hdec.
    + destruct Hdec as [Hnd [Hbd Hlt]].
      pose proof (Hhall viol Hnd Hbd). lia.
Qed.

(* ===================================================================== *)
(*  2. Handshaking Lemma & Exact Ramsey Number R(3, 4) = 9               *)
(* ===================================================================== *)

(** Degree of vertex u in {0..n-1} under boolean adjacency E : nat -> nat -> bool. *)
Definition deg_on (n : nat) (E : nat -> nat -> bool) (u : nat) : nat :=
  length (filter (E u) (seq 0 n)).

Fixpoint sum_nat_upto (f : nat -> nat) (n : nat) : nat :=
  match n with
  | O => 0
  | S m => sum_nat_upto f m + f m
  end.

(** Number of undirected edges {u, v} with u < v < n and E u v = true. *)
Fixpoint undirected_edge_count (n : nat) (E : nat -> nat -> bool) : nat :=
  match n with
  | O => 0
  | S m => undirected_edge_count m E + length (filter (fun u => E u m) (seq 0 m))
  end.

(** ★★ HANDSHAKING LEMMA: for any symmetric irreflexive relation E on {0..n-1},
    the sum of vertex degrees equals TWICE the number of undirected edges! *)
Theorem handshaking_degree_sum_even :
  forall (n : nat) (E : nat -> nat -> bool),
    (forall u v, u < n -> v < n -> E u v = E v u) ->
    (forall u, u < n -> E u u = false) ->
    sum_nat_upto (deg_on n E) n = 2 * undirected_edge_count n E.
Proof.
  induction n as [| m IH]; intros E Hsym Hirr; [ reflexivity | ].
  cbn [sum_nat_upto undirected_edge_count].
  assert (Hsplit_deg : forall u, u < m ->
            deg_on (S m) E u = deg_on m E u + (if E u m then 1 else 0)).
  { intros u Hu. unfold deg_on.
    replace (seq 0 (S m)) with (seq 0 m ++ [m]) by (rewrite <- seq_S; reflexivity).
    rewrite filter_app, length_app. cbn [filter length].
    destruct (E u m); cbn; lia. }
  assert (Hsum_prev :
    sum_nat_upto (deg_on (S m) E) m =
    sum_nat_upto (deg_on m E) m + length (filter (fun u => E u m) (seq 0 m))).
  { clear -Hsplit_deg.
    assert (Hgen : forall k, k <= m ->
              sum_nat_upto (deg_on (S m) E) k =
              sum_nat_upto (deg_on m E) k + length (filter (fun u => E u m) (seq 0 k))).
    { induction k as [| k IHk]; intro Hk; [ reflexivity | ].
      cbn [sum_nat_upto].
      replace (seq 0 (S k)) with (seq 0 k ++ [k]) by (rewrite <- seq_S; reflexivity).
      rewrite filter_app, length_app, (IHk ltac:(lia)), (Hsplit_deg k ltac:(lia)).
      cbn [filter length]. destruct (E k m); cbn; lia. }
    exact (Hgen m (le_n m)). }
  assert (Hdeg_m : deg_on (S m) E m = length (filter (fun u => E u m) (seq 0 m))).
  { unfold deg_on.
    replace (seq 0 (S m)) with (seq 0 m ++ [m]) by (rewrite <- seq_S; reflexivity).
    rewrite filter_app, length_app. cbn [filter].
    rewrite (Hirr m ltac:(lia)). cbn [length]. rewrite Nat.add_0_r.
    f_equal.
    clear -Hsym.
    assert (Hfext : forall k, k <= m ->
              filter (E m) (seq 0 k) = filter (fun u => E u m) (seq 0 k)).
    { induction k as [| k IHk]; intro Hk; [ reflexivity | ].
      replace (seq 0 (S k)) with (seq 0 k ++ [k]) by (rewrite <- seq_S; reflexivity).
      rewrite !filter_app, (IHk ltac:(lia)). f_equal. cbn.
      rewrite (Hsym m k ltac:(lia) ltac:(lia)). reflexivity. }
    exact (Hfext m (le_n m)). }
  rewrite Hsum_prev, Hdeg_m, (IH E (fun u v Hu Hv => Hsym u v ltac:(lia) ltac:(lia))
                                   (fun u Hu => Hirr u ltac:(lia))).
  lia.
Qed.

Corollary no_odd_regular_on_odd_vertices :
  forall (m d : nat) (E : nat -> nat -> bool),
    (forall u v, u < 2 * m + 1 -> v < 2 * m + 1 -> E u v = E v u) ->
    (forall u, u < 2 * m + 1 -> E u u = false) ->
    ~ (forall u, u < 2 * m + 1 -> deg_on (2 * m + 1) E u = 2 * d + 1).
Proof.
  intros m d E Hsym Hirr Hall.
  pose proof (handshaking_degree_sum_even (2 * m + 1) E Hsym Hirr) as Hh.
  assert (Hsum : forall k, k <= 2 * m + 1 ->
            sum_nat_upto (deg_on (2 * m + 1) E) k = k * (2 * d + 1)).
  { induction k as [| k IH]; intro Hk; [ reflexivity | ].
    cbn [sum_nat_upto]. rewrite (IH ltac:(lia)), (Hall k ltac:(lia)). ring. }
  rewrite (Hsum (2 * m + 1) (le_n _)) in Hh.
  lia.
Qed.

(** Canonical symmetrization of an upper-triangular coloring c : nat -> nat -> bool
    (agrees with c u v whenever u < v, matching FiniteRamsey.one_colour!). *)
Definition sym_color (c : nat -> nat -> bool) (u v : nat) : bool :=
  if u <? v then c u v else if v <? u then c v u else false.

Lemma sym_color_lt : forall c u v, u < v -> sym_color c u v = c u v.
Proof.
  intros c u v Huv. unfold sym_color.
  destruct (Nat.ltb_spec u v); [ reflexivity | lia ].
Qed.

Lemma sym_color_comm : forall c u v, sym_color c u v = sym_color c v u.
Proof.
  intros c u v. unfold sym_color.
  destruct (Nat.ltb_spec u v), (Nat.ltb_spec v u); try reflexivity; lia.
Qed.

Definition red_adj (c : nat -> nat -> bool) (u v : nat) : bool :=
  if u =? v then false else sym_color c u v.

Definition blue_adj (c : nat -> nat -> bool) (u v : nat) : bool :=
  if u =? v then false else negb (sym_color c u v).

Lemma red_plus_blue_deg_9 : forall c u,
  u < 9 -> deg_on 9 (red_adj c) u + deg_on 9 (blue_adj c) u = 8.
Proof.
  intros c u Hu. unfold deg_on, red_adj, blue_adj.
  assert (Hgen : forall l,
            length (filter (fun v => if u =? v then false else sym_color c u v) l) +
            length (filter (fun v => if u =? v then false else negb (sym_color c u v)) l) =
            length (filter (fun v => negb (u =? v)) l)).
  { induction l as [| v vs IH]; cbn; [ reflexivity | ].
    destruct (u =? v); cbn; [ exact IH | ].
    destruct (sym_color c u v); cbn; lia. }
  rewrite Hgen.
  assert (Hrem : length (filter (fun v => negb (u =? v)) (seq 0 9)) =
                 length (remove Nat.eq_dec u (seq 0 9))).
  { f_equal. clear. induction (seq 0 9) as [| x xs IH]; cbn; [ reflexivity | ].
    destruct (Nat.eq_dec u x) as [-> | Hne].
    - rewrite Nat.eqb_refl; cbn; exact IH.
    - apply Nat.eqb_neq in Hne; rewrite Hne; cbn; f_equal; exact IH. }
  rewrite Hrem, remove_NoDup_length; [ reflexivity | apply seq_NoDup | apply in_seq; lia ].
Qed.

(** Key degree-parity lemma on K_9: EVERY 2-coloring of K_9 has a vertex u < 9
    with red-degree >= 4 OR blue-degree >= 6! *)
Lemma K9_has_high_degree_pivot : forall c : nat -> nat -> bool,
  exists u : nat, u < 9 /\ (4 <= deg_on 9 (red_adj c) u \/ 6 <= deg_on 9 (blue_adj c) u).
Proof.
  intro c.
  destruct (find (fun u => (4 <=? deg_on 9 (red_adj c) u) || (6 <=? deg_on 9 (blue_adj c) u))
                 (seq 0 9)) as [u |] eqn:Ef.
  - apply find_some in Ef. destruct Ef as [Hu Hcond].
    apply in_seq in Hu.
    apply orb_true_iff in Hcond.
    exists u. split; [ lia | ].
    destruct Hcond as [Hr | Hb];
      [ left; apply Nat.leb_le, Hr | right; apply Nat.leb_le, Hb ].
  - exfalso.
    apply (no_odd_regular_on_odd_vertices 4 1 (red_adj c)).
    + intros u v _ _. unfold red_adj.
      destruct (Nat.eqb_spec u v) as [-> | Hne].
      * rewrite Nat.eqb_refl; reflexivity.
      * destruct (Nat.eqb_spec v u); [ lia | apply sym_color_comm ].
    + intros u _. unfold red_adj. rewrite Nat.eqb_refl. reflexivity.
    + intros u Hu.
      assert (Hu9 : u < 9) by (cbn in Hu; lia).
      assert (Hu_seq : In u (seq 0 9)) by (apply in_seq; lia).
      pose proof (find_none _ _ Ef u Hu_seq) as Hnone.
      cbv beta in Hnone. apply orb_false_elim in Hnone. destruct Hnone as [Hr Hb].
      apply Nat.leb_gt in Hr. apply Nat.leb_gt in Hb.
      pose proof (red_plus_blue_deg_9 c u Hu9).
      change (2 * 4 + 1) with 9. change (2 * 1 + 1) with 3. lia.
Qed.

(** Strictly increasing vertex list predicate & ordered insertion for building
    sorted cliques in seq 0 9! *)
Inductive StrictlyInc : list nat -> Prop :=
  | si_nil : StrictlyInc []
  | si_one : forall x, StrictlyInc [x]
  | si_cons : forall x y zs, x < y -> StrictlyInc (y :: zs) -> StrictlyInc (x :: y :: zs).

Lemma seq_strictly_inc : forall len start, StrictlyInc (seq start len).
Proof.
  induction len as [| [| len'] IH]; intro start; cbn; try constructor; [ lia | ].
  specialize (IH (S start)). cbn in IH. exact IH.
Qed.

Lemma filter_strictly_inc : forall p l, StrictlyInc l -> StrictlyInc (filter p l).
Proof.
  intros p l H. induction H as [| x | x y zs Hxy Hsz IH].
  - cbn; constructor.
  - cbn; destruct (p x); constructor.
  - change (filter p (x :: y :: zs)) with (if p x then x :: filter p (y :: zs) else filter p (y :: zs)).
    destruct (p x) eqn:Ex.
    + remember (filter p (y :: zs)) as fyz eqn:Efyz.
      destruct fyz as [| w ws]; [ constructor | ].
      constructor; [ | exact IH ].
      assert (Hw : In w (filter p (y :: zs))) by (rewrite <- Efyz; left; reflexivity).
      apply filter_In in Hw. destruct Hw as [Hw _].
      clear -Hxy Hsz Hw.
      assert (Hy_le : forall z, In z (y :: zs) -> y <= z).
      { clear -Hsz. revert y Hsz. induction zs as [| z zs IHz]; intros y Hs w' [<- | Hw']; [ lia | destruct Hw' | lia | ].
        inversion Hs; subst. specialize (IHz z H3 w' Hw'). lia. }
      pose proof (Hy_le w Hw). lia.
    + exact IH.
Qed.

Lemma strictly_inc_head_lt : forall x xs z,
  StrictlyInc (x :: xs) -> In z xs -> x < z.
Proof.
  intros x xs. revert x.
  induction xs as [| y ys IH]; intros x z Hs Hz; [ destruct Hz | ].
  destruct Hz as [<- | Hz].
  - inversion Hs; lia.
  - inversion Hs; subst. pose proof (IH y z H3 Hz). lia.
Qed.

Lemma strictly_inc_selected_seq : forall l n,
  StrictlyInc l ->
  (forall x, In x l -> x < n) ->
  selected nat l (seq 0 n).
Proof.
  intros l n Hsi Hbd.
  assert (Hgen : forall start len m,
            StrictlyInc m ->
            (forall x, In x m -> start <= x /\ x < start + len) ->
            selected nat m (seq start len)).
  { intros start len. revert start.
    induction len as [| len IH]; intros start m Hsm Hbm; cbn [seq].
    - destruct m as [| x xs]; [ constructor | ].
      destruct (Hbm x (or_introl eq_refl)); lia.
    - destruct m as [| x xs]; [ apply selected_nil | ].
      destruct (Hbm x (or_introl eq_refl)) as [Hx_lo Hx_hi].
      destruct (Nat.eq_dec x start) as [-> | Hne].
      + apply sel_keep, IH.
        * destruct xs; [ constructor | inversion Hsm; assumption ].
        * intros z Hz. destruct (Hbm z (or_intror Hz)) as [A B].
          pose proof (strictly_inc_head_lt start xs z Hsm Hz). lia.
      + apply sel_skip, IH; [ exact Hsm | ].
        intros z Hz. destruct (Hbm z Hz) as [A B].
        assert (x <= z).
        { destruct Hz as [<- | Hz]; [ lia | pose proof (strictly_inc_head_lt x xs z Hsm Hz); lia ]. }
        lia. }
  apply Hgen; [ exact Hsi | intros x Hx; pose proof (Hbd x Hx); lia ].
Qed.

Fixpoint insert_inc (u : nat) (l : list nat) : list nat :=
  match l with
  | [] => [u]
  | x :: xs => if u <? x then u :: x :: xs else x :: insert_inc u xs
  end.

Lemma insert_inc_spec : forall u l,
  StrictlyInc l ->
  ~ In u l ->
  StrictlyInc (insert_inc u l) /\
  length (insert_inc u l) = S (length l) /\
  (forall z, In z (insert_inc u l) <-> z = u \/ In z l).
Proof.
  intros u l Hsi. induction Hsi as [| x | x y zs Hxy Hsz IH]; intro Hnu; cbn [insert_inc].
  - split; [ apply si_one | split; [ reflexivity | intro z; cbn; firstorder congruence ] ].
  - destruct (Nat.ltb_spec u x).
    + split; [ apply si_cons; [ lia | apply si_one ] | split; [ reflexivity | intro z; cbn; firstorder congruence ] ].
    + assert (x < u) by (assert (u <> x) by (intro; subst; apply Hnu; left; reflexivity); lia).
      split; [ apply si_cons; [ lia | apply si_one ] | split; [ reflexivity | intro z; cbn; firstorder congruence ] ].
  - assert (Hux : u <> x) by (intro; subst; apply Hnu; left; reflexivity).
    destruct (Nat.ltb_spec u x).
    + split; [ | split ].
      * constructor; [ lia | constructor; assumption ].
      * cbn; lia.
      * intro z; cbn; firstorder congruence.
    + assert (Hxu : x < u) by lia.
      destruct (IH (fun H => Hnu (or_intror H))) as [Hsi' [Hlen' Hin']].
      split; [ | split ].
      * cbn [insert_inc] in Hsi' |- *.
        destruct (Nat.ltb_spec u y); constructor; try lia; exact Hsi'.
      * cbn in Hlen' |- *; lia.
      * intro z; cbn [In]. rewrite Hin'. firstorder congruence.
Qed.

Lemma strictly_inc_nth_lt : forall l i j,
  StrictlyInc l -> i < j -> j < length l -> nth i l 0 < nth j l 0.
Proof.
  intros l.
  assert (Hstep : forall m k, StrictlyInc m -> S k < length m -> nth k m 0 < nth (S k) m 0).
  { induction m as [| x [| y zs] IH]; intros [| k] Hs Hlt; cbn in *; try lia.
    - inversion Hs; lia.
    - inversion Hs; subst. apply IH; [ assumption | cbn; lia ]. }
  intros i j Hs Hij Hjl.
  remember (j - i) as d eqn:Ed.
  assert (Hd : 1 <= d /\ j = i + d) by lia. clear Ed Hij.
  destruct Hd as [Hd ->].
  induction d as [| d IH]; [ lia | ].
  destruct d as [| d'].
  - replace (i + 1) with (S i) in * by lia. exact (Hstep l i Hs Hjl).
  - pose proof (IH ltac:(lia) ltac:(lia)) as H1.
    replace (i + S (S d')) with (S (i + S d')) in * by lia.
    pose proof (Hstep l (i + S d') Hs Hjl) as H2. lia.
Qed.

Lemma strictly_inc_all_pairs_one_colour : forall c b l,
  StrictlyInc l ->
  (forall x y, In x l -> In y l -> x <> y -> sym_color c x y = b) ->
  one_colour nat c b l.
Proof.
  intros c b l Hsi. induction Hsi as [| x | x y zs Hxy Hsz IH]; intro Hpair; unfold one_colour in *.
  - constructor.
  - repeat constructor.
  - constructor.
    + apply Forall_forall. intros z Hz.
      assert (Hxz : x < z)
        by (exact (strictly_inc_head_lt x (y :: zs) z (si_cons x y zs Hxy Hsz) Hz)).
      rewrite <- (sym_color_lt c x z Hxz).
      apply Hpair; [ left; reflexivity | right; exact Hz | lia ].
    + apply IH. intros u v Hu Hv Huv.
      apply Hpair; [ right; exact Hu | right; exact Hv | exact Huv ].
Qed.

(** Extracting a monochromatic triangle index triple (i < j < k < 6) from
    mono15 (edges6 c_sub) = true! *)
Lemma mono15_extract_triple : forall c_sub : nat -> nat -> bool,
  mono15 (edges6 c_sub) = true ->
  exists i j k b,
    i < j /\ j < k /\ k < 6 /\
    c_sub i j = b /\ c_sub i k = b /\ c_sub j k = b.
Proof.
  intros c_sub H.
  unfold mono15 in H.
  repeat match type of H with
  | (?A || ?B)%bool = true =>
      apply orb_true_iff in H; destruct H as [H | H]
  end;
  unfold tri, edges6 in H; cbn [nth] in H;
  apply andb_true_iff in H; destruct H as [H1 H2];
  apply Bool.eqb_prop in H1; apply Bool.eqb_prop in H2;
  [ exists 0, 1, 2, (c_sub 0 1)
  | exists 0, 1, 3, (c_sub 0 1)
  | exists 0, 1, 4, (c_sub 0 1)
  | exists 0, 1, 5, (c_sub 0 1)
  | exists 0, 2, 3, (c_sub 0 2)
  | exists 0, 2, 4, (c_sub 0 2)
  | exists 0, 2, 5, (c_sub 0 2)
  | exists 0, 3, 4, (c_sub 0 3)
  | exists 0, 3, 5, (c_sub 0 3)
  | exists 0, 4, 5, (c_sub 0 4)
  | exists 1, 2, 3, (c_sub 1 2)
  | exists 1, 2, 4, (c_sub 1 2)
  | exists 1, 2, 5, (c_sub 1 2)
  | exists 1, 3, 4, (c_sub 1 3)
  | exists 1, 3, 5, (c_sub 1 3)
  | exists 1, 4, 5, (c_sub 1 4)
  | exists 2, 3, 4, (c_sub 2 3)
  | exists 2, 3, 5, (c_sub 2 3)
  | exists 2, 4, 5, (c_sub 2 4)
  | exists 3, 4, 5, (c_sub 3 4) ];
  repeat split; try lia; congruence.
Qed.

(** ★★ UPPER BOUND R(3, 4) <= 9 (0 axioms, constructive degree-parity + R(3,3)=6):
    Every 2-coloring of K_9 (seq 0 9) contains either a red (true) K_3 or a
    blue (false) K_4 — strictly improving FiniteRamsey.ramsey_bound 3 4 = 10! *)
Theorem R34_upper : forall c : nat -> nat -> bool,
  (exists h : list nat, selected nat h (seq 0 9) /\ length h = 3 /\ one_colour nat c true h) \/
  (exists h : list nat, selected nat h (seq 0 9) /\ length h = 4 /\ one_colour nat c false h).
Proof.
  intro c.
  destruct (K9_has_high_degree_pivot c) as [u [Hu [Hred4 | Hblue6]]].
  - (* Case 1: u has >= 4 red neighbors! *)
    set (reds := filter (red_adj c u) (seq 0 9)).
    assert (Hsi_reds : StrictlyInc reds)
      by (unfold reds; apply filter_strictly_inc, seq_strictly_inc).
    assert (Hlen_reds : 4 <= length reds) by exact Hred4.
    set (w0 := nth 0 reds 0).
    set (w1 := nth 1 reds 0).
    set (w2 := nth 2 reds 0).
    set (w3 := nth 3 reds 0).
    assert (Hw01 : w0 < w1) by (apply strictly_inc_nth_lt; [ exact Hsi_reds | lia | lia ]).
    assert (Hw12 : w1 < w2) by (apply strictly_inc_nth_lt; [ exact Hsi_reds | lia | lia ]).
    assert (Hw23 : w2 < w3) by (apply strictly_inc_nth_lt; [ exact Hsi_reds | lia | lia ]).
    assert (Hw_in : forall idx, idx < 4 ->
              In (nth idx reds 0) (seq 0 9) /\ red_adj c u (nth idx reds 0) = true).
    { intros idx Hidx.
      assert (Hin : In (nth idx reds 0) reds) by (apply nth_In; lia).
      unfold reds in Hin. apply filter_In, Hin. }
    (* Check if ANY of the 6 pairs among {w0, w1, w2, w3} is red! *)
    set (has_red_edge :=
      sym_color c w0 w1 || sym_color c w0 w2 || sym_color c w0 w3 ||
      sym_color c w1 w2 || sym_color c w1 w3 || sym_color c w2 w3).
    destruct has_red_edge eqn:Ere.
    + (* Some pair (wa, wb) among the 4 red neighbors is red -> {u, wa, wb} is a RED K_3! *)
      left.
      assert (Hpair : exists wa wb,
                wa < wb /\
                In wa [w0; w1; w2; w3] /\ In wb [w0; w1; w2; w3] /\
                sym_color c wa wb = true).
      { unfold has_red_edge in Ere.
        repeat match type of Ere with
        | (?A || ?B)%bool = true =>
            apply orb_true_iff in Ere; destruct Ere as [Ere | Ere]
        end;
        [ exists w0, w1 | exists w0, w2 | exists w0, w3
        | exists w1, w2 | exists w1, w3 | exists w2, w3 ];
        repeat split; try lia; cbn; auto 6. }
      destruct Hpair as [wa [wb [Hab [Hwa [Hwb Hred_ab]]]]].
      assert (Hwa_prop : wa < 9 /\ u <> wa /\ sym_color c u wa = true).
      { assert (Hwa_idx : exists idx, idx < 4 /\ wa = nth idx reds 0).
        { cbn in Hwa. destruct Hwa as [<- | [<- | [<- | [<- | []]]]];
            [ exists 0 | exists 1 | exists 2 | exists 3 ]; split; try lia; reflexivity. }
        destruct Hwa_idx as [idx [Hidx ->]].
        destruct (Hw_in idx Hidx) as [Hseq Hradj].
        apply in_seq in Hseq. unfold red_adj in Hradj.
        destruct (Nat.eqb_spec u (nth idx reds 0)); [ discriminate | split; [ lia | auto ] ]. }
      assert (Hwb_prop : wb < 9 /\ u <> wb /\ sym_color c u wb = true).
      { assert (Hwb_idx : exists idx, idx < 4 /\ wb = nth idx reds 0).
        { cbn in Hwb. destruct Hwb as [<- | [<- | [<- | [<- | []]]]];
            [ exists 0 | exists 1 | exists 2 | exists 3 ]; split; try lia; reflexivity. }
        destruct Hwb_idx as [idx [Hidx ->]].
        destruct (Hw_in idx Hidx) as [Hseq Hradj].
        apply in_seq in Hseq. unfold red_adj in Hradj.
        destruct (Nat.eqb_spec u (nth idx reds 0)); [ discriminate | split; [ lia | auto ] ]. }
      destruct Hwa_prop as [Hwa9 [Huwa Hc_ua]], Hwb_prop as [Hwb9 [Huwb Hc_ub]].
      assert (Hsi_ab : StrictlyInc [wa; wb]) by (constructor; [ exact Hab | constructor ]).
      assert (Hnu_ab : ~ In u [wa; wb]) by (cbn; intros [E | [E | []]]; congruence).
      destruct (insert_inc_spec u [wa; wb] Hsi_ab Hnu_ab) as [Hsi3 [Hlen3 Hin3]].
      exists (insert_inc u [wa; wb]).
      split.
      * apply strictly_inc_selected_seq; [ exact Hsi3 | ].
        intros z Hz; apply Hin3 in Hz; cbn in Hz; destruct Hz as [-> | [-> | [-> | []]]]; lia.
      * split; [ cbn in Hlen3; exact Hlen3 | ].
        apply strictly_inc_all_pairs_one_colour; [ exact Hsi3 | ].
        intros x y Hx Hy Hxy.
        apply Hin3 in Hx; apply Hin3 in Hy; cbn in Hx, Hy.
        destruct Hx as [-> | [-> | [-> | []]]], Hy as [-> | [-> | [-> | []]]];
          try congruence; try exact Hc_ua; try exact Hc_ub; try exact Hred_ab;
          rewrite sym_color_comm; assumption.
    + (* All 6 pairs among [w0; w1; w2; w3] are blue -> [w0; w1; w2; w3] is a BLUE K_4! *)
      right.
      unfold has_red_edge in Ere.
      repeat match type of Ere with
      | (?A || ?B)%bool = false =>
          apply orb_false_elim in Ere; destruct Ere as [Ere ?]
      end.
      assert (Hsi4 : StrictlyInc [w0; w1; w2; w3])
        by (repeat constructor; assumption).
      assert (Hbd4 : forall z, In z [w0; w1; w2; w3] -> z < 9).
      { intros z Hz; cbn [In] in Hz.
        destruct Hz as [Ez | [Ez | [Ez | [Ez | []]]]]; subst z;
          [ pose proof (proj1 (Hw_in 0 ltac:(lia))) as Hseq_w
          | pose proof (proj1 (Hw_in 1 ltac:(lia))) as Hseq_w
          | pose proof (proj1 (Hw_in 2 ltac:(lia))) as Hseq_w
          | pose proof (proj1 (Hw_in 3 ltac:(lia))) as Hseq_w ];
          apply in_seq in Hseq_w; unfold w0, w1, w2, w3 in *; lia. }
      exists [w0; w1; w2; w3].
      split; [ apply strictly_inc_selected_seq; assumption | ].
      split; [ reflexivity | ].
      unfold one_colour.
      repeat constructor;
        rewrite <- ?(sym_color_lt c w0 w1 ltac:(lia)),
                <- ?(sym_color_lt c w0 w2 ltac:(lia)),
                <- ?(sym_color_lt c w0 w3 ltac:(lia)),
                <- ?(sym_color_lt c w1 w2 ltac:(lia)),
                <- ?(sym_color_lt c w1 w3 ltac:(lia)),
                <- ?(sym_color_lt c w2 w3 ltac:(lia));
        assumption.
  - (* Case 2: u has >= 6 blue neighbors -> invoke RamseyBoundary.R33_upper! *)
    set (blues := filter (blue_adj c u) (seq 0 9)).
    assert (Hsi_blues : StrictlyInc blues)
      by (unfold blues; apply filter_strictly_inc, seq_strictly_inc).
    assert (Hlen_blues : 6 <= length blues) by exact Hblue6.
    set (c_sub := fun i j => sym_color c (nth i blues 0) (nth j blues 0)).
    destruct (mono15_extract_triple c_sub (R33_upper c_sub))
      as [i [j [k [b [Hij [Hjk [Hk6 [Eij [Eik Ejk]]]]]]]]].
    set (vi := nth i blues 0).
    set (vj := nth j blues 0).
    set (vk := nth k blues 0).
    assert (Hvij : vi < vj) by (apply strictly_inc_nth_lt; [ exact Hsi_blues | lia | lia ]).
    assert (Hvjk : vj < vk) by (apply strictly_inc_nth_lt; [ exact Hsi_blues | lia | lia ]).
    assert (Hv_prop : forall idx, idx < 6 ->
              nth idx blues 0 < 9 /\ u <> nth idx blues 0 /\
              sym_color c u (nth idx blues 0) = false).
    { intros idx Hidx.
      set (v := nth idx blues 0).
      assert (Hin : In v blues) by (unfold v; apply nth_In; lia).
      unfold blues in Hin. apply filter_In in Hin. destruct Hin as [Hseq Hbadj].
      apply in_seq in Hseq. unfold blue_adj in Hbadj.
      destruct (Nat.eqb_spec u v); [ discriminate | ].
      apply negb_true_iff in Hbadj. split; [ lia | auto ]. }
    destruct (Hv_prop i ltac:(lia)) as [Hvi9 [Huvi Hc_ui]]. fold vi in Hvi9, Huvi, Hc_ui.
    destruct (Hv_prop j ltac:(lia)) as [Hvj9 [Huvj Hc_uj]]. fold vj in Hvj9, Huvj, Hc_uj.
    destruct (Hv_prop k ltac:(lia)) as [Hvk9 [Huvk Hc_uk]]. fold vk in Hvk9, Huvk, Hc_uk.
    unfold c_sub in Eij, Eik, Ejk. fold vi vj vk in Eij, Eik, Ejk.
    assert (Hsi3 : StrictlyInc [vi; vj; vk]) by (repeat constructor; assumption).
    destruct b.
    + (* Red triangle [vi; vj; vk] -> RED K_3! *)
      left. exists [vi; vj; vk].
      split.
      * apply strictly_inc_selected_seq; [ exact Hsi3 | ].
        intros z Hz; cbn [In] in Hz;
          destruct Hz as [Ez | [Ez | [Ez | []]]]; subst z; lia.
      * split; [ reflexivity | ].
        apply strictly_inc_all_pairs_one_colour; [ exact Hsi3 | ].
        intros x y Hx Hy Hxy; cbn [In] in Hx, Hy.
        destruct Hx as [Ex | [Ex | [Ex | []]]], Hy as [Ey | [Ey | [Ey | []]]];
          subst x y;
          try congruence; try assumption; rewrite sym_color_comm; assumption.
    + (* Blue triangle [vi; vj; vk] + blue center u -> BLUE K_4! *)
      right.
      assert (Hnu3 : ~ In u [vi; vj; vk])
        by (cbn [In]; intros [E | [E | [E | []]]]; congruence).
      destruct (insert_inc_spec u [vi; vj; vk] Hsi3 Hnu3) as [Hsi4 [Hlen4 Hin4]].
      exists (insert_inc u [vi; vj; vk]).
      split.
      * apply strictly_inc_selected_seq; [ exact Hsi4 | ].
        intros z Hz; apply Hin4 in Hz; cbn [In] in Hz;
          destruct Hz as [Ez | [Ez | [Ez | [Ez | []]]]]; subst z; lia.
      * split; [ cbn [length] in Hlen4; exact Hlen4 | ].
        apply strictly_inc_all_pairs_one_colour; [ exact Hsi4 | ].
        intros x y Hx Hy Hxy; apply Hin4 in Hx; apply Hin4 in Hy; cbn [In] in Hx, Hy.
        destruct Hx as [Ex | [Ex | [Ex | [Ex | []]]]],
                 Hy as [Ey | [Ey | [Ey | [Ey | []]]]];
          subst x y;
          try congruence; try assumption; rewrite sym_color_comm; assumption.
Qed.

(** Lower bound R(3, 4) > 8: the 3-regular 8-vertex Wagner coloring of K_8! *)
Definition c8_wagner (u v : nat) : bool :=
  let d := (u + 8 - (v mod 8)) mod 8 in
  (d =? 1) || (d =? 4) || (d =? 7).

Fixpoint subsets_of_size (k : nat) (l : list nat) : list (list nat) :=
  match k with
  | O => [[]]
  | S k' =>
      match l with
      | [] => []
      | x :: xs =>
          map (cons x) (subsets_of_size k' xs) ++ subsets_of_size (S k') xs
      end
  end.

Lemma selected_in_subsets_of_size : forall l h,
  selected nat h l -> In h (subsets_of_size (length h) l).
Proof.
  intros l h H. induction H as [| x h l Hsel IH | x h l Hsel IH]; cbn.
  - left; reflexivity.
  - apply in_or_app; left; apply (in_map (cons x)), IH.
  - destruct h as [| y ys]; [ left; reflexivity | ].
    cbn [length] in IH |- *. apply in_or_app; right; exact IH.
Qed.

Fixpoint all_pairs_color_b (c : nat -> nat -> bool) (b : bool) (h : list nat) : bool :=
  match h with
  | [] => true
  | x :: xs =>
      forallb (fun y => Bool.eqb (c x y) b) xs && all_pairs_color_b c b xs
  end.

Lemma one_colour_to_bool : forall c b h,
  one_colour nat c b h -> all_pairs_color_b c b h = true.
Proof.
  intros c b h H. unfold one_colour in H.
  induction H as [| x xs Hfa Hord IH]; cbn; [ reflexivity | ].
  rewrite IH, andb_true_r.
  apply forallb_forall. intros y Hy.
  rewrite Forall_forall in Hfa.
  rewrite (Hfa y Hy). destruct b; reflexivity.
Qed.

Definition has_red3_or_blue4_on_8 (c : nat -> nat -> bool) : bool :=
  existsb (all_pairs_color_b c true) (subsets_of_size 3 (seq 0 8)) ||
  existsb (all_pairs_color_b c false) (subsets_of_size 4 (seq 0 8)).

Lemma wagner_8_no_red3_or_blue4_bool :
  has_red3_or_blue4_on_8 c8_wagner = false.
Proof. vm_compute. reflexivity. Qed.

(** ★★ LOWER BOUND R(3, 4) > 8 (0 axioms):
    The 8-vertex Wagner coloring c8_wagner has NEITHER a red K_3 NOR a blue K_4! *)
Theorem R34_lower :
  ~ ((exists h : list nat, selected nat h (seq 0 8) /\ length h = 3 /\ one_colour nat c8_wagner true h) \/
     (exists h : list nat, selected nat h (seq 0 8) /\ length h = 4 /\ one_colour nat c8_wagner false h)).
Proof.
  intro H.
  assert (Htrue : has_red3_or_blue4_on_8 c8_wagner = true).
  { unfold has_red3_or_blue4_on_8. apply orb_true_iff.
    destruct H as [[h [Hsel [Hlen Hone]]] | [h [Hsel [Hlen Hone]]]].
    - left. apply existsb_exists. exists h.
      split; [ rewrite <- Hlen at 1; apply selected_in_subsets_of_size, Hsel | apply one_colour_to_bool, Hone ].
    - right. apply existsb_exists. exists h.
      split; [ rewrite <- Hlen at 1; apply selected_in_subsets_of_size, Hsel | apply one_colour_to_bool, Hone ]. }
  rewrite wagner_8_no_red3_or_blue4_bool in Htrue. discriminate.
Qed.

(** ★★ EXACT RAMSEY NUMBER R(3, 4) = 9 (0 axioms):
    9 vertices ALWAYS force a red K_3 or blue K_4, while 8 vertices do NOT! *)
Theorem ramsey_3_4_exact :
  (forall c : nat -> nat -> bool,
     (exists h, selected nat h (seq 0 9) /\ length h = 3 /\ one_colour nat c true h) \/
     (exists h, selected nat h (seq 0 9) /\ length h = 4 /\ one_colour nat c false h)) /\
  (exists c : nat -> nat -> bool,
     ~ ((exists h, selected nat h (seq 0 8) /\ length h = 3 /\ one_colour nat c true h) \/
        (exists h, selected nat h (seq 0 8) /\ length h = 4 /\ one_colour nat c false h))).
Proof.
  split; [ exact R34_upper | exists c8_wagner; exact R34_lower ].
Qed.

(* ===================================================================== *)
(*  3. Euler Cycle Rank & Three-Way Tree Equivalence on stdlib.Graph     *)
(* ===================================================================== *)

(** Canonical unordered representation of an undirected edge. *)
Definition canon_edge (e : nat * nat) : nat * nat :=
  if fst e <=? snd e then e else (snd e, fst e).

Lemma canon_edge_eq_iff : forall a b c d,
  canon_edge (a, b) = canon_edge (c, d) <->
  (a = c /\ b = d) \/ (a = d /\ b = c).
Proof.
  intros a b c d. unfold canon_edge; cbn [fst snd].
  destruct (Nat.leb_spec a b) as [Hab | Hab], (Nat.leb_spec c d) as [Hcd | Hcd]; split; intro H.
  - inversion H; auto.
  - destruct H as [[-> ->] | [-> ->]]; [ reflexivity | assert (c = d) by lia; subst; reflexivity ].
  - inversion H; auto.
  - destruct H as [[-> ->] | [-> ->]]; [ lia | reflexivity ].
  - inversion H; auto.
  - destruct H as [[-> ->] | [-> ->]]; [ lia | reflexivity ].
  - inversion H; auto.
  - destruct H as [[-> ->] | [-> ->]]; [ reflexivity | lia ].
Qed.

(** Simple undirected graph on stdlib.Graph (matching GraphLaplacianGeneral.v):
    well-formed, NoDup nodes, no self-loops, and no duplicate undirected edges. *)
Definition simple_undirected_graph (g : Graph) : Prop :=
  well_formed g /\
  NoDup (g_nodes g) /\
  (forall u v, In (u, v) (g_edges g) -> u <> v) /\
  NoDup (map canon_edge (g_edges g)).

(** Symmetrized directed graph for reusing GraphReachability.is_reachable! *)
Definition sym_graph (g : Graph) : Graph :=
  mkGraph (g_nodes g) (g_edges g ++ map (fun e => (snd e, fst e)) (g_edges g)).

Definition undir_reachable (g : Graph) (u v : nat) : bool :=
  is_reachable (sym_graph g) u v.

Lemma sym_graph_wf : forall g, well_formed g -> well_formed (sym_graph g).
Proof.
  intros g Hg u v He. unfold sym_graph in He; cbn [g_edges] in He.
  apply in_app_iff in He. cbn [g_nodes].
  destruct He as [He | He].
  - exact (Hg u v He).
  - apply in_map_iff in He. destruct He as [[a b] [E Hab]].
    cbn in E; inversion E; subst.
    destruct (Hg v u Hab); auto.
Qed.

Lemma sym_edge_rev : forall g u v,
  In (u, v) (g_edges (sym_graph g)) -> In (v, u) (g_edges (sym_graph g)).
Proof.
  intros g u v H. unfold sym_graph in *; cbn [g_edges] in *.
  apply in_app_iff in H. apply in_or_app.
  destruct H as [H | H].
  - right. apply in_map_iff. exists (u, v); cbn; auto.
  - apply in_map_iff in H. destruct H as [[a b] [E Hab]].
    cbn in E; inversion E; subst; left; exact Hab.
Qed.

Lemma walk_snoc_local : forall g u p v w,
  walk g u p v -> In (v, w) (g_edges g) -> walk g u (p ++ [w]) w.
Proof.
  intros g u p. revert u. induction p as [| x xs IH]; intros u v w Hw He; inversion Hw; subst; cbn.
  - econstructor; [ exact He | constructor ].
  - econstructor; [ eassumption | eapply IH; eassumption ].
Qed.

Lemma walk_app_local : forall g u p1 v p2 w,
  walk g u p1 v -> walk g v p2 w -> walk g u (p1 ++ p2) w.
Proof.
  intros g u p1. revert u. induction p1 as [| x xs IH]; intros u v p2 w H1 H2; inversion H1; subst; cbn.
  - exact H2.
  - econstructor; [ eassumption | eapply IH; eassumption ].
Qed.

Lemma sym_walk_rev : forall g u p v,
  walk (sym_graph g) u p v -> path (sym_graph g) v u.
Proof.
  intros g u p. revert u.
  induction p as [| w ps IH]; intros u v H;
    inversion H as [| ? ? ? ? Hedge Hrest]; subst.
  - exists []. constructor.
  - destruct (IH w v Hrest) as [q Hq].
    exists (q ++ [u]). apply (walk_snoc_local (sym_graph g) v q w u Hq), sym_edge_rev, Hedge.
Qed.

Lemma undir_reachable_refl : forall g u, well_formed g -> undir_reachable g u u = true.
Proof.
  intros g u Hg. unfold undir_reachable.
  apply (proj2 (is_reachable_correct (sym_graph g) u u (sym_graph_wf g Hg))).
  exists []. constructor.
Qed.

Lemma undir_reachable_sym : forall g u v,
  well_formed g -> undir_reachable g u v = undir_reachable g v u.
Proof.
  intros g u v Hg.
  pose proof (sym_graph_wf g Hg) as Hswf.
  destruct (undir_reachable g u v) eqn:E1, (undir_reachable g v u) eqn:E2; auto.
  - unfold undir_reachable in *.
    apply (proj1 (is_reachable_correct _ _ _ Hswf)) in E1. destruct E1 as [p Hp].
    pose proof (proj2 (is_reachable_correct _ _ _ Hswf) (sym_walk_rev g u p v Hp)).
    congruence.
  - unfold undir_reachable in *.
    apply (proj1 (is_reachable_correct _ _ _ Hswf)) in E2. destruct E2 as [p Hp].
    pose proof (proj2 (is_reachable_correct _ _ _ Hswf) (sym_walk_rev g v p u Hp)).
    congruence.
Qed.

Lemma undir_reachable_trans : forall g u v w,
  well_formed g ->
  undir_reachable g u v = true ->
  undir_reachable g v w = true ->
  undir_reachable g u w = true.
Proof.
  intros g u v w Hg H1 H2.
  pose proof (sym_graph_wf g Hg) as Hswf.
  unfold undir_reachable in *.
  apply (proj1 (is_reachable_correct _ _ _ Hswf)) in H1. destruct H1 as [p1 Hp1].
  apply (proj1 (is_reachable_correct _ _ _ Hswf)) in H2. destruct H2 as [p2 Hp2].
  apply (proj2 (is_reachable_correct _ _ _ Hswf)).
  exists (p1 ++ p2). exact (walk_app_local _ _ _ _ _ _ Hp1 Hp2).
Qed.

Lemma undir_reachable_perm_edges : forall V E1 E2 u v,
  well_formed (mkGraph V E1) ->
  Permutation E1 E2 ->
  undir_reachable (mkGraph V E1) u v = undir_reachable (mkGraph V E2) u v.
Proof.
  intros V E1 E2 u v Hwf1 Hperm.
  assert (Hwf2 : well_formed (mkGraph V E2)).
  { intros a b Hab. cbn in *. apply Hwf1. eapply Permutation_in; [ apply Permutation_sym, Hperm | exact Hab ]. }
  assert (Hwalk : forall G1 G2, g_nodes G1 = g_nodes G2 ->
            (forall e, In e (g_edges G1) -> In e (g_edges G2)) ->
            forall x p y, walk (sym_graph G1) x p y -> walk (sym_graph G2) x p y).
  { intros G1 G2 _ Hsub x p. revert x.
    induction p as [| w ps IH]; intros x y Hw;
      inversion Hw as [| ? ? ? ? Hedge Hrest]; subst.
    - constructor.
    - econstructor; [ | exact (IH w y Hrest) ].
      unfold sym_graph in *; cbn in *.
      apply in_app_iff in Hedge. apply in_or_app.
      destruct Hedge as [Hedge | Hedge]; [ left; apply Hsub, Hedge | ].
      right; apply in_map_iff in Hedge; destruct Hedge as [e [<- He]];
        apply in_map_iff; exists e; split; [ reflexivity | apply Hsub, He ]. }
  pose proof (sym_graph_wf _ Hwf1) as Hs1.
  pose proof (sym_graph_wf _ Hwf2) as Hs2.
  destruct (undir_reachable (mkGraph V E1) u v) eqn:R1,
           (undir_reachable (mkGraph V E2) u v) eqn:R2; auto.
  - unfold undir_reachable in *.
    apply (proj1 (is_reachable_correct _ _ _ Hs1)) in R1. destruct R1 as [p Hp].
    assert (Hp2 : path (sym_graph (mkGraph V E2)) u v).
    { exists p. apply (Hwalk (mkGraph V E1) (mkGraph V E2) eq_refl
                        (fun e He => Permutation_in e Hperm He) u p v Hp). }
    apply (proj2 (is_reachable_correct _ _ _ Hs2)) in Hp2. congruence.
  - unfold undir_reachable in *.
    apply (proj1 (is_reachable_correct _ _ _ Hs2)) in R2. destruct R2 as [p Hp].
    assert (Hp1 : path (sym_graph (mkGraph V E1)) u v).
    { exists p. apply (Hwalk (mkGraph V E2) (mkGraph V E1) eq_refl
                        (fun e He => Permutation_in e (Permutation_sym Hperm) He) u p v Hp). }
    apply (proj2 (is_reachable_correct _ _ _ Hs1)) in Hp1. congruence.
Qed.

(** Exact reachability formula after adding ONE undirected edge (a, b)! *)
Theorem undir_reachable_add_edge : forall g a b x y,
  well_formed g ->
  In a (g_nodes g) -> In b (g_nodes g) ->
  undir_reachable (add_edge a b g) x y =
    (undir_reachable g x y ||
     (undir_reachable g x a && undir_reachable g b y) ||
     (undir_reachable g x b && undir_reachable g a y))%bool.
Proof.
  intros g a b x y Hwf Ha Hb.
  assert (Hwf' : well_formed (add_edge a b g)).
  { intros u v [Heq | Hrest]; cbn in *; [ inversion Heq; subst; auto | exact (Hwf u v Hrest) ]. }
  pose proof (sym_graph_wf g Hwf) as Hs.
  pose proof (sym_graph_wf (add_edge a b g) Hwf') as Hs'.
  assert (Hedge_ab : undir_reachable (add_edge a b g) a b = true).
  { unfold undir_reachable. apply (proj2 (is_reachable_correct _ _ _ Hs')).
    exists [b]. econstructor; [ left; reflexivity | constructor ]. }
  assert (Hedge_ba : undir_reachable (add_edge a b g) b a = true)
    by (rewrite (undir_reachable_sym (add_edge a b g) b a Hwf'); exact Hedge_ab).
  assert (Hmono : forall u v, undir_reachable g u v = true -> undir_reachable (add_edge a b g) u v = true).
  { intros u v Huv. unfold undir_reachable in *.
    apply (proj1 (is_reachable_correct _ _ _ Hs)) in Huv. destruct Huv as [p Hp].
    apply (proj2 (is_reachable_correct _ _ _ Hs')). exists p.
    clear -Hp. induction Hp as [u | u w p v He Hw IH]; [ constructor | ].
    econstructor; [ | exact IH ].
    unfold sym_graph, add_edge in *; cbn in *.
    apply in_app_iff in He. right. apply in_or_app.
    destruct He as [He | He]; [ left; exact He | right; right; exact He ]. }
  remember ((undir_reachable g x y ||
             (undir_reachable g x a && undir_reachable g b y) ||
             (undir_reachable g x b && undir_reachable g a y))%bool) as rhs eqn:Erhs.
  symmetry in Erhs.
  destruct rhs.
  - (* RHS = true => LHS = true *)
    repeat (apply orb_true_iff in Erhs; destruct Erhs as [Erhs | Erhs]).
    + exact (Hmono x y Erhs).
    + apply andb_true_iff in Erhs; destruct Erhs as [Hxa Hby].
      eapply undir_reachable_trans; [ exact Hwf' | exact (Hmono x a Hxa) | ].
      eapply undir_reachable_trans; [ exact Hwf' | exact Hedge_ab | exact (Hmono b y Hby) ].
    + apply andb_true_iff in Erhs; destruct Erhs as [Hxb Hay].
      eapply undir_reachable_trans; [ exact Hwf' | exact (Hmono x b Hxb) | ].
      eapply undir_reachable_trans; [ exact Hwf' | exact Hedge_ba | exact (Hmono a y Hay) ].
  - (* RHS = false: show LHS cannot be true by walk induction! *)
    destruct (undir_reachable (add_edge a b g) x y) eqn:Elhs; [ | reflexivity ].
    exfalso.
    unfold undir_reachable in Elhs.
    apply (proj1 (is_reachable_correct _ _ _ Hs')) in Elhs. destruct Elhs as [p Hp].
    assert (Hwalk : forall u q v,
              walk (sym_graph (add_edge a b g)) u q v ->
              (undir_reachable g u v ||
               (undir_reachable g u a && undir_reachable g b v) ||
               (undir_reachable g u b && undir_reachable g a v))%bool = true).
    { intros u q. revert u.
      induction q as [| w qs IH]; intros u v Hw;
        inversion Hw as [| ? ? ? ? Hedge Hrest]; subst.
      - rewrite (undir_reachable_refl g v Hwf); reflexivity.
      - specialize (IH w v Hrest).
        unfold sym_graph, add_edge in Hedge; cbn [g_edges map app fst snd] in Hedge.
        assert (Hstep : (u = a /\ w = b) \/ (u = b /\ w = a) \/ In (u, w) (g_edges (sym_graph g))).
        { destruct Hedge as [E1 | Hedge]; [ inversion E1; auto | ].
          apply in_app_iff in Hedge. destruct Hedge as [Hedge | [E2 | Hedge]].
          - right; right; unfold sym_graph; cbn; apply in_or_app; left; exact Hedge.
          - inversion E2; auto.
          - right; right; unfold sym_graph; cbn; apply in_or_app; right; exact Hedge. }
        repeat (apply orb_true_iff in IH; destruct IH as [IH | IH]);
        try (apply andb_true_iff in IH; destruct IH as [IH1 IH2]);
        destruct Hstep as [[-> ->] | [[-> ->] | Huw]].
        + rewrite (undir_reachable_refl g a Hwf), IH; cbn; rewrite ?orb_true_r; reflexivity.
        + rewrite (undir_reachable_refl g b Hwf), IH; cbn; rewrite !orb_true_r; reflexivity.
        + assert (Hguw : undir_reachable g u w = true)
            by (unfold undir_reachable; apply (proj2 (is_reachable_correct _ _ _ Hs)); exists [w]; econstructor; [ exact Huw | constructor ]).
          rewrite (undir_reachable_trans g u w v Hwf Hguw IH); reflexivity.
        + rewrite (undir_reachable_refl g a Hwf), IH2; cbn; rewrite ?orb_true_r; reflexivity.
        + rewrite IH2; reflexivity.
        + assert (Hguw : undir_reachable g u w = true)
            by (unfold undir_reachable; apply (proj2 (is_reachable_correct _ _ _ Hs)); exists [w]; econstructor; [ exact Huw | constructor ]).
          rewrite (undir_reachable_trans g u w a Hwf Hguw IH1), IH2; cbn; rewrite ?orb_true_r; reflexivity.
        + rewrite IH2; reflexivity.
        + rewrite (undir_reachable_refl g b Hwf), IH2; cbn; rewrite !orb_true_r; reflexivity.
        + assert (Hguw : undir_reachable g u w = true)
            by (unfold undir_reachable; apply (proj2 (is_reachable_correct _ _ _ Hs)); exists [w]; econstructor; [ exact Huw | constructor ]).
          rewrite (undir_reachable_trans g u w b Hwf Hguw IH1), IH2; cbn; rewrite !orb_true_r; reflexivity. }
    pose proof (Hwalk x p y Hp) as Htrue. congruence.
Qed.

(** Number of connected components of g via quotient representatives! *)
Fixpoint comp_reps_acc (R : nat -> nat -> bool) (seen rest : list nat) : list nat :=
  match rest with
  | [] => seen
  | u :: us =>
      if existsb (fun v => R u v) seen
      then comp_reps_acc R seen us
      else comp_reps_acc R (u :: seen) us
  end.

Definition comp_reps (g : Graph) : list nat :=
  comp_reps_acc (undir_reachable g) [] (g_nodes g).

Definition num_components (g : Graph) : nat :=
  length (comp_reps g).

(** Universal quotient-representative lemmas for ANY decidable equivalence relation R on V! *)
Lemma comp_reps_acc_spec :
  forall (R : nat -> nat -> bool) (V : list nat),
    (forall x, In x V -> R x x = true) ->
    (forall x y, In x V -> In y V -> R x y = R y x) ->
    (forall x y z, In x V -> In y V -> In z V -> R x y = true -> R y z = true -> R x z = true) ->
    forall rest seen,
      incl rest V ->
      incl seen V ->
      NoDup seen ->
      (forall a b, In a seen -> In b seen -> R a b = true -> a = b) ->
      let out := comp_reps_acc R seen rest in
        incl out V /\
        NoDup out /\
        (forall a b, In a out -> In b out -> R a b = true -> a = b) /\
        (forall x, In x seen \/ In x rest -> exists r, In r out /\ R x r = true).
Proof.
  intros R V Hrefl Hsym Htrans.
  induction rest as [| u us IH]; intros seen Hrest Hseen Hnd Hdisj; cbn [comp_reps_acc].
  - repeat split; auto.
    intros x [Hx | []]. exists x. split; [ exact Hx | apply Hrefl, Hseen, Hx ].
  - assert (HuV : In u V) by (apply Hrest; left; reflexivity).
    assert (Hus : incl us V) by (intros z Hz; apply Hrest; right; exact Hz).
    destruct (existsb (fun v => R u v) seen) eqn:Eex.
    + apply existsb_exists in Eex. destruct Eex as [v0 [Hv0 Hruv0]].
      destruct (IH seen Hus Hseen Hnd Hdisj) as [HoutV [Hnd_out [Hdisj_out Hcov]]].
      repeat split; auto.
      intros x [Hx | [<- | Hx]].
      * apply Hcov; left; exact Hx.
      * destruct (Hcov v0 (or_introl Hv0)) as [r [Hr Hvr]].
        exists r. split; [ exact Hr | eapply Htrans; eauto ].
      * apply Hcov; right; exact Hx.
    + assert (Hnot_seen : forall v, In v seen -> R u v = false).
      { intros v Hv. destruct (R u v) eqn:Er; [ | reflexivity ].
        assert (existsb (fun w => R u w) seen = true)
          by (apply existsb_exists; exists v; auto).
        congruence. }
      assert (Hseen' : incl (u :: seen) V)
        by (intros z [<- | Hz]; [ exact HuV | apply Hseen, Hz ]).
      assert (Hnd' : NoDup (u :: seen)).
      { constructor; [ | exact Hnd ].
        intro Hu_in. pose proof (Hnot_seen u Hu_in) as E.
        rewrite (Hrefl u HuV) in E; discriminate. }
      assert (Hdisj' : forall a b, In a (u :: seen) -> In b (u :: seen) -> R a b = true -> a = b).
      { intros a b [<- | Ha] [<- | Hb] Hrab.
        - reflexivity.
        - rewrite (Hnot_seen b Hb) in Hrab; discriminate.
        - rewrite (Hsym a u (Hseen a Ha) HuV), (Hnot_seen a Ha) in Hrab; discriminate.
        - exact (Hdisj a b Ha Hb Hrab). }
      destruct (IH (u :: seen) Hus Hseen' Hnd' Hdisj') as [HoutV [Hnd_out [Hdisj_out Hcov]]].
      repeat split; auto.
      intros x [Hx | [<- | Hx]].
      * apply Hcov; left; right; exact Hx.
      * apply Hcov; left; left; reflexivity.
      * apply Hcov; right; exact Hx.
Qed.

(** Two quotient representative sets of the SAME equivalence relation R have equal length,
    and merging two DISTINCT R-classes reduces the representative count by EXACTLY 1! *)
Lemma equiv_transversal_unique_length :
  forall (R : nat -> nat -> bool) (V T1 T2 : list nat),
    (forall x y, In x V -> In y V -> R x y = R y x) ->
    (forall x y z, In x V -> In y V -> In z V -> R x y = true -> R y z = true -> R x z = true) ->
    incl T1 V -> NoDup T1 ->
    (forall a b, In a T1 -> In b T1 -> R a b = true -> a = b) ->
    (forall x, In x V -> exists r, In r T1 /\ R x r = true) ->
    incl T2 V -> NoDup T2 ->
    (forall a b, In a T2 -> In b T2 -> R a b = true -> a = b) ->
    (forall x, In x V -> exists r, In r T2 /\ R x r = true) ->
    length T1 = length T2.
Proof.
  intros R V T1 T2 Hsym Htrans HT1 Hnd1 Hdisj1 Hcov1 HT2 Hnd2 Hdisj2 Hcov2.
  assert (Hle : forall A B,
            incl A V -> NoDup A ->
            (forall a1 a2, In a1 A -> In a2 A -> R a1 a2 = true -> a1 = a2) ->
            incl B V ->
            (forall x, In x V -> exists r, In r B /\ R x r = true) ->
            length A <= length B).
  { intros A B HA HndA HdisjA HB HcovB.
    (* Map each a in A to the first r in B with R a r = true! *)
    set (pick := fun a => match find (fun b => R a b) B with Some b => b | None => 0 end).
    assert (Hpick_spec : forall a, In a A -> In (pick a) B /\ R a (pick a) = true).
    { intros a Ha. unfold pick.
      destruct (find (fun b => R a b) B) as [b |] eqn:Ef.
      - apply find_some in Ef; exact Ef.
      - exfalso. destruct (HcovB a (HA a Ha)) as [r [Hr Har]].
        pose proof (find_none _ _ Ef r Hr) as Hn; cbv beta in Hn; congruence. }
    assert (Hnd_map : NoDup (map pick A)).
    { clear -HA HB HndA HdisjA Hpick_spec Hsym Htrans.
      induction HndA as [| a As Hna HndAs IH]; cbn; [ constructor | ].
      constructor.
      - intro Hin. apply in_map_iff in Hin. destruct Hin as [a2 [Heq Ha2]].
        destruct (Hpick_spec a (or_introl eq_refl)) as [Hp1 Hr1].
        destruct (Hpick_spec a2 (or_intror Ha2)) as [Hp2 Hr2].
        rewrite Heq in Hr2.
        rewrite (Hsym a2 (pick a) (HA a2 (or_intror Ha2)) (HB _ Hp1)) in Hr2.
        assert (Haa2 : R a a2 = true)
          by (eapply Htrans; [ apply HA; left; reflexivity | exact (HB _ Hp1) | apply HA; right; exact Ha2 | exact Hr1 | exact Hr2 ]).
        pose proof (HdisjA a a2 (or_introl eq_refl) (or_intror Ha2) Haa2); subst a2; contradiction.
      - apply IH; [ intros z Hz; apply HA; right; exact Hz
                  | intros x y Hx Hy; apply HdisjA; right; assumption
                  | intros z Hz; apply Hpick_spec; right; exact Hz ]. }
    rewrite <- (length_map pick A).
    apply NoDup_incl_length; [ exact Hnd_map | ].
    intros y Hy; apply in_map_iff in Hy; destruct Hy as [a [<- Ha]]; exact (proj1 (Hpick_spec a Ha)). }
  pose proof (Hle T1 T2 HT1 Hnd1 Hdisj1 HT2 Hcov2).
  pose proof (Hle T2 T1 HT2 Hnd2 Hdisj2 HT1 Hcov1).
  lia.
Qed.

(** Key Component-Step Theorem: adding an undirected edge (a, b) between two
    vertices of a well-formed graph g satisfies:
      - if undir_reachable g a b = true:  num_components (add_edge a b g) = num_components g
      - if undir_reachable g a b = false: num_components g = S (num_components (add_edge a b g))! *)
Theorem num_components_add_edge : forall g a b,
  well_formed g ->
  In a (g_nodes g) ->
  In b (g_nodes g) ->
  if undir_reachable g a b
  then num_components (add_edge a b g) = num_components g
  else num_components g = S (num_components (add_edge a b g)).
Proof.
  intros g a b Hwf Ha Hb.
  assert (Hwf' : well_formed (add_edge a b g)).
  { intros u v [Heq | Hrest]; cbn in *; [ inversion Heq; subst; auto | exact (Hwf u v Hrest) ]. }
  set (V := g_nodes g).
  set (R := undir_reachable g).
  set (R' := undir_reachable (add_edge a b g)).
  pose proof (comp_reps_acc_spec R V
                (fun x _ => undir_reachable_refl g x Hwf)
                (fun x y _ _ => undir_reachable_sym g x y Hwf)
                (fun x y z _ _ _ => undir_reachable_trans g x y z Hwf)
                V [] (incl_refl V) (fun x H => match H with end) (NoDup_nil _)
                (fun x y H => match H with end)) as [HT [HndT [HdisjT HcovT0]]].
  pose proof (comp_reps_acc_spec R' V
                (fun x _ => undir_reachable_refl (add_edge a b g) x Hwf')
                (fun x y _ _ => undir_reachable_sym (add_edge a b g) x y Hwf')
                (fun x y z _ _ _ => undir_reachable_trans (add_edge a b g) x y z Hwf')
                V [] (incl_refl V) (fun x H => match H with end) (NoDup_nil _)
                (fun x y H => match H with end)) as [HT' [HndT' [HdisjT' HcovT'0]]].
  change (comp_reps_acc R [] V) with (comp_reps g) in HT, HndT, HdisjT, HcovT0.
  change (comp_reps_acc R' [] V) with (comp_reps (add_edge a b g)) in HT', HndT', HdisjT', HcovT'0.
  assert (HcovT : forall x, In x V -> exists r, In r (comp_reps g) /\ R x r = true)
    by (intros x Hx; apply HcovT0; right; exact Hx).
  assert (HcovT' : forall x, In x V -> exists r, In r (comp_reps (add_edge a b g)) /\ R' x r = true)
    by (intros x Hx; apply HcovT'0; right; exact Hx).
  unfold R in *; destruct (undir_reachable g a b) eqn:Eab.
  - (* Same component: R' x y = R x y for ALL x, y! *)
    assert (HeqR : forall x y, R' x y = R x y).
    { intros x y. unfold R', R. rewrite (undir_reachable_add_edge g a b x y Hwf Ha Hb).
      destruct (undir_reachable g x y) eqn:Exy; [ reflexivity | cbn [orb] ].
      destruct (undir_reachable g x a && undir_reachable g b y)%bool eqn:E1.
      - apply andb_true_iff in E1; destruct E1 as [Exa Eby].
        pose proof (undir_reachable_trans g x a b Hwf Exa Eab) as Exb.
        pose proof (undir_reachable_trans g x b y Hwf Exb Eby); congruence.
      - cbn [orb].
        destruct (undir_reachable g x b && undir_reachable g a y)%bool eqn:E2; [ | reflexivity ].
        apply andb_true_iff in E2; destruct E2 as [Exb Eay].
        rewrite (undir_reachable_sym g a b Hwf) in Eab.
        pose proof (undir_reachable_trans g x b a Hwf Exb Eab) as Exa.
        pose proof (undir_reachable_trans g x a y Hwf Exa Eay); congruence. }
    unfold num_components.
    apply (equiv_transversal_unique_length R' V (comp_reps (add_edge a b g)) (comp_reps g));
      try assumption;
      try (intros; apply undir_reachable_sym, Hwf');
      try (intros x y z _ _ _; apply undir_reachable_trans, Hwf').
    + intros x y Hx Hy Hxy. rewrite HeqR in Hxy. exact (HdisjT x y Hx Hy Hxy).
    + intros x Hx. destruct (HcovT x Hx) as [r [Hr Hxr]].
      exists r. rewrite HeqR. auto.
  - (* Distinct components: find rb in comp_reps g with R b rb = true;
       then remove rb (comp_reps g) IS a valid R'-transversal of V! *)
    destruct (HcovT a Ha) as [ra [Hra Hara]].
    destruct (HcovT b Hb) as [rb [Hrb Hbrb]].
    assert (Hra_ne_rb : ra <> rb).
    { intro Heq; subst rb.
      rewrite (undir_reachable_sym g b ra Hwf) in Hbrb.
      pose proof (undir_reachable_trans g a ra b Hwf Hara Hbrb). congruence. }
    set (T_red := remove Nat.eq_dec rb (comp_reps g)).
    assert (Hlen_red : length T_red = length (comp_reps g) - 1)
      by (unfold T_red; apply remove_NoDup_length; assumption).
    assert (HT_pos : 1 <= length (comp_reps g))
      by (destruct (comp_reps g); [ cbn in Hra; contradiction | cbn; lia ]).
    assert (HT_red_V : incl T_red V)
      by (intros z Hz; apply HT; unfold T_red in Hz; apply in_remove in Hz; exact (proj1 Hz)).
    assert (Hnd_red : NoDup T_red)
      by (unfold T_red; apply remove_NoDup_preserves, HndT).
    assert (Hdisj_red : forall u v, In u T_red -> In v T_red -> R' u v = true -> u = v).
    { intros u v Hu Hv Hruv.
      unfold T_red in Hu, Hv.
      apply in_remove in Hu; destruct Hu as [Hu Hu_ne].
      apply in_remove in Hv; destruct Hv as [Hv Hv_ne].
      unfold R' in Hruv. rewrite (undir_reachable_add_edge g a b u v Hwf Ha Hb) in Hruv.
      repeat (apply orb_true_iff in Hruv; destruct Hruv as [Hruv | Hruv]).
      - exact (HdisjT u v Hu Hv Hruv).
      - apply andb_true_iff in Hruv; destruct Hruv as [Hua Hbv].
        exfalso; apply Hv_ne; apply HdisjT; [ exact Hv | exact Hrb | ].
        rewrite (undir_reachable_sym g b v Hwf) in Hbv.
        exact (undir_reachable_trans g v b rb Hwf Hbv Hbrb).
      - apply andb_true_iff in Hruv; destruct Hruv as [Hub Hav].
        exfalso; apply Hu_ne; apply HdisjT; [ exact Hu | exact Hrb | ].
        exact (undir_reachable_trans g u b rb Hwf Hub Hbrb). }
    assert (Hcov_red : forall x, In x V -> exists r, In r T_red /\ R' x r = true).
    { intros x Hx. destruct (HcovT x Hx) as [r [Hr Hxr]].
      destruct (Nat.eq_dec r rb) as [-> | Hrne].
      - (* Redirect rb's component to ra via the new edge (a, b)! *)
        exists ra. split.
        + unfold T_red; apply in_in_remove; [ exact Hra_ne_rb | exact Hra ].
        + unfold R'. rewrite (undir_reachable_add_edge g a b x ra Hwf Ha Hb).
          apply orb_true_iff; right.
          rewrite (undir_reachable_sym g b rb Hwf) in Hbrb.
          rewrite (undir_reachable_trans g x rb b Hwf Hxr Hbrb), Hara. reflexivity.
      - exists r. split.
        + unfold T_red; apply in_in_remove; [ exact Hrne | exact Hr ].
        + unfold R'. rewrite (undir_reachable_add_edge g a b x r Hwf Ha Hb), Hxr; reflexivity. }
    assert (Heq_len : length T_red = length (comp_reps (add_edge a b g))).
    { apply (equiv_transversal_unique_length R' V T_red (comp_reps (add_edge a b g)));
        try assumption;
        try (intros; apply undir_reachable_sym, Hwf');
        try (intros x y z _ _ _; apply undir_reachable_trans, Hwf'). }
    unfold num_components. lia.
Qed.

Lemma num_components_perm_edges : forall V E1 E2,
  well_formed (mkGraph V E1) ->
  Permutation E1 E2 ->
  num_components (mkGraph V E1) = num_components (mkGraph V E2).
Proof.
  intros V E1 E2 Hwf1 Hperm.
  assert (Hwf2 : well_formed (mkGraph V E2))
    by (intros a b H; cbn in *; apply Hwf1; eapply Permutation_in; [ apply Permutation_sym, Hperm | exact H ]).
  pose proof (comp_reps_acc_spec (undir_reachable (mkGraph V E1)) V
                (fun x _ => undir_reachable_refl _ x Hwf1)
                (fun x y _ _ => undir_reachable_sym _ x y Hwf1)
                (fun x y z _ _ _ => undir_reachable_trans _ x y z Hwf1)
                V [] (incl_refl V) (fun x H => match H with end) (NoDup_nil _)
                (fun x y H => match H with end)) as [HT1 [Hnd1 [Hdisj1 Hcov1]]].
  pose proof (comp_reps_acc_spec (undir_reachable (mkGraph V E2)) V
                (fun x _ => undir_reachable_refl _ x Hwf2)
                (fun x y _ _ => undir_reachable_sym _ x y Hwf2)
                (fun x y z _ _ _ => undir_reachable_trans _ x y z Hwf2)
                V [] (incl_refl V) (fun x H => match H with end) (NoDup_nil _)
                (fun x y H => match H with end)) as [HT2 [Hnd2 [Hdisj2 Hcov2]]].
  unfold num_components, comp_reps; cbn [g_nodes].
  apply (equiv_transversal_unique_length (undir_reachable (mkGraph V E1)) V
           (comp_reps_acc (undir_reachable (mkGraph V E1)) [] V)
           (comp_reps_acc (undir_reachable (mkGraph V E2)) [] V));
    try assumption;
    try (intros; apply undir_reachable_sym, Hwf1);
    try (intros x y z _ _ _; apply undir_reachable_trans, Hwf1).
  - intros x Hx; apply Hcov1; right; exact Hx.
  - intros a b Ha Hb Hab. rewrite (undir_reachable_perm_edges V E1 E2 a b Hwf1 Hperm) in Hab.
    exact (Hdisj2 a b Ha Hb Hab).
  - intros x Hx. destruct (Hcov2 x (or_intror Hx)) as [r [Hr Hxr]].
    exists r. rewrite (undir_reachable_perm_edges V E1 E2 x r Hwf1 Hperm). auto.
Qed.

Lemma num_components_edgeless : forall V : list nat,
  NoDup V -> num_components (mkGraph V []) = length V.
Proof.
  intros V Hnd.
  unfold num_components, comp_reps; cbn [g_nodes].
  assert (Hiso : forall u v, undir_reachable (mkGraph V []) u v = (u =? v)).
  { intros u v.
    assert (Hwf0 : well_formed (mkGraph V [])) by (intros a b []).
    pose proof (sym_graph_wf _ Hwf0) as Hs0.
    destruct (Nat.eqb_spec u v) as [-> | Hne].
    - apply undir_reachable_refl, Hwf0.
    - destruct (undir_reachable (mkGraph V []) u v) eqn:Er; [ | reflexivity ].
      unfold undir_reachable in Er.
      apply (proj1 (is_reachable_correct _ _ _ Hs0)) in Er.
      destruct Er as [p Hp]. inversion Hp as [| ? ? ? ? Hedge _]; subst; [ congruence | destruct Hedge ]. }
  assert (Hacc : forall rest seen,
            NoDup (seen ++ rest) ->
            length (comp_reps_acc (undir_reachable (mkGraph V [])) seen rest) =
              length seen + length rest).
  { induction rest as [| u us IH]; intros seen Hndr; cbn [comp_reps_acc length]; [ lia | ].
    assert (Hfalse : existsb (fun v => undir_reachable (mkGraph V []) u v) seen = false).
    { destruct (existsb (fun v => undir_reachable (mkGraph V []) u v) seen) eqn:E; [ | reflexivity ].
      apply existsb_exists in E. destruct E as [v [Hv Huv]].
      rewrite Hiso in Huv. apply Nat.eqb_eq in Huv; subst v.
      clear -Hv Hndr. induction seen as [| s ss IHs]; [ contradiction | ].
      cbn in Hndr; inversion Hndr as [| ? ? Hnot_in Hnd_ss]; subst.
      destruct Hv as [<- | Hv];
        [ exfalso; apply Hnot_in, in_or_app; right; left; reflexivity
        | exact (IHs Hnd_ss Hv) ]. }
    rewrite Hfalse, IH; [ cbn; lia | ].
    clear -Hndr.
    eapply Permutation_NoDup; [ apply Permutation_sym, Permutation_middle | exact Hndr ]. }
  rewrite (Hacc V [] Hnd). reflexivity.
Qed.

(** Undirected connectedness and undirected forest/acyclicity on stdlib.Graph. *)
Definition undir_connected (g : Graph) : Prop :=
  forall u v, In u (g_nodes g) -> In v (g_nodes g) -> undir_reachable g u v = true.

(** An undirected simple graph is acyclic (a forest) iff every edge is a bridge
    (no edge has an alternate path between its endpoints in G \ {e}). *)
Definition undir_acyclic (g : Graph) : Prop :=
  forall pre a b post,
    g_edges g = pre ++ (a, b) :: post ->
    undir_reachable (mkGraph (g_nodes g) (pre ++ post)) a b = false.

Lemma undir_connected_iff_one_component : forall g : Graph,
  well_formed g ->
  g_nodes g <> [] ->
  (undir_connected g <-> num_components g = 1).
Proof.
  intros g Hwf Hne.
  set (V := g_nodes g).
  pose proof (comp_reps_acc_spec (undir_reachable g) V
                (fun x _ => undir_reachable_refl g x Hwf)
                (fun x y _ _ => undir_reachable_sym g x y Hwf)
                (fun x y z _ _ _ => undir_reachable_trans g x y z Hwf)
                V [] (incl_refl V) (fun x H => match H with end) (NoDup_nil _)
                (fun x y H => match H with end)) as [HT [HndT [HdisjT HcovT]]].
  change (comp_reps_acc (undir_reachable g) [] V) with (comp_reps g) in HT, HndT, HdisjT, HcovT.
  unfold num_components. split.
  - intro Hconn.
    destruct V as [| v0 vs] eqn:EV; [ unfold V in EV; congruence | ].
    destruct (HcovT v0 (or_intror (or_introl eq_refl))) as [r0 [Hr0 _]].
    assert (Honly : forall r, In r (comp_reps g) -> r = r0).
    { intros r Hr. apply HdisjT; [ exact Hr | exact Hr0 | ].
      apply Hconn; unfold V in EV; rewrite EV; [ exact (HT r Hr) | exact (HT r0 Hr0) ]. }
    destruct (comp_reps g) as [| a [| b rest]]; [ cbn in Hr0; contradiction | reflexivity | ].
    pose proof (Honly a (or_introl eq_refl)); pose proof (Honly b (or_intror (or_introl eq_refl))); subst.
    inversion HndT as [| ? ? Hnot_in _]; subst. exfalso; apply Hnot_in; left; reflexivity.
  - intros Hlen u v Hu Hv.
    destruct (comp_reps g) as [| r0 [| r1 rest]] eqn:Ecr; try (cbn in Hlen; lia).
    destruct (HcovT u (or_intror Hu)) as [ru [[<- | []] Huru]].
    destruct (HcovT v (or_intror Hv)) as [rv [[<- | []] Hvrv]].
    rewrite (undir_reachable_sym g v r0 Hwf) in Hvrv.
    exact (undir_reachable_trans g u r0 v Hwf Huru Hvrv).
Qed.

(** ★★ EULER CYCLE RANK LOWER BOUND (0 axioms):
    For EVERY well-formed graph g with NoDup (g_nodes g),
      num_nodes g <= num_edges g + num_components g
    (so the first Betti number beta_1(G) = |E| + c(G) - |V| >= 0)! *)
Theorem euler_components_edges_lower_bound : forall g : Graph,
  well_formed g ->
  NoDup (g_nodes g) ->
  num_nodes g <= num_edges g + num_components g.
Proof.
  intros [V E] Hwf Hnd. cbn in Hnd. unfold num_nodes, num_edges; cbn [g_nodes g_edges].
  induction E as [| [a b] Es IH].
  - rewrite (num_components_edgeless V Hnd). lia.
  - assert (Hwf' : well_formed (mkGraph V Es))
      by (intros u v H; apply Hwf; right; exact H).
    destruct (Hwf a b (or_introl eq_refl)) as [Ha Hb]. cbn in Ha, Hb.
    specialize (IH Hwf').
    change (mkGraph V ((a, b) :: Es)) with (add_edge a b (mkGraph V Es)).
    pose proof (num_components_add_edge (mkGraph V Es) a b Hwf' Ha Hb) as Hstep.
    cbn [length].
    destruct (undir_reachable (mkGraph V Es) a b); lia.
Qed.

(** ★★ EXACT EULER CHARACTERIZATION OF FORESTS (0 axioms, <->):
    For EVERY well-formed graph g with NoDup (g_nodes g),
      undir_acyclic g <-> num_edges g + num_components g = num_nodes g! *)
Theorem undir_acyclic_iff_euler : forall g : Graph,
  well_formed g ->
  NoDup (g_nodes g) ->
  (undir_acyclic g <-> num_edges g + num_components g = num_nodes g).
Proof.
  intros [V E] Hwf Hnd. cbn in Hnd.
  split.
  - (* undir_acyclic -> |E| + c(G) = |V| by induction on E *)
    revert Hwf. induction E as [| [a b] Es IH]; intros Hwf Hacyc.
    + unfold num_nodes, num_edges; cbn [g_nodes g_edges length]. rewrite (num_components_edgeless V Hnd); lia.
    + assert (Hwf' : well_formed (mkGraph V Es))
        by (intros u v H; apply Hwf; right; exact H).
      destruct (Hwf a b (or_introl eq_refl)) as [Ha Hb]; cbn in Ha, Hb.
      assert (Hbridge0 : undir_reachable (mkGraph V Es) a b = false)
        by (exact (Hacyc [] a b Es eq_refl)).
      assert (Hacyc' : undir_acyclic (mkGraph V Es)).
      { intros pre x y post Heq. cbn in Heq.
        (* Monotonicity: if reachable in pre ++ post, also reachable in (a,b) :: pre ++ post! *)
        pose proof (Hacyc ((a, b) :: pre) x y post ltac:(cbn; congruence)) as Hbig.
        cbn [g_nodes app] in Hbig |- *.
        destruct (undir_reachable (mkGraph V (pre ++ post)) x y) eqn:Esmall; [ | reflexivity ].
        assert (Hwf_sub : well_formed (mkGraph V (pre ++ post))).
        { intros u v H. apply Hwf'. rewrite Heq.
          apply in_app_iff in H; apply in_or_app; destruct H; [ left; assumption | right; right; assumption ]. }
        pose proof (undir_reachable_add_edge (mkGraph V (pre ++ post)) a b x y Hwf_sub Ha Hb) as Hadd.
        change (add_edge a b (mkGraph V (pre ++ post))) with (mkGraph V ((a, b) :: pre ++ post)) in Hadd.
        rewrite Esmall in Hadd; cbn [orb] in Hadd; congruence. }
      pose proof (IH Hwf' Hacyc') as Heq'.
      unfold num_nodes, num_edges in *; cbn [g_nodes g_edges length] in *.
      change (mkGraph V ((a, b) :: Es)) with (add_edge a b (mkGraph V Es)).
      pose proof (num_components_add_edge (mkGraph V Es) a b Hwf' Ha Hb) as Hstep.
      rewrite Hbridge0 in Hstep. lia.
  - (* |E| + c(G) = |V| -> undir_acyclic: permute any target edge (a, b) to the head! *)
    intros Heuler pre a b post Heq. cbn in Heq.
    set (E_rem := pre ++ post).
    assert (Hperm : Permutation E ((a, b) :: E_rem)).
    { rewrite Heq. unfold E_rem. apply Permutation_sym, Permutation_middle. }
    assert (Hwf_perm : well_formed (mkGraph V ((a, b) :: E_rem))).
    { intros u v H. apply Hwf. eapply Permutation_in; [ apply Permutation_sym, Hperm | exact H ]. }
    assert (Hwf_rem : well_formed (mkGraph V E_rem))
      by (intros u v H; apply Hwf_perm; right; exact H).
    destruct (Hwf_perm a b (or_introl eq_refl)) as [Ha Hb]; cbn in Ha, Hb.
    pose proof (num_components_perm_edges V E ((a, b) :: E_rem) Hwf Hperm) as Hc_perm.
    pose proof (Permutation_length Hperm) as Hlen_perm.
    pose proof (euler_components_edges_lower_bound (mkGraph V E_rem) Hwf_rem Hnd) as Hlow_rem.
    unfold num_nodes, num_edges in *; cbn [g_nodes g_edges length] in *.
    change (mkGraph V ((a, b) :: E_rem)) with (add_edge a b (mkGraph V E_rem)) in Hc_perm.
    pose proof (num_components_add_edge (mkGraph V E_rem) a b Hwf_rem Ha Hb) as Hstep.
    destruct (undir_reachable (mkGraph V E_rem) a b); [ lia | reflexivity ].
Qed.

(** ★★ THREE-WAY TREE EQUIVALENCE (0 axioms):
    For EVERY simple undirected graph g on n = num_nodes g >= 1 vertices,
    the three classical characterizations of a tree are pairwise equivalent:
      (1) connected /\ acyclic
      (2) connected /\ |E| + 1 = |V|
      (3) acyclic   /\ |E| + 1 = |V|! *)
Theorem tree_three_way_equivalence : forall g : Graph,
  simple_undirected_graph g ->
  1 <= num_nodes g ->
  ((undir_connected g /\ undir_acyclic g) <-> (undir_connected g /\ num_edges g + 1 = num_nodes g)) /\
  ((undir_connected g /\ num_edges g + 1 = num_nodes g) <-> (undir_acyclic g /\ num_edges g + 1 = num_nodes g)) /\
  ((undir_connected g /\ undir_acyclic g) <-> (undir_acyclic g /\ num_edges g + 1 = num_nodes g)).
Proof.
  intros g [Hwf [Hnd _]] Hpos.
  assert (Hne : g_nodes g <> [])
    by (unfold num_nodes in Hpos; destruct (g_nodes g); [ cbn in Hpos; lia | discriminate ]).
  pose proof (undir_connected_iff_one_component g Hwf Hne) as Hconn.
  pose proof (undir_acyclic_iff_euler g Hwf Hnd) as Hacyc.
  pose proof (euler_components_edges_lower_bound g Hwf Hnd) as Hlow.
  rewrite Hconn, Hacyc.
  split; [ | split ]; split; intros [A B]; split; lia.
Qed.
