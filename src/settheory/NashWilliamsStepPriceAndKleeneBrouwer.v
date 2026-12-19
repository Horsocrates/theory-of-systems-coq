(** * NashWilliamsStepPriceAndKleeneBrouwer.v — Price of the Nash-Williams Step Condition:
      WLPO on Finitely-Branching Trees, Lower Bounds through Rung 3 over All Numbers,
      and Kleene-Brouwer Bridge (Part XVIII)

    Elements: decidable quasi-orders r : nat -> nat -> bool; finite beginnings u : list nat;
              finitely-branching candidate trees cands : list nat -> list nat;
              column-lexicographic, threshold-firing, and walk-interval quasi-orders;
              prefix-closed decidable trees T : list nat -> bool under Kleene-Brouwer order
    Roles:    goes_on_bad r u = Nash-Williams' step condition ("prefix u extends to a bad sequence");
              goes_on_bad_cands r cands u = finitely-branching (Konig) restriction of goes_on_bad;
              StepDecided / EmptyStepDecided = decidability of goes_on_bad over decidable quasi-orders;
              kb_le = decidable Kleene-Brouwer linear order on list nat
    Rules:    1. Part I (Finitely-Branching Bad Trees — Exact Price WLPO, 0 axioms):
                 - On the single-branch candidate tree cands u = [length u] (its only
                   branch is 0, 1, 2, ...), deciding goes_on_bad_cands at the empty
                   beginning for all decidable quasi-orders is equivalent to WLPO with NO
                   extra premise (deterministic_step_condition_iff_WLPO);
                 - On arbitrary finitely-branching candidate trees cands, every infinite
                   bad extension satisfies finite-horizon reachability bad_reach at all
                   depths K, and under YesNoChoice, deciding goes_on_bad_cands is
                   constructively equivalent to WLPO (finitely_branching_step_iff_WLPO)
                   and builds an explicit first-candidate bad continuation!
              2. Part II (Unbounded N-Branching Quasi-Orders — Lower Bounds, 0 axioms):
                 Raising the lower bound WLPO of WqoOverDecidable.v / Chapter 18.4 [^11] / H117:
                 WITH NO CHOICE PREMISE AT ALL (0 axioms, no YesNoChoice), EmptyStepDecided
                 (deciding goes_on_bad r [] \/ ~ goes_on_bad r [] for decidable quasi-orders)
                 implies three rungs:
                 - EmptyStepDecided -> LPO (rung 1) via column-lexicographic order and
                   omega^2 descent (empty_step_gives_LPO);
                 - EmptyStepDecided -> LPO_omega (rung 2) via threshold-firing order and
                   finite-bucket Dirichlet pigeonhole (empty_step_gives_LPO_omega);
                 - EmptyStepDecided -> rung 3 (Sigma^0_3 omniscience) via candidate-hit walk,
                   dc_chain, and interval-silence order (empty_step_gives_rung_3).
              3. Part III (Kleene-Brouwer Order & YesNoChoice Ladder Collapse, 0 axioms):
                 - kb_le is a decidable reflexive, transitive, antisymmetric, total linear
                   order on list nat;
                 - encoding (T, kb_le) into a decidable quasi-order kb_tree_qo T on nat
                   proves that every infinite path in T produces an infinite bad sequence
                   (infinite_path_gives_kb_bad), while every inductively barred tree
                   Bar_tree T [] admits NO bad sequence (barred_tree_has_no_kb_bad);
                 - YesNoChoice + LPO collapses the entire finite quantifier-depth ladder
                   (yes_no_choice_and_LPO_give_every_rung : YesNoChoice -> LPO -> forall d, rung d),
                   explaining why QuantifierDepthLadder.v must avoid YesNoChoice.

    Scope:    the equivalence with WLPO is for the finitely-branching restriction
              goes_on_bad_cands; for all candidate trees it needs YesNoChoice.  For the
              unrestricted step condition only lower bounds are proved (LPO, LPO_omega,
              rung 3; every rung under YesNoChoice); no upper bound is proved, so its
              exact price is not established.  The Kleene-Brouwer part proves two
              implications - a path gives a bad sequence, a barred prefix-closed tree
              has none - and not their converses.

    STATUS: 61 Qed, 0 Defined, 0 Admitted, 0 axioms (Closed under the global context)
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool List Cantor Wf_nat.
From ToS Require Import foundation.RoleLimitLadder foundation.QuantifierDepthLadder.
From ToS Require Import foundation.TowerOfFloors.
From ToS Require Import combinatorics.ErdosSzekeres combinatorics.InfinitePigeonholePrice.
From ToS Require Import cs.DecidableSelection cs.CountableSelectionFree cs.CountableDependentChoiceFree.
From ToS Require Import settheory.WqoOverDecidable.
Import ListNotations.

(* ===================================================================== *)
(** ** 1. Finitely-branching bad trees (Konig regime): exact price WLPO  *)
(* ===================================================================== *)

Definition prefix_is_bad_b (r : nat -> nat -> bool) (u : list nat) : bool :=
  forallb (fun j => forallb (fun i => negb (r (nth i u 0) (nth j u 0))) (seq 0 j))
          (seq 0 (length u)).

Lemma prefix_is_bad_b_spec : forall r u,
  prefix_is_bad_b r u = true <->
  (forall i j, i < j -> j < length u -> r (nth i u 0) (nth j u 0) = false).
Proof.
  intros r u. unfold prefix_is_bad_b. rewrite forallb_forall. split.
  - intros H i j Hij Hj.
    specialize (H j ltac:(apply in_seq; lia)).
    rewrite forallb_forall in H.
    specialize (H i ltac:(apply in_seq; lia)).
    apply negb_true_iff in H. exact H.
  - intros H j Hj. apply in_seq in Hj.
    rewrite forallb_forall. intros i Hi. apply in_seq in Hi.
    apply negb_true_iff. apply H; lia.
Qed.

Lemma beginning_nth : forall (f : nat -> nat) (n i : nat),
  i < n -> nth i (beginning f n) 0 = f i.
Proof.
  intros f n i Hi. unfold beginning.
  rewrite (nth_indep (map f (seq 0 n)) 0 (f 0)) by (rewrite length_map, length_seq; exact Hi).
  rewrite map_nth, seq_nth by exact Hi. reflexivity.
Qed.

Lemma bad_iff_all_beginnings_bad : forall r (f : nat -> nat),
  bad r f <-> (forall n, prefix_is_bad_b r (beginning f n) = true).
Proof.
  intros r f. split.
  - intros Hbad n. apply prefix_is_bad_b_spec.
    rewrite length_beginning. intros i j Hij Hj.
    rewrite !beginning_nth by lia. exact (Hbad i j Hij).
  - intros Hall i j Hij.
    pose proof (proj1 (prefix_is_bad_b_spec r (beginning f (S j))) (Hall (S j))) as H.
    rewrite length_beginning in H.
    specialize (H i j Hij ltac:(lia)).
    rewrite !beginning_nth in H by lia. exact H.
Qed.

(** Finitely-branching badness from prefix u: f begins with u, is bad everywhere,
    and for every step n >= length u, f n is chosen from cands (beginning f n). *)
Definition goes_on_bad_cands (r : nat -> nat -> bool) (cands : list nat -> list nat)
    (u : list nat) : Prop :=
  exists f : nat -> nat,
    bad r f /\
    beginning f (length u) = u /\
    (forall n : nat, length u <= n -> In (f n) (cands (beginning f n))).

Fixpoint bad_reach (r : nat -> nat -> bool) (cands : list nat -> list nat)
    (K : nat) (u : list nat) : bool :=
  prefix_is_bad_b r u &&
  match K with
  | O => true
  | S k => existsb (fun x => bad_reach r cands k (u ++ [x])) (cands u)
  end.

Lemma bad_reach_mono : forall r cands m n u,
  n <= m -> bad_reach r cands m u = true -> bad_reach r cands n u = true.
Proof.
  intros r cands m. induction m as [| m IH]; intros [| n] u Hle H; simpl in *; try lia.
  - exact H.
  - apply andb_true_iff in H. rewrite (proj1 H). reflexivity.
  - apply andb_true_iff in H. destruct H as [Hp Hex].
    rewrite Hp. simpl.
    apply existsb_exists in Hex. destruct Hex as [x [Hx Hbr]].
    apply existsb_exists. exists x. split; [ exact Hx | apply (IH n _ ltac:(lia) Hbr) ].
Qed.

Lemma goes_on_bad_cands_reaches_all : forall r cands K u,
  goes_on_bad_cands r cands u -> bad_reach r cands K u = true.
Proof.
  intros r cands K. induction K as [| K IH]; intros u [f [Hbad [Hu Hcand]]].
  - simpl. rewrite andb_true_r, <- Hu.
    exact (proj1 (bad_iff_all_beginnings_bad r f) Hbad (length u)).
  - simpl. apply andb_true_iff. split.
    + rewrite <- Hu. exact (proj1 (bad_iff_all_beginnings_bad r f) Hbad (length u)).
    + apply existsb_exists. exists (f (length u)). split.
      * rewrite <- Hu at 2. apply Hcand. lia.
      * apply IH. exists f.
        assert (Hlen1 : length (u ++ [f (length u)]) = S (length u)).
        { rewrite length_app. simpl. lia. }
        split; [ exact Hbad | split ].
        -- rewrite Hlen1, beginning_S, Hu. reflexivity.
        -- intros n Hn. apply Hcand. rewrite Hlen1 in Hn. lia.
Qed.

Theorem deterministic_step_condition_iff_WLPO :
  (forall r : nat -> nat -> bool, quasi_order r ->
     goes_on_bad_cands r (fun u => [length u]) [] \/
     ~ goes_on_bad_cands r (fun u => [length u]) []) <-> WLPO.
Proof.
  split.
  - intros H g.
    destruct (H (grows g) (grows_quasi_order g)) as [[f [Hf _]] | Hno]; [ left | right ].
    + intro n. destruct (g n) eqn:E; [ exfalso | reflexivity ].
      destruct (grows_fired g n E f) as [i [j [Hij Hr]]].
      rewrite (Hf i j Hij) in Hr. discriminate.
    + intro Hs. apply Hno. exists (fun i => i).
      split; [ | split; [ reflexivity | ] ].
      * intros i j Hij. apply grows_silent; [ exact Hs | lia ].
      * intros n _. rewrite length_beginning. left. reflexivity.
  - intros wlpo r _.
    destruct (wlpo (fun c => let p := Cantor.of_nat c in r (fst p) (fst p + S (snd p))))
      as [Hall | Hnot].
    + left. exists (fun i => i).
      split; [ | split; [ reflexivity | intros n _; rewrite length_beginning; left; reflexivity ] ].
      intros i j Hij.
      specialize (Hall (Cantor.to_nat (i, j - S i))). cbv beta zeta in Hall.
      rewrite Cantor.cancel_of_to in Hall. cbn [fst snd] in Hall.
      replace (i + S (j - S i)) with j in Hall by lia. exact Hall.
    + right. intros [f [Hbad [_ Hcand]]].
      assert (Hid : forall n, f n = n).
      { intro n. simpl in Hcand.
        specialize (Hcand n (Nat.le_0_l n)).
        rewrite length_beginning in Hcand.
        destruct Hcand as [E | []]. symmetry. exact E. }
      apply Hnot. intro c. cbv zeta.
      pose proof (Hbad (fst (Cantor.of_nat c)) (fst (Cantor.of_nat c) + S (snd (Cantor.of_nat c))) ltac:(lia)) as Hb.
      rewrite !Hid in Hb. exact Hb.
Qed.

Lemma bad_cands_list_common_bound : forall r cands (u : list nat) (l : list nat),
  (forall x, In x l -> ~ (forall K, bad_reach r cands K (u ++ [x]) = true)) ->
  ~ ~ (exists N, forall x, In x l -> bad_reach r cands N (u ++ [x]) = false).
Proof.
  intros r cands u l. induction l as [| x rest IH]; intros Hno Hk.
  - apply Hk. exists 0. intros x [].
  - apply IH; [ intros y Hy; apply Hno; right; exact Hy | ].
    intros [N HN].
    apply (Hno x (or_introl eq_refl)).
    intro K. destruct (bad_reach r cands K (u ++ [x])) eqn:EK; [ reflexivity | exfalso ].
    apply Hk. exists (K + N). intros y [<- | Hy].
    + destruct (bad_reach r cands (K + N) (u ++ [x])) eqn:E2; [ | reflexivity ].
      pose proof (bad_reach_mono r cands (K + N) K (u ++ [x]) ltac:(lia) E2). congruence.
    + destruct (bad_reach r cands (K + N) (u ++ [y])) eqn:E2; [ | reflexivity ].
      pose proof (bad_reach_mono r cands (K + N) N (u ++ [y]) ltac:(lia) E2).
      pose proof (HN y Hy). congruence.
Qed.

Lemma konig_bad_step : forall r cands (ok : list nat -> bool),
  (forall v, ok v = true <-> (forall K, bad_reach r cands K v = true)) ->
  forall u, ok u = true -> exists x, In x (cands u) /\ ok (u ++ [x]) = true.
Proof.
  intros r cands ok Hok u Hu.
  destruct (existsb (fun x => ok (u ++ [x])) (cands u)) eqn:E.
  - apply existsb_exists in E. exact E.
  - exfalso.
    assert (Hno : forall x, In x (cands u) -> ~ (forall K, bad_reach r cands K (u ++ [x]) = true)).
    { intros x Hx Hinf. apply Hok in Hinf.
      assert (Ex : existsb (fun y => ok (u ++ [y])) (cands u) = true).
      { apply existsb_exists. exists x. split; [ exact Hx | exact Hinf ]. }
      congruence. }
    apply (bad_cands_list_common_bound r cands u (cands u) Hno).
    intros [N HN].
    pose proof (proj1 (Hok u) Hu (S N)) as HSN. simpl in HSN.
    apply andb_true_iff in HSN. destruct HSN as [_ Hex].
    apply existsb_exists in Hex. destruct Hex as [x [Hx Hbr]].
    rewrite (HN x Hx) in Hbr. discriminate.
Qed.

Section BoundedBadBuild.
  Variable r : nat -> nat -> bool.
  Variable cands : list nat -> list nat.
  Variable ok : list nat -> bool.
  Hypothesis ok_spec : forall v, ok v = true <-> (forall K, bad_reach r cands K v = true).

  Definition pick_bad_cand (u : list nat) : nat :=
    match first_witness nat (fun x => ok (u ++ [x])) (cands u) with
    | Some x => x
    | None => 0
    end.

  Lemma pick_bad_cand_spec : forall u,
    ok u = true -> In (pick_bad_cand u) (cands u) /\ ok (u ++ [pick_bad_cand u]) = true.
  Proof.
    intros u Hu. unfold pick_bad_cand.
    destruct (first_witness nat (fun x => ok (u ++ [x])) (cands u)) as [x | ] eqn:E.
    - exact (first_witness_sound nat (fun y => ok (u ++ [y])) (cands u) x E).
    - exfalso.
      exact (first_witness_complete nat (fun y => ok (u ++ [y])) (cands u)
               (konig_bad_step r cands ok ok_spec u Hu) E).
  Qed.

  Fixpoint extend_prefix (u : list nat) (n : nat) : list nat :=
    match n with
    | O => u
    | S k => let v := extend_prefix u k in v ++ [pick_bad_cand v]
    end.

  Lemma extend_prefix_ok : forall u n, ok u = true -> ok (extend_prefix u n) = true.
  Proof.
    intros u n Hu. induction n as [| n IH]; simpl; [ exact Hu | ].
    exact (proj2 (pick_bad_cand_spec (extend_prefix u n) IH)).
  Qed.

  Definition built_bad_seq (u : list nat) (i : nat) : nat :=
    if i <? length u then nth i u 0 else pick_bad_cand (extend_prefix u (i - length u)).

  Lemma beginning_built_bad_le : forall u m,
    m <= length u -> beginning (built_bad_seq u) m = firstn m u.
  Proof.
    intros u m Hm.
    apply (nth_ext _ _ 0 0).
    - rewrite length_beginning, length_firstn. lia.
    - rewrite length_beginning. intros i Hi.
      rewrite beginning_nth by exact Hi.
      rewrite nth_firstn.
      destruct (Nat.ltb_spec i m); [ | lia ].
      unfold built_bad_seq.
      destruct (Nat.ltb_spec i (length u)); [ reflexivity | lia ].
  Qed.

  Lemma extend_prefix_is_beginning : forall u n,
    extend_prefix u n = beginning (built_bad_seq u) (length u + n).
  Proof.
    intros u n. induction n as [| n IH].
    - rewrite Nat.add_0_r, beginning_built_bad_le by lia.
      symmetry. apply firstn_all.
    - replace (length u + S n) with (S (length u + n)) by lia.
      rewrite beginning_S. simpl extend_prefix. rewrite <- IH.
      f_equal. unfold built_bad_seq.
      destruct (Nat.ltb_spec (length u + n) (length u)); [ lia | ].
      replace (length u + n - length u) with n by lia. reflexivity.
  Qed.

  Lemma ok_iff_goes_on_bad_cands : forall u, ok u = true <-> goes_on_bad_cands r cands u.
  Proof.
    intro u. split.
    - intro Hu. exists (built_bad_seq u).
      assert (Hbeg_u : beginning (built_bad_seq u) (length u) = u).
      { pose proof (extend_prefix_is_beginning u 0) as E0.
        rewrite Nat.add_0_r in E0. simpl in E0. symmetry. exact E0. }
      split; [ | split; [ exact Hbeg_u | ] ].
      + apply bad_iff_all_beginnings_bad. intro n.
        destruct (le_lt_dec n (length u)) as [Hle | Hgt].
        * pose proof (proj1 (ok_spec u) Hu 0) as H0. simpl in H0.
          rewrite andb_true_r in H0.
          apply prefix_is_bad_b_spec. rewrite length_beginning. intros i j Hij Hj.
          rewrite beginning_built_bad_le by exact Hle.
          rewrite !nth_firstn.
          destruct (Nat.ltb_spec i n); [ | lia ].
          destruct (Nat.ltb_spec j n); [ | lia ].
          exact (proj1 (prefix_is_bad_b_spec r u) H0 i j Hij ltac:(lia)).
        * replace n with (length u + (n - length u)) by lia.
          rewrite <- extend_prefix_is_beginning.
          pose proof (proj1 (ok_spec _) (extend_prefix_ok u (n - length u) Hu) 0) as H0.
          simpl in H0. rewrite andb_true_r in H0. exact H0.
      + intros n Hn.
        unfold built_bad_seq at 1.
        destruct (Nat.ltb_spec n (length u)); [ lia | ].
        replace n with (length u + (n - length u)) at 2 by lia.
        rewrite <- extend_prefix_is_beginning.
        exact (proj1 (pick_bad_cand_spec (extend_prefix u (n - length u))
                        (extend_prefix_ok u (n - length u) Hu))).
    - intro Hgo. apply ok_spec. intro K.
      exact (goes_on_bad_cands_reaches_all r cands K u Hgo).
  Qed.
End BoundedBadBuild.

Fixpoint code_list_body (l : list nat) : nat :=
  match l with
  | [] => 0
  | a :: rest => Cantor.to_nat (a, code_list_body rest)
  end.

Definition code_nat_list (l : list nat) : nat :=
  Cantor.to_nat (length l, code_list_body l).

Lemma read_list_code_body : forall l : list nat,
  read_list (length l) (code_list_body l) = l.
Proof.
  induction l as [| a rest IH]; [ reflexivity | ].
  cbn [length code_list_body read_list].
  rewrite Cantor.cancel_of_to. cbn [fst snd].
  rewrite IH. reflexivity.
Qed.

Lemma nats_of_code_nat_list : forall l : list nat,
  nats_of (code_nat_list l) = l.
Proof.
  intro l. unfold nats_of, code_nat_list.
  rewrite Cantor.cancel_of_to. cbn [fst snd].
  exact (read_list_code_body l).
Qed.

Lemma code_nat_list_inj : forall u v : list nat,
  code_nat_list u = code_nat_list v -> u = v.
Proof.
  intros u v H.
  rewrite <- (nats_of_code_nat_list u), <- (nats_of_code_nat_list v), H.
  reflexivity.
Qed.

Theorem finitely_branching_step_iff_WLPO :
  YesNoChoice ->
  ((forall r cands, quasi_order r ->
      forall u, goes_on_bad_cands r cands u \/ ~ goes_on_bad_cands r cands u) <-> WLPO).
Proof.
  intro AC. split.
  - intro H. apply deterministic_step_condition_iff_WLPO.
    intros r Hr. exact (H r (fun u => [length u]) Hr []).
  - intros wlpo r cands _ u.
    destruct (AC (fun c => forall K, bad_reach r cands K (nats_of c) = true)) as [t Ht].
    { intro c.
      destruct (wlpo (fun K => negb (bad_reach r cands K (nats_of c)))) as [Hall | Hnot].
      - left. intro K. specialize (Hall K). cbv beta in Hall.
        destruct (bad_reach r cands K (nats_of c)); [ reflexivity | discriminate ].
      - right. intro Hinf. apply Hnot. intro K. cbv beta.
        rewrite (Hinf K). reflexivity. }
    pose (ok := fun v : list nat => t (code_nat_list v)).
    assert (Hok : forall v, ok v = true <-> (forall K, bad_reach r cands K v = true)).
    { intro v. unfold ok. rewrite (Ht (code_nat_list v)), nats_of_code_nat_list. reflexivity. }
    destruct (ok u) eqn:Eu.
    + left. exact (proj1 (ok_iff_goes_on_bad_cands r cands ok Hok u) Eu).
    + right. intro Hgo.
      pose proof (proj2 (ok_iff_goes_on_bad_cands r cands ok Hok u) Hgo).
      congruence.
Qed.

(* ===================================================================== *)
(** ** 2. Unbounded N-branching quasi-orders: climbing past WLPO         *)
(* ===================================================================== *)

Definition StepDecided : Prop :=
  forall r : nat -> nat -> bool, quasi_order r ->
    forall u : list nat, goes_on_bad r u \/ ~ goes_on_bad r u.

Definition EmptyStepDecided : Prop :=
  forall r : nat -> nat -> bool, quasi_order r ->
    goes_on_bad r [] \/ ~ goes_on_bad r [].

Lemma step_decided_implies_empty : StepDecided -> EmptyStepDecided.
Proof. intros H r Hr. exact (H r Hr []). Qed.

(** --- Climb 1: EmptyStepDecided -> LPO (rung 1) via omega^2 descent --- *)

Definition col_lex_qo (g : nat -> bool) (x y : nat) : bool :=
  let px := Cantor.of_nat x in
  let py := Cantor.of_nat y in
  Nat.eqb x y ||
  (fst px <? fst py) ||
  ((fst px =? fst py) && negb (g (fst px)) && (snd px <=? snd py)).

Lemma col_lex_is_quasi_order : forall g : nat -> bool, quasi_order (col_lex_qo g).
Proof.
  intro g. split.
  - intro a. unfold col_lex_qo. rewrite Nat.eqb_refl. reflexivity.
  - intros a b c Hab Hbc.
    destruct (Nat.eq_dec a b) as [-> | Hab_ne]; [ exact Hbc | ].
    destruct (Nat.eq_dec b c) as [-> | Hbc_ne]; [ exact Hab | ].
    destruct (Nat.eq_dec a c) as [-> | Hac_ne].
    { unfold col_lex_qo. rewrite Nat.eqb_refl. reflexivity. }
    unfold col_lex_qo in *.
    apply Nat.eqb_neq in Hab_ne. apply Nat.eqb_neq in Hbc_ne. apply Nat.eqb_neq in Hac_ne.
    rewrite Hab_ne in Hab. rewrite Hbc_ne in Hbc. rewrite Hac_ne.
    cbn [orb] in *.
    set (na := fst (Cantor.of_nat a)) in *.
    set (ka := snd (Cantor.of_nat a)) in *.
    set (nb := fst (Cantor.of_nat b)) in *.
    set (kb := snd (Cantor.of_nat b)) in *.
    set (nc := fst (Cantor.of_nat c)) in *.
    set (kc := snd (Cantor.of_nat c)) in *.
    apply orb_true_iff in Hab, Hbc. apply orb_true_iff.
    destruct Hab as [Hlt1 | Heq1].
    + apply Nat.ltb_lt in Hlt1.
      destruct Hbc as [Hlt2 | Heq2].
      * apply Nat.ltb_lt in Hlt2. left. apply Nat.ltb_lt. lia.
      * apply andb_true_iff in Heq2. destruct Heq2 as [Heq2 _].
        apply andb_true_iff in Heq2. destruct Heq2 as [Heq2 _].
        apply Nat.eqb_eq in Heq2. left. apply Nat.ltb_lt. lia.
    + apply andb_true_iff in Heq1. destruct Heq1 as [Heq1 Hk1].
      apply andb_true_iff in Heq1. destruct Heq1 as [Hnab Hg1].
      apply Nat.eqb_eq in Hnab. apply Nat.leb_le in Hk1.
      destruct Hbc as [Hlt2 | Heq2].
      * apply Nat.ltb_lt in Hlt2. left. apply Nat.ltb_lt. lia.
      * apply andb_true_iff in Heq2. destruct Heq2 as [Heq2 Hk2].
        apply andb_true_iff in Heq2. destruct Heq2 as [Hnbc _].
        apply Nat.eqb_eq in Hnbc. apply Nat.leb_le in Hk2.
        right. apply andb_true_iff. split; [ apply andb_true_iff; split | ].
        -- apply Nat.eqb_eq. lia.
        -- exact Hg1.
        -- apply Nat.leb_le. lia.
Qed.

Lemma col_lex_no_bad_when_silent : forall (g : nat -> bool) (c : nat),
  (forall m, m <= c -> g m = false) ->
  forall (k : nat) (f : nat -> nat),
    fst (Cantor.of_nat (f 0)) = c ->
    snd (Cantor.of_nat (f 0)) = k ->
    ~ bad (col_lex_qo g) f.
Proof.
  intros g c.
  induction c as [c IHc] using lt_wf_ind.
  intros Hsil k.
  induction k as [k IHk] using lt_wf_ind.
  intros f Hc0 Hk0 Hbad.
  pose proof (Hbad 0 1 ltac:(lia)) as H01.
  unfold col_lex_qo in H01.
  rewrite Hc0, Hk0 in H01.
  set (c1 := fst (Cantor.of_nat (f 1))) in *.
  set (k1 := snd (Cantor.of_nat (f 1))) in *.
  apply orb_false_iff in H01. destruct H01 as [H01 Hsame].
  apply orb_false_iff in H01. destruct H01 as [_ Hnlt].
  apply Nat.ltb_ge in Hnlt.
  assert (Htail : bad (col_lex_qo g) (fun i => f (S i))).
  { intros i j Hij. apply Hbad. lia. }
  destruct (Nat.eq_dec c1 c) as [Ec1 | Hne].
  - rewrite Ec1, Nat.eqb_refl, (Hsil c (Nat.le_refl c)) in Hsame.
    simpl in Hsame. apply Nat.leb_gt in Hsame.
    exact (IHk k1 Hsame (fun i => f (S i)) Ec1 eq_refl Htail).
  - assert (Hclt : c1 < c) by lia.
    exact (IHc c1 Hclt (fun m Hm => Hsil m ltac:(lia)) k1 (fun i => f (S i)) eq_refl eq_refl Htail).
Qed.

Lemma cantor_to_nat_inj : forall p q : nat * nat,
  Cantor.to_nat p = Cantor.to_nat q -> p = q.
Proof.
  intros p q H.
  apply (f_equal Cantor.of_nat) in H.
  rewrite !Cantor.cancel_of_to in H. exact H.
Qed.

Lemma col_lex_goes_on_bad_iff_fires : forall g : nat -> bool,
  goes_on_bad (col_lex_qo g) [] <-> (exists n : nat, g n = true).
Proof.
  intro g. split.
  - intros [f [Hbad _]].
    set (c0 := fst (Cantor.of_nat (f 0))).
    destruct (finite_search g (S c0)) as [[n [_ Hgn]] | Hsil].
    + exists n. exact Hgn.
    + exfalso.
      exact (col_lex_no_bad_when_silent g c0 (fun m Hm => Hsil m ltac:(lia))
               (snd (Cantor.of_nat (f 0))) f eq_refl eq_refl Hbad).
  - intros [n Hgn].
    exists (fun i => Cantor.to_nat (n, i)).
    split; [ | reflexivity ].
    intros i j Hij. unfold col_lex_qo.
    rewrite !Cantor.cancel_of_to. cbn [fst snd negb andb].
    rewrite Nat.ltb_irrefl, Nat.eqb_refl, Hgn. cbn [negb andb].
    rewrite !orb_false_r. apply Nat.eqb_neq.
    intro Heq. apply cantor_to_nat_inj in Heq. injection Heq as Eij. lia.
Qed.

(** ★ EmptyStepDecided (and hence StepDecided) implies LPO = rung 1 (0 axioms)! *)
Theorem empty_step_gives_LPO : EmptyStepDecided -> LPO.
Proof.
  intros H g.
  destruct (H (col_lex_qo g) (col_lex_is_quasi_order g)) as [Hgo | Hno].
  - left. exact (proj1 (col_lex_goes_on_bad_iff_fires g) Hgo).
  - right. intro n. destruct (g n) eqn:E; [ exfalso | reflexivity ].
    apply Hno, col_lex_goes_on_bad_iff_fires. exists n. exact E.
Qed.

Corollary step_condition_gives_LPO : StepDecided -> LPO.
Proof.
  intro H. exact (empty_step_gives_LPO (step_decided_implies_empty H)).
Qed.

(** --- Climb 2: EmptyStepDecided -> LPO_omega (rung 2) via threshold-firing order --- *)

Definition fired_window (c : nat -> bool) (T len : nat) : bool :=
  existsb c (seq T (S len)).

Lemma fired_window_spec : forall c T len,
  fired_window c T len = true <-> (exists t : nat, T <= t /\ t <= T + len /\ c t = true).
Proof.
  intros c T len. unfold fired_window. rewrite existsb_exists. split.
  - intros [t [Hin Hct]]. apply in_seq in Hin.
    exists t. split; [ lia | split; [ lia | exact Hct ] ].
  - intros [t [H1 [H2 Hct]]]. exists t.
    split; [ apply in_seq; lia | exact Hct ].
Qed.

Lemma fired_window_mono : forall c T m1 m2,
  m1 <= m2 -> fired_window c T m1 = true -> fired_window c T m2 = true.
Proof.
  intros c T m1 m2 Hle H.
  apply fired_window_spec in H. destruct H as [t [H1 [H2 Hct]]].
  apply fired_window_spec. exists t. split; [ exact H1 | split; [ lia | exact Hct ] ].
Qed.

Definition thresh_fire_qo (c : nat -> bool) (x y : nat) : bool :=
  let px := Cantor.of_nat x in
  let py := Cantor.of_nat y in
  Nat.eqb x y ||
  (fst px <? fst py) ||
  ((fst px =? fst py) && fired_window c (fst px) (Nat.min (snd px) (snd py))).

Lemma thresh_fire_is_quasi_order : forall c : nat -> bool, quasi_order (thresh_fire_qo c).
Proof.
  intro c. split.
  - intro a. unfold thresh_fire_qo. rewrite Nat.eqb_refl. reflexivity.
  - intros a b d Hab Hbd.
    destruct (Nat.eq_dec a b) as [-> | Hab_ne]; [ exact Hbd | ].
    destruct (Nat.eq_dec b d) as [-> | Hbd_ne]; [ exact Hab | ].
    destruct (Nat.eq_dec a d) as [-> | Had_ne].
    { unfold thresh_fire_qo. rewrite Nat.eqb_refl. reflexivity. }
    unfold thresh_fire_qo in *.
    apply Nat.eqb_neq in Hab_ne. apply Nat.eqb_neq in Hbd_ne. apply Nat.eqb_neq in Had_ne.
    rewrite Hab_ne in Hab. rewrite Hbd_ne in Hbd. rewrite Had_ne.
    cbn [orb] in *.
    set (Ta := fst (Cantor.of_nat a)) in *.
    set (ka := snd (Cantor.of_nat a)) in *.
    set (Tb := fst (Cantor.of_nat b)) in *.
    set (kb := snd (Cantor.of_nat b)) in *.
    set (Td := fst (Cantor.of_nat d)) in *.
    set (kd := snd (Cantor.of_nat d)) in *.
    apply orb_true_iff in Hab, Hbd. apply orb_true_iff.
    destruct Hab as [Hlt1 | Heq1].
    + apply Nat.ltb_lt in Hlt1.
      destruct Hbd as [Hlt2 | Heq2].
      * apply Nat.ltb_lt in Hlt2. left. apply Nat.ltb_lt. lia.
      * apply andb_true_iff in Heq2. destruct Heq2 as [Heq2 _].
        apply Nat.eqb_eq in Heq2. left. apply Nat.ltb_lt. lia.
    + apply andb_true_iff in Heq1. destruct Heq1 as [Hnab Hfw1].
      apply Nat.eqb_eq in Hnab.
      destruct Hbd as [Hlt2 | Heq2].
      * apply Nat.ltb_lt in Hlt2. left. apply Nat.ltb_lt. lia.
      * apply andb_true_iff in Heq2. destruct Heq2 as [Hnbd Hfw2].
        apply Nat.eqb_eq in Hnbd.
        right. apply andb_true_iff. split; [ apply Nat.eqb_eq; lia | ].
        destruct (le_lt_dec ka kd) as [Hle | Hgt].
        -- apply (fired_window_mono c Ta (Nat.min ka kb)); [ lia | exact Hfw1 ].
        -- rewrite Hnab. apply (fired_window_mono c Tb (Nat.min kb kd)); [ lia | exact Hfw2 ].
Qed.

Lemma thresh_fire_bad_gives_silence : forall (c : nat -> bool) (f : nat -> nat),
  bad (thresh_fire_qo c) f ->
  forall t : nat, fst (Cantor.of_nat (f 0)) <= t -> c t = false.
Proof.
  intros c f Hbad t Ht.
  destruct (c t) eqn:Ect; [ exfalso | reflexivity ].
  set (T0 := fst (Cantor.of_nat (f 0))) in *.
  assert (Hcol : forall i : nat, fst (Cantor.of_nat (f i)) <= T0).
  { intro i. destruct i as [| i']; [ lia | ].
    pose proof (Hbad 0 (S i') ltac:(lia)) as H0i.
    unfold thresh_fire_qo in H0i.
    apply orb_false_iff in H0i. destruct H0i as [H0i _].
    apply orb_false_iff in H0i. destruct H0i as [_ Hnlt].
    apply Nat.ltb_ge in Hnlt. exact Hnlt. }
  set (W := S t).
  set (B := (S T0) * W).
  pose (bucket := fun i : nat =>
    fst (Cantor.of_nat (f i)) * W + Nat.min (snd (Cantor.of_nat (f i))) t).
  destruct (pigeonhole_via_L5 (S B) B bucket) as [i [j [Hij [_ Ebuck]]]].
  - intros i _. unfold bucket, B, W.
    pose proof (Hcol i).
    assert (Nat.min (snd (Cantor.of_nat (f i))) t < S t) by lia.
    nia.
  - unfold B, W. nia.
  - unfold bucket in Ebuck.
    set (Ti := fst (Cantor.of_nat (f i))) in *.
    set (ki := snd (Cantor.of_nat (f i))) in *.
    set (Tj := fst (Cantor.of_nat (f j))) in *.
    set (kj := snd (Cantor.of_nat (f j))) in *.
    assert (Hr1 : Nat.min ki t < W) by (unfold W; lia).
    assert (Hr2 : Nat.min kj t < W) by (unfold W; lia).
    assert (HTeq : Ti = Tj) by nia.
    assert (Hreq : Nat.min ki t = Nat.min kj t) by nia.
    pose proof (Hbad i j Hij) as Hbij.
    unfold thresh_fire_qo in Hbij.
    destruct (le_lt_dec t ki) as [Hbig | Hsmall].
    + assert (Hmin_ge : t <= Nat.min ki kj) by lia.
      assert (Hfw : fired_window c Ti (Nat.min ki kj) = true).
      { apply fired_window_spec. exists t.
        pose proof (Hcol i).
        split; [ lia | split; [ lia | exact Ect ] ]. }
      change (fst (Cantor.of_nat (f i))) with Ti in Hbij.
      change (snd (Cantor.of_nat (f i))) with ki in Hbij.
      change (fst (Cantor.of_nat (f j))) with Tj in Hbij.
      change (snd (Cantor.of_nat (f j))) with kj in Hbij.
      rewrite <- HTeq, Nat.eqb_refl, Hfw, orb_true_r in Hbij.
      discriminate.
    + assert (Hk_eq : ki = kj) by lia.
      assert (Hpair : Cantor.of_nat (f i) = Cantor.of_nat (f j)).
      { unfold Ti, Tj in HTeq. unfold ki, kj in Hk_eq.
        destruct (Cantor.of_nat (f i)) as [a1 b1], (Cantor.of_nat (f j)) as [a2 b2].
        cbn [fst snd] in HTeq, Hk_eq. subst. reflexivity. }
      assert (Hfeq : f i = f j).
      { rewrite <- (Cantor.cancel_to_of (f i)), <- (Cantor.cancel_to_of (f j)), Hpair.
        reflexivity. }
      rewrite Hfeq, Nat.eqb_refl in Hbij.
      discriminate.
Qed.

Lemma thresh_fire_silence_gives_bad : forall (c : nat -> bool) (T : nat),
  (forall t : nat, T <= t -> c t = false) ->
  goes_on_bad (thresh_fire_qo c) [].
Proof.
  intros c T Hsil.
  exists (fun i => Cantor.to_nat (T, i)).
  split; [ | reflexivity ].
  intros i j Hij. unfold thresh_fire_qo.
  rewrite !Cantor.cancel_of_to. cbn [fst snd].
  rewrite Nat.ltb_irrefl, Nat.eqb_refl. cbn [andb].
  assert (Hne : Nat.eqb (Cantor.to_nat (T, i)) (Cantor.to_nat (T, j)) = false).
  { apply Nat.eqb_neq. intro Heq. apply cantor_to_nat_inj in Heq.
    injection Heq as Eij. lia. }
  rewrite Hne. cbn [orb].
  destruct (fired_window c T (Nat.min i j)) eqn:Efw; [ | reflexivity ].
  apply fired_window_spec in Efw. destruct Efw as [t [Hle [_ Hct]]].
  rewrite (Hsil t Hle) in Hct. discriminate.
Qed.

(** EmptyStepDecided decides whether any boolean stream eventually stops or fires forever! *)
Theorem empty_step_decides_stream_tail :
  EmptyStepDecided ->
  forall c : nat -> bool,
    (exists T : nat, forall t : nat, T <= t -> c t = false) \/
    (forall T : nat, exists t : nat, T <= t /\ c t = true).
Proof.
  intros Hstep c.
  pose proof (lpo_mp (empty_step_gives_LPO Hstep)) as Hmp.
  destruct (Hstep (thresh_fire_qo c) (thresh_fire_is_quasi_order c)) as [[f [Hbad _]] | Hno].
  - left. exists (fst (Cantor.of_nat (f 0))).
    exact (thresh_fire_bad_gives_silence c f Hbad).
  - right. intro T.
    assert (Hnot_sil : ~ (forall d : nat, c (T + d) = false)).
    { intro Hsil. apply Hno. apply (thresh_fire_silence_gives_bad c T).
      intros t Ht. replace t with (T + (t - T)) by lia. apply Hsil. }
    destruct (Hmp (fun d => c (T + d)) Hnot_sil) as [d Hd].
    exists (T + d). split; [ lia | exact Hd ].
Qed.

(** ★ EmptyStepDecided (and hence StepDecided) implies rung 2 and LPO_omega (0 axioms, NO YesNoChoice)! *)
Theorem empty_step_gives_rung_2 : EmptyStepDecided -> rung 2.
Proof.
  intros Hstep g.
  pose (a := fun N k : nat => g [k; N]).
  destruct (empty_step_decides_stream_tail Hstep (changes a)) as [[T HT] | Hinf].
  - left. exists (fst (walk a T)). intros [k Hk]. apply Hk. cbn [wins].
    exact (the_last_candidate_stands a T HT k).
  - right. intros [N HN]. apply HN.
    destruct (every_candidate_comes a Hinf N) as [_ [k Hk]].
    exists k. cbn [wins]. unfold a in Hk. rewrite Hk. discriminate.
Qed.

Theorem empty_step_gives_LPO_omega : EmptyStepDecided -> LPO_omega.
Proof.
  intro Hstep. exact (proj1 depth_2_is_LPO_omega (empty_step_gives_rung_2 Hstep)).
Qed.

Corollary step_condition_gives_LPO_omega : StepDecided -> LPO_omega.
Proof.
  intro Hstep. exact (empty_step_gives_LPO_omega (step_decided_implies_empty Hstep)).
Qed.

(** --- Climb 3: EmptyStepDecided -> rung 3 (Sigma^0_3 omniscience) --- *)

Section HitWalk.
  Variable b : nat -> nat -> bool.

  Fixpoint hit_walk (t : nat) : nat * nat :=
    match t with
    | O => (0, 0)
    | S s =>
        let p := hit_walk s in
        if b (fst p) (snd p) then (S (fst p), 0) else (fst p, S (snd p))
    end.

  Definition hit_fires (t : nat) : bool := b (fst (hit_walk t)) (snd (hit_walk t)).

  Lemma hit_step_yes : forall t, hit_fires t = true -> hit_walk (S t) = (S (fst (hit_walk t)), 0).
  Proof.
    intros t H. unfold hit_fires in H. cbn [hit_walk]. cbv zeta.
    rewrite H. reflexivity.
  Qed.

  Lemma hit_step_no : forall t, hit_fires t = false -> hit_walk (S t) = (fst (hit_walk t), S (snd (hit_walk t))).
  Proof.
    intros t H. unfold hit_fires in H. cbn [hit_walk]. cbv zeta.
    rewrite H. reflexivity.
  Qed.

  Lemma hit_failed_below : forall t j, j < snd (hit_walk t) -> b (fst (hit_walk t)) j = false.
  Proof.
    induction t as [| t IH]; intros j Hj; [ simpl in Hj; lia | ].
    destruct (hit_fires t) eqn:E.
    - rewrite (hit_step_yes t E) in Hj. simpl in Hj. lia.
    - rewrite (hit_step_no t E) in Hj |- *. cbn [fst snd] in *.
      destruct (Nat.eq_dec j (snd (hit_walk t))) as [-> | Hne]; [ exact E | apply IH; lia ].
  Qed.

  Lemma hit_advances_on_firing : forall m t,
    hit_fires (t + m) = true ->
    (exists z, b (fst (hit_walk t)) z = true) /\ exists s, hit_walk s = (S (fst (hit_walk t)), 0).
  Proof.
    induction m as [| m IH]; intros t H.
    - rewrite Nat.add_0_r in H. split.
      + exists (snd (hit_walk t)). exact H.
      + exists (S t). exact (hit_step_yes t H).
    - destruct (hit_fires t) eqn:E.
      + split; [ exists (snd (hit_walk t)); exact E | exists (S t); exact (hit_step_yes t E) ].
      + specialize (IH (S t)). rewrite Nat.add_succ_comm in IH. specialize (IH H).
        rewrite (hit_step_no t E) in IH. cbn [fst] in IH. exact IH.
  Qed.

  Lemma infinitely_many_hits_give_all_y :
    (forall T, exists t, T <= t /\ hit_fires t = true) ->
    forall y, exists z, b y z = true.
  Proof.
    intro Hinf.
    assert (Step : forall y, (exists t, hit_walk t = (y, 0)) ->
      (exists z, b y z = true) /\ (exists s, hit_walk s = (S y, 0))).
    { intros y [t Ht]. destruct (Hinf t) as [u [Hu Hc]].
      destruct (hit_advances_on_firing (u - t) t) as [H1 H2].
      { replace (t + (u - t)) with u by lia. exact Hc. }
      rewrite Ht in H1, H2. split; assumption. }
    assert (Reach : forall y, exists t, hit_walk t = (y, 0)).
    { induction y as [| y IH]; [ exists 0; reflexivity | exact (proj2 (Step y IH)) ]. }
    intro y. exact (proj1 (Step y (Reach y))).
  Qed.

  Lemma hit_wait_reaches_least : forall k t z,
    snd (hit_walk t) + k = z ->
    (forall j, j < z -> b (fst (hit_walk t)) j = false) ->
    hit_walk (t + k) = (fst (hit_walk t), z).
  Proof.
    induction k as [| k IH]; intros t z Hz Hno.
    - rewrite !Nat.add_0_r in *. destruct (hit_walk t); cbn in *; subst; reflexivity.
    - assert (Hf : hit_fires t = false).
      { unfold hit_fires. apply Hno. lia. }
      assert (Ef : fst (hit_walk t) = fst (hit_walk (S t))).
      { rewrite (hit_step_no t Hf). reflexivity. }
      replace (t + S k) with (S t + k) by lia.
      rewrite Ef.
      apply IH.
      + rewrite (hit_step_no t Hf). cbn [snd]. lia.
      + rewrite <- Ef. exact Hno.
  Qed.

  Lemma all_y_give_infinitely_many_hits :
    (forall y, exists z, b y z = true) ->
    forall T, exists t, T <= t /\ hit_fires t = true.
  Proof.
    intros Hall T.
    set (y := fst (hit_walk T)).
    destruct (nat_least (b y) (Hall y)) as [z [Hz Hleast]].
    assert (Hle : snd (hit_walk T) <= z).
    { destruct (le_lt_dec (snd (hit_walk T)) z) as [H | Hlt]; [ exact H | exfalso ].
      pose proof (hit_failed_below T z Hlt) as Hf. fold y in Hf. congruence. }
    exists (T + (z - snd (hit_walk T))).
    split; [ lia | ].
    unfold hit_fires.
    rewrite (hit_wait_reaches_least (z - snd (hit_walk T)) T z ltac:(lia) Hleast).
    cbn [fst snd]. exact Hz.
  Qed.
End HitWalk.

Definition no_hit_between (c : nat -> bool) (m1 m2 : nat) : bool :=
  forallb (fun t => negb (c t)) (seq m1 (m2 - m1)).

Lemma no_hit_between_spec : forall c m1 m2,
  no_hit_between c m1 m2 = true <-> (forall t, m1 <= t -> t < m2 -> c t = false).
Proof.
  intros c m1 m2. unfold no_hit_between. rewrite forallb_forall. split.
  - intros H t H1 H2.
    specialize (H t ltac:(apply in_seq; lia)).
    apply negb_true_iff in H. exact H.
  - intros H t Hin. apply in_seq in Hin.
    apply negb_true_iff. apply H; lia.
Qed.

Lemma no_hit_between_trans : forall c a b d,
  no_hit_between c a b = true ->
  no_hit_between c b d = true ->
  no_hit_between c a d = true.
Proof.
  intros c a b d H1 H2.
  pose proof (proj1 (no_hit_between_spec c a b) H1) as H1'.
  pose proof (proj1 (no_hit_between_spec c b d) H2) as H2'.
  apply no_hit_between_spec. intros t Hat Htd.
  destruct (Nat.lt_ge_cases t b) as [Htb | Hbt].
  - exact (H1' t Hat Htb).
  - exact (H2' t Hbt Htd).
Qed.

Definition col_no_hit_qo (g : list nat -> bool) (u v : nat) : bool :=
  let pu := Cantor.of_nat u in
  let pv := Cantor.of_nat v in
  (fst pu <? fst pv) ||
  ((fst pu =? fst pv) &&
   no_hit_between (hit_fires (fun y z => negb (g [z; y; fst pu]))) (snd pu) (snd pv)).

Lemma col_no_hit_is_quasi_order : forall g : list nat -> bool,
  quasi_order (col_no_hit_qo g).
Proof.
  intro g. split.
  - intro a. unfold col_no_hit_qo.
    rewrite Nat.eqb_refl. apply orb_true_iff. right. cbn [andb].
    apply no_hit_between_spec. intros t H1 H2. lia.
  - intros a b d Hab Hbd. unfold col_no_hit_qo in *.
    set (xa := fst (Cantor.of_nat a)) in *.
    set (ma := snd (Cantor.of_nat a)) in *.
    set (xb := fst (Cantor.of_nat b)) in *.
    set (mb := snd (Cantor.of_nat b)) in *.
    set (xd := fst (Cantor.of_nat d)) in *.
    set (md := snd (Cantor.of_nat d)) in *.
    apply orb_true_iff in Hab, Hbd. apply orb_true_iff.
    destruct Hab as [Hlt1 | Heq1].
    + apply Nat.ltb_lt in Hlt1.
      destruct Hbd as [Hlt2 | Heq2].
      * apply Nat.ltb_lt in Hlt2. left. apply Nat.ltb_lt. lia.
      * apply andb_true_iff in Heq2. destruct Heq2 as [Heq2 _].
        apply Nat.eqb_eq in Heq2. left. apply Nat.ltb_lt. lia.
    + apply andb_true_iff in Heq1. destruct Heq1 as [Hxab Hnh1].
      apply Nat.eqb_eq in Hxab.
      destruct Hbd as [Hlt2 | Heq2].
      * apply Nat.ltb_lt in Hlt2. left. apply Nat.ltb_lt. lia.
      * apply andb_true_iff in Heq2. destruct Heq2 as [Hxbd Hnh2].
        apply Nat.eqb_eq in Hxbd.
        right. apply andb_true_iff. split; [ apply Nat.eqb_eq; lia | ].
        rewrite <- Hxab in Hnh2.
        exact (no_hit_between_trans _ ma mb md Hnh1 Hnh2).
Qed.

Lemma finite_columns_inf_or_uniform_stop :
  EmptyStepDecided ->
  forall (h : nat -> nat -> bool) (K : nat),
    (exists x, x < K /\ forall T, exists t, T <= t /\ h x t = true) \/
    (exists Tall, forall x t, x < K -> Tall <= t -> h x t = false).
Proof.
  intros Hstep h K. induction K as [| K IH].
  - right. exists 0. intros x t Hx _. lia.
  - destruct IH as [[x [Hx Hinf]] | [T1 HT1]].
    + left. exists x. split; [ lia | exact Hinf ].
    + destruct (empty_step_decides_stream_tail Hstep (h K)) as [[T2 HT2] | HinfK].
      * right. exists (Nat.max T1 T2). intros x t Hx Ht.
        destruct (Nat.eq_dec x K) as [-> | Hne].
        -- apply HT2. lia.
        -- apply HT1; lia.
      * left. exists K. split; [ lia | exact HinfK ].
Qed.

(** ★ EmptyStepDecided (and hence StepDecided) implies rung 3 (0 axioms, NO YesNoChoice)! *)
Theorem empty_step_gives_rung_3 : EmptyStepDecided -> rung 3.
Proof.
  intros Hstep g.
  pose proof (empty_step_gives_LPO Hstep) as Hlpo.
  destruct (Hstep (col_no_hit_qo g) (col_no_hit_is_quasi_order g)) as [[f [Hbad _]] | Hno].
  - set (x0 := fst (Cantor.of_nat (f 0))).
    destruct (finite_columns_inf_or_uniform_stop Hstep
                (fun x => hit_fires (fun y z => negb (g [z; y; x]))) (S x0))
      as [[x [Hx Hinf]] | [Tall HTall]].
    + left. exists x. intros [y Hy]. apply Hy.
      destruct (infinitely_many_hits_give_all_y (fun y0 z0 => negb (g [z0; y0; x])) Hinf y) as [z Hz].
      exists z. cbn [wins]. apply negb_true_iff in Hz. rewrite Hz. discriminate.
    + exfalso.
      assert (Hcol : forall i : nat, fst (Cantor.of_nat (f i)) <= x0).
      { intro i. destruct i as [| i']; [ lia | ].
        pose proof (Hbad 0 (S i') ltac:(lia)) as H0i.
        unfold col_no_hit_qo in H0i.
        apply orb_false_iff in H0i. destruct H0i as [Hnlt _].
        apply Nat.ltb_ge in Hnlt. exact Hnlt. }
      set (W := S Tall).
      set (B := (S x0) * W).
      pose (bucket := fun i : nat =>
        fst (Cantor.of_nat (f i)) * W + Nat.min (snd (Cantor.of_nat (f i))) Tall).
      destruct (pigeonhole_via_L5 (S B) B bucket) as [i [j [Hij [_ Ebuck]]]].
      * intros i _. unfold bucket, B, W.
        pose proof (Hcol i).
        assert (Nat.min (snd (Cantor.of_nat (f i))) Tall < S Tall) by lia.
        nia.
      * unfold B, W. nia.
      * unfold bucket in Ebuck.
        set (xi := fst (Cantor.of_nat (f i))) in *.
        set (mi := snd (Cantor.of_nat (f i))) in *.
        set (xj := fst (Cantor.of_nat (f j))) in *.
        set (mj := snd (Cantor.of_nat (f j))) in *.
        assert (Nat.min mi Tall < W) by (unfold W; lia).
        assert (Nat.min mj Tall < W) by (unfold W; lia).
        assert (Hxeq : xi = xj) by nia.
        assert (Hmeq : Nat.min mi Tall = Nat.min mj Tall) by nia.
        pose proof (Hbad i j Hij) as Hbij.
        unfold col_no_hit_qo in Hbij.
        change (fst (Cantor.of_nat (f i))) with xi in Hbij.
        change (snd (Cantor.of_nat (f i))) with mi in Hbij.
        change (fst (Cantor.of_nat (f j))) with xj in Hbij.
        change (snd (Cantor.of_nat (f j))) with mj in Hbij.
        assert (Hnh : no_hit_between (hit_fires (fun y z => negb (g [z; y; xi]))) mi mj = true).
        { apply no_hit_between_spec. intros t Hmt Htm.
          destruct (le_lt_dec Tall mi) as [Hge | Hlt].
          - apply HTall; [ pose proof (Hcol i); lia | lia ].
          - assert (mi = mj) by lia. lia. }
        rewrite <- Hxeq, Nat.eqb_refl, Hnh, orb_true_r in Hbij.
        discriminate.
  - right. intros [x Hnw2].
    assert (Hall_y : forall y : nat, exists z : nat, negb (g [z; y; x]) = true).
    { intro y.
      destruct (Hlpo (fun z => negb (g [z; y; x]))) as [Hex | Hsil]; [ exact Hex | exfalso ].
      apply Hnw2. exists y. intros [z Hz]. apply Hz. cbn [wins].
      specialize (Hsil z). cbv beta in Hsil.
      destruct (g [z; y; x]); [ reflexivity | discriminate ]. }
    pose proof (all_y_give_infinitely_many_hits (fun y z => negb (g [z; y; x])) Hall_y) as Hinf.
    pose (Rstep := fun m m' : nat =>
      (m <? m') && negb (no_hit_between (hit_fires (fun y z => negb (g [z; y; x]))) m m')).
    assert (Htot : forall m : nat, exists m' : nat, Rstep m m' = true).
    { intro m. destruct (Hinf m) as [t [Hmt Hht]].
      exists (S t). unfold Rstep. apply andb_true_iff. split; [ apply Nat.ltb_lt; lia | ].
      apply negb_true_iff.
      destruct (no_hit_between (hit_fires (fun y z => negb (g [z; y; x]))) m (S t)) eqn:E; [ | reflexivity ].
      pose proof (proj1 (no_hit_between_spec _ m (S t)) E t Hmt ltac:(lia)).
      congruence. }
    pose (mseq := dc_chain Rstep Htot 0).
    assert (Hstep_ok : forall k : nat, Rstep (mseq k) (mseq (S k)) = true).
    { intro k. apply dc_chain_step. }
    assert (Hm_inc : forall i j : nat, i < j -> mseq i < mseq j).
    { intros i j Hij. induction Hij as [| j Hij IH].
      - pose proof (Hstep_ok i) as Hk. unfold Rstep in Hk.
        apply andb_true_iff in Hk. destruct Hk as [Hk _]. apply Nat.ltb_lt in Hk. exact Hk.
      - pose proof (Hstep_ok j) as Hk. unfold Rstep in Hk.
        apply andb_true_iff in Hk. destruct Hk as [Hk _]. apply Nat.ltb_lt in Hk. lia. }
    apply Hno.
    exists (fun i => Cantor.to_nat (x, mseq i)).
    split; [ | reflexivity ].
    intros i j Hij. unfold col_no_hit_qo.
    rewrite !Cantor.cancel_of_to. cbn [fst snd].
    rewrite Nat.ltb_irrefl, Nat.eqb_refl. cbn [orb andb].
    pose proof (Hstep_ok i) as Hsi. unfold Rstep in Hsi.
    apply andb_true_iff in Hsi. destruct Hsi as [_ Hnh_false].
    apply negb_true_iff in Hnh_false.
    destruct (no_hit_between (hit_fires (fun y z => negb (g [z; y; x]))) (mseq i) (mseq j)) eqn:Eij;
      [ exfalso | reflexivity ].
    pose proof (proj1 (no_hit_between_spec _ (mseq i) (mseq j)) Eij) as Eij'.
    assert (Hsub : no_hit_between (hit_fires (fun y z => negb (g [z; y; x]))) (mseq i) (mseq (S i)) = true).
    { apply no_hit_between_spec. intros t H1 H2.
      assert (S i <= j) by lia.
      assert (mseq (S i) <= mseq j).
      { destruct (Nat.eq_dec (S i) j) as [-> | Hne]; [ lia | pose proof (Hm_inc (S i) j ltac:(lia)); lia ]. }
      apply Eij'; lia. }
    congruence.
Qed.

Corollary step_condition_gives_rung_3 : StepDecided -> rung 3.
Proof.
  intro H. exact (empty_step_gives_rung_3 (step_decided_implies_empty H)).
Qed.

(* ===================================================================== *)
(** ** 3. Kleene-Brouwer linear order & YesNoChoice ladder collapse      *)
(* ===================================================================== *)

Fixpoint kb_le (u v : list nat) : bool :=
  match u, v with
  | _, [] => true
  | [], _ :: _ => false
  | a :: u', b :: v' =>
      if a <? b then true
      else if b <? a then false
      else kb_le u' v'
  end.

Lemma kb_le_refl : forall u : list nat, kb_le u u = true.
Proof.
  induction u as [| a u' IH]; simpl; [ reflexivity | ].
  rewrite Nat.ltb_irrefl. exact IH.
Qed.

Lemma kb_le_antisym : forall u v : list nat,
  kb_le u v = true -> kb_le v u = true -> u = v.
Proof.
  induction u as [| a u' IH]; intros [| b v'] H1 H2; simpl in *; try discriminate; [ reflexivity | ].
  destruct (Nat.ltb_spec a b) as [Hab | Hab];
  destruct (Nat.ltb_spec b a) as [Hba | Hba]; try lia; try discriminate.
  assert (a = b) by lia. subst b. f_equal. exact (IH v' H1 H2).
Qed.

Lemma kb_le_total : forall u v : list nat,
  kb_le u v = true \/ kb_le v u = true.
Proof.
  induction u as [| a u' IH]; intros [| b v']; simpl.
  - left; reflexivity.
  - right; reflexivity.
  - left; reflexivity.
  - destruct (Nat.ltb_spec a b) as [Hab | Hab].
    + left; reflexivity.
    + destruct (Nat.ltb_spec b a) as [Hba | Hba].
      * right; reflexivity.
      * exact (IH v').
Qed.

Lemma kb_le_trans : forall u v w : list nat,
  kb_le u v = true -> kb_le v w = true -> kb_le u w = true.
Proof.
  induction u as [| a u' IH]; intros [| b v'] [| c w'] H1 H2; simpl in *;
    try reflexivity; try discriminate.
  destruct (Nat.ltb_spec a b) as [Hab | Hab];
  destruct (Nat.ltb_spec b a) as [Hba | Hba]; try lia; try discriminate;
  destruct (Nat.ltb_spec b c) as [Hbc | Hbc];
  destruct (Nat.ltb_spec c b) as [Hcb | Hcb]; try lia; try discriminate;
  destruct (Nat.ltb_spec a c) as [Hac | Hac];
  destruct (Nat.ltb_spec c a) as [Hca | Hca]; try lia; try reflexivity.
  exact (IH v' w' H1 H2).
Qed.

Lemma kb_le_app_same_prefix : forall p u v : list nat,
  kb_le (p ++ u) (p ++ v) = kb_le u v.
Proof.
  induction p as [| a p' IH]; intros u v; simpl; [ reflexivity | ].
  rewrite Nat.ltb_irrefl. exact (IH u v).
Qed.

Lemma kb_strict_descend_on_proper_ext : forall u x rest : list nat,
  forall a : nat, kb_le u (u ++ a :: rest) = false.
Proof.
  intros u _ rest a.
  replace u with (u ++ []) at 1 by apply app_nil_r.
  rewrite kb_le_app_same_prefix. reflexivity.
Qed.

Definition kb_valid_node (T : list nat -> bool) (c : nat) : bool :=
  (code_nat_list (nats_of c) =? c) && T (nats_of c).

Definition kb_tree_qo (T : list nat -> bool) (c1 c2 : nat) : bool :=
  negb (kb_valid_node T c1) || (kb_valid_node T c2 && kb_le (nats_of c1) (nats_of c2)).

Lemma kb_tree_is_quasi_order : forall T : list nat -> bool,
  quasi_order (kb_tree_qo T).
Proof.
  intro T. split.
  - intro c. unfold kb_tree_qo.
    destruct (kb_valid_node T c); simpl; [ apply kb_le_refl | reflexivity ].
  - intros a b d Hab Hbd. unfold kb_tree_qo in *.
    destruct (kb_valid_node T a) eqn:Va; [ | reflexivity ].
    simpl in Hab |- *.
    apply andb_true_iff in Hab. destruct Hab as [Vb Hle1].
    rewrite Vb in Hbd. simpl in Hbd.
    apply andb_true_iff in Hbd. destruct Hbd as [Vd Hle2].
    rewrite Vd. simpl. exact (kb_le_trans _ _ _ Hle1 Hle2).
Qed.

Lemma beginning_proper_extension : forall (alpha : nat -> nat) (i j : nat),
  i < j -> exists a rest, beginning alpha j = beginning alpha i ++ a :: rest.
Proof.
  intros alpha i j Hij.
  exists (alpha i), (map alpha (seq (S i) (j - S i))).
  unfold beginning.
  replace j with (i + S (j - S i)) at 1 by lia.
  rewrite seq_app, map_app. cbn [seq map Nat.add].
  replace (0 + i) with i by lia. reflexivity.
Qed.

(** ★ Every infinite path through a decidable tree T yields an infinite bad sequence in kb_tree_qo T! *)
Theorem infinite_path_gives_kb_bad : forall (T : list nat -> bool),
  (exists alpha : nat -> nat, forall n : nat, T (beginning alpha n) = true) ->
  goes_on_bad (kb_tree_qo T) [].
Proof.
  intros T [alpha Hpath].
  exists (fun n => code_nat_list (beginning alpha n)).
  split; [ | reflexivity ].
  intros i j Hij. unfold kb_tree_qo, kb_valid_node.
  rewrite !nats_of_code_nat_list, !Nat.eqb_refl, !Hpath.
  cbn [andb negb orb].
  destruct (beginning_proper_extension alpha i j Hij) as [a [rest Eext]].
  rewrite Eext.
  exact (kb_strict_descend_on_proper_ext (beginning alpha i) [] rest a).
Qed.

(** Brouwer's inductive bar on prefix-closed decidable trees list nat -> bool. *)
Definition is_prefix_closed_tree (T : list nat -> bool) : Prop :=
  forall u x, T (u ++ [x]) = true -> T u = true.

Lemma prefix_closed_app : forall T,
  is_prefix_closed_tree T ->
  forall w u, T (u ++ w) = true -> T u = true.
Proof.
  intros T Hpc w.
  induction w as [| x w' IH]; intros u H.
  - rewrite app_nil_r in H. exact H.
  - replace (u ++ x :: w') with ((u ++ [x]) ++ w') in H by (rewrite <- app_assoc; reflexivity).
    exact (Hpc u x (IH (u ++ [x]) H)).
Qed.

Inductive Bar_tree (T : list nat -> bool) : list nat -> Prop :=
  | BT_out  : forall u, T u = false -> Bar_tree T u
  | BT_next : forall u, (forall x : nat, Bar_tree T (u ++ [x])) -> Bar_tree T u.

Definition cone_kb_lt (T : list nat -> bool) (u w1 w2 : list nat) : Prop :=
  T (u ++ w1) = true /\ kb_le w2 w1 = false.

Lemma bar_tree_cone_acc : forall (T : list nat -> bool),
  is_prefix_closed_tree T ->
  forall u : list nat, Bar_tree T u ->
    forall w : list nat, Acc (cone_kb_lt T u) w.
Proof.
  intros T Hpc u Hbt.
  induction Hbt as [u Hout | u Hall IH].
  - intro w. constructor. intros w1 [HT1 _].
    pose proof (prefix_closed_app T Hpc w1 u HT1) as HTu.
    congruence.
  - assert (Hcons : forall (x : nat) (v : list nat), Acc (cone_kb_lt T u) (x :: v)).
    { intro x. induction x as [x IHx] using lt_wf_ind.
      intro v.
      pose proof (IH x v) as Hv.
      induction Hv as [v _ IHv].
      constructor. intros [| x1 v1] [HT1 Hlt1].
      - simpl in Hlt1. discriminate.
      - simpl in Hlt1.
        destruct (Nat.ltb_spec x x1) as [Hxx1 | Hxx1]; [ discriminate | ].
        destruct (Nat.ltb_spec x1 x) as [Hx1x | Hx1x].
        + exact (IHx x1 Hx1x v1).
        + assert (x1 = x) by lia. subst x1.
          apply (IHv v1). unfold cone_kb_lt.
          replace ((u ++ [x]) ++ v1) with (u ++ x :: v1) by (rewrite <- app_assoc; reflexivity).
          split; [ exact HT1 | exact Hlt1 ]. }
    intros [| x v].
    + constructor. intros [| x1 v1] [HT1 Hlt1].
      * simpl in Hlt1. discriminate.
      * exact (Hcons x1 v1).
    + exact (Hcons x v).
Qed.

(** ★ Constructive Kleene-Brouwer Well-Foundedness: every inductively barred prefix-closed
    tree admits NO infinite bad sequence in kb_tree_qo T (0 axioms)! *)
Theorem barred_tree_has_no_kb_bad : forall (T : list nat -> bool),
  is_prefix_closed_tree T ->
  Bar_tree T [] ->
  ~ goes_on_bad (kb_tree_qo T) [].
Proof.
  intros T Hpc Hbar [f [Hbad _]].
  assert (Hstep : forall n : nat,
    T (nats_of (f n)) = true /\ kb_le (nats_of (f n)) (nats_of (f (S n))) = false).
  { intro n.
    pose proof (Hbad n (S n) ltac:(lia)) as Hn.
    pose proof (Hbad (S n) (S (S n)) ltac:(lia)) as Hsn.
    unfold kb_tree_qo in Hn, Hsn.
    apply orb_false_iff in Hn, Hsn.
    destruct Hn as [Hv1 Hrest]. destruct Hsn as [Hv2 _].
    apply negb_false_iff in Hv1, Hv2.
    rewrite Hv2 in Hrest. cbn [andb] in Hrest.
    unfold kb_valid_node in Hv1. apply andb_true_iff in Hv1.
    split; [ exact (proj2 Hv1) | exact Hrest ]. }
  assert (Hwalk : forall w : list nat,
    Acc (cone_kb_lt T []) w ->
    forall n : nat, nats_of (f n) = w -> False).
  { intros w Hacc.
    induction Hacc as [w _ IHw]; intros n Hw.
    destruct (Hstep n) as [_ Hlt].
    destruct (Hstep (S n)) as [HTsn _].
    apply (IHw (nats_of (f (S n)))) with (n := S n); [ | reflexivity ].
    unfold cone_kb_lt. cbn [app].
    rewrite <- Hw. split; [ exact HTsn | exact Hlt ]. }
  exact (Hwalk (nats_of (f 0)) (bar_tree_cone_acc T Hpc [] Hbar (nats_of (f 0))) 0 eq_refl).
Qed.

(** ★ Structural Collapse Theorem for Chapters 18.2, 18.3, and 18.5:
    Under YesNoChoice, ONE dose of LPO collapses the ENTIRE finite quantifier-depth ladder! *)
Theorem yes_no_choice_and_LPO_give_every_rung :
  YesNoChoice -> LPO -> forall d : nat, rung d.
Proof.
  intros AC Hlpo d.
  induction d as [| d IH].
  - exact depth_0_is_free.
  - intro g.
    destruct (AC (fun c => wins d g (nats_of c))) as [t Ht].
    { intro c. exact (rung_at_a_position d IH g (nats_of c)). }
    destruct (Hlpo (fun x => negb (t (code_nat_list [x])))) as [[x Hx] | Hall].
    + left. exists x. intro Hw.
      assert (Htx : t (code_nat_list [x]) = true).
      { apply Ht. rewrite nats_of_code_nat_list. exact Hw. }
      cbv beta in Hx. rewrite Htx in Hx. discriminate.
    + right. intros [x Hnw]. apply Hnw.
      specialize (Hall x). cbv beta in Hall.
      apply negb_false_iff in Hall.
      apply Ht in Hall. rewrite nats_of_code_nat_list in Hall. exact Hall.
Qed.

Corollary step_decided_with_choice_gives_every_rung :
  YesNoChoice -> EmptyStepDecided -> forall d : nat, rung d.
Proof.
  intros AC Hstep.
  exact (yes_no_choice_and_LPO_give_every_rung AC (empty_step_gives_LPO Hstep)).
Qed.

(** Capstone summary of the Nash-Williams step calibration. *)
Theorem nash_williams_step_calibration_capstone :
  ((forall r, quasi_order r ->
      goes_on_bad_cands r (fun u => [length u]) [] \/
      ~ goes_on_bad_cands r (fun u => [length u]) []) <-> WLPO) /\
  (YesNoChoice ->
    ((forall r cands, quasi_order r ->
        forall u, goes_on_bad_cands r cands u \/ ~ goes_on_bad_cands r cands u) <-> WLPO)) /\
  (EmptyStepDecided -> LPO /\ LPO_omega /\ rung 3) /\
  (forall T, is_prefix_closed_tree T ->
    ((exists alpha, forall n, T (beginning alpha n) = true) -> goes_on_bad (kb_tree_qo T) []) /\
    (Bar_tree T [] -> ~ goes_on_bad (kb_tree_qo T) [])) /\
  (YesNoChoice -> LPO -> forall d, rung d).
Proof.
  split; [ exact deterministic_step_condition_iff_WLPO | ].
  split; [ exact finitely_branching_step_iff_WLPO | ].
  split; [ intro H; split; [ exact (empty_step_gives_LPO H)
                           | split; [ exact (empty_step_gives_LPO_omega H)
                                    | exact (empty_step_gives_rung_3 H) ] ] | ].
  split.
  - intros T Hpc. split; [ exact (infinite_path_gives_kb_bad T)
                         | exact (barred_tree_has_no_kb_bad T Hpc) ].
  - exact yes_no_choice_and_LPO_give_every_rung.
Qed.

