(** * FreeUltrafilterLadderAndSaturation.v — the rungs a free ultrafilter reaches, a free measure on a countable subalgebra, and countable order saturation

    Elements: decidable stage sets S : nat -> bool; Boolean terms bform over a countable family F;
              nested bounds L_seq, R_seq : nat -> GProc
    Roles:    eval_depth = iterated boolean application of m (seen ...);
              bval = greedy Lindenbaum-Tarski two-valued free measure on a countable subalgebra;
              eta1_mid = stage-wise midpoint at the deepest valid prefix level k <= n
    Rules:    without MP, a free measure decides the negative-translated (witness-free) win at every
              arithmetic depth d; with MP as a premise (no choice, no LEM), iterating m gives EVERY rung d
              of QuantifierDepthLadder (in particular LPO_omega, ThreeAnswers, UnitOrZeroDivisor);
              a functional HitsOracle (a premise) gives a free two-valued measure on the Boolean terms
              over any countable family F, without AC/BPI; and for every free measure m, Q^N/m has
              countable order saturation (the eta_1 property) by an explicit computable sequence
    P4:       a free measure is a total boolean rule (nat -> bool) -> bool, and as such it composes
              with itself across every finite quantifier depth.  The witness of countable saturation
              is computed stage by stage (truncation k <= n), with no choice.  Horizon: a converse
              from the rungs of the ladder to a free measure on all decidable sets is not proved here.

    STATUS: 53 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa ZArith Lia Arith Bool List ConstructiveEpsilon.
Import ListNotations.
From ToS Require Import foundation.RoleLimitLadder foundation.QuantifierDepthLadder.
From ToS Require Import nonstandard.GermInfinitesimal nonstandard.GermRing nonstandard.GermDichotomy.
From ToS Require Import nonstandard.UltrafilterMeasure nonstandard.GermFieldByMeasure.

Open Scope nat_scope.

(* ================================================================== *)
(** ** 1. Iterating a free measure across the arithmetic depth ladder  *)
(* ================================================================== *)

(** A functional boolean WLPO operator: returns false iff the stream is identically false. *)
Definition is_wlpo_operator (r : (nat -> bool) -> bool) : Prop :=
  forall g : nat -> bool,
    (r g = false <-> (forall n, g n = false)) /\
    (r g = true <-> ~ (forall n, g n = false)).

(** From any free ultrafilter m, fun g => m (seen g) is a functional WLPO operator. *)
Definition free_wlpo_op (m : rule) (g : nat -> bool) : bool :=
  m (seen g).

Lemma free_measure_gives_wlpo_operator : forall m,
  ultrafilter m -> free m -> is_wlpo_operator (free_wlpo_op m).
Proof.
  intros m U F g. unfold free_wlpo_op. split.
  - split.
    + intros E n. destruct (g n) eqn:K; [ | reflexivity ]. exfalso.
      rewrite (free_cofinite m U F) in E; [ discriminate | ].
      exists n. intros p Hp. apply seen_spec. exists n. split; assumption.
    + intro Hall. destruct (m (seen g)) eqn:E; [ exfalso | reflexivity ].
      rewrite (uf_ext m U (seen g) none) in E.
      * rewrite (proj1 (proj2 U)) in E. discriminate.
      * intro n. unfold none. destruct (seen g n) eqn:K; [ | reflexivity ].
        apply seen_spec in K. destruct K as [k [_ Hk]]. rewrite (Hall k) in Hk. discriminate.
  - split.
    + intros E Hall.
      rewrite (uf_ext m U (seen g) none) in E.
      * rewrite (proj1 (proj2 U)) in E. discriminate.
      * intro n. unfold none. destruct (seen g n) eqn:K; [ | reflexivity ].
        apply seen_spec in K. destruct K as [k [_ Hk]]. rewrite (Hall k) in Hk. discriminate.
    + intro Hnot. destruct (m (seen g)) eqn:E; [ reflexivity | exfalso ].
      apply Hnot. intro n. destruct (g n) eqn:K; [ | reflexivity ]. exfalso.
      rewrite (free_cofinite m U F) in E; [ discriminate | ].
      exists n. intros p Hp. apply seen_spec. exists n. split; assumption.
Qed.

(** Witness-free (double-negated) win of a depth-d game: needs no Markov principle. *)
Fixpoint wins_dn (d : nat) (g : list nat -> bool) (l : list nat) : Prop :=
  match d with
  | O => g l = true
  | S k => ~ (forall x, wins_dn k g (x :: l))
  end.

Definition rung_dn (d : nat) : Prop :=
  forall g : list nat -> bool, wins_dn d g [] \/ ~ wins_dn d g [].

(** Iterating a boolean WLPO operator d times evaluates depth-d quantifier blocks. *)
Fixpoint eval_depth_op (r : (nat -> bool) -> bool) (d : nat) (g : list nat -> bool) (l : list nat) : bool :=
  match d with
  | O => g l
  | S k => r (fun x => negb (eval_depth_op r k g (x :: l)))
  end.

(** Without MP, eval_depth_op decides wins_dn at EVERY depth d. *)
Lemma eval_depth_op_spec_dn : forall r,
  is_wlpo_operator r ->
  forall d g l,
    (eval_depth_op r d g l = true <-> wins_dn d g l) /\
    (eval_depth_op r d g l = false <-> ~ wins_dn d g l).
Proof.
  intros r Hr. induction d as [| k IH]; intros g l; cbn [eval_depth_op wins_dn].
  - destruct (g l); split; split; intro H; try reflexivity; try discriminate; exfalso; apply H; reflexivity.
  - destruct (Hr (fun x => negb (eval_depth_op r k g (x :: l)))) as [Hf Ht].
    assert (EqAll : (forall x, negb (eval_depth_op r k g (x :: l)) = false) <->
                    (forall x, wins_dn k g (x :: l))).
    { split; intros Hall x.
      - apply (proj1 (IH g (x :: l))). apply negb_false_iff. exact (Hall x).
      - apply negb_false_iff. apply (proj1 (IH g (x :: l))). exact (Hall x). }
    split.
    + rewrite Ht. split; intros Hnot Hall; apply Hnot; apply EqAll; exact Hall.
    + split.
      * intros E Hnot. apply Hnot. apply EqAll. apply Hf. exact E.
      * intro Hnn. destruct (r (fun x => negb (eval_depth_op r k g (x :: l)))) eqn:E; [ exfalso | reflexivity ].
        apply Hnn. intro Hall. apply (proj1 Ht eq_refl). apply EqAll. exact Hall.
Qed.

Theorem wlpo_operator_gives_every_dn_rung : forall r,
  is_wlpo_operator r -> forall d, rung_dn d.
Proof.
  intros r Hr d g.
  destruct (eval_depth_op_spec_dn r Hr d g []) as [Ht Hf].
  destruct (eval_depth_op r d g []).
  - left. apply Ht. reflexivity.
  - right. apply Hf. reflexivity.
Qed.

Corollary free_measure_gives_every_dn_rung : forall m,
  ultrafilter m -> free m -> forall d, rung_dn d.
Proof.
  intros m U F. apply (wlpo_operator_gives_every_dn_rung (free_wlpo_op m)).
  exact (free_measure_gives_wlpo_operator m U F).
Qed.

(** Without MP, a free measure decides double-negated finiteness and cofiniteness of any decidable set. *)
Definition tail_has_hit (m : rule) (S : nat -> bool) (N : nat) : bool :=
  free_wlpo_op m (fun n => Nat.leb N n && S n).

Lemma tail_has_hit_false_iff : forall m S N,
  ultrafilter m -> free m ->
  (tail_has_hit m S N = false <-> (forall n, N <= n -> S n = false)).
Proof.
  intros m S N U F. unfold tail_has_hit.
  destruct (free_measure_gives_wlpo_operator m U F (fun n => Nat.leb N n && S n)) as [Hf _].
  rewrite Hf. split.
  - intros Hall n Hn. specialize (Hall n). apply Nat.leb_le in Hn. rewrite Hn in Hall. exact Hall.
  - intros Hall n. destruct (Nat.leb N n) eqn:E; [ | reflexivity ].
    apply Nat.leb_le in E. exact (Hall n E).
Qed.

Theorem free_measure_decides_double_neg_finite : forall m,
  ultrafilter m -> free m ->
  forall S : nat -> bool, ~ finite S \/ ~ ~ finite S.
Proof.
  intros m U F S.
  pose (test := free_wlpo_op m (fun N => negb (tail_has_hit m S N))).
  destruct (free_measure_gives_wlpo_operator m U F (fun N => negb (tail_has_hit m S N))) as [Hf Ht].
  destruct test eqn:E.
  - right. intro Hnfin. apply (proj1 Ht E). intro N.
    apply negb_false_iff. destruct (tail_has_hit m S N) eqn:Et; [ reflexivity | exfalso ].
    apply Hnfin. exists N. apply (tail_has_hit_false_iff m S N U F). exact Et.
  - left. intros [N HN].
    assert (Et : tail_has_hit m S N = false) by (apply (tail_has_hit_false_iff m S N U F); exact HN).
    pose proof (proj1 Hf E N) as K. rewrite Et in K. discriminate.
Qed.

Theorem free_measure_decides_double_neg_cofinite : forall m,
  ultrafilter m -> free m ->
  forall S : nat -> bool, ~ cofinite S \/ ~ ~ cofinite S.
Proof.
  intros m U F S.
  destruct (free_measure_decides_double_neg_finite m U F (compl S)) as [Hn | Hnn].
  - left. intros [N HN]. apply Hn. exists N. intros n Hn'. unfold compl. rewrite (HN n Hn'). reflexivity.
  - right. intro Hncof. apply Hnn. intros [N HN]. apply Hncof.
    exists N. intros n Hn'. specialize (HN n Hn'). unfold compl in HN. apply negb_false_iff in HN. exact HN.
Qed.

(** ★ WITH MARKOV'S PRINCIPLE ALONE (no choice, no LEM):
    iterating a boolean WLPO operator d times decides true positive wins at EVERY depth d! *)
Lemma eval_depth_op_spec_mp : forall r,
  is_wlpo_operator r -> MP ->
  forall d g l,
    (eval_depth_op r d g l = true -> wins d g l) /\
    (eval_depth_op r d g l = false -> ~ wins d g l).
Proof.
  intros r Hr Hmp. induction d as [| k IH]; intros g l; cbn [eval_depth_op wins].
  - split; intro E; [ exact E | rewrite E; discriminate ].
  - destruct (Hr (fun x => negb (eval_depth_op r k g (x :: l)))) as [Hf Ht].
    split.
    + intro E. apply (proj1 Ht) in E.
      destruct (Hmp (fun x => negb (eval_depth_op r k g (x :: l))) E) as [x Hx].
      apply negb_true_iff in Hx. exists x.
      exact (proj2 (IH g (x :: l)) Hx).
    + intros E [x Hx]. pose proof (proj1 Hf E x) as Ex. apply negb_false_iff in Ex.
      apply Hx. exact (proj1 (IH g (x :: l)) Ex).
Qed.

Theorem wlpo_operator_and_markov_give_every_rung : forall r,
  is_wlpo_operator r -> MP -> forall d, rung d.
Proof.
  intros r Hr Hmp d g.
  destruct (eval_depth_op_spec_mp r Hr Hmp d g []) as [Ht Hf].
  destruct (eval_depth_op r d g []).
  - left. exact (Ht eq_refl).
  - right. exact (Hf eq_refl).
Qed.

(** ★ Lower bound for a free ultrafilter on the ladder:
      free measure + MP climbs EVERY finite quantifier depth rung d (no YesNoChoice, no LEM). *)
Theorem free_measure_and_markov_give_every_rung : forall m,
  ultrafilter m -> free m -> MP -> forall d, rung d.
Proof.
  intros m U F Hmp.
  apply (wlpo_operator_and_markov_give_every_rung (free_wlpo_op m)).
  - exact (free_measure_gives_wlpo_operator m U F).
  - exact Hmp.
Qed.

Corollary free_measure_and_markov_give_LPO_omega : forall m,
  ultrafilter m -> free m -> MP -> LPO_omega.
Proof.
  intros m U F Hmp. apply depth_2_is_LPO_omega.
  exact (free_measure_and_markov_give_every_rung m U F Hmp 2).
Qed.

Corollary free_measure_and_markov_give_three_answers : forall m,
  ultrafilter m -> free m -> MP -> ThreeAnswers.
Proof.
  intros m U F Hmp. apply three_answers_are_LPO_omega.
  exact (free_measure_and_markov_give_LPO_omega m U F Hmp).
Qed.

Corollary free_measure_and_markov_give_unit_or_zero_divisor : forall m,
  ultrafilter m -> free m -> MP -> UnitOrZeroDivisor.
Proof.
  intros m U F Hmp. apply unit_or_zero_divisor_is_LPO_omega.
  exact (free_measure_and_markov_give_LPO_omega m U F Hmp).
Qed.

(* ================================================================== *)
(** ** 2. Countable Lindenbaum-Tarski free ultrafilter without AC/BPI  *)
(* ================================================================== *)

(** Functional boolean oracle for "are the hits of S cofinal, or is S finite?". *)
Record HitsOracle : Type := mkHitsOracle {
  hits_cofinal : (nat -> bool) -> bool;
  hits_true_cofinal : forall S, hits_cofinal S = true -> cofinal S;
  hits_false_finite : forall S, hits_cofinal S = false -> finite S
}.

(** Every HitsOracle induces LPO_omega (HitsStopOrNot). *)
Lemma hits_oracle_gives_LPO_omega : HitsOracle -> LPO_omega.
Proof.
  intro O. apply hits_stop_or_not_is_LPO_omega. intro S.
  destruct (hits_cofinal O S) eqn:E.
  - right. exact (hits_true_cofinal O S E).
  - left. exact (hits_false_finite O S E).
Qed.

(** Conversely, a free measure + MP builds an explicit HitsOracle with zero choice. *)
Definition cofinal_by_free_measure (m : rule) (S : nat -> bool) : bool :=
  negb (free_wlpo_op m (fun N => negb (tail_has_hit m S N))).

Lemma free_measure_and_markov_build_hits_oracle : forall m,
  ultrafilter m -> free m -> MP -> HitsOracle.
Proof.
  intros m U F Hmp.
  refine (mkHitsOracle (cofinal_by_free_measure m) _ _).
  - intros S E. unfold cofinal_by_free_measure in E. apply negb_true_iff in E.
    destruct (free_measure_gives_wlpo_operator m U F (fun N => negb (tail_has_hit m S N))) as [Hf _].
    pose proof (proj1 Hf E) as Hall.
    intro N. specialize (Hall N). apply negb_false_iff in Hall.
    unfold tail_has_hit in Hall.
    destruct (free_measure_gives_wlpo_operator m U F (fun n => Nat.leb N n && S n)) as [_ Ht].
    pose proof (proj1 Ht Hall) as Hnot.
    destruct (Hmp (fun n => Nat.leb N n && S n) Hnot) as [n Hn].
    apply andb_true_iff in Hn. destruct Hn as [Hle Hs]. apply Nat.leb_le in Hle.
    exists n. split; assumption.
  - intros S E. unfold cofinal_by_free_measure in E. apply negb_false_iff in E.
    destruct (free_measure_gives_wlpo_operator m U F (fun N => negb (tail_has_hit m S N))) as [_ Ht].
    pose proof (proj1 Ht E) as Hnot.
    destruct (Hmp (fun N => negb (tail_has_hit m S N)) Hnot) as [N HN].
    apply negb_true_iff in HN.
    exists N. apply (tail_has_hit_false_iff m S N U F). exact HN.
Qed.

(** Key splitting lemma: if join A B is cofinal and A is finite, then B is cofinal. *)
Lemma cofinal_join_of_finite_left : forall A B,
  cofinal (join A B) -> finite A -> cofinal B.
Proof.
  intros A B Hcof [N0 HN0] N.
  destruct (Hcof (Nat.max N N0)) as [n [Hn Hab]].
  unfold join in Hab. rewrite (HN0 n ltac:(lia)) in Hab. cbn [orb] in Hab.
  exists n. split; [ lia | exact Hab ].
Qed.

(** Greedy Lindenbaum chain over a countable family F : nat -> (nat -> bool). *)
Fixpoint lindenbaum_chain (O : HitsOracle) (F : nat -> (nat -> bool)) (k : nat) : nat -> bool :=
  match k with
  | O => all
  | S j =>
      let C := lindenbaum_chain O F j in
      if hits_cofinal O (meet C (F j)) then meet C (F j) else meet C (compl (F j))
  end.

Definition gen_bit (O : HitsOracle) (F : nat -> (nat -> bool)) (j : nat) : bool :=
  hits_cofinal O (meet (lindenbaum_chain O F j) (F j)).

Lemma lindenbaum_chain_cofinal : forall O F k,
  cofinal (lindenbaum_chain O F k).
Proof.
  intros O F. induction k as [| j IH]; cbn [lindenbaum_chain].
  - intro N. exists N. split; [ lia | reflexivity ].
  - destruct (hits_cofinal O (meet (lindenbaum_chain O F j) (F j))) eqn:E.
    + exact (hits_true_cofinal O _ E).
    + apply (cofinal_join_of_finite_left (meet (lindenbaum_chain O F j) (F j))).
      * intro N. destruct (IH N) as [n [Hn Hc]]. exists n. split; [ exact Hn | ].
        unfold join, meet, compl. rewrite Hc. destruct (F j n); reflexivity.
      * exact (hits_false_finite O _ E).
Qed.

Lemma lindenbaum_chain_step_subset : forall O F j,
  subset (lindenbaum_chain O F (S j)) (lindenbaum_chain O F j).
Proof.
  intros O F j n Hn. cbn [lindenbaum_chain] in Hn.
  destruct (hits_cofinal O (meet (lindenbaum_chain O F j) (F j)));
    unfold meet in Hn; apply andb_true_iff in Hn; exact (proj1 Hn).
Qed.

Lemma lindenbaum_chain_antitone : forall O F i k,
  i <= k -> subset (lindenbaum_chain O F k) (lindenbaum_chain O F i).
Proof.
  intros O F i k Hle. induction Hle as [| k Hle IH].
  - intros n Hn. exact Hn.
  - intros n Hn. apply IH. apply lindenbaum_chain_step_subset. exact Hn.
Qed.

Lemma lindenbaum_chain_decides_gen : forall O F j k,
  S j <= k ->
  if gen_bit O F j
  then subset (lindenbaum_chain O F k) (F j)
  else subset (lindenbaum_chain O F k) (compl (F j)).
Proof.
  intros O F j k Hle.
  pose proof (lindenbaum_chain_antitone O F (S j) k Hle) as Hsub.
  unfold gen_bit. cbn [lindenbaum_chain] in Hsub.
  destruct (hits_cofinal O (meet (lindenbaum_chain O F j) (F j))).
  - intros n Hn. specialize (Hsub n Hn). unfold meet in Hsub. apply andb_true_iff in Hsub. exact (proj2 Hsub).
  - intros n Hn. specialize (Hsub n Hn). unfold meet in Hsub. apply andb_true_iff in Hsub. exact (proj2 Hsub).
Qed.

(** Syntax of the Boolean subalgebra generated by F 0, F 1, F 2, ... *)
Inductive bform : Type :=
  | BTop : bform
  | BBot : bform
  | BGen (i : nat) : bform
  | BNot (A : bform) : bform
  | BAnd (A B : bform) : bform
  | BOr  (A B : bform) : bform.

Fixpoint beval (F : nat -> (nat -> bool)) (A : bform) : nat -> bool :=
  match A with
  | BTop => all
  | BBot => none
  | BGen i => F i
  | BNot A => compl (beval F A)
  | BAnd A B => meet (beval F A) (beval F B)
  | BOr A B => join (beval F A) (beval F B)
  end.

Fixpoint bdepth_gen (A : bform) : nat :=
  match A with
  | BTop | BBot => 0
  | BGen i => S i
  | BNot A => bdepth_gen A
  | BAnd A B | BOr A B => Nat.max (bdepth_gen A) (bdepth_gen B)
  end.

Fixpoint bval (O : HitsOracle) (F : nat -> (nat -> bool)) (A : bform) : bool :=
  match A with
  | BTop => true
  | BBot => false
  | BGen i => gen_bit O F i
  | BNot A => negb (bval O F A)
  | BAnd A B => bval O F A && bval O F B
  | BOr A B => bval O F A || bval O F B
  end.

Lemma lindenbaum_chain_determines_bform : forall O F A k,
  bdepth_gen A <= k ->
  if bval O F A
  then subset (lindenbaum_chain O F k) (beval F A)
  else subset (lindenbaum_chain O F k) (compl (beval F A)).
Proof.
  intros O F A. induction A as [| | i | A IHA | A IHA B IHB | A IHA B IHB]; intros k Hk;
    cbn [bval beval bdepth_gen] in *.
  - intros n _. reflexivity.
  - intros n _. reflexivity.
  - exact (lindenbaum_chain_decides_gen O F i k Hk).
  - specialize (IHA k Hk). destruct (bval O F A); cbn [negb].
    + intros n Hn. unfold compl. rewrite negb_involutive. exact (IHA n Hn).
    + exact IHA.
  - specialize (IHA k ltac:(lia)). specialize (IHB k ltac:(lia)).
    destruct (bval O F A), (bval O F B); cbn [andb].
    + intros n Hn. unfold meet. rewrite (IHA n Hn), (IHB n Hn). reflexivity.
    + intros n Hn. unfold compl, meet. pose proof (IHB n Hn) as K. unfold compl in K.
      apply negb_true_iff in K. rewrite K, andb_false_r. reflexivity.
    + intros n Hn. unfold compl, meet. pose proof (IHA n Hn) as K. unfold compl in K.
      apply negb_true_iff in K. rewrite K. reflexivity.
    + intros n Hn. unfold compl, meet. pose proof (IHA n Hn) as K. unfold compl in K.
      apply negb_true_iff in K. rewrite K. reflexivity.
  - specialize (IHA k ltac:(lia)). specialize (IHB k ltac:(lia)).
    destruct (bval O F A), (bval O F B); cbn [orb].
    + intros n Hn. unfold join. rewrite (IHA n Hn). reflexivity.
    + intros n Hn. unfold join. rewrite (IHA n Hn). reflexivity.
    + intros n Hn. unfold join. rewrite (IHB n Hn), orb_true_r. reflexivity.
    + intros n Hn. unfold compl, join. pose proof (IHA n Hn) as KA. pose proof (IHB n Hn) as KB.
      unfold compl in KA, KB. apply negb_true_iff in KA. apply negb_true_iff in KB.
      rewrite KA, KB. reflexivity.
Qed.

(** ★ Subset monotonicity & well-definedness on sets:
      bval depends ONLY on the underlying stage set beval F A, not on its syntactic presentation! *)
Theorem countable_subalgebra_mono : forall O F A B,
  subset (beval F A) (beval F B) ->
  bval O F A = true -> bval O F B = true.
Proof.
  intros O F A B Hsub HA.
  destruct (bval O F B) eqn:HB; [ reflexivity | exfalso ].
  pose (K := Nat.max (bdepth_gen A) (bdepth_gen B)).
  pose proof (lindenbaum_chain_determines_bform O F A K ltac:(lia)) as SA.
  pose proof (lindenbaum_chain_determines_bform O F B K ltac:(lia)) as SB.
  rewrite HA in SA. rewrite HB in SB.
  destruct (lindenbaum_chain_cofinal O F K 0) as [n [_ Hn]].
  pose proof (Hsub n (SA n Hn)) as TB.
  pose proof (SB n Hn) as FB. unfold compl in FB. rewrite TB in FB. discriminate.
Qed.

Corollary countable_subalgebra_ext : forall O F A B,
  (forall n, beval F A n = beval F B n) ->
  bval O F A = bval O F B.
Proof.
  intros O F A B Heq.
  destruct (bval O F A) eqn:EA; destruct (bval O F B) eqn:EB; try reflexivity.
  - pose proof (countable_subalgebra_mono O F A B ltac:(intros n H; rewrite <- Heq; exact H) EA). congruence.
  - pose proof (countable_subalgebra_mono O F B A ltac:(intros n H; rewrite Heq; exact H) EB). congruence.
Qed.

(** ★ Freeness on the generated countable subalgebra: every finite set has measure false,
      every cofinite set has measure true — from the HitsOracle O, with no Axiom of Choice / BPI. *)
Theorem countable_subalgebra_free : forall O F A,
  finite (beval F A) -> bval O F A = false.
Proof.
  intros O F A [N HN].
  destruct (bval O F A) eqn:EA; [ exfalso | reflexivity ].
  pose proof (lindenbaum_chain_determines_bform O F A (bdepth_gen A) (le_n _)) as SA.
  rewrite EA in SA.
  destruct (lindenbaum_chain_cofinal O F (bdepth_gen A) N) as [n [Hn Hc]].
  pose proof (SA n Hc) as TA. rewrite (HN n Hn) in TA. discriminate.
Qed.

Corollary countable_subalgebra_cofinite : forall O F A,
  cofinite (beval F A) -> bval O F A = true.
Proof.
  intros O F A [N HN].
  assert (Hfin : finite (beval F (BNot A))).
  { exists N. intros n Hn. cbn [beval]. unfold compl. rewrite (HN n Hn). reflexivity. }
  pose proof (countable_subalgebra_free O F (BNot A) Hfin) as E.
  cbn [bval] in E. apply negb_false_iff in E. exact E.
Qed.

Theorem countable_free_ultrafilter_from_hits_oracle : forall (O : HitsOracle) (F : nat -> (nat -> bool)),
  bval O F BTop = true /\
  bval O F BBot = false /\
  (forall A B, (forall n, beval F A n = beval F B n) -> bval O F A = bval O F B) /\
  (forall A B, subset (beval F A) (beval F B) -> bval O F A = true -> bval O F B = true) /\
  (forall A B, bval O F (BAnd A B) = bval O F A && bval O F B) /\
  (forall A B, bval O F (BOr A B) = bval O F A || bval O F B) /\
  (forall A, bval O F (BNot A) = negb (bval O F A)) /\
  (forall A, finite (beval F A) -> bval O F A = false).
Proof.
  intros O F.
  split; [ reflexivity | ].
  split; [ reflexivity | ].
  split; [ exact (countable_subalgebra_ext O F) | ].
  split; [ exact (countable_subalgebra_mono O F) | ].
  split; [ intros; reflexivity | ].
  split; [ intros; reflexivity | ].
  split; [ intro; reflexivity | ].
  exact (countable_subalgebra_free O F).
Qed.

(* ================================================================== *)
(** ** 3. Hausdorff pseudo-intersection on countable cofinal families  *)
(* ================================================================== *)

(** Finite prefix intersection A 0 /\ A 1 /\ ... /\ A k. *)
Fixpoint prefix_meet (A : nat -> (nat -> bool)) (k : nat) : nat -> bool :=
  match k with
  | O => A 0
  | S j => meet (prefix_meet A j) (A (S j))
  end.

Lemma prefix_meet_proj : forall A j k n,
  j <= k -> prefix_meet A k n = true -> A j n = true.
Proof.
  intros A j k. induction k as [| k IH]; intros n Hjk Hm.
  - replace j with 0 by lia. exact Hm.
  - cbn [prefix_meet] in Hm. unfold meet in Hm. apply andb_true_iff in Hm.
    destruct (Nat.eq_dec j (S k)) as [-> | Hne].
    + exact (proj2 Hm).
    + apply IH; [ lia | exact (proj1 Hm) ].
Qed.

(** Constructive L5 search for the first witness n >= bound where S n = true. *)
Definition next_hit_sig (S : nat -> bool) (bound : nat) (Hcof : cofinal S) :
  { n : nat | bound <= n /\ S n = true }.
Proof.
  apply constructive_indefinite_ground_description_nat.
  - intro n. destruct (le_lt_dec bound n) as [Hge | Hlt].
    + destruct (S n) eqn:E.
      * left. split; [ exact Hge | reflexivity ].
      * right. intros [_ H]. congruence.
    + right. intros [H _]. lia.
  - exact (Hcof bound).
Qed.

Fixpoint diag_stage (A : nat -> (nat -> bool)) (Hcof : forall k, cofinal (prefix_meet A k)) (k : nat) : nat :=
  match k with
  | O => proj1_sig (next_hit_sig (prefix_meet A 0) 0 (Hcof 0))
  | S j => proj1_sig (next_hit_sig (prefix_meet A (S j)) (S (diag_stage A Hcof j)) (Hcof (S j)))
  end.

Lemma diag_stage_hit : forall A Hcof k,
  prefix_meet A k (diag_stage A Hcof k) = true.
Proof.
  intros A Hcof [| j]; cbn [diag_stage].
  - exact (proj2 (proj2_sig (next_hit_sig (prefix_meet A 0) 0 (Hcof 0)))).
  - exact (proj2 (proj2_sig (next_hit_sig (prefix_meet A (S j)) (S (diag_stage A Hcof j)) (Hcof (S j))))).
Qed.

Lemma diag_stage_strict_inc : forall A Hcof j,
  diag_stage A Hcof j < diag_stage A Hcof (S j).
Proof.
  intros A Hcof j. cbn [diag_stage].
  pose proof (proj1 (proj2_sig (next_hit_sig (prefix_meet A (S j)) (S (diag_stage A Hcof j)) (Hcof (S j))))) as H.
  lia.
Qed.

Lemma diag_stage_ge_index : forall A Hcof k,
  k <= diag_stage A Hcof k.
Proof.
  intros A Hcof. induction k as [| j IH]; [ lia | ].
  pose proof (diag_stage_strict_inc A Hcof j). lia.
Qed.

Lemma diag_stage_mono_lt : forall A Hcof i k,
  i < k -> diag_stage A Hcof i < diag_stage A Hcof k.
Proof.
  intros A Hcof i k Hlt. induction Hlt as [| k Hlt IH].
  - apply diag_stage_strict_inc.
  - pose proof (diag_stage_strict_inc A Hcof k). lia.
Qed.

(** Decidable diagonal pseudo-intersection set D : nat -> bool. *)
Definition diag_pseudo_set (A : nat -> (nat -> bool)) (Hcof : forall k, cofinal (prefix_meet A k)) (n : nat) : bool :=
  existsb (fun k => Nat.eqb (diag_stage A Hcof k) n) (seq 0 (S n)).

(** ★ Countable stage-set saturation (0 axioms, NO LPO, NO ultrafilter, NO choice):
      every countable family with cofinal finite intersections admits a decidable cofinal
      pseudo-intersection eventually contained in every member A j. *)
Theorem countable_saturation_pseudo_intersection_0ax : forall (A : nat -> (nat -> bool))
  (Hcof : forall k, cofinal (prefix_meet A k)),
  exists D : nat -> bool,
    cofinal D /\
    forall j : nat, exists N : nat, forall n : nat, N <= n -> D n = true -> A j n = true.
Proof.
  intros A Hcof. exists (diag_pseudo_set A Hcof). split.
  - intro N. exists (diag_stage A Hcof N). split.
    + apply diag_stage_ge_index.
    + unfold diag_pseudo_set. apply existsb_exists. exists N. split.
      * apply in_seq. pose proof (diag_stage_ge_index A Hcof N). lia.
      * apply Nat.eqb_refl.
  - intro j. exists (diag_stage A Hcof j). intros n Hn HD.
    unfold diag_pseudo_set in HD. apply existsb_exists in HD.
    destruct HD as [k [Hk Heq]]. apply Nat.eqb_eq in Heq. subst n.
    assert (Hjk : j <= k).
    { destruct (Nat.le_gt_cases j k) as [Hle | Hgt]; [ exact Hle | exfalso ].
      pose proof (diag_stage_mono_lt A Hcof k j Hgt). lia. }
    exact (prefix_meet_proj A j k (diag_stage A Hcof k) Hjk (diag_stage_hit A Hcof k)).
Qed.

(* ================================================================== *)
(** ** 4. Hausdorff eta_1 countable order saturation of Q^N/m (0 ax)   *)
(* ================================================================== *)

Open Scope Q_scope.

Definition qmax2 (a b : Q) : Q := if Qle_bool a b then b else a.
Definition qmin2 (a b : Q) : Q := if Qle_bool a b then a else b.

Lemma qmax2_ge_l : forall a b, a <= qmax2 a b.
Proof.
  intros a b. unfold qmax2. destruct (Qle_bool a b) eqn:E.
  - apply Qle_bool_iff in E. exact E.
  - apply Qle_refl.
Qed.

Lemma qmax2_ge_r : forall a b, b <= qmax2 a b.
Proof.
  intros a b. unfold qmax2. destruct (Qle_bool a b) eqn:E.
  - apply Qle_refl.
  - destruct (Qlt_le_dec b a) as [H | H]; [ lra | apply Qle_bool_iff in H; congruence ].
Qed.

Lemma qmax2_lub : forall a b c, a < c -> b < c -> qmax2 a b < c.
Proof.
  intros a b c Ha Hb. unfold qmax2. destruct (Qle_bool a b); assumption.
Qed.

Lemma qmin2_le_l : forall a b, qmin2 a b <= a.
Proof.
  intros a b. unfold qmin2. destruct (Qle_bool a b) eqn:E.
  - apply Qle_refl.
  - destruct (Qlt_le_dec b a) as [H | H]; [ lra | apply Qle_bool_iff in H; congruence ].
Qed.

Lemma qmin2_le_r : forall a b, qmin2 a b <= b.
Proof.
  intros a b. unfold qmin2. destruct (Qle_bool a b) eqn:E.
  - apply Qle_bool_iff in E. exact E.
  - apply Qle_refl.
Qed.

Lemma qmin2_glb : forall c a b, c < a -> c < b -> c < qmin2 a b.
Proof.
  intros c a b Ha Hb. unfold qmin2. destruct (Qle_bool a b); assumption.
Qed.

Fixpoint prefix_qmax (L_seq : nat -> GProc) (k n : nat) : Q :=
  match k with
  | O => L_seq 0%nat n
  | S i => qmax2 (prefix_qmax L_seq i n) (L_seq (S i) n)
  end.

Fixpoint prefix_qmin (R_seq : nat -> GProc) (k n : nat) : Q :=
  match k with
  | O => R_seq 0%nat n
  | S j => qmin2 (prefix_qmin R_seq j n) (R_seq (S j) n)
  end.

Lemma prefix_qmax_ub : forall L_seq i k n,
  (i <= k)%nat -> L_seq i n <= prefix_qmax L_seq k n.
Proof.
  intros L_seq i k. induction k as [| k IH]; intros n Hik.
  - replace i with 0%nat by lia. apply Qle_refl.
  - cbn [prefix_qmax]. destruct (Nat.eq_dec i (S k)) as [-> | Hne].
    + apply qmax2_ge_r.
    + apply Qle_trans with (prefix_qmax L_seq k n); [ apply IH; lia | apply qmax2_ge_l ].
Qed.

Lemma prefix_qmin_lb : forall R_seq j k n,
  (j <= k)%nat -> prefix_qmin R_seq k n <= R_seq j n.
Proof.
  intros R_seq j k. induction k as [| k IH]; intros n Hjk.
  - replace j with 0%nat by lia. apply Qle_refl.
  - cbn [prefix_qmin]. destruct (Nat.eq_dec j (S k)) as [-> | Hne].
    + apply qmin2_le_r.
    + apply Qle_trans with (prefix_qmin R_seq k n); [ apply qmin2_le_l | apply IH; lia ].
Qed.

Lemma prefix_qmax_lt_bound : forall L_seq k n c,
  (forall i, (i <= k)%nat -> L_seq i n < c) -> prefix_qmax L_seq k n < c.
Proof.
  intros L_seq k. induction k as [| k IH]; intros n c H.
  - exact (H 0%nat (le_n 0%nat)).
  - cbn [prefix_qmax]. apply qmax2_lub.
    + apply IH. intros i Hi. apply H. lia.
    + apply H. lia.
Qed.

Lemma prefix_qmin_gt_bound : forall R_seq k n c,
  (forall j, (j <= k)%nat -> c < R_seq j n) -> c < prefix_qmin R_seq k n.
Proof.
  intros R_seq k. induction k as [| k IH]; intros n c H.
  - exact (H 0%nat (le_n 0%nat)).
  - cbn [prefix_qmin]. apply qmin2_glb.
    + apply IH. intros j Hj. apply H. lia.
    + apply H. lia.
Qed.

Definition good_level (L_seq R_seq : nat -> GProc) (k n : nat) : bool :=
  Qlt_bool (prefix_qmax L_seq k n) (prefix_qmin R_seq k n).

(** Deepest level k <= bound at stage n where prefix_qmax < prefix_qmin. *)
Fixpoint best_level (L_seq R_seq : nat -> GProc) (bound n : nat) : option nat :=
  match bound with
  | O => if good_level L_seq R_seq 0%nat n then Some 0%nat else None
  | S b => if good_level L_seq R_seq (S b) n then Some (S b) else best_level L_seq R_seq b n
  end.

Lemma best_level_ge_and_good : forall L_seq R_seq bound K n,
  (K <= bound)%nat -> good_level L_seq R_seq K n = true ->
  exists k, best_level L_seq R_seq bound n = Some k /\ (K <= k)%nat /\ good_level L_seq R_seq k n = true.
Proof.
  intros L_seq R_seq bound. induction bound as [| b IH]; intros K n HK Hgood.
  - replace K with 0%nat in * by lia. cbn [best_level]. rewrite Hgood.
    exists 0%nat. split; [ reflexivity | split; [ lia | exact Hgood ] ].
  - cbn [best_level]. destruct (good_level L_seq R_seq (S b) n) eqn:E.
    + exists (S b). split; [ reflexivity | split; [ exact HK | exact E ] ].
    + destruct (Nat.eq_dec K (S b)) as [-> | Hne]; [ congruence | ].
      apply IH; [ lia | exact Hgood ].
Qed.

(** Stage-wise computable witness for countable order saturation! *)
Definition eta1_mid (L_seq R_seq : nat -> GProc) (n : nat) : Q :=
  match best_level L_seq R_seq n n with
  | Some k => (prefix_qmax L_seq k n + prefix_qmin R_seq k n) * (1 # 2)
  | None => 0
  end.

Lemma prefix_qmin_gt_large : forall m L_seq R_seq,
  ultrafilter m ->
  (forall i j : nat, mlt m (L_seq i) (R_seq j)) ->
  forall i K : nat, m (fun n => Qlt_bool (L_seq i n) (prefix_qmin R_seq K n)) = true.
Proof.
  intros m L_seq R_seq U Hsep i K. induction K as [| K IH].
  - cbn [prefix_qmin]. exact (Hsep i 0%nat).
  - pose proof (uf_meet m U _ _ IH (Hsep i (S K))) as Hm.
    revert Hm. apply (uf_mono m U). intros n Hn. unfold meet in Hn.
    apply andb_true_iff in Hn. destruct Hn as [A B].
    apply Qlt_bool_iff in A. apply Qlt_bool_iff in B. apply Qlt_bool_iff.
    cbn [prefix_qmin]. apply qmin2_glb; assumption.
Qed.

Lemma good_level_large : forall m L_seq R_seq,
  ultrafilter m ->
  (forall i j : nat, mlt m (L_seq i) (R_seq j)) ->
  forall K : nat, m (fun n => good_level L_seq R_seq K n) = true.
Proof.
  intros m L_seq R_seq U Hsep K.
  assert (Hmax : forall I, m (fun n => Qlt_bool (prefix_qmax L_seq I n) (prefix_qmin R_seq K n)) = true).
  { induction I as [| I IHI].
    - cbn [prefix_qmax]. exact (prefix_qmin_gt_large m L_seq R_seq U Hsep 0%nat K).
    - pose proof (uf_meet m U _ _ IHI (prefix_qmin_gt_large m L_seq R_seq U Hsep (S I) K)) as Hm.
      revert Hm. apply (uf_mono m U). intros n Hn. unfold meet in Hn.
      apply andb_true_iff in Hn. destruct Hn as [A B].
      apply Qlt_bool_iff in A. apply Qlt_bool_iff in B. apply Qlt_bool_iff.
      cbn [prefix_qmax]. apply qmax2_lub; assumption. }
  exact (Hmax K).
Qed.

(** ★ Hausdorff eta_1 countable order saturation of the ultrapower field Q^N/m:
      for every free ultrafilter m and every pair of countable sequences L_seq i <_m R_seq j,
      the explicit computable process eta1_mid L_seq R_seq sits strictly between ALL of them! *)
Theorem eta1_countable_order_saturation : forall m (L_seq R_seq : nat -> GProc),
  ultrafilter m -> free m ->
  (forall i j : nat, mlt m (L_seq i) (R_seq j)) ->
  forall k : nat,
    mlt m (L_seq k) (eta1_mid L_seq R_seq) /\
    mlt m (eta1_mid L_seq R_seq) (R_seq k).
Proof.
  intros m L_seq R_seq U F Hsep K.
  assert (Hcof : m (fun n => Nat.leb K n) = true).
  { apply (free_cofinite m U F). exists K. intros n Hn. apply Nat.leb_le. exact Hn. }
  pose proof (uf_meet m U _ _ Hcof (good_level_large m L_seq R_seq U Hsep K)) as HG.
  assert (Hpoint : forall n,
    meet (fun p => Nat.leb K p) (fun p => good_level L_seq R_seq K p) n = true ->
    L_seq K n < eta1_mid L_seq R_seq n /\ eta1_mid L_seq R_seq n < R_seq K n).
  { intros n Hn. unfold meet in Hn. apply andb_true_iff in Hn. destruct Hn as [Hle Hgood].
    apply Nat.leb_le in Hle.
    destruct (best_level_ge_and_good L_seq R_seq n K n Hle Hgood) as [k [Hbest [HKk Hgoodk]]].
    unfold eta1_mid. rewrite Hbest.
    unfold good_level in Hgoodk. apply Qlt_bool_iff in Hgoodk.
    pose proof (prefix_qmax_ub L_seq K k n HKk) as Hlub.
    pose proof (prefix_qmin_lb R_seq K k n HKk) as Hglb.
    split; lra. }
  split.
  - revert HG. apply (uf_mono m U). intros n Hn. apply Qlt_bool_iff. exact (proj1 (Hpoint n Hn)).
  - revert HG. apply (uf_mono m U). intros n Hn. apply Qlt_bool_iff. exact (proj2 (Hpoint n Hn)).
Qed.

(** Every countable family of m-positive germs has a strictly smaller m-positive germ (infinitesimal depth). *)
Corollary countable_positive_has_smaller_positive : forall m (P_seq : nat -> GProc),
  ultrafilter m -> free m ->
  (forall k : nat, mlt m (gconst 0) (P_seq k)) ->
  exists z : GProc, mlt m (gconst 0) z /\ forall k : nat, mlt m z (P_seq k).
Proof.
  intros m P_seq U F Hpos.
  exists (eta1_mid (fun _ => gconst 0) P_seq).
  split.
  - exact (proj1 (eta1_countable_order_saturation m (fun _ => gconst 0) P_seq U F (fun _ j => Hpos j) 0%nat)).
  - intro k.
    exact (proj2 (eta1_countable_order_saturation m (fun _ => gconst 0) P_seq U F (fun _ j => Hpos j) k)).
Qed.

Lemma prefix_qmax_mono : forall L_seq i k st,
  (i <= k)%nat -> prefix_qmax L_seq i st <= prefix_qmax L_seq k st.
Proof.
  intros L_seq i k st Hle. induction Hle as [| p Hp IHp]; [ apply Qle_refl | ].
  cbn [prefix_qmax]. apply Qle_trans with (prefix_qmax L_seq p st); [ exact IHp | apply qmax2_ge_l ].
Qed.

Lemma prefix_qmin_antitone : forall R_seq i k st,
  (i <= k)%nat -> prefix_qmin R_seq k st <= prefix_qmin R_seq i st.
Proof.
  intros R_seq i k st Hle. induction Hle as [| p Hp IHp]; [ apply Qle_refl | ].
  cbn [prefix_qmin]. apply Qle_trans with (prefix_qmin R_seq p st); [ apply qmin2_le_l | exact IHp ].
Qed.

(** Every countable family of germs has a strictly greater germ (du Bois-Reymond upper bound). *)
Corollary countable_family_has_upper_bound : forall m (U_seq : nat -> GProc),
  ultrafilter m -> free m ->
  exists W : GProc, forall k : nat, mlt m (U_seq k) W.
Proof.
  intros m U_seq U F.
  pose (L_seq := fun k n => prefix_qmax U_seq k n).
  pose (R_seq := fun _ : nat => fun n : nat => prefix_qmax U_seq n n + 1).
  assert (Hsep : forall i j : nat, mlt m (L_seq i) (R_seq j)).
  { intros i j. apply (free_cofinite m U F). exists i. intros n Hn.
    unfold L_seq, R_seq. apply Qlt_bool_iff.
    pose proof (prefix_qmax_mono U_seq i n n Hn) as Hle. lra. }
  exists (eta1_mid L_seq R_seq). intro k.
  pose proof (proj1 (eta1_countable_order_saturation m L_seq R_seq U F Hsep k)) as Hlt.
  revert Hlt. apply (uf_mono m U). intros n Hn. apply Qlt_bool_iff in Hn. apply Qlt_bool_iff.
  change (L_seq k n) with (prefix_qmax U_seq k n) in Hn.
  pose proof (prefix_qmax_ub U_seq k k n (le_n k)).
  lra.
Qed.

(** Frechet-level (zero-ultrafilter!) countable order saturation:
    if L_seq i < R_seq j holds eventually for each pair, eta1_mid separates them eventually! *)
Theorem frechet_countable_order_saturation_0ax : forall (L_seq R_seq : nat -> GProc),
  (forall i j : nat, eventually (fun n => Qlt_bool (L_seq i n) (R_seq j n))) ->
  forall k : nat,
    eventually (fun n => Qlt_bool (L_seq k n) (eta1_mid L_seq R_seq n)) /\
    eventually (fun n => Qlt_bool (eta1_mid L_seq R_seq n) (R_seq k n)).
Proof.
  intros L_seq R_seq Hsep.
  assert (Hmin : forall i K, eventually (fun n => Qlt_bool (L_seq i n) (prefix_qmin R_seq K n))).
  { intros i K. induction K as [| K [N1 HN1]].
    - cbn [prefix_qmin]. exact (Hsep i 0%nat).
    - destruct (Hsep i (S K)) as [N2 HN2]. exists (Nat.max N1 N2). intros n Hn.
      pose proof (HN1 n ltac:(lia)) as A. pose proof (HN2 n ltac:(lia)) as B.
      apply Qlt_bool_iff in A. apply Qlt_bool_iff in B. apply Qlt_bool_iff.
      cbn [prefix_qmin]. apply qmin2_glb; assumption. }
  assert (Hgood : forall K, eventually (fun n => good_level L_seq R_seq K n)).
  { intro K.
    assert (Hmax : forall I, eventually (fun n => Qlt_bool (prefix_qmax L_seq I n) (prefix_qmin R_seq K n))).
    { induction I as [| I [N1 HN1]].
      - cbn [prefix_qmax]. exact (Hmin 0%nat K).
      - destruct (Hmin (S I) K) as [N2 HN2]. exists (Nat.max N1 N2). intros n Hn.
        pose proof (HN1 n ltac:(lia)) as A. pose proof (HN2 n ltac:(lia)) as B.
        apply Qlt_bool_iff in A. apply Qlt_bool_iff in B. apply Qlt_bool_iff.
        cbn [prefix_qmax]. apply qmax2_lub; assumption. }
    exact (Hmax K). }
  intro K. destruct (Hgood K) as [N HN].
  split; exists (Nat.max K N); intros n Hn;
    destruct (best_level_ge_and_good L_seq R_seq n K n ltac:(lia) (HN n ltac:(lia))) as [k [Hbest [HKk Hgk]]];
    unfold eta1_mid; rewrite Hbest; unfold good_level in Hgk; apply Qlt_bool_iff in Hgk;
    pose proof (prefix_qmax_ub L_seq K k n HKk); pose proof (prefix_qmin_lb R_seq K k n HKk);
    apply Qlt_bool_iff; lra.
Qed.

(** ★ CAPSTONE. *)
Theorem free_ultrafilter_ladder_and_saturation_capstone :
  (forall m, ultrafilter m -> free m -> forall d, rung_dn d) /\
  (forall m, ultrafilter m -> free m -> MP -> forall d, rung d) /\
  (forall (O : HitsOracle) (F : nat -> (nat -> bool)) A,
      finite (beval F A) -> bval O F A = false) /\
  (forall m (L_seq R_seq : nat -> GProc),
      ultrafilter m -> free m ->
      (forall i j : nat, mlt m (L_seq i) (R_seq j)) ->
      forall k : nat,
        mlt m (L_seq k) (eta1_mid L_seq R_seq) /\
        mlt m (eta1_mid L_seq R_seq) (R_seq k)).
Proof.
  split; [ exact free_measure_gives_every_dn_rung | ].
  split; [ exact free_measure_and_markov_give_every_rung | ].
  split; [ exact countable_subalgebra_free | ].
  exact eta1_countable_order_saturation.
Qed.
