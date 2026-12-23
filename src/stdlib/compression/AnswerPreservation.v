(** * AnswerPreservation.v — The answer of a network survives a bounded shift of its weights as ToS System
    Elements: outputs of a network (list Q); the answer — the index of the largest
              output; interval boxes of inputs (list (Q * Q)); two networks of one shape.
    Roles:    leads i m y — output i is ahead of every other output by more than m;
              top_index — the answer as a function; net_ibox — interval bounds of the
              outputs over a box of inputs; certify — the checker of the certificate.
    Rules:    if the outputs of two networks differ by at most B and output i leads by
              more than 2 * B, both networks give the answer i (answer_preserved_top);
              the margin 2 * B is sharp (margin_two_B_sharp).  For a network and its
              quantized copy this holds at every input where the margin is checked
              (quantized_answer_preserved) and on a whole box of inputs when the
              interval bounds of the original network leave the margin
              (region_quantized_answer_preserved).  The checker accepts only when the
              theorem applies (certify_sound).
              P4: finite lists and rational numbers only; the box of inputs is not
              enumerated — the statement about all its points follows from finitely
              many rational comparisons.
    Status:   Step K3 of the plan "compression with a machine-checked guarantee"
              (Книги/PLAN-Сжатие-и-квантование-с-гарантией.md, 3.2).
              Forced by the theorem: the margin 2 * B.  Chosen, not forced: interval
              bounds (simple sound bounds) for the region; the bound B by norms
              from step K1.
              What the file does not say: a refusal of the checker means "not
              certified", not "the answer changes"; interval bounds are loose on deep
              networks — tighter linear bounds (PInterval_CROWN.v, proved there for one
              neuron) are not lifted to a layer here; rounding during the execution of
              the network in a machine is not covered; a tie of outputs has no winner.
    STATUS: 39 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax Lqa Lia PeanoNat ZArith List Bool.
From ToS Require Import stdlib.NeuralNet.
From ToS Require Import stdlib.compression.WeightPerturbationBound.
From ToS Require Import stdlib.compression.WeightQuantizationBound.
Import ListNotations.
Open Scope Q_scope.

(* ========================================================================= *)
(* 1. Closeness of two vectors, place by place                               *)
(* ========================================================================= *)

Lemma close_vec_length : forall (eps : Q) (y y' : list Q),
  close_vec eps y y' -> length y = length y'.
Proof.
  intros eps y y' H. unfold close_vec in H.
  induction H as [|a a' r r' Ha Hr IH]; cbn [length]; [reflexivity | f_equal; exact IH].
Qed.

Lemma close_vec_nth : forall (eps : Q) (y y' : list Q), close_vec eps y y' ->
  forall j : nat, (j < length y)%nat -> Qabs (nth j y 0 - nth j y' 0) <= eps.
Proof.
  intros eps y y' H. unfold close_vec in H.
  induction H as [|a a' r r' Ha Hr IH]; intros j Hj.
  - cbn [length] in Hj. lia.
  - destruct j as [|j].
    + exact Ha.
    + change (Qabs (nth j r 0 - nth j r' 0) <= eps). apply IH. cbn [length] in Hj. lia.
Qed.

(* ========================================================================= *)
(* 2. The answer: the winner, the margin, the index of the largest output    *)
(* ========================================================================= *)

(** Output i is strictly larger than every other output. *)
Definition wins (i : nat) (y : list Q) : Prop :=
  (i < length y)%nat /\
  forall j : nat, (j < length y)%nat -> j <> i -> nth j y 0 < nth i y 0.

(** Output i is ahead of every other output by more than m. *)
Definition leads (i : nat) (m : Q) (y : list Q) : Prop :=
  (i < length y)%nat /\
  forall j : nat, (j < length y)%nat -> j <> i -> nth j y 0 + m < nth i y 0.

Lemma leads_wins : forall (i : nat) (m : Q) (y : list Q), 0 <= m -> leads i m y -> wins i y.
Proof.
  intros i m y Hm [Hi Hl]. split; [exact Hi |].
  intros j Hj Hne. pose proof (Hl j Hj Hne). lra.
Qed.

(** ★ The margin theorem: outputs within B of each other and a lead of more than 2 * B
    leave the winner in place. *)
Theorem answer_preserved : forall (B : Q) (i : nat) (y y' : list Q),
  close_vec B y y' -> leads i (2 * B) y -> wins i y /\ wins i y'.
Proof.
  intros B i y y' Hc [Hi Hl].
  pose proof (close_vec_length B y y' Hc) as Hlen.
  pose proof (close_vec_nth B y y' Hc i Hi) as H2.
  apply Qabs_Qle_condition in H2.
  split.
  - apply (leads_wins i (2 * B) y); [lra | split; assumption].
  - split; [lia |]. intros j Hj Hne.
    assert (Hj' : (j < length y)%nat) by lia.
    pose proof (close_vec_nth B y y' Hc j Hj') as H1.
    apply Qabs_Qle_condition in H1.
    pose proof (Hl j Hj' Hne) as H3. lra.
Qed.

(** The answer as a function: the index of the largest output (the first one on a tie). *)
Fixpoint top_index (y : list Q) : nat :=
  match y with
  | nil => O
  | v :: r =>
      match r with
      | nil => O
      | _ :: _ => if Qlt_le_dec v (nth (top_index r) r 0) then S (top_index r) else O
      end
  end.

Lemma top_index_cons : forall (v w : Q) (r : list Q),
  top_index (v :: w :: r) =
  if Qlt_le_dec v (nth (top_index (w :: r)) (w :: r) 0) then S (top_index (w :: r)) else O.
Proof. reflexivity. Qed.

Lemma top_index_lt : forall y : list Q, y <> nil -> (top_index y < length y)%nat.
Proof.
  induction y as [|v r IH]; intro Hne; [congruence |].
  destruct r as [|w r'].
  - cbn [top_index length]. lia.
  - rewrite top_index_cons.
    assert (Hr : (top_index (w :: r') < length (w :: r'))%nat) by (apply IH; discriminate).
    destruct (Qlt_le_dec v (nth (top_index (w :: r')) (w :: r') 0));
      cbn [length] in *; lia.
Qed.

Theorem wins_top_index : forall (y : list Q) (i : nat), wins i y -> top_index y = i.
Proof.
  induction y as [|v r IH]; intros i [Hi Hw].
  - cbn [length] in Hi. lia.
  - destruct r as [|w r'].
    + cbn [length] in Hi. cbn [top_index]. lia.
    + rewrite top_index_cons.
      pose proof (top_index_lt (w :: r') ltac:(discriminate)) as Hk.
      destruct i as [|i'].
      * destruct (Qlt_le_dec v (nth (top_index (w :: r')) (w :: r') 0)) as [Hlt | Hle];
          [| reflexivity].
        exfalso.
        assert (H : nth (S (top_index (w :: r'))) (v :: w :: r') 0 < nth O (v :: w :: r') 0).
        { apply Hw; [cbn [length] in *; lia | discriminate]. }
        change (nth (top_index (w :: r')) (w :: r') 0 < v) in H. lra.
      * assert (Hwr : wins i' (w :: r')).
        { split; [cbn [length] in *; lia |].
          intros j Hj Hne.
          assert (H : nth (S j) (v :: w :: r') 0 < nth (S i') (v :: w :: r') 0).
          { apply Hw; [cbn [length] in *; lia | lia]. }
          exact H. }
        rewrite (IH i' Hwr).
        destruct (Qlt_le_dec v (nth i' (w :: r') 0)) as [Hlt | Hle]; [reflexivity |].
        exfalso.
        assert (H : nth O (v :: w :: r') 0 < nth (S i') (v :: w :: r') 0).
        { apply Hw; [cbn [length]; lia | discriminate]. }
        change (v < nth i' (w :: r') 0) in H. lra.
Qed.

(** The margin theorem in the form of the answer: both vectors have the answer i. *)
Theorem answer_preserved_top : forall (B : Q) (i : nat) (y y' : list Q),
  close_vec B y y' -> leads i (2 * B) y -> top_index y = i /\ top_index y' = i.
Proof.
  intros B i y y' Hc Hl.
  destruct (answer_preserved B i y y' Hc Hl) as [H1 H2].
  split; apply wins_top_index; assumption.
Qed.

(* ========================================================================= *)
(* 3. The checker of the margin                                              *)
(* ========================================================================= *)

Definition ltb_Q (a b : Q) : bool := if Qlt_le_dec a b then true else false.

Lemma ltb_Q_true : forall a b : Q, ltb_Q a b = true -> a < b.
Proof.
  intros a b. unfold ltb_Q. destruct (Qlt_le_dec a b) as [H | H]; [intros _; exact H | discriminate].
Qed.

Fixpoint leads_from (k i : nat) (m top : Q) (l : list Q) : bool :=
  match l with
  | nil => true
  | v :: r => (Nat.eqb k i || ltb_Q (v + m) top) && leads_from (S k) i m top r
  end.

Definition leads_check (i : nat) (m : Q) (y : list Q) : bool :=
  (i <? length y)%nat && leads_from O i m (nth i y 0) y.

Lemma leads_from_sound : forall (l : list Q) (k i : nat) (m top : Q),
  leads_from k i m top l = true ->
  forall j : nat, (j < length l)%nat -> (k + j)%nat <> i -> nth j l 0 + m < top.
Proof.
  induction l as [|v r IH]; intros k i m top H j Hj Hne.
  - cbn [length] in Hj. lia.
  - cbn [leads_from] in H. apply andb_true_iff in H. destruct H as [H1 H2].
    destruct j as [|j].
    + apply orb_true_iff in H1. destruct H1 as [H1 | H1].
      * apply Nat.eqb_eq in H1. lia.
      * apply ltb_Q_true in H1. exact H1.
    + change (nth j r 0 + m < top).
      apply (IH (S k) i m top H2); [cbn [length] in Hj; lia | lia].
Qed.

Theorem leads_check_sound : forall (i : nat) (m : Q) (y : list Q),
  leads_check i m y = true -> leads i m y.
Proof.
  intros i m y H. unfold leads_check in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply Nat.ltb_lt in H1. split; [exact H1 |].
  intros j Hj Hne. apply (leads_from_sound y O i m (nth i y 0) H2 j Hj). cbn. exact Hne.
Qed.

(* ========================================================================= *)
(* 4. One input: the answer of a shifted and of a quantized network          *)
(* ========================================================================= *)

Theorem perturbed_answer_preserved : forall (deltas : list Q) (net net' : list Layer)
    (x : list Q) (R : Q) (i : nat),
  0 <= R -> close_net deltas net net' -> in_box R x ->
  leads i (2 * net_bound deltas net (length x) R 0) (net_forward net x) ->
  top_index (net_forward net x) = i /\ top_index (net_forward net' x) = i.
Proof.
  intros deltas net net' x R i HR Hc HB Hl.
  apply (answer_preserved_top (net_bound deltas net (length x) R 0)); [| exact Hl].
  apply net_perturbation; assumption.
Qed.

(** At an input where the original network leads by more than twice the bound of step
    K2, the quantized network gives the same answer. *)
Theorem quantized_answer_preserved : forall (steps : list Q) (net : list Layer)
    (x : list Q) (R : Q) (i : nat),
  0 <= R -> length steps = length net -> Forall (fun s => 0 < s) steps -> in_box R x ->
  leads i (2 * net_bound (half_steps steps) net (length x) R 0) (net_forward net x) ->
  top_index (net_forward net x) = i /\
  top_index (net_forward (quantize_net steps net) x) = i.
Proof.
  intros steps net x R i HR Hlen Hpos HB Hl.
  apply (perturbed_answer_preserved (half_steps steps) net (quantize_net steps net) x R i);
    try assumption.
  apply quantize_net_close; assumption.
Qed.

(* ========================================================================= *)
(* 5. Interval bounds of the outputs over a box of inputs                    *)
(* ========================================================================= *)

Definition IBox := list (Q * Q).

Definition in_ibox (b : IBox) (x : list Q) : Prop :=
  Forall2 (fun iv a => fst iv <= a /\ a <= snd iv) b x.

Lemma in_ibox_length : forall (b : IBox) (x : list Q), in_ibox b x -> length b = length x.
Proof.
  intros b x H. unfold in_ibox in H.
  induction H as [|iv a b' x' Ha Hr IH]; cbn [length]; [reflexivity | f_equal; exact IH].
Qed.

Lemma in_ibox_nth : forall (b : IBox) (x : list Q), in_ibox b x ->
  forall j : nat, (j < length b)%nat ->
  fst (nth j b (0, 0)) <= nth j x 0 /\ nth j x 0 <= snd (nth j b (0, 0)).
Proof.
  intros b x H. unfold in_ibox in H.
  induction H as [|iv a b' x' Ha Hr IH]; intros j Hj.
  - cbn [length] in Hj. lia.
  - destruct j as [|j].
    + exact Ha.
    + change (fst (nth j b' (0, 0)) <= nth j x' 0 /\ nth j x' 0 <= snd (nth j b' (0, 0))).
      apply IH. cbn [length] in Hj. lia.
Qed.

(** Lower and upper ends of a weighted sum over a box. *)
Fixpoint ws_lo (b : IBox) (r : list Q) : Q :=
  match b, r with
  | iv :: b', w :: r' => (if Qlt_le_dec w 0 then snd iv * w else fst iv * w) + ws_lo b' r'
  | _, _ => 0
  end.

Fixpoint ws_hi (b : IBox) (r : list Q) : Q :=
  match b, r with
  | iv :: b', w :: r' => (if Qlt_le_dec w 0 then fst iv * w else snd iv * w) + ws_hi b' r'
  | _, _ => 0
  end.

Lemma mul_interval_nonneg : forall lo hi a w : Q,
  lo <= a -> a <= hi -> 0 <= w -> lo * w <= a * w /\ a * w <= hi * w.
Proof.
  intros lo hi a w H1 H2 Hw. split; apply Qmult_le_compat_r; assumption.
Qed.

Lemma mul_interval_neg : forall lo hi a w : Q,
  lo <= a -> a <= hi -> w < 0 -> hi * w <= a * w /\ a * w <= lo * w.
Proof.
  intros lo hi a w H1 H2 Hw.
  assert (Hn : 0 <= - w) by lra.
  pose proof (Qmult_le_compat_r _ _ _ H1 Hn) as P1.
  pose proof (Qmult_le_compat_r _ _ _ H2 Hn) as P2.
  split; lra.
Qed.

Lemma ws_interval : forall (b : IBox) (x r : list Q), in_ibox b x ->
  ws_lo b r <= Statistics.weighted_sum x r /\ Statistics.weighted_sum x r <= ws_hi b r.
Proof.
  intros b x r H. revert r. unfold in_ibox in H.
  induction H as [|iv a b' x' [Hlo Hhi] Hr IH]; intro r.
  - cbn [ws_lo ws_hi Statistics.weighted_sum]. split; apply Qle_refl.
  - destruct r as [|w r'].
    + cbn [ws_lo ws_hi Statistics.weighted_sum]. split; apply Qle_refl.
    + cbn [ws_lo ws_hi Statistics.weighted_sum].
      destruct (IH r') as [I1 I2].
      destruct (Qlt_le_dec w 0) as [Hw | Hw].
      * destruct (mul_interval_neg (fst iv) (snd iv) a w Hlo Hhi Hw) as [T1 T2]. split; lra.
      * destruct (mul_interval_nonneg (fst iv) (snd iv) a w Hlo Hhi Hw) as [T1 T2]. split; lra.
Qed.

Definition layer_ibox (L : Layer) (b : IBox) : IBox :=
  map (fun n => (ws_lo b (fst n) + snd n, ws_hi b (fst n) + snd n)) L.

Lemma layer_linear_ibox : forall (L : Layer) (b : IBox) (x : list Q),
  in_ibox b x -> in_ibox (layer_ibox L b) (layer_linear L x).
Proof.
  intros L b x H. unfold in_ibox, layer_ibox, layer_linear.
  induction L as [|n L IH]; cbn [map]; constructor; [| exact IH].
  cbn [fst snd]. unfold neuron_linear.
  destruct (ws_interval b x (fst n) H) as [H1 H2]. split; lra.
Qed.

Lemma relu_monotone : forall a b : Q, a <= b -> relu a <= relu b.
Proof.
  intros a b H. unfold relu. apply Q.max_le_compat_l. exact H.
Qed.

Definition relu_ibox (b : IBox) : IBox := map (fun iv => (relu (fst iv), relu (snd iv))) b.

Lemma relu_ibox_sound : forall (b : IBox) (y : list Q),
  in_ibox b y -> in_ibox (relu_ibox b) (map relu y).
Proof.
  intros b y H. unfold in_ibox, relu_ibox in *.
  induction H as [|iv a b' y' [Hlo Hhi] Hr IH]; cbn [map]; constructor; [| exact IH].
  cbn [fst snd]. split; apply relu_monotone; assumption.
Qed.

Lemma layer_forward_ibox : forall (L : Layer) (b : IBox) (x : list Q),
  in_ibox b x -> in_ibox (relu_ibox (layer_ibox L b)) (layer_forward L x).
Proof.
  intros L b x H. rewrite layer_forward_relu.
  apply relu_ibox_sound, layer_linear_ibox. exact H.
Qed.

(** Interval bounds of the outputs of a network: ReLU between layers, last layer linear. *)
Fixpoint net_ibox (net : list Layer) (b : IBox) : IBox :=
  match net with
  | nil => b
  | L :: rest =>
      match rest with
      | nil => layer_ibox L b
      | _ :: _ => net_ibox rest (relu_ibox (layer_ibox L b))
      end
  end.

Theorem net_ibox_sound : forall (net : list Layer) (b : IBox) (x : list Q),
  in_ibox b x -> in_ibox (net_ibox net b) (net_forward net x).
Proof.
  induction net as [|L rest IH]; intros b x H.
  - exact H.
  - destruct rest as [|L2 rest2].
    + cbn [net_ibox net_forward]. apply layer_linear_ibox. exact H.
    + change (in_ibox (net_ibox (L2 :: rest2) (relu_ibox (layer_ibox L b)))
                      (net_forward (L2 :: rest2) (layer_forward L x))).
      apply IH. apply layer_forward_ibox. exact H.
Qed.

(* ========================================================================= *)
(* 6. A whole box of inputs                                                  *)
(* ========================================================================= *)

(** Over the box, the lower end of output i is above the upper end of every other output
    by more than m. *)
Definition ibox_leads (i : nat) (m : Q) (ob : IBox) : Prop :=
  (i < length ob)%nat /\
  forall j : nat, (j < length ob)%nat -> j <> i ->
    snd (nth j ob (0, 0)) + m < fst (nth i ob (0, 0)).

Lemma ibox_leads_leads : forall (i : nat) (m : Q) (ob : IBox) (y : list Q),
  in_ibox ob y -> ibox_leads i m ob -> leads i m y.
Proof.
  intros i m ob y Hin [Hi Hl].
  pose proof (in_ibox_length ob y Hin) as Hlen.
  split; [lia |]. intros j Hj Hne.
  assert (Hj' : (j < length ob)%nat) by lia.
  destruct (in_ibox_nth ob y Hin j Hj') as [_ Hju].
  destruct (in_ibox_nth ob y Hin i Hi) as [Hil _].
  pose proof (Hl j Hj' Hne). lra.
Qed.

(** The interval box lies inside the symmetric box of step K1. *)
Definition ibox_within (R : Q) (b : IBox) : Prop :=
  Forall (fun iv => - R <= fst iv /\ snd iv <= R) b.

Lemma ibox_within_in_box : forall (R : Q) (b : IBox) (x : list Q),
  ibox_within R b -> in_ibox b x -> in_box R x.
Proof.
  intros R b x Hw Hin. unfold in_box, ibox_within, in_ibox in *.
  induction Hin as [|iv a b' x' [Hlo Hhi] Hr IH]; constructor.
  - inversion Hw as [|iv0 b0 [W1 W2] Hw0]; subst.
    apply Qabs_Qle_condition. split; lra.
  - apply IH. inversion Hw; assumption.
Qed.

(** ★ The region theorem: if over the box the interval bounds of the original network
    leave a lead of more than twice the bound of step K1, both networks give the answer
    i at every input of the box. *)
Theorem region_answer_preserved : forall (deltas : list Q) (net net' : list Layer)
    (b : IBox) (R : Q) (i : nat),
  0 <= R -> close_net deltas net net' -> ibox_within R b ->
  ibox_leads i (2 * net_bound deltas net (length b) R 0) (net_ibox net b) ->
  forall x : list Q, in_ibox b x ->
    top_index (net_forward net x) = i /\ top_index (net_forward net' x) = i.
Proof.
  intros deltas net net' b R i HR Hc Hw Hl x Hx.
  pose proof (in_ibox_length b x Hx) as Hlen. rewrite Hlen in Hl.
  apply (perturbed_answer_preserved deltas net net' x R i HR Hc
           (ibox_within_in_box R b x Hw Hx)).
  apply (ibox_leads_leads i _ (net_ibox net b)); [apply net_ibox_sound; exact Hx | exact Hl].
Qed.

Theorem region_quantized_answer_preserved : forall (steps : list Q) (net : list Layer)
    (b : IBox) (R : Q) (i : nat),
  0 <= R -> length steps = length net -> Forall (fun s => 0 < s) steps ->
  ibox_within R b ->
  ibox_leads i (2 * net_bound (half_steps steps) net (length b) R 0) (net_ibox net b) ->
  forall x : list Q, in_ibox b x ->
    top_index (net_forward net x) = i /\
    top_index (net_forward (quantize_net steps net) x) = i.
Proof.
  intros steps net b R i HR Hlen Hpos Hw Hl.
  apply (region_answer_preserved (half_steps steps) net (quantize_net steps net) b R i);
    try assumption.
  apply quantize_net_close; assumption.
Qed.

(* ========================================================================= *)
(* 7. The checker of the certificate                                         *)
(* ========================================================================= *)

Lemma nth_map_snd : forall (ob : IBox) (j : nat),
  nth j (map snd ob) 0 = snd (nth j ob (0, 0)).
Proof.
  intros ob j. exact (map_nth snd ob (0, 0) j).
Qed.

Definition ibox_leads_check (i : nat) (m : Q) (ob : IBox) : bool :=
  (i <? length ob)%nat && leads_from O i m (fst (nth i ob (0, 0))) (map snd ob).

Lemma ibox_leads_check_sound : forall (i : nat) (m : Q) (ob : IBox),
  ibox_leads_check i m ob = true -> ibox_leads i m ob.
Proof.
  intros i m ob H. unfold ibox_leads_check in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply Nat.ltb_lt in H1. split; [exact H1 |].
  intros j Hj Hne. rewrite <- nth_map_snd.
  apply (leads_from_sound (map snd ob) O i m _ H2 j).
  - rewrite length_map. exact Hj.
  - cbn. exact Hne.
Qed.

Definition ibox_within_check (R : Q) (b : IBox) : bool :=
  forallb (fun iv => Qle_bool (- R) (fst iv) && Qle_bool (snd iv) R) b.

Lemma ibox_within_check_sound : forall (R : Q) (b : IBox),
  ibox_within_check R b = true -> ibox_within R b.
Proof.
  intros R b H. unfold ibox_within_check in H. unfold ibox_within.
  apply Forall_forall. intros iv Hiv.
  pose proof (proj1 (forallb_forall _ b) H iv Hiv) as Hc. cbv beta in Hc.
  apply andb_true_iff in Hc. destruct Hc as [C1 C2].
  apply Qle_bool_iff in C1. apply Qle_bool_iff in C2. split; assumption.
Qed.

(** The checker: the steps of the layers, the original network, a box of inputs, the
    radius R of the symmetric box that contains it, the claimed answer i. *)
Definition certify (steps : list Q) (net : list Layer) (b : IBox) (R : Q) (i : nat) : bool :=
  Qle_bool 0 R
  && Nat.eqb (length steps) (length net)
  && forallb (fun s => ltb_Q 0 s) steps
  && ibox_within_check R b
  && ibox_leads_check i (2 * net_bound (half_steps steps) net (length b) R 0) (net_ibox net b).

(** ★ The theorem of the checker: if it accepts, then at every input of the box the
    original network and the quantized one give the answer i. *)
Theorem certify_sound : forall (steps : list Q) (net : list Layer) (b : IBox) (R : Q) (i : nat),
  certify steps net b R i = true ->
  forall x : list Q, in_ibox b x ->
    top_index (net_forward net x) = i /\
    top_index (net_forward (quantize_net steps net) x) = i.
Proof.
  intros steps net b R i H. unfold certify in H.
  apply andb_true_iff in H. destruct H as [H H5].
  apply andb_true_iff in H. destruct H as [H H4].
  apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply Qle_bool_iff in H1. apply Nat.eqb_eq in H2.
  apply (region_quantized_answer_preserved steps net b R i H1 H2).
  - apply Forall_forall. intros s Hs.
    apply ltb_Q_true. exact (proj1 (forallb_forall _ steps) H3 s Hs).
  - apply ibox_within_check_sound. exact H4.
  - apply ibox_leads_check_sound. exact H5.
Qed.

(** The checker for one input: the margin of the original network at x is compared with
    twice the bound of step K2. *)
Definition certify_point (steps : list Q) (net : list Layer) (x : list Q) (R : Q) (i : nat)
    : bool :=
  Qle_bool 0 R
  && Nat.eqb (length steps) (length net)
  && forallb (fun s => ltb_Q 0 s) steps
  && forallb (fun a => Qle_bool (Qabs a) R) x
  && leads_check i (2 * net_bound (half_steps steps) net (length x) R 0) (net_forward net x).

Theorem certify_point_sound : forall (steps : list Q) (net : list Layer) (x : list Q)
    (R : Q) (i : nat),
  certify_point steps net x R i = true ->
  top_index (net_forward net x) = i /\
  top_index (net_forward (quantize_net steps net) x) = i.
Proof.
  intros steps net x R i H. unfold certify_point in H.
  apply andb_true_iff in H. destruct H as [H H5].
  apply andb_true_iff in H. destruct H as [H H4].
  apply andb_true_iff in H. destruct H as [H H3].
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply Qle_bool_iff in H1. apply Nat.eqb_eq in H2.
  apply (quantized_answer_preserved steps net x R i H1 H2).
  - apply Forall_forall. intros s Hs.
    apply ltb_Q_true. exact (proj1 (forallb_forall _ steps) H3 s Hs).
  - unfold in_box. apply Forall_forall. intros a Ha.
    apply Qle_bool_iff. exact (proj1 (forallb_forall _ x) H4 a Ha).
  - apply leads_check_sound. exact H5.
Qed.

(* ========================================================================= *)
(* 8. Examples                                                               *)
(* ========================================================================= *)

(** The margin 2 * B is sharp: with a lead of exactly 2 * B the winner can be lost. *)
Example margin_two_B_sharp :
  close_vec 1 [2; 0] [1; 1] /\
  nth 1 [2; 0] 0 + 2 * 1 == nth 0 [2; 0] 0 /\
  ~ wins 0 [1; 1].
Proof.
  split; [| split].
  - unfold close_vec.
    constructor; [| constructor; [| constructor]]; apply Qle_bool_iff; reflexivity.
  - vm_compute. reflexivity.
  - intros [_ H]. specialize (H 1%nat). cbn [length nth] in H.
    assert (H' : 1 < 1) by (apply H; [lia | discriminate]).
    exact (Qlt_irrefl 1 H').
Qed.

(** A classifier 2-2-2; several of its weights do not lie on the grid with step 1/16. *)
Definition demo_classifier : list Layer :=
  [ [([9 # 10; -11 # 10], 1 # 20); ([-1; 6 # 5], -1 # 10)];
    [([1; -1 # 3], 0); ([-1 # 4; 1], 1 # 10)] ].

(** A box of inputs around the point (1, 0). *)
Definition demo_box : IBox := [(9 # 10, 11 # 10); (-1 # 10, 1 # 10)].

(** With step 1/16 on both layers the certificate is issued for the whole box. *)
Example demo_certified :
  certify [1 # 16; 1 # 16] demo_classifier demo_box (11 # 10) 0 = true.
Proof. vm_compute. reflexivity. Qed.

Example demo_region : forall x : list Q, in_ibox demo_box x ->
  top_index (net_forward demo_classifier x) = 0%nat /\
  top_index (net_forward (quantize_net [1 # 16; 1 # 16] demo_classifier) x) = 0%nat.
Proof.
  exact (certify_sound [1 # 16; 1 # 16] demo_classifier demo_box (11 # 10) 0%nat demo_certified).
Qed.

(** The two networks are different networks: at the point (1, 0) their outputs differ. *)
Example demo_networks_differ :
  nth 0 (net_forward demo_classifier [1; 0]) 0 == 19 # 20 /\
  nth 0 (net_forward (quantize_net [1 # 16; 1 # 16] demo_classifier) [1; 0]) 0 == 15 # 16.
Proof. split; vm_compute; reflexivity. Qed.

(** A coarser step: the certificate is not issued (which does not say that the answer
    changes). *)
Example demo_coarse_refused :
  certify [1 # 8; 1 # 8] demo_classifier demo_box (11 # 10) 0 = false.
Proof. vm_compute. reflexivity. Qed.

(** A wide box that reaches the boundary between the answers: not issued at any step
    tried — the interval bounds of the original network leave no lead there. *)
Example demo_wide_refused :
  certify [1 # 1024; 1 # 1024] demo_classifier [(1 # 2, 11 # 10); (-1 # 10, 1 # 2)] (11 # 10) 0
  = false.
Proof. vm_compute. reflexivity. Qed.

(** One input: the certificate for the point (0, 1) and the answer 1. *)
Example demo_point_certified :
  certify_point [1 # 16; 1 # 16] demo_classifier [0; 1] (11 # 10) 1 = true.
Proof. vm_compute. reflexivity. Qed.
