(** * WeightPerturbationBound.v — Output deviation of a network under bounded weight shifts as ToS System
    Elements: rational vectors (list Q); layers (list of neurons: weights and a bias);
              networks (lists of layers).
    Roles:    net and net' — two networks of one shape; deltas — the tolerance of every
              layer; R — the box of inputs; net_bound — the explicit rational bound.
    Rules:    if every weight and bias of layer l moves by at most delta_l and the input
              lies in the box, every output of net' is within net_bound of the output of
              net (net_perturbation).  The bound is computed from net, the box and the
              tolerances alone.
    Status:   Step K1 of the plan "compression with a machine-checked guarantee"
              (Книги/PLAN-Сжатие-и-квантование-с-гарантией.md, 3.2).
    STATUS: 38 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax Lqa Lia PeanoNat ZArith List.
From ToS Require Import stdlib.NeuralNet.
Import ListNotations.
Open Scope Q_scope.

(* ========================================================================= *)
(* DEFINITIONS (fixed by the audit, verbatim)                                *)
(* ========================================================================= *)

Fixpoint sum_abs (r : list Q) : Q :=
  match r with
  | nil => 0
  | w :: r' => Qabs w + sum_abs r'
  end.

Definition close_vec (eps : Q) (x x' : list Q) : Prop :=
  Forall2 (fun a a' => Qabs (a - a') <= eps) x x'.

Definition in_box (R : Q) (x : list Q) : Prop :=
  Forall (fun a => Qabs a <= R) x.

Definition close_layer (delta : Q) (L L' : Layer) : Prop :=
  Forall2 (fun n n' => close_vec delta (fst n) (fst n') /\ Qabs (snd n - snd n') <= delta) L L'.

Fixpoint layer_norm (L : Layer) : Q :=
  match L with
  | nil => 0
  | n :: L' => Qmax (sum_abs (fst n)) (layer_norm L')
  end.

Fixpoint layer_bias (L : Layer) : Q :=
  match L with
  | nil => 0
  | n :: L' => Qmax (Qabs (snd n)) (layer_bias L')
  end.

Definition step_eps (L : Layer) (n : nat) (delta R eps : Q) : Q :=
  layer_norm L * eps + inject_Z (Z.of_nat n) * delta * (R + eps) + delta.

Definition step_box (L : Layer) (R : Q) : Q :=
  layer_norm L * R + layer_bias L.

Fixpoint net_forward (net : list Layer) (x : list Q) : list Q :=
  match net with
  | nil => x
  | L :: rest =>
      match rest with
      | nil => layer_linear L x
      | _ :: _ => net_forward rest (layer_forward L x)
      end
  end.

Fixpoint close_net (deltas : list Q) (net net' : list Layer) : Prop :=
  match deltas, net, net' with
  | nil, nil, nil => True
  | d :: ds, L :: r, L' :: r' => 0 <= d /\ close_layer d L L' /\ close_net ds r r'
  | _, _, _ => False
  end.

Fixpoint net_bound (deltas : list Q) (net : list Layer) (n : nat) (R eps : Q) : Q :=
  match deltas, net with
  | d :: ds, L :: rest => net_bound ds rest (length L) (step_box L R) (step_eps L n d R eps)
  | _, _ => eps
  end.

(* ========================================================================= *)
(* AUXILIARY LEMMAS: absolute value and nonnegativity                        *)
(* ========================================================================= *)

Lemma abs_bounds : forall a : Q, a <= Qabs a /\ - a <= Qabs a.
Proof.
  intro a. split.
  - apply Qle_Qabs.
  - rewrite <- (Qabs_opp a). apply Qle_Qabs.
Qed.

Lemma abs_le_intro : forall a c : Q, a <= c -> - a <= c -> Qabs a <= c.
Proof.
  intros a c H1 H2. apply Qabs_Qle_condition. split; lra.
Qed.

Lemma abs_le_elim : forall a c : Q, Qabs a <= c -> - c <= a /\ a <= c.
Proof.
  intros a c H. apply Qabs_Qle_condition in H. exact H.
Qed.

(** |a| <= R and |a - a'| <= eps give |a'| <= R + eps. *)
Lemma abs_shift : forall a a' R eps : Q,
  Qabs a <= R -> Qabs (a - a') <= eps -> Qabs a' <= R + eps.
Proof.
  intros a a' R eps H1 H2.
  apply abs_le_elim in H1. apply abs_le_elim in H2.
  apply abs_le_intro; lra.
Qed.

Lemma abs_zero_le : forall c : Q, 0 <= c -> Qabs 0 <= c.
Proof. intros c H. exact H. Qed.

Lemma sum_abs_nonneg : forall r : list Q, 0 <= sum_abs r.
Proof.
  induction r as [|w r IH]; cbn [sum_abs].
  - apply Qle_refl.
  - pose proof (Qabs_nonneg w). lra.
Qed.

Lemma inject_nat_nonneg : forall n : nat, 0 <= inject_Z (Z.of_nat n).
Proof.
  intro n. change 0 with (inject_Z 0). rewrite <- Zle_Qle. lia.
Qed.

Lemma inject_len_cons : forall (a : Q) (l : list Q),
  inject_Z (Z.of_nat (length (a :: l))) == inject_Z (Z.of_nat (length l)) + 1.
Proof.
  intros a l. change (length (a :: l)) with (S (length l)).
  rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus. reflexivity.
Qed.

Lemma prod3_nonneg : forall a b c : Q, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= a * b * c.
Proof.
  intros a b c Ha Hb Hc.
  apply Qmult_le_0_compat; [apply Qmult_le_0_compat |]; assumption.
Qed.

(** A pointwise relation lifted through [map] on both sides. *)
Lemma Forall2_map_intro : forall (A B C D : Type) (P : A -> B -> Prop) (P' : C -> D -> Prop)
  (f : A -> C) (g : B -> D) (l : list A) (l' : list B),
  Forall2 P l l' -> (forall a b, In a l -> P a b -> P' (f a) (g b)) ->
  Forall2 P' (map f l) (map g l').
Proof.
  intros A B C D P P' f g l l' H.
  induction H as [|a b l l' Hab Hll IH]; intros Hf; cbn [map].
  - constructor.
  - constructor.
    + apply Hf; [left; reflexivity | exact Hab].
    + apply IH. intros a0 b0 Hin Hp. apply Hf; [right; exact Hin | exact Hp].
Qed.

(* ========================================================================= *)
(* ReLU                                                                      *)
(* ========================================================================= *)

Theorem relu_nonexpansive : forall a b : Q, Qabs (relu a - relu b) <= Qabs (a - b).
Proof.
  intros a b. unfold relu.
  destruct (abs_bounds (a - b)) as [H1 H2].
  apply abs_le_intro;
    destruct (Q.max_spec 0 a) as [[Ha Hma] | [Ha Hma]];
    destruct (Q.max_spec 0 b) as [[Hb Hmb] | [Hb Hmb]];
    rewrite Hma, Hmb; lra.
Qed.

Theorem relu_abs_le : forall a : Q, Qabs (relu a) <= Qabs a.
Proof.
  intro a. unfold relu.
  destruct (abs_bounds a) as [H1 H2].
  apply abs_le_intro;
    destruct (Q.max_spec 0 a) as [[Ha Hma] | [Ha Hma]]; rewrite Hma; lra.
Qed.

(* ========================================================================= *)
(* Layer norm and bias bound                                                 *)
(* ========================================================================= *)

Theorem layer_norm_nonneg : forall L : Layer, 0 <= layer_norm L.
Proof.
  induction L as [|n L IH]; cbn [layer_norm].
  - apply Qle_refl.
  - eapply Qle_trans; [exact IH | apply Q.le_max_r].
Qed.

Theorem layer_norm_spec : forall (L : Layer) (n : list Q * Q), In n L -> sum_abs (fst n) <= layer_norm L.
Proof.
  induction L as [|m L IH]; intros n Hin.
  - destruct Hin.
  - cbn [layer_norm]. destruct Hin as [Heq | Hin].
    + subst m. apply Q.le_max_l.
    + eapply Qle_trans; [exact (IH n Hin) | apply Q.le_max_r].
Qed.

Theorem layer_bias_nonneg : forall L : Layer, 0 <= layer_bias L.
Proof.
  induction L as [|n L IH]; cbn [layer_bias].
  - apply Qle_refl.
  - eapply Qle_trans; [exact IH | apply Q.le_max_r].
Qed.

Theorem layer_bias_spec : forall (L : Layer) (n : list Q * Q), In n L -> Qabs (snd n) <= layer_bias L.
Proof.
  induction L as [|m L IH]; intros n Hin.
  - destruct Hin.
  - cbn [layer_bias]. destruct Hin as [Heq | Hin].
    + subst m. apply Q.le_max_l.
    + eapply Qle_trans; [exact (IH n Hin) | apply Q.le_max_r].
Qed.

Lemma step_box_nonneg : forall (L : Layer) (R : Q), 0 <= R -> 0 <= step_box L R.
Proof.
  intros L R HR. unfold step_box.
  pose proof (Qmult_le_0_compat _ _ (layer_norm_nonneg L) HR) as H1.
  pose proof (layer_bias_nonneg L) as H2.
  lra.
Qed.

Lemma step_eps_nonneg : forall (L : Layer) (n : nat) (d R eps : Q),
  0 <= d -> 0 <= R -> 0 <= eps -> 0 <= step_eps L n d R eps.
Proof.
  intros L n d R eps Hd HR He. unfold step_eps.
  pose proof (Qmult_le_0_compat _ _ (layer_norm_nonneg L) He) as H1.
  assert (H2 : 0 <= inject_Z (Z.of_nat n) * d * (R + eps)).
  { apply prod3_nonneg; [apply inject_nat_nonneg | exact Hd | lra]. }
  lra.
Qed.

(* ========================================================================= *)
(* One neuron: the weighted sum under shifts of the input and the weights    *)
(* ========================================================================= *)

(** One product: a*w - a'*w' = w*(a - a') + a'*(w - w'), and |a'| <= R + eps. *)
Lemma term_perturb : forall a a' w w' delta eps R : Q,
  Qabs (a - a') <= eps -> Qabs (w - w') <= delta -> Qabs a <= R ->
  Qabs (a * w - a' * w') <= Qabs w * eps + delta * (R + eps).
Proof.
  intros a a' w w' delta eps R Ha Hw HR.
  assert (Ha' : Qabs a' <= R + eps) by exact (abs_shift a a' R eps HR Ha).
  assert (Heq : a * w - a' * w' == w * (a - a') + a' * (w - w')) by ring.
  rewrite Heq.
  eapply Qle_trans; [apply Qabs_triangle |].
  rewrite !Qabs_Qmult.
  apply Qplus_le_compat.
  - rewrite (Qmult_comm (Qabs w) (Qabs (a - a'))), (Qmult_comm (Qabs w) eps).
    apply Qmult_le_compat_r; [exact Ha | apply Qabs_nonneg].
  - rewrite (Qmult_comm delta (R + eps)).
    apply Qmult_le_compat_nonneg; split; try assumption; apply Qabs_nonneg.
Qed.

(** [Statistics.weighted_sum] truncates to the shorter list; both pairs have equal lengths,
    so the truncations agree and every summand obeys [term_perturb]. *)
Lemma ws_perturb : forall (x x' r r' : list Q) (delta eps R : Q),
  0 <= delta -> 0 <= eps -> 0 <= R ->
  close_vec eps x x' -> close_vec delta r r' -> in_box R x ->
  Qabs (Statistics.weighted_sum x r - Statistics.weighted_sum x' r')
    <= sum_abs r * eps + inject_Z (Z.of_nat (length x)) * delta * (R + eps).
Proof.
  induction x as [|a x IH]; intros x' r r' delta eps R Hd He HR Hx Hr HB;
    unfold close_vec, in_box in *.
  - inversion Hx; subst.
    cbn [Statistics.weighted_sum]. apply abs_zero_le.
    pose proof (Qmult_le_0_compat _ _ (sum_abs_nonneg r) He) as H1.
    assert (H2 : 0 <= inject_Z (Z.of_nat (length (@nil Q))) * delta * (R + eps)).
    { apply prod3_nonneg; [apply inject_nat_nonneg | exact Hd | lra]. }
    lra.
  - inversion Hx as [|a0 a' x0 x0' Ha Hx0]; subst.
    inversion HB as [|a1 x1 HBa HB0]; subst.
    destruct r as [|w r].
    + inversion Hr; subst.
      cbn [Statistics.weighted_sum sum_abs]. apply abs_zero_le.
      assert (H2 : 0 <= inject_Z (Z.of_nat (length (a :: x))) * delta * (R + eps)).
      { apply prod3_nonneg; [apply inject_nat_nonneg | exact Hd | lra]. }
      lra.
    + inversion Hr as [|w0 w' r0 r0' Hw Hr0]; subst.
      cbn [Statistics.weighted_sum sum_abs].
      pose proof (term_perturb a a' w w' delta eps R Ha Hw HBa) as Ht.
      pose proof (IH x0' r r0' delta eps R Hd He HR Hx0 Hr0 HB0) as Hs.
      rewrite inject_len_cons.
      assert (Heq : a * w + Statistics.weighted_sum x r - (a' * w' + Statistics.weighted_sum x0' r0')
                    == (a * w - a' * w') + (Statistics.weighted_sum x r - Statistics.weighted_sum x0' r0')) by ring.
      rewrite Heq.
      eapply Qle_trans; [apply Qabs_triangle |].
      assert (Hrhs : (Qabs w + sum_abs r) * eps
                       + (inject_Z (Z.of_nat (length x)) + 1) * delta * (R + eps)
                     == (Qabs w * eps + delta * (R + eps))
                       + (sum_abs r * eps + inject_Z (Z.of_nat (length x)) * delta * (R + eps)))
        by ring.
      rewrite Hrhs.
      apply Qplus_le_compat; assumption.
Qed.

Lemma neuron_perturb : forall (r r' x x' : list Q) (b b' delta eps R : Q),
  0 <= delta -> 0 <= eps -> 0 <= R ->
  close_vec delta r r' -> Qabs (b - b') <= delta ->
  close_vec eps x x' -> in_box R x ->
  Qabs (neuron_linear r x b - neuron_linear r' x' b')
    <= sum_abs r * eps + inject_Z (Z.of_nat (length x)) * delta * (R + eps) + delta.
Proof.
  intros r r' x x' b b' delta eps R Hd He HR Hr Hb Hx HB.
  unfold neuron_linear.
  assert (Heq : Statistics.weighted_sum x r + b - (Statistics.weighted_sum x' r' + b')
                == (Statistics.weighted_sum x r - Statistics.weighted_sum x' r') + (b - b')) by ring.
  rewrite Heq.
  eapply Qle_trans; [apply Qabs_triangle |].
  apply Qplus_le_compat; [apply ws_perturb; assumption | exact Hb].
Qed.

(** The box: |r . x| <= sum_abs r * R. *)
Lemma ws_box : forall (x r : list Q) (R : Q), 0 <= R -> in_box R x ->
  Qabs (Statistics.weighted_sum x r) <= sum_abs r * R.
Proof.
  induction x as [|a x IH]; intros r R HR HB; unfold in_box in *.
  - cbn [Statistics.weighted_sum]. apply abs_zero_le.
    exact (Qmult_le_0_compat _ _ (sum_abs_nonneg r) HR).
  - inversion HB as [|a0 x0 Ha HB0]; subst.
    destruct r as [|w r].
    + cbn [Statistics.weighted_sum sum_abs]. apply abs_zero_le.
      exact (Qmult_le_0_compat _ _ (Qle_refl 0) HR).
    + cbn [Statistics.weighted_sum sum_abs].
      eapply Qle_trans; [apply Qabs_triangle |].
      rewrite Qabs_Qmult.
      assert (Hrhs : (Qabs w + sum_abs r) * R == R * Qabs w + sum_abs r * R) by ring.
      rewrite Hrhs.
      apply Qplus_le_compat.
      * apply Qmult_le_compat_r; [exact Ha | apply Qabs_nonneg].
      * apply IH; assumption.
Qed.

(* ========================================================================= *)
(* One layer                                                                 *)
(* ========================================================================= *)

Theorem layer_linear_perturbation : forall (L L' : Layer) (x x' : list Q) (delta eps R : Q), 0 <= delta -> 0 <= eps -> 0 <= R -> close_layer delta L L' -> close_vec eps x x' -> in_box R x -> close_vec (step_eps L (length x) delta R eps) (layer_linear L x) (layer_linear L' x').
Proof.
  intros L L' x x' delta eps R Hd He HR HL Hx HB.
  unfold close_vec at 1. unfold layer_linear.
  apply Forall2_map_intro
    with (P := fun n n' => close_vec delta (fst n) (fst n') /\ Qabs (snd n - snd n') <= delta);
    [exact HL |].
  intros n n' Hin [Hw Hb]. cbv beta.
  eapply Qle_trans;
    [exact (neuron_perturb (fst n) (fst n') x x' (snd n) (snd n') delta eps R Hd He HR Hw Hb Hx HB) |].
  unfold step_eps.
  apply Qplus_le_compat; [apply Qplus_le_compat |]; try apply Qle_refl.
  apply Qmult_le_compat_r; [apply layer_norm_spec; exact Hin | exact He].
Qed.

Lemma layer_forward_relu : forall (L : Layer) (x : list Q),
  layer_forward L x = map relu (layer_linear L x).
Proof.
  intros L x. unfold layer_forward, layer_linear, neuron_relu.
  rewrite map_map. reflexivity.
Qed.

Lemma close_vec_relu : forall (eps : Q) (y y' : list Q),
  close_vec eps y y' -> close_vec eps (map relu y) (map relu y').
Proof.
  intros eps y y' H. unfold close_vec in *.
  apply Forall2_map_intro with (P := fun a a' => Qabs (a - a') <= eps); [exact H |].
  intros a b _ Hab. cbv beta in *.
  eapply Qle_trans; [apply relu_nonexpansive | exact Hab].
Qed.

Theorem layer_forward_perturbation : forall (L L' : Layer) (x x' : list Q) (delta eps R : Q), 0 <= delta -> 0 <= eps -> 0 <= R -> close_layer delta L L' -> close_vec eps x x' -> in_box R x -> close_vec (step_eps L (length x) delta R eps) (layer_forward L x) (layer_forward L' x').
Proof.
  intros L L' x x' delta eps R Hd He HR HL Hx HB.
  rewrite !layer_forward_relu.
  apply close_vec_relu.
  apply layer_linear_perturbation; assumption.
Qed.

Theorem layer_linear_box : forall (L : Layer) (x : list Q) (R : Q), 0 <= R -> in_box R x -> in_box (step_box L R) (layer_linear L x).
Proof.
  intros L x R HR HB.
  unfold in_box at 1. unfold layer_linear.
  apply Forall_forall. intros y Hy.
  apply in_map_iff in Hy. destruct Hy as [n [Hn Hin]]. subst y.
  unfold neuron_linear, step_box.
  eapply Qle_trans; [apply Qabs_triangle |].
  apply Qplus_le_compat.
  - eapply Qle_trans; [exact (ws_box x (fst n) R HR HB) |].
    apply Qmult_le_compat_r; [apply layer_norm_spec; exact Hin | exact HR].
  - apply layer_bias_spec. exact Hin.
Qed.

Theorem layer_forward_box : forall (L : Layer) (x : list Q) (R : Q), 0 <= R -> in_box R x -> in_box (step_box L R) (layer_forward L x).
Proof.
  intros L x R HR HB.
  pose proof (layer_linear_box L x R HR HB) as H.
  rewrite layer_forward_relu.
  unfold in_box in *.
  apply Forall_forall. intros y Hy.
  apply in_map_iff in Hy. destruct Hy as [z [Hz Hin]]. subst y.
  rewrite Forall_forall in H.
  eapply Qle_trans; [apply relu_abs_le | exact (H z Hin)].
Qed.

(* ========================================================================= *)
(* The network                                                               *)
(* ========================================================================= *)

Theorem net_forward_two_layers : forall (hidden output : Layer) (x : list Q), net_forward [hidden; output] x = two_layer_forward hidden output x.
Proof.
  intros hidden output x. reflexivity.
Qed.

Theorem net_perturbation_gen : forall (deltas : list Q) (net net' : list Layer) (x x' : list Q) (R eps : Q), 0 <= R -> 0 <= eps -> close_net deltas net net' -> in_box R x -> close_vec eps x x' -> close_vec (net_bound deltas net (length x) R eps) (net_forward net x) (net_forward net' x').
Proof.
  induction deltas as [|d ds IH]; intros net net' x x' R eps HR He Hc HB Hx.
  - destruct net as [|L r]; destruct net' as [|L' r']; cbn [close_net] in Hc;
      try contradiction.
    exact Hx.
  - destruct net as [|L r]; destruct net' as [|L' r']; cbn [close_net] in Hc;
      try contradiction.
    destruct Hc as [Hd [HL Hc]].
    destruct r as [|L2 r2].
    + (* last layer: linear, no ReLU *)
      destruct ds as [|d2 ds2]; destruct r' as [|L2' r2']; cbn [close_net] in Hc;
        try contradiction.
      exact (layer_linear_perturbation L L' x x' d eps R Hd He HR HL Hx HB).
    + (* hidden layer: ReLU, then the rest of the network *)
      destruct r' as [|L2' r2'].
      * destruct ds as [|d2 ds2]; cbn [close_net] in Hc; contradiction.
      * pose proof (IH (L2 :: r2) (L2' :: r2') (layer_forward L x) (layer_forward L' x')
                       (step_box L R) (step_eps L (length x) d R eps)
                       (step_box_nonneg L R HR)
                       (step_eps_nonneg L (length x) d R eps Hd HR He)
                       Hc
                       (layer_forward_box L x R HR HB)
                       (layer_forward_perturbation L L' x x' d eps R Hd He HR HL Hx HB))
          as H.
        rewrite layer_forward_length in H.
        exact H.
Qed.

Lemma close_vec_refl : forall x : list Q, close_vec 0 x x.
Proof.
  unfold close_vec. induction x as [|a x IH]; constructor.
  - cbv beta. assert (H : a - a == 0) by ring. rewrite H. apply Qle_refl.
  - exact IH.
Qed.

Theorem net_perturbation : forall (deltas : list Q) (net net' : list Layer) (x : list Q) (R : Q), 0 <= R -> close_net deltas net net' -> in_box R x -> close_vec (net_bound deltas net (length x) R 0) (net_forward net x) (net_forward net' x).
Proof.
  intros deltas net net' x R HR Hc HB.
  apply net_perturbation_gen;
    [exact HR | apply Qle_refl | exact Hc | exact HB | apply close_vec_refl].
Qed.

Lemma Forall2_close_net : forall (delta : Q) (net net' : list Layer),
  0 <= delta -> Forall2 (close_layer delta) net net' ->
  close_net (repeat delta (length net)) net net'.
Proof.
  intros delta net net' Hd H.
  induction H as [|L L' r r' HL Hr IH]; cbn [length repeat close_net].
  - exact I.
  - split; [exact Hd | split; [exact HL | exact IH]].
Qed.

Theorem net_perturbation_uniform : forall (delta : Q) (net net' : list Layer) (x : list Q) (R : Q), 0 <= delta -> 0 <= R -> Forall2 (close_layer delta) net net' -> in_box R x -> close_vec (net_bound (repeat delta (length net)) net (length x) R 0) (net_forward net x) (net_forward net' x).
Proof.
  intros delta net net' x R Hd HR H HB.
  apply net_perturbation; [exact HR | apply Forall2_close_net; assumption | exact HB].
Qed.

(* ========================================================================= *)
(* The budget in closed form for one and two layers                          *)
(* ========================================================================= *)

Theorem net_bound_one_layer : forall (d : Q) (L : Layer) (n : nat) (R : Q), net_bound [d] [L] n R 0 == inject_Z (Z.of_nat n) * d * R + d.
Proof.
  intros d L n R. unfold net_bound, step_eps. ring.
Qed.

Theorem net_bound_two_layers : forall (d1 d2 : Q) (L1 L2 : Layer) (n : nat) (R : Q), net_bound [d1; d2] [L1; L2] n R 0 == layer_norm L2 * (inject_Z (Z.of_nat n) * d1 * R + d1) + inject_Z (Z.of_nat (length L1)) * d2 * (layer_norm L1 * R + layer_bias L1 + inject_Z (Z.of_nat n) * d1 * R + d1) + d2.
Proof.
  intros d1 d2 L1 L2 n R. unfold net_bound, step_eps, step_box. ring.
Qed.

(* ========================================================================= *)
(* The bound is attained                                                     *)
(* ========================================================================= *)

(** One neuron [1; 1] + 0 against [11/10; 11/10] + 1/10, input [3; 3], delta = 1/10:
    the budget 2 * (1/10) * 3 + 1/10 = 7/10 is the actual deviation. *)
Example bound_attained_value : net_bound [1#10] [[([1; 1], 0)]] 2 3 0 == 7#10.
Proof. vm_compute. reflexivity. Qed.

Example bound_attained_outputs : nth 0 (net_forward [[([11#10; 11#10], 1#10)]] [3; 3]) 0 - nth 0 (net_forward [[([1; 1], 0)]] [3; 3]) 0 == 7#10.
Proof. vm_compute. reflexivity. Qed.
