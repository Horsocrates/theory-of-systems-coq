(** * CantorNormalForm.v — Constructive Cantor Normal Form below epsilon_0,
      Termination of Decreasing Normal-Form Sequences (the well-foundedness core of the
      Kirby–Paris hydra argument; the hydra game itself is not formalized here),
      and Goodstein's Theorem (Part X.5–X.6, Direction X-Д)

    Elements: Cantor Normal Form trees t : CTree (0 or omega^e * (c+1) + r);
              hereditary base-B evaluations eval_hbase B t and encodings to_hbase B n
    Roles:    is_cnf t = strictly decreasing exponent invariant of Cantor Normal Form;
              lt_cnf = strict lexicographic well-ordering of ordinals below epsilon_0;
              valid_hbase B t = hereditary base-B representation with digits < B
    Rules:    (1) Gentzen's Well-Foundedness (wf_lt_cnf): lt_cnf is constructively
                  well-founded on CTree (pure structural Acc induction, 0 axioms!);
              (2) Embedding into Ordinal.v / OrdinalOrders.v (ctree_to_ord) and
                  strict bounding of every CTree below the finite omega-tower of epsilon_0;
              (3) Termination of decreasing CNF sequences (decreasing_cnf_sequence_terminates,
                  named hydra_battle_terminates before 04.12.2026): EVERY strictly
                  ctree_lt-decreasing sequence of CNF trees reaches 0 in finitely many steps —
                  the well-foundedness core of the Kirby–Paris hydra argument; the hydra game
                  itself (cutting heads, regrowth) and the decrease of its moves are NOT
                  formalized here;
              (4) Exact Hereditary Base Representation (to_hbase_spec, valid_hbase_unique)
                  and Strict Base-B Order Reflection (eval_hbase_mono, eval_hbase_lt_reflect);
              (5) Goodstein's Theorem (goodstein_sequence_terminates): for EVERY base
                  b0 >= 2 and EVERY starting natural number n0, the numerical Goodstein
                  sequence climbs (e.g. G(4): 4 -> 26 -> 41 -> ...) yet provably hits 0
                  at a finite step K — proved constructively in Rocq with 0 axioms,
                  without ZFC transfinite sets, Choice, or Excluded Middle!

    STATUS: 39 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Lia PeanoNat Compare_dec Wf_nat List Wellfounded.
From ToS Require Import foundation.Ordinal foundation.OrdinalOrders.
Import ListNotations.

(* ===================================================================== *)
(*  Part I: Cantor Normal Form Trees (< epsilon_0) & Order Properties     *)
(* ===================================================================== *)

(** [CNode e c r] represents the ordinal [omega^e * (S c) + r]. *)
Inductive CTree : Set :=
  | CZero : CTree
  | CNode : CTree -> nat -> CTree -> CTree.

Lemma ctree_eq_dec : forall a b : CTree, {a = b} + {a <> b}.
Proof.
  decide equality. apply Nat.eq_dec.
Qed.

(** Strict lexicographic order on Cantor trees. *)
Inductive ctree_lt : CTree -> CTree -> Prop :=
  | ct_zero_node : forall e c r,
      ctree_lt CZero (CNode e c r)
  | ct_exp_lt    : forall e1 c1 r1 e2 c2 r2,
      ctree_lt e1 e2 -> ctree_lt (CNode e1 c1 r1) (CNode e2 c2 r2)
  | ct_coeff_lt  : forall e c1 r1 c2 r2,
      (c1 < c2)%nat -> ctree_lt (CNode e c1 r1) (CNode e c2 r2)
  | ct_rest_lt   : forall e c r1 r2,
      ctree_lt r1 r2 -> ctree_lt (CNode e c r1) (CNode e c r2).

Definition ctree_le (a b : CTree) : Prop := ctree_lt a b \/ a = b.

Lemma ctree_lt_irrefl : forall a : CTree, ~ ctree_lt a a.
Proof.
  induction a as [| e IHe c r IHr]; intro H; inversion H; subst; try lia; eauto.
Qed.

Lemma ctree_lt_trans : forall a b d : CTree,
  ctree_lt a b -> ctree_lt b d -> ctree_lt a d.
Proof.
  intros a b d Hab. revert d.
  induction Hab as [e c r | e1 c1 r1 e2 c2 r2 He IHe | e c1 r1 c2 r2 Hc | e c r1 r2 Hr IHr];
    intros d Hbd; inversion Hbd; subst;
    try (apply ct_zero_node);
    try (apply ct_exp_lt; eauto; fail);
    try (apply ct_coeff_lt; lia);
    try (apply ct_rest_lt; eauto; fail).
Qed.

Lemma ctree_lt_trichotomy : forall a b : CTree,
  {ctree_lt a b} + {a = b} + {ctree_lt b a}.
Proof.
  induction a as [| e1 IHe c1 r1 IHr]; intros [| e2 c2 r2].
  - left; right; reflexivity.
  - left; left; apply ct_zero_node.
  - right; apply ct_zero_node.
  - destruct (IHe e2) as [[He_lt | ->] | He_gt].
    + left; left; apply ct_exp_lt, He_lt.
    + destruct (lt_eq_lt_dec c1 c2) as [[Hc_lt | ->] | Hc_gt].
      * left; left; apply ct_coeff_lt, Hc_lt.
      * destruct (IHr r2) as [[Hr_lt | ->] | Hr_gt].
        -- left; left; apply ct_rest_lt, Hr_lt.
        -- left; right; reflexivity.
        -- right; apply ct_rest_lt, Hr_gt.
      * right; apply ct_coeff_lt, Hc_gt.
    + right; apply ct_exp_lt, He_gt.
Qed.

(** Cantor Normal Form invariant: exponents strictly decrease along each spine. *)
Definition head_exp_lt (e r : CTree) : Prop :=
  match r with
  | CZero => True
  | CNode e2 _ _ => ctree_lt e2 e
  end.

Fixpoint is_cnf (t : CTree) : Prop :=
  match t with
  | CZero => True
  | CNode e _ r => is_cnf e /\ is_cnf r /\ head_exp_lt e r
  end.

Fixpoint all_exps_lt (e t : CTree) : Prop :=
  match t with
  | CZero => True
  | CNode e' _ r' => ctree_lt e' e /\ all_exps_lt e r'
  end.

Lemma head_lt_implies_all_exps_lt : forall r e : CTree,
  is_cnf r -> head_exp_lt e r -> all_exps_lt e r.
Proof.
  induction r as [| e2 _ c2 r2 IHr]; intros e Hr Hhead; cbn in *.
  - exact I.
  - destruct Hr as [_ [Hr2 Hh2]].
    split; [ exact Hhead | ].
    apply IHr; [ exact Hr2 | ].
    destruct r2 as [| e3 c3 r3]; cbn in *; [ exact I | ].
    exact (ctree_lt_trans e3 e2 e Hh2 Hhead).
Qed.

Lemma all_exps_lt_trans : forall t e1 e2 : CTree,
  all_exps_lt e1 t -> ctree_lt e1 e2 -> all_exps_lt e2 t.
Proof.
  induction t as [| e' _ c' r' IH]; intros e1 e2 Hall Hlt; cbn in *.
  - exact I.
  - destruct Hall as [He' Hr'].
    split; [ exact (ctree_lt_trans e' e1 e2 He' Hlt) | exact (IH e1 e2 Hr' Hlt) ].
Qed.

(* ===================================================================== *)
(*  Part II: Gentzen's Well-Foundedness of CNF (< epsilon_0), 0 Axioms!   *)
(* ===================================================================== *)

Definition lt_cnf (a b : CTree) : Prop :=
  is_cnf a /\ ctree_lt a b.

Lemma acc_lt_cnf_zero : Acc lt_cnf CZero.
Proof.
  constructor. intros u [_ Hlt]. inversion Hlt.
Qed.

(** Structural helper: once all exponents < e are known to build accessible
    nodes over accessible remainders, ANY CNF tree whose top-level exponents
    all lie below e is immediately accessible! *)
Lemma acc_all_exps_lt : forall (e : CTree),
  (forall e', lt_cnf e' e ->
    forall c' r', is_cnf r' -> Acc lt_cnf r' -> Acc lt_cnf (CNode e' c' r')) ->
  forall t : CTree, is_cnf t -> all_exps_lt e t -> Acc lt_cnf t.
Proof.
  intros e IHe t.
  induction t as [| e' _ c' r' IHt]; intros Ht Hall.
  - exact acc_lt_cnf_zero.
  - cbn in Ht, Hall.
    destruct Ht as [He'_cnf [Hr'_cnf _]].
    destruct Hall as [He'_lt Hr'_all].
    apply (IHe e' (conj He'_cnf He'_lt) c' r' Hr'_cnf).
    exact (IHt Hr'_cnf Hr'_all).
Qed.

(** Nested structural accessibility induction on (Acc e, nat-wf c, Acc r). *)
Lemma acc_cnode : forall e : CTree,
  Acc lt_cnf e -> is_cnf e ->
  forall (c : nat) (r : CTree),
    is_cnf r -> Acc lt_cnf r -> Acc lt_cnf (CNode e c r).
Proof.
  intros e He.
  induction He as [e _ IHe].
  intro He_cnf.
  assert (IHe' : forall e', lt_cnf e' e ->
            forall c' r', is_cnf r' -> Acc lt_cnf r' -> Acc lt_cnf (CNode e' c' r')).
  { intros e' He' c' r' Hr'_cnf Hr'_acc.
    exact (IHe e' He' (proj1 He') c' r' Hr'_cnf Hr'_acc). }
  intro c.
  induction (lt_wf c) as [c _ IHc].
  intros r Hr_cnf Hr_acc.
  revert Hr_cnf.
  induction Hr_acc as [r _ IHr]; intro Hr_cnf.
  constructor. intros u [Hu_cnf Hlt].
  inversion Hlt as [| e1 c1 r1 e2 c2 r2 He_lt | e0 c1 r1 c2 r2 Hc_lt | e0 c0 r1 r2 Hr_lt]; subst.
  - (* u = CZero *)
    exact acc_lt_cnf_zero.
  - (* u = CNode e1 c1 r1 with e1 < e *)
    apply (acc_all_exps_lt e IHe' (CNode e1 c1 r1) Hu_cnf).
    cbn in Hu_cnf |- *.
    destruct Hu_cnf as [_ [Hr1_cnf Hhead1]].
    split; [ exact He_lt | ].
    exact (all_exps_lt_trans r1 e1 e
             (head_lt_implies_all_exps_lt r1 e1 Hr1_cnf Hhead1) He_lt).
  - (* u = CNode e c1 r1 with c1 < c *)
    cbn in Hu_cnf. destruct Hu_cnf as [_ [Hr1_cnf Hhead1]].
    apply (IHc c1 Hc_lt r1 Hr1_cnf).
    exact (acc_all_exps_lt e IHe' r1 Hr1_cnf
             (head_lt_implies_all_exps_lt r1 e Hr1_cnf Hhead1)).
  - (* u = CNode e c r1 with r1 < r *)
    cbn in Hu_cnf. destruct Hu_cnf as [_ [Hr1_cnf _]].
    exact (IHr r1 (conj Hr1_cnf Hr_lt) Hr1_cnf).
Qed.

Lemma acc_lt_cnf_all_cnf : forall t : CTree, is_cnf t -> Acc lt_cnf t.
Proof.
  induction t as [| e IHe c r IHr]; intro Ht.
  - exact acc_lt_cnf_zero.
  - cbn in Ht. destruct Ht as [He [Hr _]].
    exact (acc_cnode e (IHe He) He c r Hr (IHr Hr)).
Qed.

(** ★★ GENTZEN'S EPSILON_0 WELL-FOUNDEDNESS THEOREM (0 axioms!): *)
Theorem wf_lt_cnf : well_founded lt_cnf.
Proof.
  intro t. constructor. intros u [Hu_cnf Hlt].
  exact (acc_lt_cnf_all_cnf u Hu_cnf).
Qed.

(* ===================================================================== *)
(*  Part III: Embedding into Ordinal.v / epsilon_0 & decreasing sequences *)
(* ===================================================================== *)

Fixpoint ctree_to_ord (t : CTree) : Ord :=
  match t with
  | CZero => OZero
  | CNode e c r =>
      ord_add (ord_mul (ord_exp omega (ctree_to_ord e)) (nat_to_ord (S c)))
              (ctree_to_ord r)
  end.

Definition nat_to_ctree (n : nat) : CTree :=
  match n with
  | O => CZero
  | S c => CNode CZero c CZero
  end.

Lemma nat_to_ctree_is_cnf : forall n : nat, is_cnf (nat_to_ctree n).
Proof.
  destruct n; cbn; tauto.
Qed.

Lemma ctree_to_ord_nat : forall n : nat,
  ctree_to_ord (nat_to_ctree n) = nat_to_ord n.
Proof.
  destruct n as [| c]; [ reflexivity | ].
  cbn [nat_to_ctree ctree_to_ord ord_exp ord_add].
  exact (mul_one_numeral (S c)).
Qed.

Corollary ctree_nat_lt_epsilon_0 : forall n : nat,
  olt (ctree_to_ord (nat_to_ctree n)) epsilon_0.
Proof.
  intro n. rewrite ctree_to_ord_nat.
  exact (olt_trans _ omega _ (olt_nat_omega n) olt_omega_epsilon_0).
Qed.

(** Finite stages of the epsilon_0 omega-tower inside CTree:
    0, 1 = omega^0, omega = omega^1, omega^omega, omega^(omega^omega), ... *)
Fixpoint ctree_tower (n : nat) : CTree :=
  match n with
  | O => CZero
  | S n' => CNode (ctree_tower n') 0 CZero
  end.

Fixpoint ctree_exp_depth (t : CTree) : nat :=
  match t with
  | CZero => 0
  | CNode e _ r => Nat.max (S (ctree_exp_depth e)) (ctree_exp_depth r)
  end.

Lemma ctree_tower_is_cnf : forall n : nat, is_cnf (ctree_tower n).
Proof.
  induction n as [| n IH]; cbn; [ exact I | split; [ exact IH | tauto ] ].
Qed.

Lemma ctree_tower_strict_mono : forall m n : nat,
  (m < n)%nat -> ctree_lt (ctree_tower m) (ctree_tower n).
Proof.
  induction m as [| m IHm]; intros [| n] Hlt; try lia; cbn [ctree_tower].
  - apply ct_zero_node.
  - apply ct_exp_lt, IHm; lia.
Qed.

Lemma ctree_tower_mono_le : forall m n : nat,
  (m <= n)%nat -> ctree_le (ctree_tower m) (ctree_tower n).
Proof.
  intros m n Hle.
  destruct (Nat.eq_dec m n) as [-> | Hne].
  - right; reflexivity.
  - left; apply ctree_tower_strict_mono; lia.
Qed.

(** Every Cantor tree t lies strictly below stage S (ctree_exp_depth t) of the
    epsilon_0 omega-tower! *)
Theorem ctree_bounded_by_epsilon_0_tower : forall t : CTree,
  ctree_lt t (ctree_tower (S (ctree_exp_depth t))).
Proof.
  induction t as [| e IHe c r _]; cbn [ctree_exp_depth ctree_tower].
  - apply ct_zero_node.
  - apply ct_exp_lt.
    assert (Hle : (S (ctree_exp_depth e) <= Nat.max (S (ctree_exp_depth e)) (ctree_exp_depth r))%nat)
      by apply Nat.le_max_l.
    destruct (ctree_tower_mono_le _ _ Hle) as [Hlt | Heq].
    + exact (ctree_lt_trans _ _ _ IHe Hlt).
    + rewrite <- Heq. exact IHe.
Qed.

(** ★ Termination of decreasing CNF sequences (0 axioms):
    Any sequence (h : nat -> CTree) of valid CNF trees in which every non-zero tree
    is followed by a strictly smaller CNF tree terminates at CZero. This is the
    well-foundedness core of the Kirby–Paris hydra argument: IF every move of a hydra
    battle strictly decreases the CNF tree, the battle ends. The game itself and the
    decrease of its moves are not formalized in this file. *)
Theorem decreasing_cnf_sequence_terminates : forall (h : nat -> CTree),
  is_cnf (h 0%nat) ->
  (forall n : nat, h n <> CZero -> is_cnf (h (S n)) /\ ctree_lt (h (S n)) (h n)) ->
  exists N : nat, h N = CZero.
Proof.
  intros h H0 Hstep.
  assert (Hgen : forall t : CTree,
    forall k : nat, h k = t -> is_cnf t -> exists N : nat, h N = CZero).
  { intro t.
    induction (wf_lt_cnf t) as [t _ IHt].
    intros k Hk Ht_cnf.
    destruct (ctree_eq_dec t CZero) as [-> | Hnz].
    - exists k. exact Hk.
    - assert (Hhk_nz : h k <> CZero) by congruence.
      destruct (Hstep k Hhk_nz) as [HS_cnf HS_lt].
      rewrite Hk in HS_lt.
      exact (IHt (h (S k)) (conj HS_cnf HS_lt) (S k) eq_refl HS_cnf). }
  exact (Hgen (h 0%nat) 0%nat eq_refl H0).
Qed.

(* ===================================================================== *)
(*  Part IV: Hereditary Base-B Representation & Strict Order Reflection   *)
(* ===================================================================== *)

Fixpoint eval_hbase (B : nat) (t : CTree) : nat :=
  match t with
  | CZero => 0
  | CNode e c r => (S c) * Nat.pow B (eval_hbase B e) + eval_hbase B r
  end.

Fixpoint valid_hbase (B : nat) (t : CTree) : Prop :=
  match t with
  | CZero => True
  | CNode e c r =>
      (S c < B)%nat /\ valid_hbase B e /\ valid_hbase B r /\ head_exp_lt e r
  end.

Lemma valid_hbase_is_cnf : forall (B : nat) (t : CTree),
  valid_hbase B t -> is_cnf t.
Proof.
  intros B t.
  induction t as [| e IHe c r IHr]; intro Hv; cbn in *.
  - exact I.
  - destruct Hv as [_ [He [Hr Hh]]].
    exact (conj (IHe He) (conj (IHr Hr) Hh)).
Qed.

Lemma valid_hbase_bump : forall (B B' : nat) (t : CTree),
  (B <= B')%nat -> valid_hbase B t -> valid_hbase B' t.
Proof.
  intros B B' t Hle.
  induction t as [| e IHe c r IHr]; intro Hv; cbn in *.
  - exact I.
  - destruct Hv as [Hc [He [Hr Hh]]].
    split; [ lia | split; [ exact (IHe He) | split; [ exact (IHr Hr) | exact Hh ] ] ].
Qed.

Lemma pow_pos_ge2 : forall B k : nat,
  (2 <= B)%nat -> (1 <= Nat.pow B k)%nat.
Proof.
  intros B k HB.
  induction k as [| k IH]; cbn [Nat.pow]; [ lia | nia ].
Qed.

Lemma pow_strict_mono_ge2 : forall B a b : nat,
  (2 <= B)%nat -> (a < b)%nat -> (Nat.pow B a < Nat.pow B b)%nat.
Proof.
  intros B a b HB Hlt.
  induction Hlt as [| b Hlt IH]; cbn [Nat.pow].
  - pose proof (pow_pos_ge2 B a HB). nia.
  - nia.
Qed.

Lemma pow_mono_le_ge2 : forall B a b : nat,
  (2 <= B)%nat -> (a <= b)%nat -> (Nat.pow B a <= Nat.pow B b)%nat.
Proof.
  intros B a b HB Hle.
  destruct (Nat.eq_dec a b) as [-> | Hne].
  - lia.
  - pose proof (pow_strict_mono_ge2 B a b HB ltac:(lia)). lia.
Qed.

Fixpoint ctree_size (t : CTree) : nat :=
  match t with
  | CZero => 0
  | CNode e _ r => S (ctree_size e + ctree_size r)
  end.

Lemma eval_lt_pow_from_mono : forall (B : nat) (r e : CTree),
  (2 <= B)%nat ->
  valid_hbase B e ->
  valid_hbase B r ->
  all_exps_lt e r ->
  (forall x y : CTree,
      (ctree_size x + ctree_size y <= ctree_size e + ctree_size r)%nat ->
      valid_hbase B x -> valid_hbase B y -> ctree_lt x y ->
      (eval_hbase B x < eval_hbase B y)%nat) ->
  (eval_hbase B r < Nat.pow B (eval_hbase B e))%nat.
Proof.
  intros B r.
  induction r as [| e2 _ c2 r2 IHr]; intros e HB He Hr Hall Hmono; cbn [eval_hbase].
  - exact (pow_pos_ge2 B (eval_hbase B e) HB).
  - cbn [valid_hbase] in Hr.
    destruct Hr as [Hc2 [He2 [Hr2 Hhead2]]].
    cbn [all_exps_lt] in Hall.
    destruct Hall as [He2_lt _].
    assert (Hr2_all : all_exps_lt e2 r2).
    { exact (head_lt_implies_all_exps_lt r2 e2 (valid_hbase_is_cnf B r2 Hr2) Hhead2). }
    assert (Hr2_bound : (eval_hbase B r2 < Nat.pow B (eval_hbase B e2))%nat).
    { apply (IHr e2 HB He2 Hr2 Hr2_all).
      intros x y Hsz. apply Hmono. cbn [ctree_size] in *. lia. }
    assert (He2_eval : (eval_hbase B e2 < eval_hbase B e)%nat).
    { apply (Hmono e2 e); [ cbn [ctree_size]; lia | exact He2 | exact He | exact He2_lt ]. }
    assert (Hpow_step : (B * Nat.pow B (eval_hbase B e2) <= Nat.pow B (eval_hbase B e))%nat).
    { change (B * Nat.pow B (eval_hbase B e2))%nat with (Nat.pow B (S (eval_hbase B e2))).
      apply pow_mono_le_ge2; lia. }
    nia.
Qed.

(** Strict monotonicity: ctree_lt strictly preserves base-B evaluation! *)
Theorem eval_hbase_mono : forall (B : nat) (u v : CTree),
  (2 <= B)%nat ->
  valid_hbase B u ->
  valid_hbase B v ->
  ctree_lt u v ->
  (eval_hbase B u < eval_hbase B v)%nat.
Proof.
  intros B u0 v0 HB.
  assert (Hgen : forall N u v,
    (ctree_size u + ctree_size v <= N)%nat ->
    valid_hbase B u -> valid_hbase B v -> ctree_lt u v ->
    (eval_hbase B u < eval_hbase B v)%nat).
  { intro N.
    induction (lt_wf N) as [N _ IHN].
    intros u v Hsz Hu Hv Hlt.
    inversion Hlt as [e c r | e1 c1 r1 e2 c2 r2 He_lt | e c1 r1 c2 r2 Hc_lt | e c r1 r2 Hr_lt]; subst.
    - cbn [eval_hbase].
      pose proof (pow_pos_ge2 B (eval_hbase B e) HB). nia.
    - (* e1 < e2: entire u = CNode e1 c1 r1 has all_exps_lt e2 u, so eval u < B^(eval e2)! *)
      assert (Hu_all : all_exps_lt e2 (CNode e1 c1 r1)).
      { cbn [valid_hbase] in Hu. destruct Hu as [_ [_ [Hr1 Hh1]]].
        cbn [all_exps_lt]. split; [ exact He_lt | ].
        exact (all_exps_lt_trans r1 e1 e2
                 (head_lt_implies_all_exps_lt r1 e1 (valid_hbase_is_cnf B r1 Hr1) Hh1) He_lt). }
      cbn [valid_hbase] in Hv. destruct Hv as [_ [He2 _]].
      assert (Hu_lt_pow : (eval_hbase B (CNode e1 c1 r1) < Nat.pow B (eval_hbase B e2))%nat).
      { apply (eval_lt_pow_from_mono B (CNode e1 c1 r1) e2 HB He2 Hu Hu_all).
        intros x y Hxy. apply (IHN (ctree_size x + ctree_size y)%nat); [ | lia ].
        cbn [ctree_size] in Hsz, Hxy |- *. lia. }
      cbn [eval_hbase] in Hu_lt_pow |- *. nia.
    - (* c1 < c2 at same exponent e *)
      cbn [valid_hbase] in Hu. destruct Hu as [_ [He [Hr1 Hh1]]].
      assert (Hr1_all : all_exps_lt e r1)
        by exact (head_lt_implies_all_exps_lt r1 e (valid_hbase_is_cnf B r1 Hr1) Hh1).
      assert (Hr1_lt_pow : (eval_hbase B r1 < Nat.pow B (eval_hbase B e))%nat).
      { apply (eval_lt_pow_from_mono B r1 e HB He Hr1 Hr1_all).
        intros x y Hxy. apply (IHN (ctree_size x + ctree_size y)%nat); [ | lia ].
        cbn [ctree_size] in Hsz, Hxy |- *. lia. }
      cbn [eval_hbase]. nia.
    - (* r1 < r2 at same e, c *)
      cbn [valid_hbase] in Hu, Hv.
      destruct Hu as [_ [_ [Hr1 _]]].
      destruct Hv as [_ [_ [Hr2 _]]].
      assert (Hr_eval : (eval_hbase B r1 < eval_hbase B r2)%nat).
      { apply (IHN (ctree_size r1 + ctree_size r2)%nat); [ | lia | exact Hr1 | exact Hr2 | exact Hr_lt ].
        cbn [ctree_size] in Hsz |- *. lia. }
      cbn [eval_hbase]. lia. }
  intros Hu Hv Hlt.
  exact (Hgen (ctree_size u0 + ctree_size v0)%nat u0 v0 (Nat.le_refl _) Hu Hv Hlt).
Qed.

(** Converse reflection & uniqueness via trichotomy of ctree_lt! *)
Corollary eval_hbase_lt_reflect : forall (B : nat) (u v : CTree),
  (2 <= B)%nat ->
  valid_hbase B u ->
  valid_hbase B v ->
  (eval_hbase B u < eval_hbase B v)%nat ->
  ctree_lt u v.
Proof.
  intros B u v HB Hu Hv Heval.
  destruct (ctree_lt_trichotomy u v) as [[Hlt | ->] | Hgt].
  - exact Hlt.
  - lia.
  - exfalso. pose proof (eval_hbase_mono B v u HB Hv Hu Hgt). lia.
Qed.

Corollary valid_hbase_unique : forall (B : nat) (u v : CTree),
  (2 <= B)%nat ->
  valid_hbase B u ->
  valid_hbase B v ->
  eval_hbase B u = eval_hbase B v ->
  u = v.
Proof.
  intros B u v HB Hu Hv Heq.
  destruct (ctree_lt_trichotomy u v) as [[Hlt | Heq'] | Hgt].
  - exfalso. pose proof (eval_hbase_mono B u v HB Hu Hv Hlt). lia.
  - exact Heq'.
  - exfalso. pose proof (eval_hbase_mono B v u HB Hv Hu Hgt). lia.
Qed.

(* ===================================================================== *)
(*  Part V: Computable Hereditary Base Encoder & Goodstein's Theorem      *)
(* ===================================================================== *)

Lemma k_lt_pow_ge2 : forall B k : nat,
  (2 <= B)%nat -> (k < Nat.pow B k)%nat.
Proof.
  intros B k HB.
  induction k as [| k IH]; cbn [Nat.pow]; [ lia | nia ].
Qed.

Fixpoint max_pow_up (B n fuel k cur : nat) : nat :=
  match fuel with
  | O => k
  | S fuel' =>
      if Nat.leb (B * cur) n
      then max_pow_up B n fuel' (S k) (B * cur)
      else k
  end.

Definition max_pow_exp (B n : nat) : nat := max_pow_up B n n 0 1.

Lemma max_pow_up_spec : forall fuel B n k cur : nat,
  (2 <= B)%nat ->
  cur = Nat.pow B k ->
  (cur <= n)%nat ->
  (n < Nat.pow B (k + S fuel))%nat ->
  (Nat.pow B (max_pow_up B n fuel k cur) <= n <
   Nat.pow B (S (max_pow_up B n fuel k cur)))%nat.
Proof.
  induction fuel as [| fuel' IH]; intros B n k cur HB Hcur Hlow Hub; cbn [max_pow_up].
  - subst cur. replace (k + 1)%nat with (S k) in Hub by lia.
    split; [ exact Hlow | exact Hub ].
  - destruct (Nat.leb_spec0 (B * cur) n) as [Hle | Hgt].
    + apply IH.
      * exact HB.
      * subst cur. reflexivity.
      * exact Hle.
      * replace (S k + S fuel')%nat with (k + S (S fuel'))%nat by lia. exact Hub.
    + subst cur. cbn [Nat.pow]. split; [ exact Hlow | lia ].
Qed.

Lemma max_pow_exp_spec : forall B n : nat,
  (2 <= B)%nat -> (1 <= n)%nat ->
  (Nat.pow B (max_pow_exp B n) <= n < Nat.pow B (S (max_pow_exp B n)))%nat.
Proof.
  intros B n HB Hn.
  unfold max_pow_exp.
  apply max_pow_up_spec; [ exact HB | reflexivity | exact Hn | ].
  cbn [Nat.add]. pose proof (k_lt_pow_ge2 B (S n) HB). lia.
Qed.

Fixpoint to_hbase_fuel (fuel B n : nat) : CTree :=
  match fuel with
  | O => CZero
  | S fuel' =>
      match n with
      | O => CZero
      | S _ =>
          let k := max_pow_exp B n in
          let p := Nat.pow B k in
          let q := Nat.div n p in
          let rem := Nat.modulo n p in
          CNode (to_hbase_fuel fuel' B k) (Nat.pred q) (to_hbase_fuel fuel' B rem)
      end
  end.

Definition to_hbase (B n : nat) : CTree := to_hbase_fuel n B n.

Lemma to_hbase_fuel_spec : forall (fuel B n : nat),
  (2 <= B)%nat -> (n <= fuel)%nat ->
  valid_hbase B (to_hbase_fuel fuel B n) /\
  eval_hbase B (to_hbase_fuel fuel B n) = n.
Proof.
  induction fuel as [| fuel' IH]; intros B n HB Hle.
  - assert (n = 0)%nat as -> by lia.
    cbn; split; [ exact I | reflexivity ].
  - destruct n as [| n'].
    + cbn; split; [ exact I | reflexivity ].
    + cbn [to_hbase_fuel].
      set (k := max_pow_exp B (S n')).
      set (p := Nat.pow B k).
      set (q := Nat.div (S n') p).
      set (rem := Nat.modulo (S n') p).
      destruct (max_pow_exp_spec B (S n') HB ltac:(lia)) as [Hp_le Hp_ub].
      fold k in Hp_le, Hp_ub.
      cbn [Nat.pow] in Hp_ub.
      fold p in Hp_le, Hp_ub.
      pose proof (pow_pos_ge2 B k HB) as Hp_pos. fold p in Hp_pos.
      assert (Hp_nz : p <> 0%nat) by lia.
      pose proof (Nat.div_mod (S n') p Hp_nz) as Hdivmod.
      fold q in Hdivmod. fold rem in Hdivmod.
      pose proof (Nat.mod_upper_bound (S n') p Hp_nz) as Hrem_ub.
      fold rem in Hrem_ub.
      assert (Hk_lt_n : (k < S n')%nat).
      { pose proof (k_lt_pow_ge2 B k HB). unfold p in Hp_le. lia. }
      assert (Hq_bounds : (1 <= q < B)%nat).
      { split.
        - destruct q as [| q']; [ nia | lia ].
        - destruct (Nat.lt_ge_cases q B) as [HltB | HgeB]; [ exact HltB | nia ]. }
      destruct (IH B k HB ltac:(lia)) as [Hk_val Hk_eval].
      destruct (IH B rem HB ltac:(lia)) as [Hrem_val Hrem_eval].
      split.
      * cbn [valid_hbase].
        split; [ lia | split; [ exact Hk_val | split; [ exact Hrem_val | ] ] ].
        (* Prove head_exp_lt (to_hbase_fuel fuel' B k) (to_hbase_fuel fuel' B rem) *)
        destruct (to_hbase_fuel fuel' B rem) as [| e_rem c_rem r_rem] eqn:Heq_rem;
          cbn [head_exp_lt]; [ exact I | ].
        cbn [valid_hbase] in Hrem_val.
        destruct Hrem_val as [_ [He_rem_val _]].
        cbn [eval_hbase] in Hrem_eval.
        set (pe := Nat.pow B (eval_hbase B e_rem)) in Hrem_eval.
        assert (Hpow_erem : (pe < p)%nat) by nia.
        assert (Herem_lt_k : (eval_hbase B e_rem < k)%nat).
        { unfold p, pe in Hpow_erem.
          destruct (Nat.lt_ge_cases (eval_hbase B e_rem) k) as [Hlt | Hge]; [ exact Hlt | ].
          pose proof (pow_mono_le_ge2 B k (eval_hbase B e_rem) HB Hge). lia. }
        apply (eval_hbase_lt_reflect B e_rem (to_hbase_fuel fuel' B k) HB He_rem_val Hk_val).
        lia.
      * cbn [eval_hbase].
        rewrite Hk_eval, Hrem_eval.
        fold p. replace (S (Nat.pred q)) with q by lia. nia.
Qed.

Theorem to_hbase_spec : forall (B n : nat),
  (2 <= B)%nat ->
  valid_hbase B (to_hbase B n) /\ eval_hbase B (to_hbase B n) = n.
Proof.
  intros B n HB.
  unfold to_hbase.
  exact (to_hbase_fuel_spec n B n HB (Nat.le_refl n)).
Qed.

Lemma to_hbase_zero_iff : forall (B n : nat),
  (2 <= B)%nat -> (to_hbase B n = CZero <-> n = 0%nat).
Proof.
  intros B n HB.
  destruct (to_hbase_spec B n HB) as [_ Heval].
  split.
  - intro Hz. rewrite Hz in Heval. cbn in Heval. symmetry; exact Heval.
  - intros ->. reflexivity.
Qed.

(** Numerical Goodstein step: write n in hereditary base B, bump B -> B + 1,
    and subtract 1! *)
Definition goodstein_step (B n : nat) : nat :=
  match n with
  | O => O
  | S _ => Nat.pred (eval_hbase (S B) (to_hbase B n))
  end.

Fixpoint goodstein_seq (b0 n0 step : nat) : nat :=
  match step with
  | O => n0
  | S s => goodstein_step (b0 + s) (goodstein_seq b0 n0 s)
  end.

(** Concrete sanity check on G(4) starting in base 2:
    Step 0: 4 = 2^(2^1)
    Step 1: 3^(3^1) - 1 = 27 - 1 = 26
    Step 2: 2*4^2 + 2*4^1 + 2 - 1 = 41 (rapid initial growth!) *)
Example goodstein_4_step_0 : goodstein_seq 2 4 0 = 4%nat.
Proof. reflexivity. Qed.

Example goodstein_4_step_1 : goodstein_seq 2 4 1 = 26%nat.
Proof. vm_compute. reflexivity. Qed.

Example goodstein_4_step_2 : goodstein_seq 2 4 2 = 41%nat.
Proof. vm_compute. reflexivity. Qed.

(** Key descent lemma: every non-zero numerical Goodstein step strictly
    decreases the hereditary Cantor Normal Form tree! *)
Lemma goodstein_step_cnf_decreases : forall (B n : nat),
  (2 <= B)%nat ->
  (1 <= n)%nat ->
  lt_cnf (to_hbase (S B) (goodstein_step B n)) (to_hbase B n).
Proof.
  intros B n HB Hn.
  destruct (to_hbase_spec B n HB) as [Ht_val Ht_eval].
  set (t := to_hbase B n) in *.
  assert (Ht_nz : t <> CZero).
  { intro Hz. rewrite Hz in Ht_eval. cbn in Ht_eval. lia. }
  assert (Ht_val_SB : valid_hbase (S B) t)
    by exact (valid_hbase_bump B (S B) t ltac:(lia) Ht_val).
  assert (Heval_SB_pos : (1 <= eval_hbase (S B) t)%nat).
  { destruct t as [| e c r]; [ contradiction | ].
    cbn [eval_hbase].
    pose proof (pow_pos_ge2 (S B) (eval_hbase (S B) e) ltac:(lia)). nia. }
  assert (Hstep_eq : S (goodstein_step B n) = eval_hbase (S B) t).
  { destruct n as [| n']; [ lia | ].
    unfold goodstein_step. fold t. lia. }
  destruct (to_hbase_spec (S B) (goodstein_step B n) ltac:(lia)) as [Ht'_val Ht'_eval].
  split.
  - exact (valid_hbase_is_cnf (S B) _ Ht'_val).
  - apply (eval_hbase_lt_reflect (S B) _ t ltac:(lia) Ht'_val Ht_val_SB).
    lia.
Qed.

(** ★★ GOODSTEIN'S THEOREM (0 axioms, constructive termination for ALL b0 >= 2, n0):
    Despite super-exponential / Ackermann / epsilon_0 growth, EVERY Goodstein
    sequence hits 0 at a finite step K! *)
Theorem goodstein_sequence_terminates : forall (b0 n0 : nat),
  (2 <= b0)%nat ->
  exists K : nat, goodstein_seq b0 n0 K = 0%nat.
Proof.
  intros b0 n0 Hb0.
  assert (Hgen : forall (t : CTree) (step : nat),
    to_hbase (b0 + step) (goodstein_seq b0 n0 step) = t ->
    is_cnf t ->
    exists K : nat, goodstein_seq b0 n0 K = 0%nat).
  { intro t.
    induction (wf_lt_cnf t) as [t _ IHt].
    intros step Htree Ht_cnf.
    set (cur := goodstein_seq b0 n0 step) in *.
    destruct (Nat.eq_dec cur 0%nat) as [Hz | Hnz].
    - exists step. exact Hz.
    - assert (HB : (2 <= b0 + step)%nat) by lia.
      assert (Hlt : lt_cnf (to_hbase (S (b0 + step)) (goodstein_step (b0 + step) cur)) t).
      { rewrite <- Htree.
        apply goodstein_step_cnf_decreases; lia. }
      assert (Hnext_base : (b0 + S step = S (b0 + step))%nat) by lia.
      apply (IHt (to_hbase (S (b0 + step)) (goodstein_step (b0 + step) cur)) Hlt (S step)).
      + cbn [goodstein_seq]. fold cur. rewrite Hnext_base. reflexivity.
      + exact (proj1 Hlt). }
  destruct (to_hbase_spec b0 n0 Hb0) as [Hval0 _].
  apply (Hgen (to_hbase b0 n0) 0%nat).
  - cbn [goodstein_seq]. rewrite Nat.add_0_r. reflexivity.
  - exact (valid_hbase_is_cnf b0 (to_hbase b0 n0) Hval0).
Qed.

