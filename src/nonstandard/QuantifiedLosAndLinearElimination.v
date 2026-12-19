(** * QuantifiedLosAndLinearElimination.v — quantified Los transfer for Q-linear arithmetic, constructive Fourier-Motzkin QE over Q, and Skolem lifting by search

    Elements: first-order linear formulas fo_lform over (Q, 0, 1, +, -, c*, =, <);
              first-order nonlinear ordered-field formulas field_fo over (Q, +, *, -, /, =, <);
              stage valuations at_stage e n : nat -> Q and germ environments e : nat -> GProc
    Roles:    fm_elim = constructive Fourier-Motzkin quantifier elimination;
              fm_witness = explicit rational midpoint/substitution Skolem function;
              choice_free_skolem_sig = choice-free L5 first-witness search over fraction : nat -> Q
    Rules:    every first-order formula of ordered Q-linear arithmetic with arbitrary nested
              forall/exists quantifiers reduces constructively (0 axioms, no LPO, no choice) to an
              equivalent quantifier-free formula over Q and, for any ultrafilter m, over Q^N/m, giving
              the quantified Los equivalence and Transfer for this language; in the field language
              with multiplication the same is proved from a stage-truth oracle FieldStageOracle (a premise)
    P4:       GermFieldByMeasure.v stopped at quantifier-free formulas.  Here the boundary is drawn
              in two places: for linear arithmetic, stage truth is decidable at every quantifier depth
              via Fourier-Motzkin; for field formulas with multiplication, the witness of an existential
              is found by L5 search over the enumeration of Q, and what stays a premise is the boolean
              stage-truth oracle (the first-order theory of the field Q is undecidable: J. Robinson 1949).

    STATUS: 55 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa ZArith Lia Arith Bool List ConstructiveEpsilon.
Import ListNotations.
From ToS Require Import nonstandard.GermInfinitesimal nonstandard.GermRing nonstandard.GermDichotomy.
From ToS Require Import nonstandard.UltrafilterMeasure nonstandard.GermFieldByMeasure.
From ToS Require Import nonstandard.DerivativeEveryInfinitesimal.
From ToS Require Import nonstandard.FreeUltrafilterLadderAndSaturation.

Open Scope Q_scope.

(* ================================================================== *)
(** ** 1. De Bruijn environments for rationals and germ processes      *)
(* ================================================================== *)

Definition vcons (x : Q) (v : nat -> Q) (i : nat) : Q :=
  match i with
  | O => x
  | S j => v j
  end.

Definition gcons (x : GProc) (e : nat -> GProc) (i : nat) : GProc :=
  match i with
  | O => x
  | S j => e j
  end.

Lemma vcons_zero : forall x v, vcons x v 0%nat = x.
Proof. reflexivity. Qed.

Lemma vcons_succ : forall x v j, vcons x v (S j) = v j.
Proof. reflexivity. Qed.

Lemma gcons_zero : forall x e, gcons x e 0%nat = x.
Proof. reflexivity. Qed.

Lemma gcons_succ : forall x e j, gcons x e (S j) = e j.
Proof. reflexivity. Qed.

Lemma at_stage_gcons : forall x e n i,
  at_stage (gcons x e) n i = vcons (x n) (at_stage e n) i.
Proof.
  intros x e n [| j]; reflexivity.
Qed.

Lemma qeq_negb_trichotomy : forall a b : Q,
  negb (Qeq_bool a b) = Qlt_bool a b || Qlt_bool b a.
Proof.
  intros a b.
  destruct (Qeq_bool a b) eqn:Eeq; cbn [negb].
  - apply Qeq_bool_iff in Eeq.
    destruct (Qlt_bool a b) eqn:E1; [ apply Qlt_bool_iff in E1; lra | ].
    destruct (Qlt_bool b a) eqn:E2; [ apply Qlt_bool_iff in E2; lra | reflexivity ].
  - destruct (Qlt_le_dec a b) as [Hlt | Hle].
    + apply Qlt_bool_iff in Hlt. rewrite Hlt. reflexivity.
    + apply Qle_lteq in Hle. destruct Hle as [Hgt | Heq].
      * apply Qlt_bool_iff in Hgt. rewrite Hgt, orb_true_r. reflexivity.
      * symmetry in Heq. apply Qeq_bool_iff in Heq. congruence.
Qed.

Lemma qlt_negb_trichotomy : forall a b : Q,
  negb (Qlt_bool a b) = Qlt_bool b a || Qeq_bool a b.
Proof.
  intros a b.
  destruct (Qlt_bool a b) eqn:Elt; cbn [negb].
  - apply Qlt_bool_iff in Elt.
    destruct (Qlt_bool b a) eqn:E1; [ apply Qlt_bool_iff in E1; lra | ].
    destruct (Qeq_bool a b) eqn:E2; [ apply Qeq_bool_iff in E2; lra | reflexivity ].
  - apply Qlt_bool_false in Elt. apply Qle_lteq in Elt. destruct Elt as [Hgt | Heq].
    + apply Qlt_bool_iff in Hgt. rewrite Hgt. reflexivity.
    + symmetry in Heq. apply Qeq_bool_iff in Heq. rewrite Heq, orb_true_r. reflexivity.
Qed.

(* ================================================================== *)
(** ** 2. Linear arithmetic syntax, semantics, and variable-0 split   *)
(* ================================================================== *)

Inductive lterm : Type :=
  | LConst (q : Q) : lterm
  | LVar (i : nat) : lterm
  | LAdd (s t : lterm) : lterm
  | LOpp (s : lterm) : lterm
  | LScale (c : Q) (s : lterm) : lterm.

Fixpoint lval (v : nat -> Q) (t : lterm) : Q :=
  match t with
  | LConst q => q
  | LVar i => v i
  | LAdd s u => lval v s + lval v u
  | LOpp s => - lval v s
  | LScale c s => c * lval v s
  end.

Definition lproc (e : nat -> GProc) (t : lterm) : GProc :=
  fun n => lval (at_stage e n) t.

Lemma lproc_const : forall e q n, lproc e (LConst q) n = q.
Proof. reflexivity. Qed.

Lemma lproc_add : forall e s u n, lproc e (LAdd s u) n = lproc e s n + lproc e u n.
Proof. reflexivity. Qed.

Lemma lproc_opp : forall e s n, lproc e (LOpp s) n = - lproc e s n.
Proof. reflexivity. Qed.

Lemma lproc_scale : forall e c s n, lproc e (LScale c s) n = c * lproc e s n.
Proof. reflexivity. Qed.

Lemma lval_ext : forall v1 v2 t,
  (forall i, v1 i == v2 i) -> lval v1 t == lval v2 t.
Proof.
  intros v1 v2 t Heq. induction t as [q | i | s IHs u IHu | s IHs | c s IHs]; cbn [lval].
  - reflexivity.
  - exact (Heq i).
  - rewrite IHs, IHu. reflexivity.
  - rewrite IHs. reflexivity.
  - rewrite IHs. reflexivity.
Qed.

(** Decompose t(x, v) as c * x + rest(v), shifting free variables down by 1. *)
Fixpoint decompose_var0 (t : lterm) : Q * lterm :=
  match t with
  | LConst q => (0, LConst q)
  | LVar O => (1, LConst 0)
  | LVar (S j) => (0, LVar j)
  | LAdd s u =>
      let (cs, rs) := decompose_var0 s in
      let (cu, ru) := decompose_var0 u in
      (cs + cu, LAdd rs ru)
  | LOpp s =>
      let (cs, rs) := decompose_var0 s in
      (- cs, LOpp rs)
  | LScale a s =>
      let (cs, rs) := decompose_var0 s in
      (a * cs, LScale a rs)
  end.

Lemma decompose_var0_spec : forall t v x,
  lval (vcons x v) t == fst (decompose_var0 t) * x + lval v (snd (decompose_var0 t)).
Proof.
  induction t as [q | [| j] | s IHs u IHu | s IHs | a s IHs]; intros v x; cbn [decompose_var0 lval fst snd].
  - ring.
  - cbn [vcons]. ring.
  - cbn [vcons]. ring.
  - specialize (IHs v x). specialize (IHu v x).
    destruct (decompose_var0 s) as [cs rs]; destruct (decompose_var0 u) as [cu ru].
    cbn [fst snd lval] in *. rewrite IHs, IHu. ring.
  - specialize (IHs v x).
    destruct (decompose_var0 s) as [cs rs]. cbn [fst snd lval] in *. rewrite IHs. ring.
  - specialize (IHs v x).
    destruct (decompose_var0 s) as [cs rs]. cbn [fst snd lval] in *. rewrite IHs. ring.
Qed.

Inductive qf_lform : Type :=
  | QFLTop : qf_lform
  | QFLBot : qf_lform
  | QFLEq (s t : lterm) : qf_lform
  | QFLLt (s t : lterm) : qf_lform
  | QFLAnd (A B : qf_lform) : qf_lform
  | QFLOr  (A B : qf_lform) : qf_lform
  | QFLNot (A : qf_lform) : qf_lform.

Fixpoint qf_lholds (v : nat -> Q) (A : qf_lform) : bool :=
  match A with
  | QFLTop => true
  | QFLBot => false
  | QFLEq s t => Qeq_bool (lval v s) (lval v t)
  | QFLLt s t => Qlt_bool (lval v s) (lval v t)
  | QFLAnd A B => qf_lholds v A && qf_lholds v B
  | QFLOr A B => qf_lholds v A || qf_lholds v B
  | QFLNot A => negb (qf_lholds v A)
  end.

Lemma qf_lholds_ext : forall v1 v2 A,
  (forall i, v1 i == v2 i) -> qf_lholds v1 A = qf_lholds v2 A.
Proof.
  intros v1 v2 A Heq. induction A as [| | s t | s t | A IHA B IHB | A IHA B IHB | A IHA]; cbn [qf_lholds].
  - reflexivity.
  - reflexivity.
  - pose proof (lval_ext v1 v2 s Heq) as Hs. pose proof (lval_ext v1 v2 t Heq) as Ht.
    destruct (Qeq_bool (lval v1 s) (lval v1 t)) eqn:E1; destruct (Qeq_bool (lval v2 s) (lval v2 t)) eqn:E2;
      try reflexivity.
    + apply Qeq_bool_iff in E1. exfalso.
      assert (K : lval v2 s == lval v2 t) by lra. apply Qeq_bool_iff in K. congruence.
    + apply Qeq_bool_iff in E2. exfalso.
      assert (K : lval v1 s == lval v1 t) by lra. apply Qeq_bool_iff in K. congruence.
  - pose proof (lval_ext v1 v2 s Heq) as Hs. pose proof (lval_ext v1 v2 t Heq) as Ht.
    destruct (Qlt_bool (lval v1 s) (lval v1 t)) eqn:E1; destruct (Qlt_bool (lval v2 s) (lval v2 t)) eqn:E2;
      try reflexivity.
    + apply Qlt_bool_iff in E1. apply Qlt_bool_false in E2. lra.
    + apply Qlt_bool_false in E1. apply Qlt_bool_iff in E2. lra.
  - rewrite IHA, IHB. reflexivity.
  - rewrite IHA, IHB. reflexivity.
  - rewrite IHA. reflexivity.
Qed.

Fixpoint qf_holds_m (m : rule) (e : nat -> GProc) (A : qf_lform) : Prop :=
  match A with
  | QFLTop => m all = true
  | QFLBot => m none = true
  | QFLEq s t => meq m (lproc e s) (lproc e t)
  | QFLLt s t => mlt m (lproc e s) (lproc e t)
  | QFLAnd A B => qf_holds_m m e A /\ qf_holds_m m e B
  | QFLOr A B => qf_holds_m m e A \/ qf_holds_m m e B
  | QFLNot A => ~ qf_holds_m m e A
  end.

Lemma qf_linear_los_iff : forall m e A,
  ultrafilter m ->
  (qf_holds_m m e A <-> m (fun n => qf_lholds (at_stage e n) A) = true).
Proof.
  intros m e A U.
  induction A as [| | s t | s t | A IHA B IHB | A IHA B IHB | A IHA]; cbn [qf_holds_m qf_lholds].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHA, IHB. split.
    + intros [HA HB]. exact (uf_meet m U _ _ HA HB).
    + intro H. split; revert H; apply (uf_mono m U); intros n Hn; unfold meet in *;
        apply andb_true_iff in Hn; apply Hn.
  - rewrite IHA, IHB.
    change (fun n => qf_lholds (at_stage e n) A || qf_lholds (at_stage e n) B)
      with (join (fun n => qf_lholds (at_stage e n) A) (fun n => qf_lholds (at_stage e n) B)).
    rewrite (uf_join m U), orb_true_iff. reflexivity.
  - rewrite IHA.
    change (fun n => negb (qf_lholds (at_stage e n) A))
      with (compl (fun n => qf_lholds (at_stage e n) A)).
    rewrite (uf_compl m U), negb_true_iff.
    destruct (m (fun n => qf_lholds (at_stage e n) A));
      split; intro H; try reflexivity; try discriminate; exfalso; apply H; reflexivity.
Qed.

(* ================================================================== *)
(** ** 3. Constructive DNF and single-quantifier Fourier-Motzkin QE   *)
(* ================================================================== *)

Inductive pos_atom : Type :=
  | PAEq (s t : lterm) : pos_atom
  | PALt (s t : lterm) : pos_atom.

Definition pa_holds (v : nat -> Q) (a : pos_atom) : bool :=
  match a with
  | PAEq s t => Qeq_bool (lval v s) (lval v t)
  | PALt s t => Qlt_bool (lval v s) (lval v t)
  end.

Fixpoint clause_holds (v : nat -> Q) (c : list pos_atom) : bool :=
  match c with
  | [] => true
  | a :: c' => pa_holds v a && clause_holds v c'
  end.

Fixpoint dnf_holds (v : nat -> Q) (d : list (list pos_atom)) : bool :=
  match d with
  | [] => false
  | c :: d' => clause_holds v c || dnf_holds v d'
  end.

Lemma clause_holds_app : forall v c1 c2,
  clause_holds v (c1 ++ c2) = clause_holds v c1 && clause_holds v c2.
Proof.
  intros v c1 c2. induction c1 as [| a c1 IH]; cbn [app clause_holds].
  - reflexivity.
  - rewrite IH, andb_assoc. reflexivity.
Qed.

Lemma dnf_holds_app : forall v d1 d2,
  dnf_holds v (d1 ++ d2) = dnf_holds v d1 || dnf_holds v d2.
Proof.
  intros v d1 d2. induction d1 as [| c d1 IH]; cbn [app dnf_holds].
  - reflexivity.
  - rewrite IH, orb_assoc. reflexivity.
Qed.

Fixpoint dnf_and (d1 d2 : list (list pos_atom)) : list (list pos_atom) :=
  match d1 with
  | [] => []
  | c1 :: d1' => map (fun c2 => c1 ++ c2) d2 ++ dnf_and d1' d2
  end.

Lemma dnf_holds_map_prepend : forall v c1 d2,
  dnf_holds v (map (fun c2 => c1 ++ c2) d2) = clause_holds v c1 && dnf_holds v d2.
Proof.
  intros v c1 d2. induction d2 as [| c2 d2 IH]; cbn [map dnf_holds].
  - rewrite andb_false_r. reflexivity.
  - rewrite clause_holds_app, IH, andb_orb_distrib_r. reflexivity.
Qed.

Lemma dnf_holds_and : forall v d1 d2,
  dnf_holds v (dnf_and d1 d2) = dnf_holds v d1 && dnf_holds v d2.
Proof.
  intros v d1 d2. induction d1 as [| c1 d1 IH]; cbn [dnf_and dnf_holds].
  - reflexivity.
  - rewrite dnf_holds_app, dnf_holds_map_prepend, IH, andb_orb_distrib_l. reflexivity.
Qed.

Fixpoint to_dnf (pol : bool) (A : qf_lform) : list (list pos_atom) :=
  match A with
  | QFLTop => if pol then [[]] else []
  | QFLBot => if pol then [] else [[]]
  | QFLEq s t => if pol then [[PAEq s t]] else [[PALt s t]; [PALt t s]]
  | QFLLt s t => if pol then [[PALt s t]] else [[PALt t s]; [PAEq s t]]
  | QFLAnd A B =>
      if pol then dnf_and (to_dnf true A) (to_dnf true B)
      else to_dnf false A ++ to_dnf false B
  | QFLOr A B =>
      if pol then to_dnf true A ++ to_dnf true B
      else dnf_and (to_dnf false A) (to_dnf false B)
  | QFLNot A => to_dnf (negb pol) A
  end.

Lemma to_dnf_spec : forall A pol v,
  dnf_holds v (to_dnf pol A) = (if pol then qf_lholds v A else negb (qf_lholds v A)).
Proof.
  induction A as [| | s t | s t | A IHA B IHB | A IHA B IHB | A IHA]; intros [|] v;
    cbn [to_dnf qf_lholds].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn [dnf_holds clause_holds pa_holds]. rewrite andb_true_r, orb_false_r. reflexivity.
  - cbn [dnf_holds clause_holds pa_holds]. rewrite !andb_true_r, orb_false_r. symmetry. apply qeq_negb_trichotomy.
  - cbn [dnf_holds clause_holds pa_holds]. rewrite andb_true_r, orb_false_r. reflexivity.
  - cbn [dnf_holds clause_holds pa_holds]. rewrite !andb_true_r, orb_false_r. symmetry. apply qlt_negb_trichotomy.
  - rewrite dnf_holds_and, IHA, IHB. reflexivity.
  - rewrite dnf_holds_app, IHA, IHB, negb_andb. reflexivity.
  - rewrite dnf_holds_app, IHA, IHB. reflexivity.
  - rewrite dnf_holds_and, IHA, IHB, negb_orb. reflexivity.
  - rewrite IHA. reflexivity.
  - rewrite IHA, negb_involutive. reflexivity.
Qed.

(** Algebraic solving helpers for c * x == R and c * x < R. *)
Lemma qmul_eq_solve : forall c x R,
  ~ c == 0 -> (c * x == R <-> x == (/ c) * R).
Proof.
  intros c x R Hc. split; intro H.
  - rewrite <- H. field. exact Hc.
  - rewrite H. field. exact Hc.
Qed.

Lemma qmul_lt_pos_solve : forall c x R,
  0 < c -> (c * x < R <-> x < (/ c) * R).
Proof.
  intros c x R Hc.
  assert (Hnz : ~ c == 0) by lra.
  assert (Hinv : 0 < / c) by (apply Qinv_lt_0_compat; exact Hc).
  split; intro H.
  - apply (Qmult_lt_l _ _ (/ c) Hinv) in H.
    assert (E : (/ c) * (c * x) == x) by (field; exact Hnz).
    lra.
  - apply (Qmult_lt_l _ _ c Hc) in H.
    assert (E : c * ((/ c) * R) == R) by (field; exact Hnz).
    lra.
Qed.

Lemma qmul_lt_neg_solve : forall c x R,
  c < 0 -> (c * x < R <-> (/ c) * R < x).
Proof.
  intros c x R Hc.
  assert (Hnz : ~ c == 0) by lra.
  assert (Hmc : 0 < - c) by lra.
  assert (Hinv : 0 < / (- c)) by (apply Qinv_lt_0_compat; exact Hmc).
  split; intro H.
  - assert (H1 : - R < (- c) * x) by lra.
    apply (Qmult_lt_l _ _ (/ (- c)) Hinv) in H1.
    assert (E1 : (/ (- c)) * (- R) == (/ c) * R) by (field; exact Hnz).
    assert (E2 : (/ (- c)) * ((- c) * x) == x) by (field; exact Hnz).
    lra.
  - apply (Qmult_lt_l _ _ (- c) Hmc) in H.
    assert (E : (- c) * ((/ c) * R) == - R) by (field; exact Hnz).
    lra.
Qed.

Record sep_clause : Type := mkSep {
  sc_sides  : list pos_atom;
  sc_eqs    : list lterm;
  sc_lowers : list lterm;
  sc_uppers : list lterm
}.

Definition empty_sep : sep_clause := mkSep [] [] [] [].

Definition sep_holds (v : nat -> Q) (x : Q) (sc : sep_clause) : Prop :=
  clause_holds v (sc_sides sc) = true /\
  (forall t, In t (sc_eqs sc) -> x == lval v t) /\
  (forall l, In l (sc_lowers sc) -> lval v l < x) /\
  (forall u, In u (sc_uppers sc) -> x < lval v u).

Definition separate_atom (a : pos_atom) (sc : sep_clause) : sep_clause :=
  match a with
  | PAEq s u =>
      let (cs, rs) := decompose_var0 s in
      let (cu, ru) := decompose_var0 u in
      let c := cs - cu in
      let rhs := LAdd ru (LOpp rs) in
      if Qeq_bool c 0
      then mkSep (PAEq (LConst 0) rhs :: sc_sides sc) (sc_eqs sc) (sc_lowers sc) (sc_uppers sc)
      else mkSep (sc_sides sc) (LScale (/ c) rhs :: sc_eqs sc) (sc_lowers sc) (sc_uppers sc)
  | PALt s u =>
      let (cs, rs) := decompose_var0 s in
      let (cu, ru) := decompose_var0 u in
      let c := cs - cu in
      let rhs := LAdd ru (LOpp rs) in
      if Qeq_bool c 0
      then mkSep (PALt (LConst 0) rhs :: sc_sides sc) (sc_eqs sc) (sc_lowers sc) (sc_uppers sc)
      else if Qlt_bool 0 c
           then mkSep (sc_sides sc) (sc_eqs sc) (sc_lowers sc) (LScale (/ c) rhs :: sc_uppers sc)
           else mkSep (sc_sides sc) (sc_eqs sc) (LScale (/ c) rhs :: sc_lowers sc) (sc_uppers sc)
  end.

Fixpoint separate_clause (c : list pos_atom) : sep_clause :=
  match c with
  | [] => empty_sep
  | a :: c' => separate_atom a (separate_clause c')
  end.

Lemma separate_atom_spec : forall a sc v x,
  sep_holds v x (separate_atom a sc) <-> (pa_holds (vcons x v) a = true /\ sep_holds v x sc).
Proof.
  intros [s u | s u] sc v x; unfold separate_atom.
  - pose proof (decompose_var0_spec s v x) as Hs.
    pose proof (decompose_var0_spec u v x) as Hu.
    destruct (decompose_var0 s) as [cs rs]; destruct (decompose_var0 u) as [cu ru].
    cbn [fst snd] in Hs, Hu.
    destruct (Qeq_bool (cs - cu) 0) eqn:Ec.
    + apply Qeq_bool_iff in Ec.
      assert (Heq_x : cs * x == cu * x) by (assert (K : cs == cu) by lra; rewrite K; reflexivity).
      unfold sep_holds; cbn [sc_sides sc_eqs sc_lowers sc_uppers clause_holds pa_holds lval].
      rewrite andb_true_iff, !Qeq_bool_iff.
      split.
      * intros [[H0 Hsides] [Heq [Hlow Hupp]]].
        split; [ lra | split; [ exact Hsides | split; [ exact Heq | split; assumption ] ] ].
      * intros [Hpa [Hsides [Heq [Hlow Hupp]]]].
        split; [ split; [ lra | exact Hsides ] | split; [ exact Heq | split; assumption ] ].
    + assert (Hnz : ~ (cs - cu) == 0) by (intro K; apply Qeq_bool_iff in K; congruence).
      assert (Hdist : (cs - cu) * x == cs * x - cu * x) by ring.
      unfold sep_holds; cbn [sc_sides sc_eqs sc_lowers sc_uppers pa_holds lval].
      rewrite Qeq_bool_iff.
      split.
      * intros [Hsides [Heq [Hlow Hupp]]].
        pose proof (Heq (LScale (/ (cs - cu)) (LAdd ru (LOpp rs))) (or_introl eq_refl)) as Hx0.
        cbn [lval] in Hx0. apply (qmul_eq_solve (cs - cu) x (lval v ru + - lval v rs) Hnz) in Hx0.
        split; [ lra | split; [ exact Hsides | split; [ intros t Ht; apply Heq; right; exact Ht | split; assumption ] ] ].
      * intros [Hpa [Hsides [Heq [Hlow Hupp]]]].
        assert (Hcx : (cs - cu) * x == lval v ru + - lval v rs) by lra.
        apply (qmul_eq_solve (cs - cu) x (lval v ru + - lval v rs) Hnz) in Hcx.
        split; [ exact Hsides | split; [ | split; assumption ] ].
        intros t [<- | Ht]; [ cbn [lval]; exact Hcx | exact (Heq t Ht) ].
  - pose proof (decompose_var0_spec s v x) as Hs.
    pose proof (decompose_var0_spec u v x) as Hu.
    destruct (decompose_var0 s) as [cs rs]; destruct (decompose_var0 u) as [cu ru].
    cbn [fst snd] in Hs, Hu.
    destruct (Qeq_bool (cs - cu) 0) eqn:Ec.
    + apply Qeq_bool_iff in Ec.
      assert (Heq_x : cs * x == cu * x) by (assert (K : cs == cu) by lra; rewrite K; reflexivity).
      unfold sep_holds; cbn [sc_sides sc_eqs sc_lowers sc_uppers clause_holds pa_holds lval].
      rewrite andb_true_iff, !Qlt_bool_iff.
      split.
      * intros [[H0 Hsides] [Heq [Hlow Hupp]]].
        split; [ lra | split; [ exact Hsides | split; [ exact Heq | split; assumption ] ] ].
      * intros [Hpa [Hsides [Heq [Hlow Hupp]]]].
        split; [ split; [ lra | exact Hsides ] | split; [ exact Heq | split; assumption ] ].
    + assert (Hnz : ~ (cs - cu) == 0) by (intro K; apply Qeq_bool_iff in K; congruence).
      assert (Hdist : (cs - cu) * x == cs * x - cu * x) by ring.
      destruct (Qlt_bool 0 (cs - cu)) eqn:Epos.
      * apply Qlt_bool_iff in Epos.
        unfold sep_holds; cbn [sc_sides sc_eqs sc_lowers sc_uppers pa_holds lval].
        rewrite Qlt_bool_iff.
        split.
        -- intros [Hsides [Heq [Hlow Hupp]]].
           pose proof (Hupp (LScale (/ (cs - cu)) (LAdd ru (LOpp rs))) (or_introl eq_refl)) as Hx0.
           cbn [lval] in Hx0. apply (qmul_lt_pos_solve (cs - cu) x (lval v ru + - lval v rs) Epos) in Hx0.
           split; [ lra | split; [ exact Hsides | split; [ exact Heq | split; [ exact Hlow | intros t Ht; apply Hupp; right; exact Ht ] ] ] ].
        -- intros [Hpa [Hsides [Heq [Hlow Hupp]]]].
           assert (Hcx : (cs - cu) * x < lval v ru + - lval v rs) by lra.
           apply (qmul_lt_pos_solve (cs - cu) x (lval v ru + - lval v rs) Epos) in Hcx.
           split; [ exact Hsides | split; [ exact Heq | split; [ exact Hlow | ] ] ].
           intros t [<- | Ht]; [ cbn [lval]; exact Hcx | exact (Hupp t Ht) ].
      * apply Qlt_bool_false in Epos.
        assert (Hneg : cs - cu < 0) by lra.
        unfold sep_holds; cbn [sc_sides sc_eqs sc_lowers sc_uppers pa_holds lval].
        rewrite Qlt_bool_iff.
        split.
        -- intros [Hsides [Heq [Hlow Hupp]]].
           pose proof (Hlow (LScale (/ (cs - cu)) (LAdd ru (LOpp rs))) (or_introl eq_refl)) as Hx0.
           cbn [lval] in Hx0. apply (qmul_lt_neg_solve (cs - cu) x (lval v ru + - lval v rs) Hneg) in Hx0.
           split; [ lra | split; [ exact Hsides | split; [ exact Heq | split; [ intros t Ht; apply Hlow; right; exact Ht | exact Hupp ] ] ] ].
        -- intros [Hpa [Hsides [Heq [Hlow Hupp]]]].
           assert (Hcx : (cs - cu) * x < lval v ru + - lval v rs) by lra.
           apply (qmul_lt_neg_solve (cs - cu) x (lval v ru + - lval v rs) Hneg) in Hcx.
           split; [ exact Hsides | split; [ exact Heq | split; [ | exact Hupp ] ] ].
           intros t [<- | Ht]; [ cbn [lval]; exact Hcx | exact (Hlow t Ht) ].
Qed.

Lemma separate_clause_spec : forall c v x,
  sep_holds v x (separate_clause c) <-> clause_holds (vcons x v) c = true.
Proof.
  induction c as [| a c IH]; intros v x; cbn [separate_clause clause_holds].
  - unfold sep_holds, empty_sep; cbn [sc_sides sc_eqs sc_lowers sc_uppers clause_holds].
    split; [ intro; reflexivity | intros _; split; [ reflexivity | split; [ intros t []; contradiction | split; intros t []; contradiction ] ] ].
  - rewrite separate_atom_spec, IH, andb_true_iff. reflexivity.
Qed.

(** Helpers for finite max of lower bounds and min of upper bounds. *)
Fixpoint lmax_val (v : nat -> Q) (l0 : lterm) (ls : list lterm) : Q :=
  match ls with
  | [] => lval v l0
  | t :: ls' => qmax2 (lval v t) (lmax_val v l0 ls')
  end.

Fixpoint umin_val (v : nat -> Q) (u0 : lterm) (us : list lterm) : Q :=
  match us with
  | [] => lval v u0
  | t :: us' => qmin2 (lval v t) (umin_val v u0 us')
  end.

Lemma lmax_val_ge : forall v l0 ls t,
  In t (l0 :: ls) -> lval v t <= lmax_val v l0 ls.
Proof.
  intros v l0 ls. induction ls as [| a ls IH]; intros t Ht; cbn [lmax_val].
  - destruct Ht as [<- | []]. apply Qle_refl.
  - destruct Ht as [<- | [<- | Ht]].
    + apply Qle_trans with (lmax_val v l0 ls); [ apply IH; left; reflexivity | apply qmax2_ge_r ].
    + apply qmax2_ge_l.
    + apply Qle_trans with (lmax_val v l0 ls); [ apply IH; right; exact Ht | apply qmax2_ge_r ].
Qed.

Lemma lmax_val_in : forall v l0 ls,
  exists t, In t (l0 :: ls) /\ lmax_val v l0 ls == lval v t.
Proof.
  intros v l0 ls. induction ls as [| a ls [t [Ht Heq]]]; cbn [lmax_val].
  - exists l0. split; [ left; reflexivity | reflexivity ].
  - unfold qmax2. destruct (Qle_bool (lval v a) (lmax_val v l0 ls)).
    + exists t. split; [ destruct Ht as [<- | Ht]; [ left; reflexivity | right; right; exact Ht ] | exact Heq ].
    + exists a. split; [ right; left; reflexivity | reflexivity ].
Qed.

Lemma umin_val_le : forall v u0 us t,
  In t (u0 :: us) -> umin_val v u0 us <= lval v t.
Proof.
  intros v u0 us. induction us as [| a us IH]; intros t Ht; cbn [umin_val].
  - destruct Ht as [<- | []]. apply Qle_refl.
  - destruct Ht as [<- | [<- | Ht]].
    + apply Qle_trans with (umin_val v u0 us); [ apply qmin2_le_r | apply IH; left; reflexivity ].
    + apply qmin2_le_l.
    + apply Qle_trans with (umin_val v u0 us); [ apply qmin2_le_r | apply IH; right; exact Ht ].
Qed.

Lemma umin_val_in : forall v u0 us,
  exists t, In t (u0 :: us) /\ umin_val v u0 us == lval v t.
Proof.
  intros v u0 us. induction us as [| a us [t [Ht Heq]]]; cbn [umin_val].
  - exists u0. split; [ left; reflexivity | reflexivity ].
  - unfold qmin2. destruct (Qle_bool (lval v a) (umin_val v u0 us)).
    + exists a. split; [ right; left; reflexivity | reflexivity ].
    + exists t. split; [ destruct Ht as [<- | Ht]; [ left; reflexivity | right; right; exact Ht ] | exact Heq ].
Qed.

Fixpoint atoms_to_qf (c : list pos_atom) : qf_lform :=
  match c with
  | [] => QFLTop
  | PAEq s u :: c' => QFLAnd (QFLEq s u) (atoms_to_qf c')
  | PALt s u :: c' => QFLAnd (QFLLt s u) (atoms_to_qf c')
  end.

Lemma atoms_to_qf_spec : forall v c,
  qf_lholds v (atoms_to_qf c) = clause_holds v c.
Proof.
  intros v c. induction c as [| [s u | s u] c IH]; cbn [atoms_to_qf qf_lholds clause_holds pa_holds];
    try reflexivity; rewrite IH; reflexivity.
Qed.

Lemma clause_holds_forall : forall v c,
  clause_holds v c = true <-> (forall a, In a c -> pa_holds v a = true).
Proof.
  intros v c. induction c as [| a0 c IH]; cbn [clause_holds].
  - split; [ intros _ a [] | intros _; reflexivity ].
  - rewrite andb_true_iff, IH. split.
    + intros [Ha0 Hc] a [<- | Ha]; [ exact Ha0 | exact (Hc a Ha) ].
    + intro H. split; [ exact (H a0 (or_introl eq_refl)) | intros a Ha; exact (H a (or_intror Ha)) ].
Qed.

Definition elim_sep_atoms (sc : sep_clause) : list pos_atom :=
  match sc_eqs sc with
  | e0 :: eqs' =>
      sc_sides sc ++
      map (fun t => PAEq e0 t) eqs' ++
      map (fun l => PALt l e0) (sc_lowers sc) ++
      map (fun u => PALt e0 u) (sc_uppers sc)
  | [] =>
      sc_sides sc ++
      flat_map (fun l => map (fun u => PALt l u) (sc_uppers sc)) (sc_lowers sc)
  end.

Definition witness_sep (v : nat -> Q) (sc : sep_clause) : Q :=
  match sc_eqs sc with
  | e0 :: _ => lval v e0
  | [] =>
      match sc_lowers sc, sc_uppers sc with
      | [], [] => 0
      | l0 :: ls, [] => lmax_val v l0 ls + 1
      | [], u0 :: us => umin_val v u0 us - 1
      | l0 :: ls, u0 :: us => (lmax_val v l0 ls + umin_val v u0 us) * (1 # 2)
      end
  end.

Lemma elim_sep_sound : forall sc v x,
  sep_holds v x sc -> clause_holds v (elim_sep_atoms sc) = true.
Proof.
  intros [sides [| e0 eqs'] lowers uppers] v x [Hsides [Heq [Hlow Hupp]]];
    unfold elim_sep_atoms; cbn [sc_sides sc_eqs sc_lowers sc_uppers] in *.
  - rewrite clause_holds_app, Hsides; cbn [andb].
    apply clause_holds_forall. intros a Ha.
    apply in_flat_map in Ha. destruct Ha as [l [Hl Hau]].
    apply in_map_iff in Hau. destruct Hau as [u [<- Hu]].
    cbn [pa_holds]. apply Qlt_bool_iff.
    pose proof (Hlow l Hl). pose proof (Hupp u Hu). lra.
  - rewrite !clause_holds_app, Hsides; cbn [andb].
    pose proof (Heq e0 (or_introl eq_refl)) as Hx0.
    apply andb_true_iff; split; [ | apply andb_true_iff; split ]; apply clause_holds_forall.
    + intros a Ha. apply in_map_iff in Ha. destruct Ha as [t [<- Ht]].
      cbn [pa_holds]. apply Qeq_bool_iff. pose proof (Heq t (or_intror Ht)). lra.
    + intros a Ha. apply in_map_iff in Ha. destruct Ha as [l [<- Hl]].
      cbn [pa_holds]. apply Qlt_bool_iff. pose proof (Hlow l Hl). lra.
    + intros a Ha. apply in_map_iff in Ha. destruct Ha as [u [<- Hu]].
      cbn [pa_holds]. apply Qlt_bool_iff. pose proof (Hupp u Hu). lra.
Qed.

Lemma witness_sep_spec : forall sc v,
  clause_holds v (elim_sep_atoms sc) = true ->
  sep_holds v (witness_sep v sc) sc.
Proof.
  intros [sides [| e0 eqs'] lowers uppers] v Hc;
    unfold elim_sep_atoms, witness_sep, sep_holds in *;
    cbn [sc_sides sc_eqs sc_lowers sc_uppers] in *.
  - rewrite clause_holds_app, andb_true_iff in Hc. destruct Hc as [Hsides Hpairs].
    rewrite clause_holds_forall in Hpairs.
    assert (Hlu : forall l u, In l lowers -> In u uppers -> lval v l < lval v u).
    { intros l u Hl Hu.
      assert (Hin : In (PALt l u) (flat_map (fun l1 => map (fun u1 => PALt l1 u1) uppers) lowers)).
      { apply in_flat_map. exists l. split; [ exact Hl | apply in_map; exact Hu ]. }
      pose proof (Hpairs (PALt l u) Hin) as Hp. cbn [pa_holds] in Hp. apply Qlt_bool_iff in Hp. exact Hp. }
    split; [ exact Hsides | split; [ intros t [] | ] ].
    destruct lowers as [| l0 ls]; destruct uppers as [| u0 us].
    + split; intros t [].
    + split; [ intros t [] | ].
      intros u Hu. pose proof (umin_val_le v u0 us u Hu). lra.
    + split; [ | intros t [] ].
      intros l Hl. pose proof (lmax_val_ge v l0 ls l Hl). lra.
    + destruct (lmax_val_in v l0 ls) as [tl [Htl Heql]].
      destruct (umin_val_in v u0 us) as [tu [Htu Hequ]].
      pose proof (Hlu tl tu Htl Htu) as Hgap.
      split.
      * intros l Hl. pose proof (lmax_val_ge v l0 ls l Hl). lra.
      * intros u Hu. pose proof (umin_val_le v u0 us u Hu). lra.
  - rewrite !clause_holds_app, !andb_true_iff in Hc.
    destruct Hc as [Hsides [Heqs [Hlows Hupps]]].
    rewrite clause_holds_forall in Heqs, Hlows, Hupps.
    split; [ exact Hsides | split; [ | split ] ].
    + intros t [<- | Ht]; [ reflexivity | ].
      pose proof (Heqs _ (in_map (fun t1 => PAEq e0 t1) eqs' t Ht)) as Hp.
      cbn [pa_holds] in Hp. apply Qeq_bool_iff in Hp. exact Hp.
    + intros l Hl.
      pose proof (Hlows _ (in_map (fun l1 => PALt l1 e0) lowers l Hl)) as Hp.
      cbn [pa_holds] in Hp. apply Qlt_bool_iff in Hp. exact Hp.
    + intros u Hu.
      pose proof (Hupps _ (in_map (fun u1 => PALt e0 u1) uppers u Hu)) as Hp.
      cbn [pa_holds] in Hp. apply Qlt_bool_iff in Hp. exact Hp.
Qed.

Fixpoint elim_dnf_to_qf (d : list (list pos_atom)) : qf_lform :=
  match d with
  | [] => QFLBot
  | c :: d' => QFLOr (atoms_to_qf (elim_sep_atoms (separate_clause c))) (elim_dnf_to_qf d')
  end.

Fixpoint witness_dnf (v : nat -> Q) (d : list (list pos_atom)) : Q :=
  match d with
  | [] => 0
  | c :: d' =>
      let sc := separate_clause c in
      if clause_holds v (elim_sep_atoms sc)
      then witness_sep v sc
      else witness_dnf v d'
  end.

Definition elim_one (B : qf_lform) : qf_lform :=
  elim_dnf_to_qf (to_dnf true B).

Definition fm_witness (B : qf_lform) (v : nat -> Q) : Q :=
  witness_dnf v (to_dnf true B).

Lemma elim_one_sound : forall B v x,
  qf_lholds (vcons x v) B = true ->
  qf_lholds v (elim_one B) = true.
Proof.
  intros B v x HB. unfold elim_one.
  pose proof (to_dnf_spec B true (vcons x v)) as Hdnf.
  rewrite HB in Hdnf.
  induction (to_dnf true B) as [| c d IH]; cbn [dnf_holds elim_dnf_to_qf qf_lholds] in *.
  - discriminate.
  - apply orb_true_iff in Hdnf. apply orb_true_iff.
    destruct Hdnf as [Hc | Hd].
    + left. rewrite atoms_to_qf_spec. apply (elim_sep_sound _ v x).
      apply separate_clause_spec. exact Hc.
    + right. exact (IH Hd).
Qed.

Lemma fm_witness_spec : forall B v,
  qf_lholds v (elim_one B) = true ->
  qf_lholds (vcons (fm_witness B v) v) B = true.
Proof.
  intros B v HE. unfold elim_one, fm_witness in *.
  rewrite <- (to_dnf_spec B true (vcons (witness_dnf v (to_dnf true B)) v)).
  induction (to_dnf true B) as [| c d IH]; cbn [elim_dnf_to_qf qf_lholds witness_dnf dnf_holds] in *.
  - discriminate.
  - rewrite atoms_to_qf_spec in HE.
    destruct (clause_holds v (elim_sep_atoms (separate_clause c))) eqn:Ec.
    + apply orb_true_iff. left.
      apply separate_clause_spec. apply witness_sep_spec. exact Ec.
    + cbn [orb] in HE. apply orb_true_iff. right. exact (IH HE).
Qed.

(* ================================================================== *)
(** ** 4. Full first-order quantified linear arithmetic & Transfer    *)
(* ================================================================== *)

Inductive fo_lform : Type :=
  | FOLAtomEq (s t : lterm) : fo_lform
  | FOLAtomLt (s t : lterm) : fo_lform
  | FOLAnd (A B : fo_lform) : fo_lform
  | FOLOr  (A B : fo_lform) : fo_lform
  | FOLNot (A : fo_lform) : fo_lform
  | FOLExists (A : fo_lform) : fo_lform
  | FOLForall (A : fo_lform) : fo_lform.

Fixpoint fo_holds_Q (v : nat -> Q) (A : fo_lform) : Prop :=
  match A with
  | FOLAtomEq s t => lval v s == lval v t
  | FOLAtomLt s t => lval v s < lval v t
  | FOLAnd A B => fo_holds_Q v A /\ fo_holds_Q v B
  | FOLOr A B => fo_holds_Q v A \/ fo_holds_Q v B
  | FOLNot A => ~ fo_holds_Q v A
  | FOLExists A => exists x : Q, fo_holds_Q (vcons x v) A
  | FOLForall A => forall x : Q, fo_holds_Q (vcons x v) A
  end.

Fixpoint fo_holds_m (m : rule) (e : nat -> GProc) (A : fo_lform) : Prop :=
  match A with
  | FOLAtomEq s t => meq m (lproc e s) (lproc e t)
  | FOLAtomLt s t => mlt m (lproc e s) (lproc e t)
  | FOLAnd A B => fo_holds_m m e A /\ fo_holds_m m e B
  | FOLOr A B => fo_holds_m m e A \/ fo_holds_m m e B
  | FOLNot A => ~ fo_holds_m m e A
  | FOLExists A => exists x : GProc, fo_holds_m m (gcons x e) A
  | FOLForall A => forall x : GProc, fo_holds_m m (gcons x e) A
  end.

Fixpoint fm_elim (A : fo_lform) : qf_lform :=
  match A with
  | FOLAtomEq s t => QFLEq s t
  | FOLAtomLt s t => QFLLt s t
  | FOLAnd A B => QFLAnd (fm_elim A) (fm_elim B)
  | FOLOr A B => QFLOr (fm_elim A) (fm_elim B)
  | FOLNot A => QFLNot (fm_elim A)
  | FOLExists A => elim_one (fm_elim A)
  | FOLForall A => QFLNot (elim_one (QFLNot (fm_elim A)))
  end.

(** ★ Constructive Fourier-Motzkin quantifier elimination over Q (0 axioms, no LEM, no choice):
      every first-order formula of ordered Q-linear arithmetic is equivalent to a decidable
      quantifier-free boolean test! *)
Theorem fourier_motzkin_correct_Q : forall A v,
  fo_holds_Q v A <-> qf_lholds v (fm_elim A) = true.
Proof.
  induction A as [s t | s t | A IHA B IHB | A IHA B IHB | A IHA | A IHA | A IHA];
    intro v; cbn [fo_holds_Q fm_elim qf_lholds].
  - symmetry. apply Qeq_bool_iff.
  - symmetry. apply Qlt_bool_iff.
  - rewrite IHA, IHB, andb_true_iff. reflexivity.
  - rewrite IHA, IHB, orb_true_iff. reflexivity.
  - rewrite IHA, negb_true_iff.
    destruct (qf_lholds v (fm_elim A)); split; intro H; try reflexivity; try discriminate; exfalso; apply H; reflexivity.
  - split.
    + intros [x Hx]. apply IHA in Hx. exact (elim_one_sound (fm_elim A) v x Hx).
    + intro HE. exists (fm_witness (fm_elim A) v). apply IHA. exact (fm_witness_spec (fm_elim A) v HE).
  - rewrite negb_true_iff. split.
    + intro Hall. destruct (qf_lholds v (elim_one (QFLNot (fm_elim A)))) eqn:E; [ exfalso | reflexivity ].
      pose proof (fm_witness_spec (QFLNot (fm_elim A)) v E) as Hw.
      cbn [qf_lholds] in Hw. apply negb_true_iff in Hw.
      pose proof (proj1 (IHA (vcons (fm_witness (QFLNot (fm_elim A)) v) v)) (Hall _)) as Hpos.
      congruence.
    + intros E x. apply IHA.
      destruct (qf_lholds (vcons x v) (fm_elim A)) eqn:Ex; [ reflexivity | exfalso ].
      assert (Hneg : qf_lholds (vcons x v) (QFLNot (fm_elim A)) = true) by (cbn [qf_lholds]; rewrite Ex; reflexivity).
      pose proof (elim_one_sound (QFLNot (fm_elim A)) v x Hneg) as He.
      congruence.
Qed.

Corollary quantified_linear_decidable_Q : forall A v,
  fo_holds_Q v A \/ ~ fo_holds_Q v A.
Proof.
  intros A v. destruct (qf_lholds v (fm_elim A)) eqn:E.
  - left. apply fourier_motzkin_correct_Q. exact E.
  - right. intro H. apply fourier_motzkin_correct_Q in H. congruence.
Qed.

(** ★ Quantified Los theorem for ordered Q-linear arithmetic over Q^N/m (0 axioms, ANY ultrafilter m):
      arbitrary nested forall/exists formulas hold in Q^N/m iff their eliminated stage-truth set is m-large! *)
Theorem quantified_linear_los_iff : forall m A e,
  ultrafilter m ->
  (fo_holds_m m e A <-> m (fun n => qf_lholds (at_stage e n) (fm_elim A)) = true).
Proof.
  intros m A e U. revert e.
  induction A as [s t | s t | A IHA B IHB | A IHA B IHB | A IHA | A IHA | A IHA];
    intro e; cbn [fo_holds_m fm_elim].
  - reflexivity.
  - reflexivity.
  - cbn [qf_lholds]. rewrite IHA, IHB. split.
    + intros [HA HB]. exact (uf_meet m U _ _ HA HB).
    + intro H. split; revert H; apply (uf_mono m U); intros n Hn;
        apply andb_true_iff in Hn; apply Hn.
  - cbn [qf_lholds]. rewrite IHA, IHB.
    change (fun n => qf_lholds (at_stage e n) (fm_elim A) || qf_lholds (at_stage e n) (fm_elim B))
      with (join (fun n => qf_lholds (at_stage e n) (fm_elim A)) (fun n => qf_lholds (at_stage e n) (fm_elim B))).
    rewrite (uf_join m U), orb_true_iff. reflexivity.
  - cbn [qf_lholds]. rewrite IHA.
    change (fun n => negb (qf_lholds (at_stage e n) (fm_elim A)))
      with (compl (fun n => qf_lholds (at_stage e n) (fm_elim A))).
    rewrite (uf_compl m U), negb_true_iff.
    destruct (m (fun n => qf_lholds (at_stage e n) (fm_elim A)));
      split; intro H; try reflexivity; try discriminate; exfalso; apply H; reflexivity.
  - split.
    + intros [x Hx]. apply IHA in Hx.
      revert Hx. apply (uf_mono m U). intros n Hn.
      rewrite (qf_lholds_ext (at_stage (gcons x e) n) (vcons (x n) (at_stage e n)) (fm_elim A)
        (fun i => ltac:(rewrite (at_stage_gcons x e n i); reflexivity))) in Hn.
      exact (elim_one_sound (fm_elim A) (at_stage e n) (x n) Hn).
    + intro HE.
      pose (w := fun p => fm_witness (fm_elim A) (at_stage e p)).
      exists w.
      apply IHA. revert HE. apply (uf_mono m U). intros n Hn.
      rewrite (qf_lholds_ext (at_stage (gcons w e) n) (vcons (w n) (at_stage e n)) (fm_elim A)
        (fun i => ltac:(rewrite (at_stage_gcons w e n i); reflexivity))).
      unfold w. exact (fm_witness_spec (fm_elim A) (at_stage e n) Hn).
  - cbn [qf_lholds].
    change (fun n => negb (qf_lholds (at_stage e n) (elim_one (QFLNot (fm_elim A)))))
      with (compl (fun n => qf_lholds (at_stage e n) (elim_one (QFLNot (fm_elim A))))).
    rewrite (uf_compl m U), negb_true_iff. split.
    + intro Hall.
      destruct (m (fun n => qf_lholds (at_stage e n) (elim_one (QFLNot (fm_elim A))))) eqn:E;
        [ exfalso | reflexivity ].
      pose (x := fun p => fm_witness (QFLNot (fm_elim A)) (at_stage e p)).
      pose proof (proj1 (IHA (gcons x e)) (Hall x)) as Hpos.
      assert (Hneg : m (compl (fun n => qf_lholds (at_stage (gcons x e) n) (fm_elim A))) = true).
      { revert E. apply (uf_mono m U). intros n Hn. unfold compl.
        pose proof (fm_witness_spec (QFLNot (fm_elim A)) (at_stage e n) Hn) as Hw.
        cbn [qf_lholds] in Hw.
        rewrite (qf_lholds_ext (at_stage (gcons x e) n) (vcons (x n) (at_stage e n)) (fm_elim A)
          (fun i => ltac:(rewrite (at_stage_gcons x e n i); reflexivity))).
        unfold x. exact Hw. }
      rewrite (uf_compl m U), Hpos in Hneg. discriminate.
    + intros E x. apply IHA.
      assert (Hc : m (compl (fun n => qf_lholds (at_stage e n) (elim_one (QFLNot (fm_elim A))))) = true)
        by (rewrite (uf_compl m U), E; reflexivity).
      revert Hc. apply (uf_mono m U). intros n Hn. unfold compl in Hn. apply negb_true_iff in Hn.
      rewrite (qf_lholds_ext (at_stage (gcons x e) n) (vcons (x n) (at_stage e n)) (fm_elim A)
        (fun i => ltac:(rewrite (at_stage_gcons x e n i); reflexivity))).
      destruct (qf_lholds (vcons (x n) (at_stage e n)) (fm_elim A)) eqn:Ex; [ reflexivity | exfalso ].
      assert (Hnx : qf_lholds (vcons (x n) (at_stage e n)) (QFLNot (fm_elim A)) = true)
        by (cbn [qf_lholds]; rewrite Ex; reflexivity).
      pose proof (elim_one_sound (QFLNot (fm_elim A)) (at_stage e n) (x n) Hnx) as He.
      congruence.
Qed.

Theorem fourier_motzkin_correct_m : forall m A e,
  ultrafilter m ->
  (fo_holds_m m e A <-> qf_holds_m m e (fm_elim A)).
Proof.
  intros m A e U.
  rewrite (quantified_linear_los_iff m A e U), (qf_linear_los_iff m e (fm_elim A) U).
  reflexivity.
Qed.

(** ★ Full First-Order Transfer Principle for ordered Q-linear arithmetic:
      any first-order quantified linear formula holds universally over Q iff it holds over Q^N/m! *)
Theorem quantified_linear_transfer : forall m A,
  ultrafilter m ->
  ((forall v, fo_holds_Q v A) <-> (forall e, fo_holds_m m e A)).
Proof.
  intros m A U. split.
  - intros HQ e. apply (quantified_linear_los_iff m A e U).
    rewrite (uf_ext m U _ all); [ exact (proj1 U) | ].
    intro n. apply fourier_motzkin_correct_Q. exact (HQ (at_stage e n)).
  - intros Hm v. apply fourier_motzkin_correct_Q.
    specialize (Hm (fun i _ => v i)).
    apply (quantified_linear_los_iff m A _ U) in Hm.
    destruct (qf_lholds v (fm_elim A)) eqn:E; [ reflexivity | exfalso ].
    rewrite (uf_ext m U _ none) in Hm; [ rewrite (proj1 (proj2 U)) in Hm; discriminate | ].
    intro n. exact E.
Qed.

(** Closed-sentence Transfer: when A has no free variables (eliminated form is valuation-invariant),
    truth in Q at 0 is equivalent to truth in Q^N/m! *)
Corollary quantified_linear_sentence_transfer : forall m A,
  ultrafilter m ->
  (forall v1 v2, qf_lholds v1 (fm_elim A) = qf_lholds v2 (fm_elim A)) ->
  (fo_holds_Q (fun _ => 0) A <-> fo_holds_m m (fun _ => gconst 0) A).
Proof.
  intros m A U Hclosed.
  rewrite fourier_motzkin_correct_Q, (quantified_linear_los_iff m A _ U).
  destruct (qf_lholds (fun _ => 0) (fm_elim A)) eqn:E.
  - split; intros _; [ | reflexivity ].
    rewrite (uf_ext m U _ all); [ exact (proj1 U) | ].
    intro n. rewrite (Hclosed _ (fun _ => 0)). exact E.
  - split; intro H; [ discriminate | ].
    rewrite (uf_ext m U _ none) in H; [ rewrite (proj1 (proj2 U)) in H; discriminate | ].
    intro n. rewrite (Hclosed _ (fun _ => 0)). exact E.
Qed.

(** Divisibility, density, unboundedness, and modulus splitting of Q^N/m via quantified linear Transfer! *)
Example transfer_midpoint_density_m : forall m (x y : GProc),
  ultrafilter m ->
  mlt m x y ->
  exists z : GProc, mlt m x z /\ mlt m z y.
Proof.
  intros m x y U Hxy.
  pose (phi := FOLOr (FOLNot (FOLAtomLt (LVar 0) (LVar 1)))
                     (FOLExists (FOLAnd (FOLAtomLt (LVar 1) (LVar 0)) (FOLAtomLt (LVar 0) (LVar 2))))).
  assert (HQ : forall v, fo_holds_Q v phi).
  { intro v. unfold phi; cbn [fo_holds_Q vcons lval].
    destruct (Qlt_le_dec (v 0%nat) (v 1%nat)) as [Hlt | Hle].
    - right. exists ((v 0%nat + v 1%nat) * (1 # 2)). cbn [vcons lval]. split; lra.
    - left. lra. }
  pose (e := fun i : nat => match i with O => x | S _ => y end).
  pose proof (proj1 (quantified_linear_transfer m phi U) HQ e) as Hm.
  unfold phi in Hm; cbn [fo_holds_m] in Hm.
  destruct Hm as [Hnot | [z [Hz1 Hz2]]].
  - exfalso. apply Hnot. exact Hxy.
  - exists z. split; [ exact Hz1 | exact Hz2 ].
Qed.

Example transfer_divisible_group_m : forall m (c : Q) (x : GProc),
  ultrafilter m -> ~ c == 0 ->
  exists y : GProc, meq m (lproc (gcons y (fun _ => x)) (LScale c (LVar 0))) x.
Proof.
  intros m c x U Hc.
  pose (phi := FOLExists (FOLAtomEq (LScale c (LVar 0)) (LVar 1))).
  assert (HQ : forall v, fo_holds_Q v phi).
  { intro v. unfold phi; cbn [fo_holds_Q].
    exists ((/ c) * v 0%nat). cbn [lval vcons]. field. exact Hc. }
  pose proof (proj1 (quantified_linear_transfer m phi U) HQ (fun _ => x)) as [y Hy].
  exists y. exact Hy.
Qed.

Example transfer_no_endpoints_m : forall m (x : GProc),
  ultrafilter m ->
  exists y : GProc, exists z : GProc, mlt m y x /\ mlt m x z.
Proof.
  intros m x U.
  pose (phi := FOLExists (FOLExists (FOLAnd (FOLAtomLt (LVar 1) (LVar 2)) (FOLAtomLt (LVar 2) (LVar 0))))).
  assert (HQ : forall v, fo_holds_Q v phi).
  { intro v. unfold phi; cbn [fo_holds_Q].
    exists (v 0%nat - 1), (v 0%nat + 1). cbn [lval vcons]. split; lra. }
  pose proof (proj1 (quantified_linear_transfer m phi U) HQ (fun _ => x)) as [y [z [Hy Hz]]].
  exists y, z. split; [ exact Hy | exact Hz ].
Qed.

Example transfer_abs_decomp_m : forall m (x : GProc),
  ultrafilter m ->
  exists y : GProc,
    (mlt m (gconst 0) y \/ meq m (gconst 0) y) /\
    (meq m y x \/ meq m y (fun n => - x n)).
Proof.
  intros m x U.
  pose (phi := FOLExists (FOLAnd
    (FOLOr (FOLAtomLt (LConst 0) (LVar 0)) (FOLAtomEq (LConst 0) (LVar 0)))
    (FOLOr (FOLAtomEq (LVar 0) (LVar 1)) (FOLAtomEq (LVar 0) (LOpp (LVar 1)))))).
  assert (HQ : forall v, fo_holds_Q v phi).
  { intro v. unfold phi; cbn [fo_holds_Q].
    destruct (Qlt_le_dec 0 (v 0%nat)) as [Hp | Hn].
    - exists (v 0%nat). cbn [lval vcons]. split; [ left; exact Hp | left; reflexivity ].
    - exists (- v 0%nat). cbn [lval vcons].
      apply Qle_lteq in Hn. destruct Hn as [Hlt | Heq].
      + split; [ left; lra | right; reflexivity ].
      + split; [ right; lra | right; reflexivity ]. }
  pose proof (proj1 (quantified_linear_transfer m phi U) HQ (fun _ => x)) as [y Hy].
  exists y. exact Hy.
Qed.

(* ================================================================== *)
(** ** 5. Choice-free Skolem-Los transfer for the full field language *)
(* ================================================================== *)

(** Full first-order formulas extending GermFieldByMeasure.term (+, *, -, /, =, <). *)
Inductive field_fo : Type :=
  | FFEq (s t : term) : field_fo
  | FFLt (s t : term) : field_fo
  | FFAnd (A B : field_fo) : field_fo
  | FFOr  (A B : field_fo) : field_fo
  | FFNot (A : field_fo) : field_fo
  | FFExists (A : field_fo) : field_fo
  | FFForall (A : field_fo) : field_fo.

Fixpoint value_ext_lem (v1 v2 : nat -> Q) (t : term) :
  (forall i, v1 i = v2 i) -> value v1 t = value v2 t.
Proof.
  intros H. destruct t as [i | q | s u | s u | s | s]; cbn [value].
  - exact (H i).
  - reflexivity.
  - rewrite (value_ext_lem v1 v2 s H), (value_ext_lem v1 v2 u H). reflexivity.
  - rewrite (value_ext_lem v1 v2 s H), (value_ext_lem v1 v2 u H). reflexivity.
  - rewrite (value_ext_lem v1 v2 s H). reflexivity.
  - rewrite (value_ext_lem v1 v2 s H). reflexivity.
Qed.

Lemma holds_ext_eq : forall v1 v2 (B : formula),
  (forall i, v1 i = v2 i) -> holds v1 B = holds v2 B.
Proof.
  intros v1 v2 B H. induction B as [s t | s t | B1 IH1 B2 IH2 | B1 IH1 B2 IH2 | B1 IH1]; cbn [holds].
  - rewrite (value_ext_lem v1 v2 s H), (value_ext_lem v1 v2 t H). reflexivity.
  - rewrite (value_ext_lem v1 v2 s H), (value_ext_lem v1 v2 t H). reflexivity.
  - rewrite IH1, IH2. reflexivity.
  - rewrite IH1, IH2. reflexivity.
  - rewrite IH1. reflexivity.
Qed.

Fixpoint field_holds_Q (v : nat -> Q) (A : field_fo) : Prop :=
  match A with
  | FFEq s t => value v s == value v t
  | FFLt s t => value v s < value v t
  | FFAnd A B => field_holds_Q v A /\ field_holds_Q v B
  | FFOr A B => field_holds_Q v A \/ field_holds_Q v B
  | FFNot A => ~ field_holds_Q v A
  | FFExists A => exists x : Q, field_holds_Q (vcons x v) A
  | FFForall A => forall x : Q, field_holds_Q (vcons x v) A
  end.

Fixpoint field_holds_m (m : rule) (e : nat -> GProc) (A : field_fo) : Prop :=
  match A with
  | FFEq s t => meq m (process_of e s) (process_of e t)
  | FFLt s t => mlt m (process_of e s) (process_of e t)
  | FFAnd A B => field_holds_m m e A /\ field_holds_m m e B
  | FFOr A B => field_holds_m m e A \/ field_holds_m m e B
  | FFNot A => ~ field_holds_m m e A
  | FFExists A => exists x : GProc, field_holds_m m (gcons x e) A
  | FFForall A => forall x : GProc, field_holds_m m (gcons x e) A
  end.

(** Stage-truth oracle for Q in the full field language. *)
Record FieldStageOracle : Type := mkFieldStageOracle {
  fso_eval : (nat -> Q) -> field_fo -> bool;
  fso_ext  : forall v1 v2 A, (forall i, v1 i = v2 i) -> fso_eval v1 A = fso_eval v2 A;
  fso_spec : forall v A, fso_eval v A = true <-> field_holds_Q v A
}.

(** ★ Choice-free rational Skolem witness via L5 search over fraction : nat -> Q (ZERO Axiom of Choice!). *)
Definition choice_free_skolem_sig (P : Q -> bool) (Hex : exists q : Q, P q = true) :
  { q : Q | P q = true }.
Proof.
  assert (Hn : { k : nat | P (fraction k) = true }).
  { apply constructive_indefinite_ground_description_nat.
    - intro k. destruct (P (fraction k)); [ left; reflexivity | right; discriminate ].
    - destruct Hex as [q Hq]. destruct (fraction_surjective q) as [k Ek].
      exists k. rewrite Ek. exact Hq. }
  exists (fraction (proj1_sig Hn)). exact (proj2_sig Hn).
Qed.

Lemma choice_free_skolem_witness_Q : forall (T : FieldStageOracle) (e : nat -> GProc) (A : field_fo),
  exists x : GProc,
    forall n : nat,
      fso_eval T (at_stage e n) (FFExists A) = true ->
      fso_eval T (at_stage (gcons x e) n) A = true.
Proof.
  intros T e A.
  assert (Step : forall n, { q : Q |
    fso_eval T (at_stage e n) (FFExists A) = true ->
    fso_eval T (vcons q (at_stage e n)) A = true }).
  { intro n.
    destruct (fso_eval T (at_stage e n) (FFExists A)) eqn:E.
    - assert (Hex : exists q : Q, fso_eval T (vcons q (at_stage e n)) A = true).
      { pose proof (proj1 (fso_spec T (at_stage e n) (FFExists A)) E) as [q Hq].
        exists q. apply (fso_spec T). exact Hq. }
      destruct (choice_free_skolem_sig (fun q => fso_eval T (vcons q (at_stage e n)) A) Hex) as [q Hq].
      exists q. intros _. exact Hq.
    - exists 0. intro H; discriminate. }
  exists (fun p => proj1_sig (Step p)).
  intros n HE.
  rewrite (fso_ext T (at_stage (gcons (fun p => proj1_sig (Step p)) e) n)
                     (vcons (proj1_sig (Step n)) (at_stage e n)) A
                     (at_stage_gcons (fun p => proj1_sig (Step p)) e n)).
  exact (proj2_sig (Step n) HE).
Qed.

(** ★ First-order Los equivalence for (Q^N/m, +, *, -, /, =, <) from a stage-truth oracle T (a premise), with no Axiom of Choice. *)
Theorem full_field_los_with_stage_oracle : forall (T : FieldStageOracle) m A e,
  ultrafilter m ->
  (field_holds_m m e A <-> m (fun n => fso_eval T (at_stage e n) A) = true).
Proof.
  intros T m A e U. revert e.
  induction A as [s t | s t | A IHA B IHB | A IHA B IHB | A IHA | A IHA | A IHA];
    intro e; cbn [field_holds_m].
  - unfold meq, process_of. split; apply (uf_mono m U); intros n Hn.
    + apply Qeq_bool_iff in Hn. apply (fso_spec T). cbn [field_holds_Q]. exact Hn.
    + apply (fso_spec T) in Hn. cbn [field_holds_Q] in Hn. apply Qeq_bool_iff. exact Hn.
  - unfold mlt, process_of. split; apply (uf_mono m U); intros n Hn.
    + apply Qlt_bool_iff in Hn. apply (fso_spec T). cbn [field_holds_Q]. exact Hn.
    + apply (fso_spec T) in Hn. cbn [field_holds_Q] in Hn. apply Qlt_bool_iff. exact Hn.
  - rewrite IHA, IHB. split.
    + intros [HA HB]. revert HA HB.
      intros HA HB. pose proof (uf_meet m U _ _ HA HB) as Hm.
      revert Hm. apply (uf_mono m U). intros n Hn. unfold meet in Hn.
      apply andb_true_iff in Hn. destruct Hn as [H1 H2].
      apply (fso_spec T) in H1. apply (fso_spec T) in H2.
      apply (fso_spec T). cbn [field_holds_Q]. split; assumption.
    + intro H. split; revert H; apply (uf_mono m U); intros n Hn;
        apply (fso_spec T) in Hn; cbn [field_holds_Q] in Hn; apply (fso_spec T); tauto.
  - rewrite IHA, IHB.
    assert (EqOr : forall n,
      fso_eval T (at_stage e n) (FFOr A B) =
      join (fun p => fso_eval T (at_stage e p) A) (fun p => fso_eval T (at_stage e p) B) n).
    { intro n. unfold join.
      destruct (fso_eval T (at_stage e n) (FFOr A B)) eqn:E1;
      destruct (fso_eval T (at_stage e n) A || fso_eval T (at_stage e n) B) eqn:E2;
      try reflexivity; exfalso.
      - apply (fso_spec T) in E1. cbn [field_holds_Q] in E1.
        apply orb_false_iff in E2. destruct E2 as [EA EB].
        destruct E1 as [HA | HB]; [ apply (fso_spec T) in HA | apply (fso_spec T) in HB ]; congruence.
      - apply orb_true_iff in E2.
        assert (Hpos : field_holds_Q (at_stage e n) (FFOr A B)).
        { cbn [field_holds_Q]. destruct E2 as [EA | EB]; [ left | right ]; apply (fso_spec T); assumption. }
        apply (fso_spec T) in Hpos. congruence. }
    rewrite (uf_ext m U _ _ EqOr), (uf_join m U), orb_true_iff. reflexivity.
  - rewrite IHA.
    assert (EqNot : forall n,
      fso_eval T (at_stage e n) (FFNot A) =
      compl (fun p => fso_eval T (at_stage e p) A) n).
    { intro n. unfold compl.
      destruct (fso_eval T (at_stage e n) (FFNot A)) eqn:E1;
      destruct (fso_eval T (at_stage e n) A) eqn:E2; cbn [negb]; try reflexivity; exfalso.
      - apply (fso_spec T) in E1. apply (fso_spec T) in E2. exact (E1 E2).
      - assert (Hn : field_holds_Q (at_stage e n) (FFNot A)).
        { cbn [field_holds_Q]. intro HA. apply (fso_spec T) in HA. congruence. }
        apply (fso_spec T) in Hn. congruence. }
    rewrite (uf_ext m U _ _ EqNot), (uf_compl m U), negb_true_iff.
    destruct (m (fun p => fso_eval T (at_stage e p) A));
      split; intro H; try reflexivity; try discriminate; exfalso; apply H; reflexivity.
  - split.
    + intros [x Hx]. apply IHA in Hx.
      revert Hx. apply (uf_mono m U). intros n Hn.
      rewrite (fso_ext T _ (vcons (x n) (at_stage e n)) A (at_stage_gcons x e n)) in Hn.
      apply (fso_spec T) in Hn. apply (fso_spec T). cbn [field_holds_Q]. exists (x n). exact Hn.
    + intro HE.
      destruct (choice_free_skolem_witness_Q T e A) as [x Hx].
      exists x. apply IHA.
      revert HE. apply (uf_mono m U). exact Hx.
  - split.
    + intro Hall.
      destruct (m (fun n => fso_eval T (at_stage e n) (FFForall A))) eqn:E; [ reflexivity | exfalso ].
      assert (Hc : m (compl (fun n => fso_eval T (at_stage e n) (FFForall A))) = true)
        by (rewrite (uf_compl m U), E; reflexivity).
      assert (Hex_large : m (fun n => fso_eval T (at_stage e n) (FFExists (FFNot A))) = true).
      { revert Hc. apply (uf_mono m U). intros n Hn. unfold compl in Hn. apply negb_true_iff in Hn.
        (* Over Q, the oracle T turns the negation of a universal statement into an existential one: *)
        (* fso_eval T v B is a boolean, so if no x has fso_eval T (vcons x v) A = false, then every x has fso_eval T (vcons x v) A = true. *)
        destruct (fso_eval T (at_stage e n) (FFExists (FFNot A))) eqn:Eex; [ reflexivity | exfalso ].
        assert (HallQ : field_holds_Q (at_stage e n) (FFForall A)).
        { intro q. destruct (fso_eval T (vcons q (at_stage e n)) A) eqn:Eq.
          - apply (fso_spec T). exact Eq.
          - exfalso.
            assert (HexQ : field_holds_Q (at_stage e n) (FFExists (FFNot A))).
            { exists q. cbn [field_holds_Q]. intro Hq. apply (fso_spec T) in Hq. congruence. }
            apply (fso_spec T) in HexQ. congruence. }
        apply (fso_spec T) in HallQ. congruence. }
      destruct (choice_free_skolem_witness_Q T e (FFNot A)) as [x Hx].
      pose proof (proj1 (IHA (gcons x e)) (Hall x)) as Hpos.
      assert (Hneg : m (compl (fun n => fso_eval T (at_stage (gcons x e) n) A)) = true).
      { revert Hex_large. apply (uf_mono m U). intros n Hn.
        pose proof (Hx n Hn) as Hnot.
        unfold compl. destruct (fso_eval T (at_stage (gcons x e) n) A) eqn:Ea; [ exfalso | reflexivity ].
        apply (fso_spec T) in Hnot. apply (fso_spec T) in Ea. exact (Hnot Ea). }
      rewrite (uf_compl m U), Hpos in Hneg. discriminate.
    + intros H x. apply IHA.
      revert H. apply (uf_mono m U). intros n Hn.
      apply (fso_spec T) in Hn. cbn [field_holds_Q] in Hn.
      rewrite (fso_ext T _ (vcons (x n) (at_stage e n)) A (at_stage_gcons x e n)).
      apply (fso_spec T). exact (Hn (x n)).
Qed.

Theorem full_field_transfer_with_stage_oracle : forall (T : FieldStageOracle) m A,
  ultrafilter m ->
  ((forall v, field_holds_Q v A) <-> (forall e, field_holds_m m e A)).
Proof.
  intros T m A U. split.
  - intros HQ e. apply (full_field_los_with_stage_oracle T m A e U).
    rewrite (uf_ext m U _ all); [ exact (proj1 U) | ].
    intro n. apply (fso_spec T). exact (HQ (at_stage e n)).
  - intros Hm v. apply (fso_spec T).
    specialize (Hm (fun i _ => v i)).
    apply (full_field_los_with_stage_oracle T m A _ U) in Hm.
    destruct (fso_eval T v A) eqn:E; [ reflexivity | exfalso ].
    rewrite (uf_ext m U _ none) in Hm; [ rewrite (proj1 (proj2 U)) in Hm; discriminate | ].
    intro n. unfold at_stage. rewrite (fso_ext T (fun i => v i) v A (fun _ => eq_refl)). exact E.
Qed.

(* ================================================================== *)
(** ** 6. Zero-oracle, zero-choice existential lifting over Q-matrices *)
(* ================================================================== *)

(** Without ANY stage oracle and without ANY ultrafilter (0 axioms, Frechet level):
    if a quantifier-free nonlinear field condition B(x, e_n) has a rational solution at every
    stage from N on, L5 search over fraction : nat -> Q builds a germ process x solving B eventually! *)
Theorem frechet_positive_existential_transfer_0ax : forall (e : nat -> GProc) (B : formula) (N : nat),
  (forall n, (N <= n)%nat -> exists q : Q, holds (vcons q (at_stage e n)) B = true) ->
  exists x : GProc, eventually (stages (gcons x e) B).
Proof.
  intros e B N Hsol.
  assert (Step : forall n, { q : Q | (N <= n)%nat -> holds (vcons q (at_stage e n)) B = true }).
  { intro n. destruct (le_lt_dec N n) as [Hge | Hlt].
    - destruct (choice_free_skolem_sig (fun q => holds (vcons q (at_stage e n)) B) (Hsol n Hge)) as [q Hq].
      exists q. intros _. exact Hq.
    - exists 0. intro H; exfalso; lia. }
  exists (fun p => proj1_sig (Step p)).
  exists N. intros n Hn. unfold stages.
  rewrite (holds_ext_eq (at_stage (gcons (fun p => proj1_sig (Step p)) e) n)
                        (vcons (proj1_sig (Step n)) (at_stage e n)) B
                        (at_stage_gcons (fun p => proj1_sig (Step p)) e n)).
  exact (proj2_sig (Step n) Hn).
Qed.

(** Concrete nonlinear Frechet Skolem lift: solving (1 + delta_n) * y = 1 across all stages via L5 search! *)
Example frechet_reciprocal_of_one_plus_delta_0ax :
  exists y : GProc,
    eventually (stages (gcons y (fun _ => delta)) (Eq (Mul (Add (Num 1) (Var 1)) (Var 0)) (Num 1))).
Proof.
  apply (frechet_positive_existential_transfer_0ax (fun _ => delta) _ 0%nat).
  intros n _. exists (/ (1 + delta n)).
  unfold at_stage; cbn [holds value vcons]. apply Qeq_bool_iff.
  pose proof (delta_positive n) as Hd. field. lra.
Qed.

(** Over ANY ultrafilter m (0 axioms, zero oracle, zero choice):
    if a quantifier-free nonlinear field matrix B(x, e_n) is solvable on an m-large decidable stage set S,
    L5 search builds an explicit witness x : GProc satisfying true_of m (gcons x e) B! *)
Theorem skolem_lift_qf_matrix_over_measure_0ax : forall m (e : nat -> GProc) (B : formula) (S : nat -> bool),
  ultrafilter m ->
  m S = true ->
  (forall n, S n = true -> exists q : Q, holds (vcons q (at_stage e n)) B = true) ->
  exists x : GProc, true_of m (gcons x e) B.
Proof.
  intros m e B S U HS Hsol.
  assert (Step : forall n, { q : Q | S n = true -> holds (vcons q (at_stage e n)) B = true }).
  { intro n. destruct (S n) eqn:Es.
    - destruct (choice_free_skolem_sig (fun q => holds (vcons q (at_stage e n)) B) (Hsol n Es)) as [q Hq].
      exists q. intros _. exact Hq.
    - exists 0. intro H; discriminate. }
  exists (fun p => proj1_sig (Step p)).
  apply (truth_is_read_stage_by_stage m U).
  revert HS. apply (uf_mono m U). intros n Hn. unfold stages.
  rewrite (holds_ext_eq (at_stage (gcons (fun p => proj1_sig (Step p)) e) n)
                        (vcons (proj1_sig (Step n)) (at_stage e n)) B
                        (at_stage_gcons (fun p => proj1_sig (Step p)) e n)).
  exact (proj2_sig (Step n) Hn).
Qed.

(** ★ CAPSTONE. *)
Theorem quantified_los_and_linear_elimination_capstone :
  (forall A v, fo_holds_Q v A <-> qf_lholds v (fm_elim A) = true) /\
  (forall m A e, ultrafilter m ->
      (fo_holds_m m e A <-> m (fun n => qf_lholds (at_stage e n) (fm_elim A)) = true)) /\
  (forall m A, ultrafilter m ->
      ((forall v, fo_holds_Q v A) <-> (forall e, fo_holds_m m e A))) /\
  (forall (T : FieldStageOracle) m A e, ultrafilter m ->
      (field_holds_m m e A <-> m (fun n => fso_eval T (at_stage e n) A) = true)) /\
  (forall (e : nat -> GProc) (B : formula) (N : nat),
      (forall n, (N <= n)%nat -> exists q : Q, holds (vcons q (at_stage e n)) B = true) ->
      exists x : GProc, eventually (stages (gcons x e) B)).
Proof.
  split; [ exact fourier_motzkin_correct_Q | ].
  split; [ exact quantified_linear_los_iff | ].
  split; [ exact quantified_linear_transfer | ].
  split; [ exact full_field_los_with_stage_oracle | ].
  exact frechet_positive_existential_transfer_0ax.
Qed.
