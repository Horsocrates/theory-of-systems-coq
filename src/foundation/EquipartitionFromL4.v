(** * EquipartitionFromL4.v — indifference as the contrapositive of a premise about weights (L4: the text).
       Digging UNDER the equipartition residual of EnergyAsActualizationRate.v (removed on 2027-01-01).  The reading of the text:
       the "softest principle" is L4 (Sufficient Reason) written for weights.  The formula: IF a weight-
       DIFFERENCE requires a distinguishing REASON (a premise, named L4), THEN undistinguished alternatives
       get EQUAL weight.  The VALUE 1/N follows from normalization.  What is proved: the closing note.

    THE REDUCTION.
      L4 (Sufficient Reason), a PREMISE written about weights:  ~ (weight a == weight b) -> distinguishes a b.
        (to weight a over b is to make a distinction A>B; without a grounding distinction it is forbidden.)
      INDIFFERENCE (= contrapositive, derived):  ~ distinguishes a b -> weight a == weight b.
        (undistinguished alternatives carry equal weight.)  Constructive (Qeq is decidable -> 0 axioms).
      NORMALIZATION:  k equal weights summing to 1 are each 1/k -- the equipartition VALUE.
      Together (equipartition_of_undistinguished): the premise + normalization over a finite list => 1/N.
      Of the qualitative->quantitative gap of EquipartitionBedrock.v (removed on 2027-01-01) the qualitative half is this premise.

    HONEST RESIDUAL (watched closely -- the method has caught over-reductions 3x).
      (1) This yields indifference for UNDISTINGUISHED configs.  The full statistical-mechanics equipartition
          (DISTINGUISHABLE microstates equally likely) additionally needs EQUILIBRIUM = the P4-arrow endpoint
          (max distinctions, where the microstates are effectively symmetric) -- i.e. the arrow we derived.
      (2) The OTHER residual of the Boltzmann bridge -- "energy = rate of succession" -- would reduce via L5
          (fixed update rule) + discrete Noether, but that is markedly MORE SPECULATIVE than this L4 reduction
          and is NOT formalized here (honestly: a reading, not a deduction).
      (3) We are deep in interpretive territory; the tight structural force of the early results (e.g. the
          Lorentzian signature forced by P4) is no longer present here.

    Elements: configs ; the weight (a priori weight) ; the distinguishes-relation.
    Roles:    L4 = a weight-difference needs a distinguishing reason ; indifference = its contrapositive ;
              normalization = weights sum to 1.
    Rules:    L4 + (Qeq decidable) => undistinguished => equal weight ; + normalization => each = 1/N.

    ============ E/R/R разбор ============
      Elements (L1): конфиги; вес weight; отношение distinguishes.
      Roles    (L4): L4 = различие веса требует различающей причины; индифферентность = контрапозиция;
                     нормировка = веса в сумме 1.
      Rules    (L5): L4 + (Qeq разрешимо) => недистингвировано => равный вес; + нормировка => каждый = 1/N.
      ДИАГНОСТИКА (P4): равнораспределение ⟸ посылка о весах (чтение текста: L4, Достаточное основание) +
      нормировка; качественная половина разрыва — эта посылка. ОСТАТОК: (1) различимые микросостояния равновероятны
      нужно равновесие = конец P4-стрелы; (2) энергия=темп — L5/Нётер, спекулятивнее, не формализую; (3) глубоко
      в интерпретации, тугой ранней структуры тут нет. Уровень: `редукция равнораспределения к L4 + честные остатки`.

    STATUS: 8 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only; uses Qeq decidability, no `classic`)
    Author: Horsocrates (experiment) | Date: June 2026
*)

From Stdlib Require Import QArith Lqa Lia.

Local Open Scope Q_scope.

(* ===================================================================== *)
(*  Indifference is the contrapositive of the premise named L4             *)
(* ===================================================================== *)

Section Indifference.

Variable Config : Type.
(** Is there a distinction between a and b (a grounding reason to treat them differently)? *)
Variable distinguishes : Config -> Config -> Prop.
(** The a priori weight (probability density) assigned to a configuration. *)
Variable weight : Config -> Q.

(** L4 (Sufficient Reason) as a premise about weights: a DIFFERENCE in weight REQUIRES a distinguishing reason. *)
Hypothesis L4_sufficient_reason :
  forall a b, ~ (weight a == weight b) -> distinguishes a b.

(** * INDIFFERENCE = the contrapositive of the premise: undistinguished alternatives carry EQUAL weight.
    Derived constructively from the premise via the decidability of Qeq (no `classic` -- 0 axioms). *)
Theorem indifference_from_L4 :
  forall a b, ~ distinguishes a b -> weight a == weight b.
Proof.
  intros a b Hu. destruct (Qeq_dec (weight a) (weight b)) as [Heq | Hne].
  - exact Heq.
  - exfalso. apply Hu. apply L4_sufficient_reason. exact Hne.
Qed.

End Indifference.

(* ===================================================================== *)
(*  Normalization gives the equipartition VALUE 1/N                        *)
(* ===================================================================== *)

(** Concrete N=2: two equal weights summing to 1 are each 1/2. *)
Theorem equipartition_value_2 : forall w, (2 # 1) * w == 1 -> w == 1 # 2.
Proof. intros w H. lra. Qed.

(** * General N: the formula is k * w = 1 -> w = 1/k.  The sum over a list: equipartition_of_undistinguished. *)
Theorem equipartition_value :
  forall (k : positive) (w : Q), inject_Z (Zpos k) * w == 1 -> w == 1 / inject_Z (Zpos k).
Proof.
  intros k w H.
  assert (Hpos : 0 < inject_Z (Zpos k)) by (unfold Qlt; simpl; lia).
  assert (Hk : ~ (inject_Z (Zpos k) == 0)) by lra.
  rewrite <- H. field. exact Hk.
Qed.

(* ===================================================================== *)
(*  WHAT THE WORDS PROMISE, AS FORMULAS (added 08.12.2026)                 *)
(* ===================================================================== *)

From Stdlib Require Import List ZArith.

(** --- 1. The premise and indifference: one statement in two forms --- *)

(** From indifference back to the premise: up to a double negation, with no further condition. *)
Theorem indifference_gives_reason_up_to_double_negation :
  forall (Config : Type) (distinguishes : Config -> Config -> Prop) (weight : Config -> Q),
    (forall a b, ~ distinguishes a b -> weight a == weight b) ->
    forall a b, ~ (weight a == weight b) -> ~ ~ distinguishes a b.
Proof.
  intros Config distinguishes weight H a b Hne Hnd. exact (Hne (H a b Hnd)).
Qed.

(** ★ When the relation distinguishes is decidable, the premise "a difference of weights requires a
    distinguishing reason" and indifference are equivalent. *)
Theorem reason_premise_iff_indifference :
  forall (Config : Type) (distinguishes : Config -> Config -> Prop) (weight : Config -> Q),
    (forall a b, distinguishes a b \/ ~ distinguishes a b) ->
    ((forall a b, ~ (weight a == weight b) -> distinguishes a b)
     <-> (forall a b, ~ distinguishes a b -> weight a == weight b)).
Proof.
  intros Config distinguishes weight Hdec. split.
  - exact (indifference_from_L4 Config distinguishes weight).
  - intros H a b Hne. destruct (Hdec a b) as [Hd | Hnd]; [exact Hd|].
    exfalso. exact (Hne (H a b Hnd)).
Qed.

(** ★ The premise is a condition on the weights: there are weights for which it fails (two configs,
    nothing distinguishes them, the weights are 1 and 0). *)
Theorem reason_premise_can_fail :
  exists (distinguishes : bool -> bool -> Prop) (weight : bool -> Q),
    ~ (forall a b, ~ (weight a == weight b) -> distinguishes a b).
Proof.
  exists (fun _ _ : bool => False), (fun b : bool => if b then 1 else 0).
  intro H. apply (H true false). intro E. vm_compute in E. discriminate E.
Qed.

(** --- 2. The two halves joined: equipartition over a finite list --- *)

Section Equipartition.

Variable Config : Type.
Variable distinguishes : Config -> Config -> Prop.
Variable weight : Config -> Q.

(** The sum of the weights over a list of configs. *)
Fixpoint total_weight (l : list Config) : Q :=
  match l with
  | nil => 0
  | c :: t => weight c + total_weight t
  end.

Lemma total_of_equal_weights :
  forall (l : list Config) (w : Q),
    (forall a, In a l -> weight a == w) ->
    total_weight l == inject_Z (Z.of_nat (length l)) * w.
Proof.
  induction l as [|c t IH]; intros w H.
  - cbn [total_weight length]. change (inject_Z (Z.of_nat 0)) with 0. ring.
  - cbn [total_weight length].
    rewrite (H c (or_introl eq_refl)).
    rewrite (IH w (fun a Ha => H a (or_intror Ha))).
    rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus.
    change (inject_Z 1) with 1. ring.
Qed.

(** ★ EQUIPARTITION: under the premise, if no two configs of a list are distinguished and the weights
    of the list sum to 1, then each weight is 1/N, where N is the length of the list. *)
Theorem equipartition_of_undistinguished :
  (forall a b, ~ (weight a == weight b) -> distinguishes a b) ->
  forall (l : list Config) (c : Config),
    In c l ->
    (forall a b, In a l -> In b l -> ~ distinguishes a b) ->
    total_weight l == 1 ->
    weight c == 1 / inject_Z (Z.of_nat (length l)).
Proof.
  intros Hreason l c Hc Hund Hsum.
  assert (Heq : forall a, In a l -> weight a == weight c).
  { intros a Ha. apply (indifference_from_L4 Config distinguishes weight Hreason).
    apply Hund; assumption. }
  rewrite (total_of_equal_weights l (weight c) Heq) in Hsum.
  destruct l as [|x t]; [destruct Hc|].
  change (Z.of_nat (length (x :: t))) with (Z.pos (Pos.of_succ_nat (length t))) in *.
  apply equipartition_value. exact Hsum.
Qed.

End Equipartition.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                      *)
(* ===================================================================== *)

(** 1. THE PREMISE.  "L4" in this file is the premise of the section Indifference, written directly
       about weights: a difference of weights requires a distinguishing reason.  Config, distinguishes
       and weight are arbitrary.  The law L4 of the project (foundation/LawsFromDistinction.v: the L4
       shape for the sides of one distinction; own content -- every chain of grounds is founded,
       L4_grounds_are_founded) does not stand in the formulas of this file.  That the premise is L4
       written for weights is the reading of the text.

    2. INDIFFERENCE.  indifference_from_L4 is the contrapositive of the premise (Qeq is decidable, no
       axiom).  The two are one statement in two forms: from indifference the premise follows up to a
       double negation (indifference_gives_reason_up_to_double_negation), and for a decidable relation
       distinguishes the two are equivalent (reason_premise_iff_indifference).  The premise is a
       condition: there are weights for which it fails (reason_premise_can_fail).

    3. THE VALUE 1/N.  equipartition_value is the formula k * w = 1 -> w = 1/k; equipartition_value_2 is
       its case k = 2.  The two halves are joined by equipartition_of_undistinguished: under the
       premise, if no two configs of a finite list are distinguished and the weights of the list sum
       to 1, each weight is 1/N.

    4. OUTSIDE THE FORMULAS (the header, "HONEST RESIDUAL"): equal likelihood of DISTINGUISHABLE
       microstates, equilibrium, "energy = rate of succession".

    PRICE (Print Assumptions): every statement of the file is closed (no axioms). *)
