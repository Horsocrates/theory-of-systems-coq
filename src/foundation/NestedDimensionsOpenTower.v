(** * NestedDimensionsOpenTower.v — metaphysics-hint ③: nestedness / dimensions / transitions.
       The nesting hierarchy of systems (the Level tower L1, LS L1, LS(LS L1), …) read as DIMENSIONS:
       a system's "dimension" = its nesting depth (rank in the tower); a "transition through dimensions"
       = a step up (ascend / embed: enter the containing system) or down (descend / forget: drop to a part).
       The framework signature: every ACTUAL level has FINITE depth (Element — reached from the base L1 in
       finitely many steps), yet the tower has NO maximal level (role-limit — an OPEN process).  So
       "all dimensions / infinite-dimensionality" is NOT a completed object but an OPEN PROCESS — the
       flagship reframing (ℚ̄ = process, manifold = process) applied to dimension.  Upward you can always
       transition (open); downward you reach the floor L1 (well-founded).

    WHAT THE REPO HAS (surveyed): dimension is heavily formalised — DimensionRoleLimit.v (removed on 2027-01-01) (dimension VALUE:
    integer/manifold = Element vs fractal = role-limit), LevelStructure.v (removed on 2027-01-01) (geometric DOF counts),
    DimensionFromSpin (removed on 2027-01-01) / StableDimension (removed on 2027-01-01) / VolumeDimension (removed on 2027-01-01) / CausalSignature (removed on 2027-01-01) (the value/origin of D).  And
    LevelAdjunction.v / LevelFunctors.v (embed ⊣ forget).  GAP: none formalises the NESTING TOWER ITSELF
    as dimensions-with-transitions, nor the finite-depth(Element)/no-maximum(role-limit) dichotomy of the
    tower — i.e. "the tower of dimensions is a process".  Filled here, on a copy of Level.

    THE CONSTRUCTION (over nat; Level replicated from TheoryOfSystems_Core_ERR.v to stay leaf-clean).
      dimension l := depth l           (the nesting rank = the "dimension number");
      ascend l := LS l                 (embed: up one dimension);   descend (LS l) := l   (forget: down one);
      descend ∘ ascend = id            (a one-sided inverse; the reading: the embed ⊣ forget unit);
      level_lt l1 l2 -> depth l1 < depth l2   (P1: containment is strictly monotone in depth);
      can_always_ascend: l << ascend l        (always one more dimension up — OPEN);
      floor_L1: ~ (l << L1)                    (L1 is the base dimension — the floor);
      no_maximal_level                          (the tower has NO top — role-limit / open process);
      reached_from_base: l = iterLS (depth l)  (every level is finitely reached from L1 — Element).

    ============ E/R/R разбор ============
      Elements : уровни L1, LS L1, LS(LS L1)… — ступени вложенности; база L1 — дно; каждый уровень достижим
                 из базы за КОНЕЧНО шагов (Element).
      Roles    : «измерение» = глубина вложенности (depth = ранг); «переход» = шаг ascend(embed)/descend(forget).
      Rules    : P1 — высший строго содержит низший (level_lt ⟹ depth<depth); всегда есть преемник (открыто
                 вверх); L1 — дно (конечно вниз); descend∘ascend=id (чтение: единица embed⊣forget).
      ДИАГНОСТИКА (P4): каждый уровень — КОНЕЧНОЙ глубины (Element, reached_from_base), НО башня без максимума
      (role-limit, no_maximal_level) ⟹ «все измерения/бесконечномерие» = ОТКРЫТЫЙ ПРОЦЕСС, не завершённый
      объект (флагман: ℚ̄/многообразие = процесс, теперь — измерения). Переход = шаги ascend/descend: вверх
      всегда, вниз до дна. ЧЕСТНО: формализую структуру башни (открытость вверх, дно, конечная глубина,
      переход=шаг), НЕ физический механизм перехода между пространственными измерениями. Уровень:
      `синтез + новое обрамление`.

    STATUS: 21 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only; Level replicated from Core_ERR)
    Author: Horsocrates (experiment) | Date: June 2026
*)

From Stdlib Require Import Arith Lia.

(* ===================================================================== *)
(*  The nesting tower (Level replicated from TheoryOfSystems_Core_ERR.v)   *)
(* ===================================================================== *)

(** The hierarchy of systems: L1 = the base, LS = "nested one level higher". *)
Inductive Level : Set := L1 : Level | LS : Level -> Level.   (* Replicated from TheoryOfSystems_Core_ERR.v *)

(** Strict nesting order: l1 << l2 means l1 is more fundamental (deeper toward the base). *)
Fixpoint level_lt (l1 l2 : Level) : Prop :=
  match l2 with
  | L1 => False
  | LS l2' => l1 = l2' \/ level_lt l1 l2'
  end.
Notation "l1 << l2" := (level_lt l1 l2) (at level 70).

(** The nesting DEPTH = the rung in the tower = the "dimension number". *)
Fixpoint depth (l : Level) : nat :=
  match l with L1 => O | LS l' => S (depth l') end.

(** ★ The name DIMENSION is given to the nesting depth (levels of containment from the base). *)
Definition dimension (l : Level) : nat := depth l.

(* ===================================================================== *)
(*  Transitions through dimensions: ascend (embed) and descend (forget)    *)
(* ===================================================================== *)

(** ASCEND = embed into the containing system: up exactly one dimension. *)
Definition ascend (l : Level) : Level := LS l.

(** DESCEND = forget to a part: down one dimension (the floor L1 stays put). *)
Definition descend (l : Level) : Level := match l with L1 => L1 | LS l' => l' end.

(** Ascend raises the dimension by exactly one. *)
Lemma ascend_dim : forall l, dimension (ascend l) = S (dimension l).
Proof. intro l. reflexivity. Qed.

(** ★ descend ∘ ascend = id — go up a dimension, come back exactly (reading: embed ⊣ forget unit). *)
Lemma descend_ascend : forall l, descend (ascend l) = l.
Proof. intro l. reflexivity. Qed.

(** Descend from a successor drops one rung (descend_ascend with ascend unfolded). *)
Lemma descend_LS : forall l, descend (LS l) = l.
Proof. intro l. reflexivity. Qed.

(* ===================================================================== *)
(*  P1: containment is strictly monotone in dimension                      *)
(* ===================================================================== *)

(** ★ Higher level ⟹ strictly greater depth: nesting (P1, whole > parts) is strictly monotone in the
    dimension number.  This is the engine for "no maximal dimension". *)
Lemma level_lt_depth : forall l1 l2, l1 << l2 -> depth l1 < depth l2.
Proof.
  intros l1 l2; revert l1; induction l2 as [| l2' IH]; intros l1 H.
  - simpl in H. contradiction.
  - simpl in H. destruct H as [Heq | Hlt].
    + subst l1. simpl. lia.
    + apply IH in Hlt. simpl. lia.
Qed.

(* ===================================================================== *)
(*  OPEN upward (no top), FLOORED downward (L1) — the tower's two ends      *)
(* ===================================================================== *)

(** ★ You can ALWAYS transition up to a new dimension: every level has a strict successor. *)
Lemma can_always_ascend : forall l, l << ascend l.
Proof. intro l. simpl. left. reflexivity. Qed.

(** ★ L1 is the FLOOR — the base dimension, nothing below it. *)
Lemma floor_L1 : forall l, ~ (l << L1).
Proof. intros l H. simpl in H. exact H. Qed.

(** ★★ The tower has NO MAXIMAL level — "all dimensions" is an OPEN process, not a completed top
    (role-limit).  Any candidate top Lmax is exceeded by LS Lmax. *)
Lemma no_maximal_level : ~ exists Lmax, forall l, l << Lmax \/ l = Lmax.
Proof.
  intros [Lmax Hmax]. destruct (Hmax (LS Lmax)) as [Hlt | Heq].
  - apply level_lt_depth in Hlt. simpl in Hlt. lia.
  - assert (Hd : depth (LS Lmax) = depth Lmax) by (rewrite Heq; reflexivity).
    simpl in Hd. lia.
Qed.

(* ===================================================================== *)
(*  FINITE depth (Element): every level is finitely reached from the base  *)
(* ===================================================================== *)

(** Apply ascend n times from the base: the n-th rung. *)
Fixpoint iterLS (n : nat) : Level := match n with O => L1 | S k => LS (iterLS k) end.

(** The n-th rung has dimension n (the rung↔dimension correspondence). *)
Lemma iterLS_dim : forall n, depth (iterLS n) = n.
Proof. induction n as [| k IH]; simpl; [ reflexivity | rewrite IH; reflexivity ]. Qed.

(** ★★ Every ACTUAL level is reached from the base L1 by FINITELY many ascends (l = ascend^depth(l) L1) —
    every system has FINITE nesting depth (Element).  Finite-each + no-maximum-overall = the
    Element/role-limit signature: dimensions are a PROCESS, not a completed infinite stack. *)
Lemma reached_from_base : forall l, l = iterLS (depth l).
Proof.
  induction l as [| l' IH]; simpl.
  - reflexivity.
  - rewrite <- IH. reflexivity.
Qed.

(** Concrete dimensions. *)
Lemma dimension_L1 : dimension L1 = 0%nat.
Proof. reflexivity. Qed.

Lemma dimension_three : dimension (LS (LS (LS L1))) = 3%nat.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** Nestedness / dimensions / transitions, as a tower that is a PROCESS:
      (transition) ascend (embed) up one dimension, descend (forget) down — descend∘ascend = id;
      (monotone)   containment is strictly monotone in depth (P1);
      (open up)    every level has a strict successor — you can always transition up (no ceiling);
      (floor)      L1 is the base dimension — nothing below;
      (no top)     the tower has NO maximal level — "all dimensions" is an OPEN process (role-limit);
      (finite)     yet every actual level has FINITE depth, reached from L1 in finitely many steps (Element).
    So "infinite-dimensionality" is not a completed object: it is the open tower walked by ascend/descend —
    a process.  Honest: this is the STRUCTURE of the nesting/dimension tower and its transitions, NOT a
    physical mechanism for moving between spatial dimensions. *)
Theorem nested_dimensions_open_tower :
  (forall l, descend (ascend l) = l)
  /\ (forall l1 l2, l1 << l2 -> depth l1 < depth l2)
  /\ (forall l, l << ascend l)
  /\ (forall l, ~ (l << L1))
  /\ (~ exists Lmax, forall l, l << Lmax \/ l = Lmax)
  /\ (forall l, l = iterLS (depth l)).
Proof.
  split. exact descend_ascend.
  split. exact level_lt_depth.
  split. exact can_always_ascend.
  split. exact floor_L1.
  split. exact no_maximal_level.
  exact reached_from_base.
Qed.

(* ===================================================================== *)
(*  DECEMBER 2026: THE TWO TRANSITIONS ON THE ORDER OF THE LEVELS        *)
(* ===================================================================== *)

(** Below or equal. *)
Definition tower_le (l1 l2 : Level) : Prop := l1 << l2 \/ l1 = l2.

(** Auxiliary (for the Core levels: LevelAscent.level_lt_iff_depth_lt). *)
Lemma depth_injective : forall l1 l2 : Level, depth l1 = depth l2 -> l1 = l2.
Proof.
  induction l1 as [| l1 IH]; destruct l2 as [| l2]; simpl; intro H; try discriminate.
  - reflexivity.
  - f_equal. apply IH. lia.
Qed.

Lemma depth_lt_level_lt : forall l1 l2 : Level, depth l1 < depth l2 -> l1 << l2.
Proof.
  intros l1 l2; revert l1; induction l2 as [| l2 IH]; simpl; intros l1 H.
  - lia.
  - destruct (Nat.eq_dec (depth l1) (depth l2)) as [E | N].
    + left. apply depth_injective. exact E.
    + right. apply IH. lia.
Qed.

Lemma tower_le_iff_depth_le : forall l1 l2 : Level, tower_le l1 l2 <-> depth l1 <= depth l2.
Proof.
  intros l1 l2. unfold tower_le. split.
  - intros [H | E]; [ apply level_lt_depth in H; lia | subst; lia ].
  - intro H. destruct (Nat.eq_dec (depth l1) (depth l2)) as [E | N].
    + right. apply depth_injective. exact E.
    + left. apply depth_lt_level_lt. lia.
Qed.

Lemma depth_descend : forall l : Level, depth (descend l) = Nat.pred (depth l).
Proof. destruct l; reflexivity. Qed.

(** With content: on the order of the levels the two transitions are adjoint in this direction:
    descend l is below m exactly when l is below ascend m. *)
Theorem descend_is_below_iff_below_ascend : forall l m : Level,
  tower_le (descend l) m <-> tower_le l (ascend m).
Proof.
  intros l m. rewrite !tower_le_iff_depth_le, depth_descend. unfold ascend. simpl. lia.
Qed.

(** The other direction fails at the floor: ascend L1 is not below-or-equal L1, while L1 is
    below-or-equal descend L1, which is L1 itself. *)
Theorem ascend_below_is_not_below_descend_at_the_floor :
  ~ (forall l m : Level, tower_le (ascend l) m <-> tower_le l (descend m)).
Proof.
  intro H. destruct (H L1 L1) as [_ H2].
  assert (K : tower_le (ascend L1) L1) by (apply H2; right; reflexivity).
  apply tower_le_iff_depth_le in K. simpl in K. lia.
Qed.

(** And no map at all is an upper adjoint of ascend: the tower has a floor. *)
Theorem ascend_has_no_upper_adjoint :
  ~ exists g : Level -> Level,
      forall l m : Level, tower_le (ascend l) m <-> tower_le l (g m).
Proof.
  intros [g H]. destruct (H (g L1) L1) as [_ H2].
  assert (K : tower_le (ascend (g L1)) L1) by (apply H2; right; reflexivity).
  apply tower_le_iff_depth_le in K. simpl in K. lia.
Qed.

(** The other composition: above the floor it returns the level, at the floor it does not. *)
Theorem ascend_descend_above_the_floor : forall l : Level, l <> L1 -> ascend (descend l) = l.
Proof. destruct l as [| l]; [ intro H; contradiction H; reflexivity | reflexivity ]. Qed.

Theorem ascend_descend_moves_the_floor : ascend (descend L1) <> L1.
Proof. discriminate. Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, second reading, step 49, December 2026.)
    1. Level here is a copy of the Core type of levels; dimension is a second name of depth.
       The facts of the tower: the order grows strictly with the depth (level_lt_depth), every
       level has a next one (can_always_ascend), nothing is below L1 (floor_L1), there is no
       greatest level (no_maximal_level), every level is reached from L1 in depth-many steps
       (reached_from_base).
    2. The same facts on the Core levels: no_universal_level of TransfiniteInductionLevel.v;
       level_is_iterated_LS, LS_is_next_level, ascent_has_no_top and level_lt_iff_depth_lt of
       LevelAscent.v.  Here they stand on the copy.
    3. descend_ascend: descend (ascend l) = l, a one-sided inverse; descend_LS is the same
       formula.  The other composition returns the level above the floor and moves the floor
       (ascend_descend_above_the_floor, ascend_descend_moves_the_floor).
    4. On the order of the levels (tower_le) the pair is adjoint in one direction: descend l is
       below m exactly when l is below ascend m (descend_is_below_iff_below_ascend).  The other
       direction fails at the floor (ascend_below_is_not_below_descend_at_the_floor), and no map
       at all is an upper adjoint of ascend (ascend_has_no_upper_adjoint).  The adjunction
       embed ⊣ forget of systems at neighbouring levels is the matter of LevelAdjunction.v
       (pointwise, for forgettable systems); no category and no functor is defined in this file.
    5. The reading: the tower of dimensions is an open process; a transition through dimensions
       is a step ascend or descend.  The formulas hold: every level has a finite depth, and
       there is no greatest level.  A physical mechanism of transition is not claimed (the
       header says so).
    PRICE: all 21 statements are closed under the global context. *)
