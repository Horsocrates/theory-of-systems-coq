(** * DoublyStochasticForkBridge.v — the L1-forced doubly-stochastic matrix is the SHARED ROOT of the
       BORN RULE (quantum probability) and the SECOND LAW (arrow of time): irreversibility and quantum
       probability are two faces of ONE doubly-stochastic structure — crystallised on the 3-4-5 object.

    THE OBSERVATION (a candidate 7th thread).  The reading; what the formulas hold: the closing note.
    L1 (no site privileged) forces the transition matrix to be DOUBLY-STOCHASTIC
    (L1_DoublyStochastic.v; the tie to it: the last section). The symmetric 2-state case is
        T(t) = [[1−t, t],[t, 1−t]],   acting on a distribution (a, 1−a) by
        apply_T t a = (1−t)·a + t·(1−a)            (MajorizationSchur.v:13).
    This ONE object forks into the two pillars of physics, with NO shared statement until now:

      (root)   doubly-stochastic ⟹ TOTAL PROBABILITY is conserved: apply_T t a + apply_T t (1−a) = 1.

      (QM arm — Born)  at t = (4/5)² = 16/25, T(t) is the UNISTOCHASTIC |U|² of the 3-4-5 unitary
        U = [[3/5,−4/5],[4/5,3/5]] (BornRuleFromUnitarity.v (removed on 2027-01-01)): the transition probabilities from a basis
        state are apply_T(16/25) 1 = 9/25 = |U₀₀|² and apply_T(16/25) 0 = 16/25 = |U₀₁|², summing to 1
        (born_rule_p2). So the doubly-stochastic map IS the Born rule. (vein D / F, H63, ThreeFifths.)

      (thermo arm — second law)  T(t) MIXES toward the uniform distribution: apply_T t (1/2) = 1/2 is the
        fixed point, and S2(a) <= S2(apply_T t a) on the unit square (last section; S2: a surrogate,
        MajorizationSchur.v). The reading: the SAME map IS the second law (no Past Hypothesis).

    Hence: ONE doubly-stochastic structure, forced by L1, yields BOTH quantum probability (Born) AND the
    arrow of time (second law). Vein D names only the QM (unistochastic→Born) arm; the thermo
    (majorization→second law) arm is its forgotten twin. The 3-4-5 object ties this to the Cayley vein.

    WHAT IS NEW / HONEST SCALE.
    Birkhoff (doubly-stochastic = convex hull of permutations), Schur-convexity ⟹ entropy non-decrease,
    and unistochastic ⟹ Born are all classical, and the thermo facts here are concrete (vm_compute)
    rather than a general Schur theorem. NEW (synthesis+observation, machine-checked): the UNIFICATION —
    that one L1-forced doubly-stochastic matrix is simultaneously the Born rule (its t=square case = |U|²)
    AND the second-law mixing, crystallised on the 3-4-5 object. Level: synthesis+observation.

    ============ E/R/R разбор ============
      Elements : симметричная бистохастическая 2×2 T(t)=[[1−t,t],[t,1−t]] (действие apply_T t a=(1−t)a+t(1−a));
                 распределение (a,1−a); бинарная энтропия S2; 3-4-5 объект t=(4/5)²=16/25.
      Roles    : бистохастичность = сохранение полной вероятности (нормировка Борна); T=|U|² (унистохастика) =
                 правило Борна (QM-ветвь); смешивание к 1/2 (мажоризация) = второе начало (термо-ветвь);
                 единый объект = L1-вынужденная бистохастика.
      Rules    : apply_T t a + apply_T t (1−a) = 1 (сохранение вероятности); apply_T(16/25) 1 = U00² = 9/25,
                 apply_T(16/25) 0 = U01² = 16/25, U00²+U01²=1 (Борн |U|²); apply_T t (1/2)=1/2 (равномерное —
                 неподвижная точка) + S2(a)<S2(apply_T t a) (энтропия растёт, второе начало).
      ДИАГНОСТИКА (P4): ОДНА бистохастическая структура (T(t), вынужденная L1 «нет привилегированного узла»)
      даёт И правило Борна (|U|², нормировка — QM), И второе начало (мажоризация к равномерному, рост энтропии
      — термо). Необратимость (стрела времени) и квантовая вероятность — две грани одного L1-бистохастического
      объекта; crystallized на 3-4-5 (связь с веной F/H63/ThreeFifths). ЧЕСТНО: бистохастика→{мажоризация,
      унистохастика} классична (Биркгоф/Шур), термо-факты конкретны (не общая теорема Шура); ново — машинная
      унификация двух ветвей на одном объекте + L1-корень. Уровень: `синтез+наблюдение`.

    STATUS: 18 Qed, 0 Admitted, 0 axioms  (imports MajorizationSchur, L1_DoublyStochastic, DoublyStochastic; no physics file)
    Author: Horsocrates (experiment) | Date: June 2026
*)

From Stdlib Require Import QArith Lqa ZArith Lia.
From ToS Require Import stdlib.MajorizationSchur.   (* apply_T, S2, apply_T_fixed_half, entropy_increase_1 *)
(* 24.12.2026: no physics file is imported; the tie to U00, U01 is stated in physics/BornRuleFromUnitarity.v (removed on 2027-01-01). *)

Open Scope Q_scope.

(* ===================================================================== *)
(*  The two outputs sum to 1 for every t (the reading: ROOT)             *)
(* ===================================================================== *)

(** ★ The doubly-stochastic map sends a probability distribution (a, 1−a) to a probability distribution:
    its two output weights sum to 1, for every t.  The reading: the Born normalization at the root. *)
Theorem apply_T_conserves_probability : forall t a : Q,
  apply_T t a + apply_T t (1 - a) == 1.
Proof. intros t a. unfold apply_T. ring. Qed.

(* ===================================================================== *)
(*  apply_T at t = 16/25 on 1 and 0 (the reading: QM ARM, the Born rule)  *)
(* ===================================================================== *)

(** ★★ At t = (4/5)² = 16/25 the two values of the map on the basis states are the squares of 3/5
    and 4/5, and the squares sum to 1.  The numbers are written in here (since 24.12.2026); in
    physics/BornRuleFromUnitarity.v (removed on 2027-01-01) they are the entries U00, U01 of the 3-4-5 unitary, and the tie
    is stated there.  The reading: the map at a square parameter IS the Born rule. *)
Theorem apply_T_is_born :
  apply_T (16 # 25) 1 == (3 # 5) * (3 # 5)
  /\ apply_T (16 # 25) 0 == (4 # 5) * (4 # 5)
  /\ (3 # 5) * (3 # 5) + (4 # 5) * (4 # 5) == 1.
Proof.
  split. { unfold apply_T. vm_compute. reflexivity. }
  split. { unfold apply_T. vm_compute. reflexivity. }
  vm_compute. reflexivity.
Qed.

(** The two Born transition probabilities themselves sum to 1 (probability conservation of the QM arm). *)
Lemma born_probs_sum_one : apply_T (16 # 25) 1 + apply_T (16 # 25) 0 == 1.
Proof. unfold apply_T. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(*  The fixed point 1/2 and one instance of S2 (the reading: THERMO ARM)  *)
(* ===================================================================== *)

(** The uniform distribution (1/2,1/2) is the FIXED POINT of the doubly-stochastic mixing. *)
Theorem uniform_is_fixed : forall t : Q, apply_T t (1 # 2) == 1 # 2.
Proof. exact apply_T_fixed_half. Qed.

(** ★ One instance: S2(3/4) < S2(apply_T(1/3) (3/4)).  The reading: entropy INCREASES — the second law,
    with no Past Hypothesis (the doubly-stochastic map alone forces it). *)
Theorem entropy_increases : S2 (3 # 4) < S2 (apply_T (1 # 3) (3 # 4)).
Proof. exact entropy_increase_1. Qed.

(* ===================================================================== *)
(*  CAPSTONE: five facts side by side (the reading: Born + second law)    *)
(* ===================================================================== *)

(** Five facts side by side.  The reading: ONE L1-forced matrix T(t) = [[1−t,t],[t,1−t]], two pillars:
      (root)   conserves total probability — apply_T t a + apply_T t (1−a) = 1;
      (Born)   at t=(4/5)² it is the unistochastic |U|² of the 3-4-5 unitary: the transition
               probabilities are |U₀₀|²=9/25, |U₀₁|²=16/25, summing to 1 (quantum probability);
      (2nd law) it fixes the uniform distribution and strictly increases entropy (the arrow of time).
    So quantum probability (Born) and irreversibility (second law) are two faces of one doubly-stochastic
    structure forced by L1 (no privileged site) — vein D's unistochastic→Born arm and the
    majorization→second-law arm are twins. Crystallised on the 3-4-5 object (Cayley vein, H63). *)
Theorem doubly_stochastic_fork :
  (forall t a, apply_T t a + apply_T t (1 - a) == 1)                       (* root: probability conserved *)
  /\ (apply_T (16 # 25) 1 == (3 # 5) * (3 # 5) /\ apply_T (16 # 25) 0 == (4 # 5) * (4 # 5)) (* the squares of 3/5, 4/5 *)
  /\ ((3 # 5) * (3 # 5) + (4 # 5) * (4 # 5) == 1)                          (* the squares sum to 1 *)
  /\ (forall t, apply_T t (1 # 2) == 1 # 2)                                (* 2nd law: uniform is fixed *)
  /\ (S2 (3 # 4) < S2 (apply_T (1 # 3) (3 # 4))).                          (* 2nd law: entropy increases *)
Proof.
  split. exact apply_T_conserves_probability.
  split. { split; [ apply (proj1 apply_T_is_born) | apply (proj1 (proj2 apply_T_is_born)) ]. }
  split. exact (proj2 (proj2 apply_T_is_born)).
  split. exact uniform_is_fixed.
  exact entropy_increases.
Qed.

(* ===================================================================== *)
(*  WHAT apply_T AND S2 HOLD                                             *)
(* ===================================================================== *)

(** (December 2026.)  The file of the L1 theorem and the file of the table are named without
    Import. *)
From ToS Require foundation.L1_DoublyStochastic.
From ToS Require stdlib.DoublyStochastic.

(** On the two basis states apply_T t gives 1 - t and t, for every t: apply_T_is_born is
    1 - 16/25 = 9/25. *)
Theorem apply_T_at_the_basis_states : forall t : Q,
  apply_T t 1 == 1 - t /\ apply_T t 0 == t.
Proof. intros t. unfold apply_T. split; ring. Qed.

(** The Born arm at every rational point of the circle: the parameter is set to s*s by hand. *)
Theorem the_born_arm_holds_at_every_point_of_the_circle : forall c s : Q,
  c * c + s * s == 1 ->
  apply_T (s * s) 1 == c * c /\ apply_T (s * s) 0 == s * s.
Proof.
  intros c s H.
  assert (E : c * c == 1 - s * s) by (rewrite <- H; ring).
  unfold apply_T. split; [ rewrite E; ring | ring ].
Qed.

(** The matrix of the title: apply_T t is the action of the table T_distinction t of
    DoublyStochastic.v on the pair (a, 1 - a). *)
Theorem apply_T_is_the_action_of_the_table : forall t a : Q,
  apply_T t a == DoublyStochastic.T_distinction t 0%nat 0%nat * a
                 + DoublyStochastic.T_distinction t 0%nat 1%nat * (1 - a).
Proof. intros t a. unfold apply_T, DoublyStochastic.T_distinction. simpl. ring. Qed.

(** The tie to the L1 file: for every t the rows of the table sum to 1 and the table keeps the
    uniform distribution; by the theorem of that file it is doubly stochastic. *)
Theorem the_table_keeps_the_uniform_and_is_doubly_stochastic_by_the_L1_theorem : forall t : Q,
  L1_DoublyStochastic.row_stochastic (DoublyStochastic.T_distinction t) 2
  /\ L1_DoublyStochastic.is_stationary (L1_DoublyStochastic.uniform 2)
       (DoublyStochastic.T_distinction t) 2
  /\ L1_DoublyStochastic.doubly_stochastic (DoublyStochastic.T_distinction t) 2.
Proof.
  intro t.
  assert (R : L1_DoublyStochastic.row_stochastic (DoublyStochastic.T_distinction t) 2).
  { intros i Hi. destruct i as [|[|i']]; try lia;
      unfold L1_DoublyStochastic.row_sum, DoublyStochastic.T_distinction; simpl; ring. }
  assert (S : L1_DoublyStochastic.is_stationary (L1_DoublyStochastic.uniform 2)
                (DoublyStochastic.T_distinction t) 2).
  { intros j Hj. destruct j as [|[|j']]; try lia;
      unfold L1_DoublyStochastic.uniform, DoublyStochastic.T_distinction; simpl; field. }
  split; [ exact R | split; [ exact S | ] ].
  apply L1_DoublyStochastic.L1_implies_DS; [ lia | exact R | exact S ].
Qed.

(** The mixing in general: the distance to 1/2 is multiplied by 1 - 2t. *)
Theorem mixing_contracts_the_distance_to_the_uniform : forall t a : Q,
  apply_T t a - (1 # 2) == (1 - 2 * t) * (a - (1 # 2)).
Proof. intros t a. unfold apply_T. ring. Qed.

Lemma the_product_is_nonnegative_on_the_unit_interval : forall a : Q,
  0 <= a -> a <= 1 -> 0 <= a * (1 - a).
Proof. intros a H0 H1. apply Qmult_le_0_compat; lra. Qed.

(** S2 is a rational function of a * (1 - a): ln_pade x is 2 (x - 1) / (x + 1), a Pade
    approximant of the logarithm. *)
Theorem S2_closed_form : forall a : Q, 0 <= a -> a <= 1 ->
  S2 a == 6 * (a * (1 - a)) / (2 + a * (1 - a)).
Proof.
  intros a H0 H1.
  pose proof (the_product_is_nonnegative_on_the_unit_interval a H0 H1) as Hp.
  unfold S2, ln_pade. field. repeat split; lra.
Qed.

Lemma apply_T_stays_in_the_unit_interval : forall t a : Q,
  0 <= t -> t <= 1 -> 0 <= a -> a <= 1 ->
  0 <= apply_T t a /\ apply_T t a <= 1.
Proof.
  intros t a Ht0 Ht1 Ha0 Ha1. unfold apply_T.
  assert (P1 : 0 <= (1 - t) * a) by (apply Qmult_le_0_compat; lra).
  assert (P2 : 0 <= t * (1 - a)) by (apply Qmult_le_0_compat; lra).
  assert (P3 : 0 <= (1 - t) * (1 - a)) by (apply Qmult_le_0_compat; lra).
  assert (P4 : 0 <= t * a) by (apply Qmult_le_0_compat; lra).
  split; [ lra | ].
  assert (E : 1 - ((1 - t) * a + t * (1 - a)) == (1 - t) * (1 - a) + t * a) by ring.
  lra.
Qed.

Lemma mixing_raises_the_product : forall t a : Q,
  0 <= t -> t <= 1 ->
  a * (1 - a) <= apply_T t a * (1 - apply_T t a).
Proof.
  intros t a Ht0 Ht1.
  assert (E : apply_T t a * (1 - apply_T t a) - a * (1 - a)
              == (4 * (t * (1 - t))) * ((a - (1 # 2)) * (a - (1 # 2))))
    by (unfold apply_T; ring).
  assert (P1 : 0 <= t * (1 - t)) by (apply Qmult_le_0_compat; lra).
  assert (P2 : 0 <= (a - (1 # 2)) * (a - (1 # 2))).
  { destruct (Qlt_le_dec (a - (1 # 2)) 0) as [Hn | Hp].
    - setoid_replace ((a - (1 # 2)) * (a - (1 # 2)))
        with ((- (a - (1 # 2))) * (- (a - (1 # 2)))) by ring.
      apply Qmult_le_0_compat; lra.
    - apply Qmult_le_0_compat; lra. }
  assert (P3 : 0 <= (4 * (t * (1 - t))) * ((a - (1 # 2)) * (a - (1 # 2))))
    by (apply Qmult_le_0_compat; lra).
  lra.
Qed.

Lemma the_closed_form_is_monotone : forall x y : Q,
  0 <= x -> x <= y -> 6 * x / (2 + x) <= 6 * y / (2 + y).
Proof.
  intros x y Hx Hxy.
  apply Qle_minus_iff.
  assert (E : 6 * y / (2 + y) + - (6 * x / (2 + x)) == 12 * (y - x) / ((2 + x) * (2 + y)))
    by (field; split; lra).
  rewrite E.
  apply Qle_shift_div_l.
  - apply Qmult_lt_0_compat; lra.
  - lra.
Qed.

(** The general statement in the place of the instance entropy_increases: on the unit square
    S2 does not decrease under the mixing. *)
Theorem the_pade_entropy_does_not_decrease_under_mixing : forall t a : Q,
  0 <= t -> t <= 1 -> 0 <= a -> a <= 1 ->
  S2 a <= S2 (apply_T t a).
Proof.
  intros t a Ht0 Ht1 Ha0 Ha1.
  destruct (apply_T_stays_in_the_unit_interval t a Ht0 Ht1 Ha0 Ha1) as [Hb0 Hb1].
  rewrite (S2_closed_form a Ha0 Ha1).
  rewrite (S2_closed_form (apply_T t a) Hb0 Hb1).
  apply the_closed_form_is_monotone.
  - apply the_product_is_nonnegative_on_the_unit_interval; assumption.
  - apply mixing_raises_the_product; assumption.
Qed.

(** The two arms on one parameter: at t = 16/25 a basis state has S2 = 0 and its image has a
    positive S2 below the maximum. *)
Theorem at_the_born_parameter_the_entropy_of_a_basis_state_rises :
  S2 1 == 0 /\ 0 < S2 (apply_T (16 # 25) 1) /\ S2 (apply_T (16 # 25) 1) < S2 (1 # 2).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, second reading, step 44, December 2026.)
    1. apply_T t a := (1-t)*a + t*(1-a) (MajorizationSchur.v).
       apply_T_conserves_probability holds for every t, also outside 0 <= t <= 1.
    2. The matrix of the title: apply_T t is the action of the table T_distinction t
       (apply_T_is_the_action_of_the_table).  The table keeps the uniform distribution, so by
       the theorem of L1_DoublyStochastic.v it is doubly stochastic
       (the_table_keeps_the_uniform_and_is_doubly_stochastic_by_the_L1_theorem).  That the
       uniform distribution is kept is the premise of that theorem; L1 is its reading.
    3. The Born arm: 3/5 and 4/5 are two written-in numbers (U00, U01 of
       BornRuleFromUnitarity.v (removed on 2027-01-01); the tie: there).  apply_T t 1 = 1 - t and apply_T t 0 = t for every t
       (apply_T_at_the_basis_states), so apply_T_is_born is 1 - 16/25 = 9/25; the same holds
       at every rational point of the circle
       (the_born_arm_holds_at_every_point_of_the_circle): the parameter t = s*s is set by hand.
    4. The thermo arm: S2 is a rational function (S2_closed_form) built on a Pade approximant
       of the logarithm; entropy_increases is one instance.  In general the distance to 1/2 is
       multiplied by 1 - 2t (mixing_contracts_the_distance_to_the_uniform) and S2 does not
       decrease on the unit square (the_pade_entropy_does_not_decrease_under_mixing).
    5. The two arms on one parameter: at t = 16/25 a basis state has S2 = 0 and its image has
       0 < S2 < S2 (1/2) (at_the_born_parameter_the_entropy_of_a_basis_state_rises).
    6. The reading: one L1-forced doubly-stochastic matrix is the shared root of the Born rule
       and of the second law; no Past Hypothesis.  L1, time, a unitary matrix and the logarithm
       are in no formula of this file.
    PRICE: all 18 statements are closed under the global context. *)
