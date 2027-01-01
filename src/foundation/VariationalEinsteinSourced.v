(** * VariationalEinsteinSourced.v — field-level lift, step 2: the SOURCED discrete Einstein equation
       (curvature = kappa * matter) as the stationary MINIMUM of the Regge+matter action; the variational
       principle read as L4 (sufficient reason) at the field level.

    WHAT THE REPO ALREADY HAS (surveyed): ProcessRegge.v (action S = sum deficit*area, "Regge = Einstein-
    Hilbert") and ProcessReggeVariation.v (dS/dl by finite differences; stationary & l>0 => deficit = 0,
    the VACUUM equation; the L4 -> Variational -> Einstein path).  GAP: there the matter coupling is
    zeroth-order (matter_action_derivative := 0, "higher order" deferred), so the SOURCED equation
    curvature = kappa*matter is NOT formalized, and there is no link to the "gravity = Rule" arc.

    WHAT THIS ADDS.  A kappa-scaled Regge+matter action  S(delta) = delta^2 - 2*kappa*m*delta  whose
    stationarity residual is  delta - kappa*m :
      - VACUUM  (m=0): delta = 0 is stationary   (flat; ProcessReggeVariation is named, not imported);
      - SOURCED (m<>0): stationary at delta = kappa*m  (CURVATURE = kappa*MATTER — the Rule responds to
                        the content; the case the repo deferred);
      - it is a genuine MINIMUM: S(delta) - S(kappa*m) = (delta - kappa*m)^2 >= 0 (completing the square).
    Read as L4: the actual geometry is the self-grounded extremum (no unspent variation).  This is the
    variational ORIGIN of the Rule=content matching (EinsteinRuleElementCoupling (removed on 2027-01-01)), now with a source.

    ============ E/R/R разбор ============
      Elements : дефицит delta (значение кривизны), масса m (содержание/источник в вершине).
      Roles    : варьируемая конфигурация геометрии (то, по чему берётся вариация).
      Rules    : действие S = Rule-содержание + связь с содержанием; уравнение поля delta=kappa*m =
                 Правило (кривизна) отвечает на содержание (материю).
      ДИАГНОСТИКА (L4): стационарность delta S=0 ЕСТЬ L4 (достаточное основание) на поле — актуальная
      геометрия самообоснована (нет неизрасходованной вариации); вакуум m=0=>delta=0, источник=>delta=kappa*m
      (НОВОЕ), подлинный минимум (квадрат>=0). Дно: L4 (актуальное=самообоснованный экстремум) + Правило=содержание.
      ЧЕСТНО: модельное квадратичное действие над Q, НЕ вывод полного действия ЭГ из геометрии. Уровень:
      `синтез+наблюдение` (сорсированное уравнение + L4-прочтение поверх существующего вакуумного Regge-слоя).

    STATUS: 14 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only; see the closing note)
    Author: Horsocrates (experiment) | Date: June 2026
*)

From Stdlib Require Import QArith Lqa.

Open Scope Q_scope.

(* ===================================================================== *)
(*  The kappa-scaled Regge + matter action and its stationarity residual   *)
(* ===================================================================== *)

(** Action (kappa-scaled): S(delta) = delta^2 - 2*kappa*m*delta  (gravity ~ delta^2, matter ~ -m*delta). *)
Definition action (kappa m delta : Q) : Q := delta*delta - 2*kappa*m*delta.

(** Stationarity residual: dS/d(delta) = 2*(delta - kappa*m); the field equation is residual = 0. *)
Definition stationarity (kappa m delta : Q) : Q := delta - kappa*m.

(** The finite-difference derivative of the action is 2*stationarity (+ O(eps)) — as in ProcessReggeVariation. *)
Lemma action_finite_diff : forall kappa m delta eps,
  action kappa m (delta + eps) - action kappa m delta
  == 2*(delta - kappa*m)*eps + eps*eps.
Proof. intros. unfold action. ring. Qed.

(* ===================================================================== *)
(*  The field equation: stationary <-> delta = kappa*m  (curvature = kappa*matter) *)
(* ===================================================================== *)

(** ★ The residual is zero iff delta = kappa * m (the reading: the discrete Einstein equation). *)
Lemma field_equation : forall kappa m delta,
  stationarity kappa m delta == 0 <-> delta == kappa * m.
Proof. intros. unfold stationarity. split; intro H; lra. Qed.

(** VACUUM (m = 0): delta = 0 is stationary (one point; the converse: the closing section). *)
Lemma vacuum_flat : forall kappa, stationarity kappa 0 0 == 0.
Proof. intro kappa. unfold stationarity. ring. Qed.

(** ★ SOURCED (matter present): delta = kappa*m is stationary — curvature responds to content. *)
Lemma sourced_einstein : forall kappa m, stationarity kappa m (kappa*m) == 0.
Proof. intros. unfold stationarity. ring. Qed.

(* ===================================================================== *)
(*  It is a MINIMUM (the reading: L4, the self-grounded extremum)          *)
(* ===================================================================== *)

Lemma q_sq_nonneg : forall a : Q, 0 <= a * a.
Proof.
  intro a. destruct (Qlt_le_dec a 0) as [Hlt | Hge].
  - assert (H : 0 < (- a) * (- a)) by (apply Qmult_lt_0_compat; lra).
    assert (Heq : (- a) * (- a) == a * a) by ring.
    rewrite Heq in H. lra.
  - destruct (Qlt_le_dec 0 a) as [Hlt0 | Hle0].
    + apply Qlt_le_weak. apply Qmult_lt_0_compat; assumption.
    + assert (Ha0 : a == 0) by (apply Qle_antisym; assumption).
      assert (Haa : a * a == 0) by (rewrite Ha0; ring).
      rewrite Haa. apply Qle_refl.
Qed.

(** Completing the square: S(delta) - S(kappa*m) = (delta - kappa*m)^2. *)
Lemma action_above_min : forall kappa m delta,
  action kappa m delta - action kappa m (kappa*m) == (delta - kappa*m) * (delta - kappa*m).
Proof. intros. unfold action. ring. Qed.

(** ★ The solution delta = kappa*m is the GLOBAL MINIMUM of the action (the reading: L4, self-grounded). *)
Lemma einstein_is_minimum : forall kappa m delta,
  action kappa m (kappa*m) <= action kappa m delta.
Proof.
  intros kappa m delta.
  assert (H := action_above_min kappa m delta).
  assert (Hsq := q_sq_nonneg (delta - kappa*m)).
  lra.
Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** Variational origin of the sourced Einstein equation:
      (field eq)  stationarity <-> delta = kappa*m  (curvature = kappa*matter);
      (vacuum)    at m = 0 the point delta = 0 is stationary (flat);
      (sourced)   delta = kappa*m is stationary (the Rule responds to the content — the NEW case);
      (minimum)   delta = kappa*m globally minimizes the action (the reading: L4, self-grounded);
      (derivative) the finite-difference dS = 2*stationarity*eps + O(eps^2).
    The reading: the variational principle is L4 (sufficient reason) on the field: the geometry is the
    one with no unspent variation; the field equation is the Rule (curvature) self-grounding against the
    content (matter). *)
Theorem variational_einstein :
  (forall kappa m delta, stationarity kappa m delta == 0 <-> delta == kappa * m)
  /\ (forall kappa, stationarity kappa 0 0 == 0)
  /\ (forall kappa m, stationarity kappa m (kappa*m) == 0)
  /\ (forall kappa m delta, action kappa m (kappa*m) <= action kappa m delta)
  /\ (forall kappa m delta eps,
        action kappa m (delta + eps) - action kappa m delta == 2*(delta - kappa*m)*eps + eps*eps).
Proof.
  split. exact field_equation.
  split. exact vacuum_flat.
  split. exact sourced_einstein.
  split. exact einstein_is_minimum.
  exact action_finite_diff.
Qed.

(* ===================================================================== *)
(*  DECEMBER 2026: THE MINIMUM IS UNIQUE, AND WHAT THE ACTION READS      *)
(* ===================================================================== *)

Lemma q_sq_zero : forall a : Q, a * a == 0 -> a == 0.
Proof.
  intros a H. destruct (Qeq_dec a 0) as [E | N]; [ exact E | ].
  exfalso. destruct (Qlt_le_dec a 0) as [Hlt | Hge].
  - assert (H1 : 0 < (- a) * (- a)) by (apply Qmult_lt_0_compat; lra).
    assert (Heq : (- a) * (- a) == a * a) by ring.
    rewrite Heq in H1. lra.
  - assert (Hpos : 0 < a).
    { destruct (Qlt_le_dec 0 a) as [P | P]; [ exact P | ]. exfalso. apply N. lra. }
    assert (H1 : 0 < a * a) by (apply Qmult_lt_0_compat; assumption). lra.
Qed.

(** The vacuum, in both directions: at m = 0 a configuration is stationary iff it is flat. *)
Theorem in_vacuum_stationary_iff_flat : forall kappa delta,
  stationarity kappa 0 delta == 0 <-> delta == 0.
Proof. intros. unfold stationarity. split; intro H; lra. Qed.

(** With content: the minimum is attained at the solution only. *)
Theorem the_minimum_is_attained_only_at_the_solution : forall kappa m delta,
  action kappa m delta == action kappa m (kappa * m) -> delta == kappa * m.
Proof.
  intros kappa m delta H.
  pose proof (action_above_min kappa m delta) as E.
  assert (Z : (delta - kappa * m) * (delta - kappa * m) == 0) by lra.
  apply q_sq_zero in Z. lra.
Qed.

(** So a configuration minimizes the action exactly when it is stationary. *)
Theorem a_configuration_minimizes_the_action_iff_it_is_stationary : forall kappa m delta,
  (forall d, action kappa m delta <= action kappa m d) <-> stationarity kappa m delta == 0.
Proof.
  intros kappa m delta. split.
  - intro Hmin. apply field_equation.
    apply the_minimum_is_attained_only_at_the_solution.
    apply Qle_antisym; [ apply Hmin | apply einstein_is_minimum ].
  - intros Hs d. apply field_equation in Hs.
    assert (E : action kappa m delta == action kappa m (kappa * m)).
    { unfold action. rewrite Hs. reflexivity. }
    rewrite E. apply einstein_is_minimum.
Qed.

(** The minimal value. *)
Theorem the_minimal_value_of_the_action : forall kappa m,
  action kappa m (kappa * m) == - ((kappa * m) * (kappa * m)).
Proof. intros. unfold action. ring. Qed.

(** What the action reads: kappa and m enter through their product only. *)
Theorem the_action_reads_kappa_and_m_only_through_their_product : forall k1 m1 k2 m2,
  k1 * m1 == k2 * m2 -> forall delta, action k1 m1 delta == action k2 m2 delta.
Proof.
  intros k1 m1 k2 m2 H delta. unfold action.
  assert (E1 : 2 * k1 * m1 * delta == 2 * (k1 * m1) * delta) by ring.
  assert (E2 : 2 * k2 * m2 * delta == 2 * (k2 * m2) * delta) by ring.
  rewrite E1, E2, H. reflexivity.
Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, second reading, step 52, December 2026.)
    1. The model.  action is delta^2 - 2*kappa*m*delta over Q and stationarity is delta - kappa*m,
       both by definition; delta, m, kappa are rational numbers.  The coupling term is written
       into the action, and the solution kappa*m is its coefficient: the action reads kappa and m
       through their product only (the_action_reads_kappa_and_m_only_through_their_product).
    2. field_equation is an identity of the definition of stationarity.  action_finite_diff ties
       the residual to the action: the increment of the action is 2*(delta - kappa*m)*eps + eps^2.
    3. The minimum.  action_above_min completes the square, and einstein_is_minimum follows:
       kappa*m is a global minimum.  It is the only one
       (the_minimum_is_attained_only_at_the_solution); a configuration minimizes the action
       exactly when it is stationary (a_configuration_minimizes_the_action_iff_it_is_stationary);
       the minimal value is -(kappa*m)^2 (the_minimal_value_of_the_action).
    4. The vacuum.  vacuum_flat checks one point: at m = 0 the point delta = 0 is stationary.
       Both directions: in_vacuum_stationary_iff_flat.  ProcessReggeVariation.v is named in the
       comments and is not imported; there is no formal link to the vacuum equation of that file.
    5. In no formula of this file: L4, curvature, matter, geometry.  That stationarity is
       sufficient reason on the field is the reading (the header: read as L4), and the header
       names the wall itself: a model quadratic action over Q, not a derivation of the full
       action from geometry.
    PRICE: all 14 statements are closed under the global context. *)
