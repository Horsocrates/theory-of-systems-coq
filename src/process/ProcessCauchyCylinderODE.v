(** * ProcessCauchyCylinderODE.v — True Process Solution of y' = f(t, y) on a
      Local Invariant Cylinder: Removing Global Boundedness, Cross-Stage
      Picard Convergence, FTC-1 Differential Equation Verification, Volterra
      Uniqueness, and Non-Autonomous Euler == Picard Equivalence over Q
      (Part VIII, chapters 1, 3, 4)

    ============ E/R/R разбор (Elements / Roles / Rules) ============
    Elements:
      - Локальный цилиндр Коши [CauchyCylinder]: область
        C = [t0, t0 + T] x [y0 - b, y0 + b] над Q и неавтономное векторное
        поле f : Q -> Q -> Q с локальной оценкой |f(t, y)| <= M и локальным
        условием Липшица |f(t1, y1) - f(t2, y2)| <= Kt |t1 - t2| + L |y1 - y2|
        ТОЛЬКО внутри цилиндра C.
      - Двухиндуктивные итерации Пикара [picard_iter_cyl C n t N] (n — номер
        итерации Пикара, N — стадия левой суммы Римана), диагональный процесс
        решения [picard_diag C t k := picard_iter_cyl C k t k] и диадические
        ломаные Эйлера [euler_cyl_dyadic C tau j] (2^j шагов длины tau / 2^j).
      - Семейства процессов Вольтерра [is_volterra_cyl_process C U] со
        значениями в полосе [y0 - b, y0 + b] и равномерно затухающей невязкой
        интегрального уравнения Вольтерра.

    Roles:
      - [CauchyCylinder] — локальная инвариантная арена (условие конуса
        M * T <= b снимает глобальное ограничение is_bounded_auto из
        ProcessPicard.v и ProcessEulerRefinement.v, охватывая y' = y и
        нелинейные неавтономные уравнения типа Риккати y' = t + y^2).
      - [Cy_star C := (M + T * Kt) / (1 - L * T)] и [Kg_star C := Kt + L * Cy_star] —
        равномерные по ВСЕМ (n, N) временные константы Липшица для траекторий
        и подынтегральных функций, разрывающие порочный круг зависимости
        модуля непрерывности от стадии N.
      - [picard_diag C] — канонический процесс истинного решения задачи Коши;
        [euler_cyl_dyadic C] — конструктивный полигональный процесс Эйлера.

    Rules:
      1. Самоотображение полосы: при M * T <= b оператор [picard_step_cyl] и
         все шаги [euler_cyl] удерживают траектории внутри [y0 - b, y0 + b]
         ([picard_iter_cyl_in_band], [euler_cyl_in_band]).
      2. Совместная сходимость по (n, N): количественная аддитивность Римана
         [lipschitz_riemann_additivity_rate] с явной скоростью 2 K T^2 / (N + 1)
         и равномерный инвариант [picard_iter_uniform_t_lipschitz] дают явную
         межуровневую оценку [picard_cross_stage_bound] и критерий Коши
         [picard_joint_and_diag_cauchy] (закрывая Ч. 1 сноски [^9] гл. 8.1).
      3. Истинное удовлетворение ОДУ (FTC-1) и единственность Вольтерра:
         оценка разностного отношения [picard_diag_ode_quotient_bound] доказывает
         равномерную по t сходимость (Y_k(t+h) - Y_k(t))/h -> f(t, Y_k(t))
         ([picard_diag_solves_ode], закрывая Ч. 2 сноски [^9] гл. 8.1), а
         2b-бутстрап [volterra_process_unique] даёт единственность процесса
         без вычисления супремума по бесконечному множеству точек Q.
      4. Эквивалентность Эйлера и Пикара на цилиндре: [euler_cyl_dyadic_is_Cauchy]
         сходится при ВСЕХ 0 <= tau <= T даже без условия L * T < 1 (закрывая
         сноску [^10] гл. 8.3), а при L * T < 1 [euler_eq_picard_on_cylinder]
         доказывает euler_cyl_dyadic C tau ~~ picard_diag C (t0 + tau), включая
         эталоны y' = y ([lin_exp_cylinder_complete]) и нелинейное уравнение
         Риккати y' = t + y^2 ([riccati_nonlinear_complete_solution]).

    ============ ДИАГНОСТИКА P4 (конечные стадии процесса) ============
    На каждой конечной стадии k диагональное приближение Y_k(t) и диадическая
    ломаная Эйлера E_j(tau) являются конечными рациональными вычислениями над Q
    (проверяемыми vm_compute, см. [riccati_computational_checkpoints]), без
    аксиом классической логики, выбора или актуально бесконечного континуума R.
    Само «истинное решение ОДУ» в P4 есть согласованный класс эквивалентности
    процессов (~~), для которого разностное отношение и интегральная невязка
    Вольтерра управляемо стремятся к нулю с предъявленными рациональными оценками.

    ============ NOT claimed (границы формализации) ============
    - Модуль работает для скалярных задач Коши первого порядка y' = f(t, y)
      над Q на локальном цилиндре при условии сжатия L * T < 1 для Пикара и
      единственности (для сходимости ломаных Эйлера достаточно M * T <= b);
      глобальное продолжение решения до границы области через цепочку
      цилиндров, теорема Пеано без условия Липшица (требующая компактности
      Арцела–Асколи) и векторные системы y' = F(t, y) в Q^d в этот файл не входят.

    STATUS: 49 Qed + 2 Defined, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Qminmax ZArith Lia Lqa PeanoNat.
From ToS Require Import CauchyReal SeriesConvergence FixedPoint.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessArithmetic.
From ToS Require Import process.ProcessDerivative.
From ToS Require Import process.ProcessIntegral.
From ToS Require Import process.ProcessPicard.
From ToS Require Import process.ProcessPicardStepContraction.
From ToS Require Import process.ProcessMCT.
From ToS Require Import process.ProcessFubiniGeneral.
From ToS Require Import MeanValueTheorem.
From ToS Require Import RiemannIntegration.
From ToS Require Import process.ProcessRiemannComplete.
From ToS Require Import process.ProcessExpProcess.
From ToS Require Import process.ProcessExpLadder.

Open Scope Q_scope.

(* ===================================================================== *)
(*  PART I: QUANTITATIVE LIPSCHITZ RIEMANN ADDITIVITY & LOCAL CYLINDER   *)
(* ===================================================================== *)

Lemma lipschitz_subinterval : forall (g : Q -> Q) (K a b u v : Q),
  lipschitz_on g K a b -> a <= u -> u <= v -> v <= b ->
  lipschitz_on g K u v.
Proof.
  intros g K a b u v [HK [Hab Hlip]] Hau Huv Hvb.
  split; [exact HK | split; [exact Huv |]].
  intros x y Hux Hxv Huy Hyv; apply Hlip; lra.
Qed.

Lemma integral_process_degenerate : forall (g : Q -> Q) (a b : Q) (N : nat),
  a == b -> integral_process g a b N == 0.
Proof.
  intros g a b N Hab; unfold integral_process, integral_step.
  rewrite riemann_sum_as_q_sum.
  pose proof (inject_Z_Sn_pos N) as Hd.
  assert (Hs : (b - a) / inject_Z (Z.of_nat (S N)) == 0)
    by (rewrite Hab; field; lra).
  rewrite Hs; ring.
Qed.

Lemma integral_process_eq_endpoints :
  forall (g : Q -> Q) (K t0 T a1 b1 a2 b2 : Q) (N : nat),
  lipschitz_on g K t0 (t0 + T) ->
  t0 <= a1 -> a1 <= b1 -> b1 <= t0 + T ->
  a1 == a2 -> b1 == b2 ->
  integral_process g a1 b1 N == integral_process g a2 b2 N.
Proof.
  intros g K t0 T a1 b1 a2 b2 N Hlip Ha1 Hab1 Hb1 Ea Eb.
  pose proof (lipschitz_implies_ucont g K t0 (t0 + T) Hlip) as Hu.
  pose proof (ucont_subinterval g t0 (t0 + T) a1 b1 Hu Ha1 Hab1 Hb1) as Hu1.
  assert (Ha2 : t0 <= a2) by lra.
  assert (Hab2 : a2 <= b2) by lra.
  assert (Hb2 : b2 <= t0 + T) by lra.
  pose proof (ucont_subinterval g t0 (t0 + T) a2 b2 Hu Ha2 Hab2 Hb2) as Hu2.
  unfold integral_process, integral_step.
  pose proof (riemann_sum_grid_pt_eq g a1 b1 (S N) Hu1 ltac:(lia)) as Hrs1.
  pose proof (riemann_sum_grid_pt_eq g a2 b2 (S N) Hu2 ltac:(lia)) as Hrs2.
  cbn zeta in Hrs1, Hrs2; rewrite Hrs1, Hrs2.
  set (s1 := (b1 - a1) / inject_Z (Z.of_nat (S N))).
  set (s2 := (b2 - a2) / inject_Z (Z.of_nat (S N))).
  pose proof (inject_Z_Sn_pos N) as Hd.
  assert (Es : s1 == s2) by (unfold s1, s2; rewrite Ea, Eb; field; lra).
  assert (Esum : q_sum (fun i => g (grid_pt a1 s1 i)) (S N) ==
                 q_sum (fun i => g (grid_pt a2 s2 i)) (S N)).
  { apply q_sum_ext_lt; intros i Hi.
    destruct (grid_pt_in_interval a1 b1 (S N) i Hab1 ltac:(lia) ltac:(lia)) as [G1 G2].
    destruct (grid_pt_in_interval a2 b2 (S N) i Hab2 ltac:(lia) ltac:(lia)) as [G3 G4].
    fold s1 in G1, G2; fold s2 in G3, G4.
    apply (ucont_proper_on g t0 (t0 + T) (grid_pt a1 s1 i) (grid_pt a2 s2 i)
             Hu ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)).
    unfold grid_pt; rewrite Ea, Es; reflexivity. }
  rewrite Es, Esum; reflexivity.
Qed.

Lemma inv_Sn_pos : forall n : nat, 0 < 1 / inject_Z (Z.of_nat (S n)).
Proof.
  intro n; unfold Qdiv; apply Qmult_lt_0_compat;
    [lra | apply Qinv_lt_0_compat, inject_Z_Sn_pos].
Qed.

Lemma lipschitz_riemann_rate_le : forall (g : Q -> Q) (K a b : Q) (m n : nat),
  a <= b -> lipschitz_on g K a b ->
  Qabs (integral_process g a b m - integral_process g a b n) <=
    (K * (b - a) * (b - a) * (1 # 2)) *
    (1 / inject_Z (Z.of_nat (S m)) + 1 / inject_Z (Z.of_nat (S n))).
Proof.
  intros g K a b m n Hab Hlip.
  destruct (Qeq_dec a b) as [Heq | Hne].
  - rewrite (integral_process_degenerate g a b m Heq).
    rewrite (integral_process_degenerate g a b n Heq).
    setoid_replace (0 - 0) with 0 by ring; change (Qabs 0) with 0.
    destruct Hlip as [HK _].
    pose proof (inv_Sn_pos m); pose proof (inv_Sn_pos n).
    assert (0 <= K * (b - a) * (b - a) * (1#2)).
    { apply Qmult_le_0_compat; [| lra].
      apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
    apply Qmult_le_0_compat; lra.
  - apply lipschitz_riemann_rate; [lra | exact Hlip].
Qed.

Lemma inv_Sn_antitone : forall m n : nat,
  (m <= n)%nat -> 1 / inject_Z (Z.of_nat (S n)) <= 1 / inject_Z (Z.of_nat (S m)).
Proof.
  intros m n Hmn.
  pose proof (inject_Z_Sn_pos m) as Hm; pose proof (inject_Z_Sn_pos n) as Hn.
  pose proof (inject_Z_of_nat_le (S m) (S n) ltac:(lia)) as Hle.
  apply Qle_shift_div_r; [exact Hn |].
  assert (E : (1 / inject_Z (Z.of_nat (S m))) * inject_Z (Z.of_nat (S n)) ==
              inject_Z (Z.of_nat (S n)) / inject_Z (Z.of_nat (S m)))
    by (field; lra).
  rewrite E; apply Qle_shift_div_l; [exact Hm | lra].
Qed.

(** ★★ QUANTITATIVE LIPSCHITZ INTERVAL-ADDITIVITY RATE (UNIFORM IN g!):
       Depends ONLY on the Lipschitz constant K and interval length T — crucial
       when the integrand G_k(s) = f(s, Y_k(s)) varies with stage k! *)
Theorem lipschitz_riemann_additivity_rate :
  forall (g : Q -> Q) (K t0 T u v : Q) (N : nat),
  0 <= T -> t0 <= u -> u <= v -> v <= t0 + T ->
  lipschitz_on g K t0 (t0 + T) ->
  Qabs ((integral_process g t0 v N - integral_process g t0 u N) -
        integral_process g u v N) <=
    (2 * K * T * T) / inject_Z (Z.of_nat (S N)).
Proof.
  intros g K t0 T u v N HT Htu Huv Hvt Hlip.
  destruct Hlip as [HK [Ht0T Hlip_bd]].
  assert (Hlip_full : lipschitz_on g K t0 (t0 + T)) by (split; [exact HK | split; assumption]).
  pose proof (lipschitz_implies_ucont g K t0 (t0 + T) Hlip_full) as Hu_full.
  pose proof (inject_Z_Sn_pos N) as HNq.
  assert (Hrhs_nn : 0 <= (2 * K * T * T) / inject_Z (Z.of_nat (S N))).
  { apply Qle_shift_div_l; [exact HNq |].
    assert (0 <= K * T) by (apply Qmult_le_0_compat; lra).
    assert (0 <= (K * T) * T) by (apply Qmult_le_0_compat; lra).
    lra. }
  destruct (Qeq_dec t0 u) as [Etu | Hnetu].
  - rewrite (integral_process_degenerate g t0 u N Etu).
    rewrite (integral_process_eq_endpoints g K t0 T t0 v u v N Hlip_full
               ltac:(lra) ltac:(lra) Hvt Etu (Qeq_refl v)).
    setoid_replace ((integral_process g u v N - 0) - integral_process g u v N) with 0 by ring.
    change (Qabs 0) with 0; exact Hrhs_nn.
  - destruct (Qeq_dec u v) as [Euv | Hneuv].
    + rewrite (integral_process_degenerate g u v N Euv).
      rewrite (integral_process_eq_endpoints g K t0 T t0 v t0 u N Hlip_full
                 ltac:(lra) ltac:(lra) Hvt (Qeq_refl t0) (Qeq_sym _ _ Euv)).
      setoid_replace ((integral_process g t0 u N - integral_process g t0 u N) - 0) with 0 by ring.
      change (Qabs 0) with 0; exact Hrhs_nn.
    + assert (Htu_lt : t0 < u) by lra.
      assert (Huv_lt : u < v) by lra.
      assert (Htv_lt : t0 < v) by lra.
      destruct (rational_midpoint_grid_ratio t0 u v Htu_lt Huv_lt)
        as [P [Q0 [HP [HPQ [Hstep_tu Hstep_uv]]]]].
      set (Ks := S N).
      set (idx_tv := (Ks * Q0 - 1)%nat).
      set (idx_tu := (Ks * P - 1)%nat).
      set (idx_uv := (Ks * (Q0 - P) - 1)%nat).
      assert (HSm_tv : S idx_tv = (Ks * Q0)%nat) by (unfold idx_tv, Ks; nia).
      assert (HSm_tu : S idx_tu = (Ks * P)%nat) by (unfold idx_tu, Ks; nia).
      assert (HSm_uv : S idx_uv = (Ks * (Q0 - P))%nat) by (unfold idx_uv, Ks; nia).
      pose proof (ucont_subinterval g t0 (t0 + T) t0 v Hu_full ltac:(lra) ltac:(lra) Hvt) as Hu_tv.
      pose proof (ucont_subinterval g t0 (t0 + T) t0 u Hu_full ltac:(lra) ltac:(lra) ltac:(lra)) as Hu_tu.
      pose proof (ucont_subinterval g t0 (t0 + T) u v Hu_full Htu Huv Hvt) as Hu_uv.
      (* Exact split at synchronized grid indices *)
      assert (Hexact :
        integral_process g t0 v idx_tv ==
        integral_process g t0 u idx_tu + integral_process g u v idx_uv).
      { unfold integral_process, integral_step.
        rewrite HSm_tv, HSm_tu, HSm_uv.
        set (Mtv := (Ks * Q0)%nat); set (Mtu := (Ks * P)%nat); set (Muv := (Ks * (Q0 - P))%nat).
        assert (HMtv : (0 < Mtv)%nat) by (unfold Mtv, Ks; nia).
        assert (HMtu : (0 < Mtu)%nat) by (unfold Mtu, Ks; nia).
        assert (HMuv : (0 < Muv)%nat) by (unfold Muv, Ks; nia).
        pose proof (riemann_sum_grid_pt_eq g t0 v Mtv Hu_tv HMtv) as Ertv.
        pose proof (riemann_sum_grid_pt_eq g t0 u Mtu Hu_tu HMtu) as Ertu.
        pose proof (riemann_sum_grid_pt_eq g u v Muv Hu_uv HMuv) as Eruv.
        cbn zeta in Ertv, Ertu, Eruv; rewrite Ertv, Ertu, Eruv.
        set (h_tv := (v - t0) / inject_Z (Z.of_nat Mtv)).
        set (h_tu := (u - t0) / inject_Z (Z.of_nat Mtu)).
        set (h_uv := (v - u) / inject_Z (Z.of_nat Muv)).
        pose proof (inject_Z_of_nat_pos Ks ltac:(unfold Ks; lia)) as HKsq.
        pose proof (inject_Z_of_nat_pos P HP) as HPq.
        pose proof (inject_Z_of_nat_pos Q0 ltac:(lia)) as HQq.
        pose proof (inject_Z_of_nat_pos (Q0 - P) ltac:(lia)) as HQPq.
        assert (Hhtu : h_tu == h_tv).
        { unfold h_tu, h_tv, Mtu, Mtv; rewrite !inject_Z_of_nat_mul.
          transitivity (((u - t0) / inject_Z (Z.of_nat P)) / inject_Z (Z.of_nat Ks));
            [field; split; lra | rewrite Hstep_tu; field; split; lra]. }
        assert (Hhuv : h_uv == h_tv).
        { unfold h_uv, h_tv, Muv, Mtv; rewrite !inject_Z_of_nat_mul.
          transitivity (((v - u) / inject_Z (Z.of_nat (Q0 - P))) / inject_Z (Z.of_nat Ks));
            [field; split; lra | rewrite Hstep_uv; field; split; lra]. }
        assert (HMsum : Mtv = (Mtu + Muv)%nat) by (unfold Mtv, Mtu, Muv; nia).
        rewrite HMsum, q_sum_split_at.
        assert (HLsum : q_sum (fun i => g (grid_pt t0 h_tv i)) Mtu ==
                        q_sum (fun i => g (grid_pt t0 h_tu i)) Mtu).
        { apply q_sum_ext_lt; intros i Hi.
          destruct (grid_pt_in_interval t0 v Mtv i ltac:(lra) HMtv ltac:(nia)) as [A1 A2].
          destruct (grid_pt_in_interval t0 u Mtu i ltac:(lra) HMtu ltac:(lia)) as [A3 A4].
          fold h_tv in A1, A2; fold h_tu in A3, A4.
          apply (ucont_proper_on g t0 (t0 + T) _ _ Hu_full A1 ltac:(lra) A3 ltac:(lra)).
          unfold grid_pt; rewrite Hhtu; reflexivity. }
        assert (HRsum : q_sum (fun j => g (grid_pt t0 h_tv (Mtu + j)%nat)) Muv ==
                        q_sum (fun j => g (grid_pt u h_uv j)) Muv).
        { apply q_sum_ext_lt; intros j Hj.
          destruct (grid_pt_in_interval t0 v Mtv (Mtu + j) ltac:(lra) HMtv ltac:(nia)) as [A1 A2].
          destruct (grid_pt_in_interval u v Muv j ltac:(lra) HMuv ltac:(lia)) as [A3 A4].
          fold h_tv in A1, A2; fold h_uv in A3, A4.
          apply (ucont_proper_on g t0 (t0 + T)
                   (grid_pt t0 h_tv (Mtu + j)%nat) (grid_pt u h_uv j)
                   Hu_full A1 ltac:(lra) ltac:(lra) ltac:(lra)).
          unfold grid_pt; rewrite inject_Z_of_nat_add, Hhuv.
          assert (Hsh : t0 + inject_Z (Z.of_nat Mtu) * h_tv == u).
          { assert (E1 : inject_Z (Z.of_nat Mtu) * h_tv == inject_Z (Z.of_nat Mtu) * h_tu)
              by (rewrite Hhtu; reflexivity).
            rewrite E1; unfold h_tu; pose proof (inject_Z_of_nat_pos Mtu HMtu); field; lra. }
          lra. }
        rewrite HLsum, HRsum, Hhtu, Hhuv; ring. }
      pose proof (lipschitz_riemann_rate g K t0 v N idx_tv Htv_lt
        (lipschitz_subinterval g K t0 (t0 + T) t0 v Hlip_full ltac:(lra) ltac:(lra) Hvt)) as R1.
      pose proof (lipschitz_riemann_rate g K t0 u N idx_tu Htu_lt
        (lipschitz_subinterval g K t0 (t0 + T) t0 u Hlip_full ltac:(lra) ltac:(lra) ltac:(lra))) as R2.
      pose proof (lipschitz_riemann_rate g K u v N idx_uv Huv_lt
        (lipschitz_subinterval g K t0 (t0 + T) u v Hlip_full Htu Huv Hvt)) as R3.
      pose proof (inv_Sn_antitone N idx_tv ltac:(unfold idx_tv, Ks; nia)) as I1.
      pose proof (inv_Sn_antitone N idx_tu ltac:(unfold idx_tu, Ks; nia)) as I2.
      pose proof (inv_Sn_antitone N idx_uv ltac:(unfold idx_uv, Ks; nia)) as I3.
      set (invN := 1 / inject_Z (Z.of_nat (S N))) in *.
      assert (HinvN_nn : 0 <= invN) by (unfold invN; apply Qle_shift_div_l; lra).
      assert (B1 : Qabs (integral_process g t0 v N - integral_process g t0 v idx_tv) <=
                   (K * (v - t0) * (v - t0)) * invN).
      { eapply Qle_trans; [exact R1 |].
        assert (0 <= K * (v - t0) * (v - t0) * (1#2)).
        { apply Qmult_le_0_compat; [| lra]; apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
        apply Qle_trans with ((K * (v - t0) * (v - t0) * (1#2)) * (invN + invN));
          [apply qmult_le_compat_l; [lra | exact H] | lra]. }
      assert (B2 : Qabs (integral_process g t0 u N - integral_process g t0 u idx_tu) <=
                   (K * (u - t0) * (u - t0)) * invN).
      { eapply Qle_trans; [exact R2 |].
        assert (0 <= K * (u - t0) * (u - t0) * (1#2)).
        { apply Qmult_le_0_compat; [| lra]; apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
        apply Qle_trans with ((K * (u - t0) * (u - t0) * (1#2)) * (invN + invN));
          [apply qmult_le_compat_l; [lra | exact H] | lra]. }
      assert (B3 : Qabs (integral_process g u v N - integral_process g u v idx_uv) <=
                   (K * (v - u) * (v - u)) * invN).
      { eapply Qle_trans; [exact R3 |].
        assert (0 <= K * (v - u) * (v - u) * (1#2)).
        { apply Qmult_le_0_compat; [| lra]; apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
        apply Qle_trans with ((K * (v - u) * (v - u) * (1#2)) * (invN + invN));
          [apply qmult_le_compat_l; [lra | exact H] | lra]. }
      assert (Htri :
        Qabs ((integral_process g t0 v N - integral_process g t0 u N) - integral_process g u v N) <=
        Qabs (integral_process g t0 v N - integral_process g t0 v idx_tv) +
        (Qabs (integral_process g t0 u N - integral_process g t0 u idx_tu) +
         Qabs (integral_process g u v N - integral_process g u v idx_uv))).
      { assert (Hdec :
          (integral_process g t0 v N - integral_process g t0 u N) - integral_process g u v N ==
          (integral_process g t0 v N - integral_process g t0 v idx_tv) +
          (- (integral_process g t0 u N - integral_process g t0 u idx_tu) +
           - (integral_process g u v N - integral_process g u v idx_uv)))
          by (rewrite Hexact; ring).
        rewrite (Qabs_wd _ _ Hdec).
        eapply Qle_trans; [apply Qabs_triangle |].
        apply Qplus_le_compat; [lra |].
        eapply Qle_trans; [apply Qabs_triangle |].
        rewrite !Qabs_opp; lra. }
      assert (Hsq : (v - t0) * (v - t0) + (u - t0) * (u - t0) + (v - u) * (v - u) <= 2 * T * T).
      { assert (Hvt2 : (v - t0) * (v - t0) <= T * T)
          by (apply Qmult_le_compat_nonneg; split; lra).
        assert (Hsub : (u - t0) * (u - t0) + (v - u) * (v - u) <= (v - t0) * (v - t0)).
        { assert (E : (v - t0) * (v - t0) - ((u - t0) * (u - t0) + (v - u) * (v - u)) ==
                      2 * (u - t0) * (v - u)) by ring.
          assert (0 <= 2 * (u - t0) * (v - u))
            by (apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]).
          lra. }
        lra. }
      assert (Htot :
        (K * (v - t0) * (v - t0)) * invN +
        ((K * (u - t0) * (u - t0)) * invN + (K * (v - u) * (v - u)) * invN) <=
        (2 * K * T * T) * invN).
      { assert (E1 :
          (K * (v - t0) * (v - t0)) * invN +
          ((K * (u - t0) * (u - t0)) * invN + (K * (v - u) * (v - u)) * invN) ==
          (K * invN) * ((v - t0) * (v - t0) + (u - t0) * (u - t0) + (v - u) * (v - u))) by ring.
        assert (E2 : (2 * K * T * T) * invN == (K * invN) * (2 * T * T)) by ring.
        rewrite E1, E2; apply qmult_le_compat_l; [exact Hsq | apply Qmult_le_0_compat; lra]. }
      unfold Ks in *.
      apply Qle_trans with ((2 * K * T * T) * invN).
      { clearbody invN; lra. }
      assert (Ediv : (2 * K * T * T) * invN == (2 * K * T * T) / inject_Z (Z.of_nat (S N)))
        by (unfold invN, Qdiv; ring).
      rewrite Ediv; apply Qle_refl.
Qed.

(** Quantitative Lipschitz short-interval mean approximation (for BOTH left & right endpoints!) *)
Lemma short_interval_lip_approx :
  forall (g : Q -> Q) (K t0 T u v x0 : Q) (N : nat),
  t0 <= u -> u <= v -> v <= t0 + T ->
  u <= x0 -> x0 <= v ->
  lipschitz_on g K t0 (t0 + T) ->
  Qabs (integral_process g u v N - g x0 * (v - u)) <= K * (v - u) * (v - u).
Proof.
  intros g K t0 T u v x0 N Htu Huv Hvt Hux Hxv Hlip.
  destruct (Qeq_dec u v) as [Euv | Hne].
  - rewrite (integral_process_degenerate g u v N Euv), Euv.
    setoid_replace (0 - g x0 * (v - v)) with 0 by ring.
    setoid_replace (K * (v - v) * (v - v)) with 0 by ring.
    change (Qabs 0) with 0; lra.
  - assert (Huv_lt : u < v) by lra.
    destruct Hlip as [HK [Ht0T Hlip_bd]].
    pose proof (lipschitz_implies_ucont g K t0 (t0 + T) (conj HK (conj Ht0T Hlip_bd))) as Hu_full.
    pose proof (ucont_subinterval g t0 (t0 + T) u v Hu_full Htu Huv Hvt) as Hu_uv.
    unfold integral_process, integral_step.
    set (step := (v - u) / inject_Z (Z.of_nat (S N))).
    pose proof (inject_Z_Sn_pos N) as HNq.
    assert (Hstep_pos : 0 < step) by (unfold step; apply Qlt_shift_div_l; lra).
    pose proof (riemann_sum_grid_pt_eq g u v (S N) Hu_uv ltac:(lia)) as Hrs.
    cbn zeta in Hrs; fold step in Hrs.
    assert (Hdiff :
      riemann_sum g u step (S N) - g x0 * (v - u) ==
      step * q_sum (fun i => g (grid_pt u step i) - g x0) (S N)).
    { rewrite Hrs.
      assert (Hx0 : g x0 * (v - u) == step * q_sum (fun _ : nat => g x0) (S N))
        by (rewrite q_sum_const_val; unfold step; field; lra).
      rewrite Hx0, q_sum_minus; ring. }
    rewrite (Qabs_wd _ _ Hdiff), Qabs_Qmult, (Qabs_pos step) by lra.
    assert (Hbd : Qabs (q_sum (fun i => g (grid_pt u step i) - g x0) (S N)) <=
                  inject_Z (Z.of_nat (S N)) * (K * (v - u))).
    { apply q_sum_abs_bound; [apply Qmult_le_0_compat; lra |].
      intros i Hi.
      destruct (grid_pt_in_interval u v (S N) i Huv ltac:(lia) ltac:(lia)) as [G1 G2].
      fold step in G1, G2.
      eapply Qle_trans; [apply (Hlip_bd (grid_pt u step i) x0 ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) |].
      apply qmult_le_compat_l; [| exact HK].
      apply Qabs_Qle_condition; split; lra. }
    eapply Qle_trans; [apply qmult_le_compat_l; [exact Hbd | lra] |].
    assert (E : step * (inject_Z (Z.of_nat (S N)) * (K * (v - u))) == K * (v - u) * (v - u))
      by (unfold step; field; lra).
    lra.
Qed.

(* ===================================================================== *)
(*  PART II: LOCAL CAUCHY-PICARD CYLINDER, SELF-MAPPING, UNIFORM         *)
(*           TEMPORAL LIPSCHITZ REGULARITY, & CROSS-STAGE CONVERGENCE    *)
(* ===================================================================== *)

Record CauchyCylinder := mkCauchyCylinder {
  cc_f : VectorField;
  cc_t0 : Q;
  cc_y0 : Q;
  cc_T : Q;
  cc_b : Q;
  cc_M : Q;
  cc_Kt : Q;
  cc_L : Q;
  cc_T_pos : 0 < cc_T;
  cc_b_pos : 0 < cc_b;
  cc_M_nonneg : 0 <= cc_M;
  cc_Kt_nonneg : 0 <= cc_Kt;
  cc_L_pos : 0 < cc_L;
  cc_cone_fit : cc_M * cc_T <= cc_b;
  cc_local_bound : forall t y,
    cc_t0 <= t -> t <= cc_t0 + cc_T ->
    Qabs (y - cc_y0) <= cc_b ->
    Qabs (cc_f t y) <= cc_M;
  cc_local_lip : forall t1 t2 y1 y2,
    cc_t0 <= t1 -> t1 <= cc_t0 + cc_T ->
    cc_t0 <= t2 -> t2 <= cc_t0 + cc_T ->
    Qabs (y1 - cc_y0) <= cc_b ->
    Qabs (y2 - cc_y0) <= cc_b ->
    Qabs (cc_f t1 y1 - cc_f t2 y2) <= cc_Kt * Qabs (t1 - t2) + cc_L * Qabs (y1 - y2)
}.

Lemma cc_f_wd_in_cyl : forall (C : CauchyCylinder) t1 t2 y1 y2,
  cc_t0 C <= t1 -> t1 <= cc_t0 C + cc_T C ->
  cc_t0 C <= t2 -> t2 <= cc_t0 C + cc_T C ->
  Qabs (y1 - cc_y0 C) <= cc_b C ->
  Qabs (y2 - cc_y0 C) <= cc_b C ->
  t1 == t2 -> y1 == y2 ->
  cc_f C t1 y1 == cc_f C t2 y2.
Proof.
  intros C t1 t2 y1 y2 Ht1a Ht1b Ht2a Ht2b Hy1 Hy2 Et Ey.
  pose proof (cc_local_lip C t1 t2 y1 y2 Ht1a Ht1b Ht2a Ht2b Hy1 Hy2) as Hlip.
  assert (Et0 : Qabs (t1 - t2) == 0)
    by (setoid_replace (t1 - t2) with 0 by lra; reflexivity).
  assert (Ey0 : Qabs (y1 - y2) == 0)
    by (setoid_replace (y1 - y2) with 0 by lra; reflexivity).
  assert (Hle0 : Qabs (cc_f C t1 y1 - cc_f C t2 y2) <= 0).
  { eapply Qle_trans; [exact Hlip |].
    assert (E : cc_Kt C * Qabs (t1 - t2) + cc_L C * Qabs (y1 - y2) == 0)
      by (rewrite Et0, Ey0; ring).
    lra. }
  apply Qabs_Qle_condition in Hle0; lra.
Qed.

Definition in_cyl_band (C : CauchyCylinder) (y : Q -> Q) : Prop :=
  forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
    Qabs (y t - cc_y0 C) <= cc_b C.

Definition picard_step_cyl (C : CauchyCylinder) (y : Q -> Q) (t : Q) (N : nat) : Q :=
  cc_y0 C + integral_process (fun s => cc_f C s (y s)) (cc_t0 C) t N.

Fixpoint picard_iter_cyl (C : CauchyCylinder) (n : nat) (t : Q) (N : nat) : Q :=
  match n with
  | O => cc_y0 C
  | S m => picard_step_cyl C (fun s => picard_iter_cyl C m s N) t N
  end.

Lemma walk_point_t0_range : forall (t0 t : Q) (N k : nat),
  t0 <= t -> (k <= N)%nat ->
  t0 <= walk_point t0 (integral_step t0 t N) k /\
  walk_point t0 (integral_step t0 t N) k <= t.
Proof.
  intros t0 t N k Hle Hk; rewrite walk_point_qeq; unfold integral_step.
  set (d := inject_Z (Z.of_nat (S N))).
  pose proof (inject_Z_Sn_pos N) as Hd; fold d in Hd.
  pose proof (inject_Z_of_nat_nonneg k) as Hk0.
  pose proof (inject_Z_of_nat_le k N Hk) as HkN.
  assert (Hkd : inject_Z (Z.of_nat k) <= d)
    by (unfold d; apply inject_Z_of_nat_le; lia).
  assert (Hs : 0 <= (t - t0) / d) by (apply Qle_shift_div_l; lra).
  split.
  - assert (0 <= inject_Z (Z.of_nat k) * ((t - t0) / d)) by (apply Qmult_le_0_compat; lra); lra.
  - assert (inject_Z (Z.of_nat k) * ((t - t0) / d) <= d * ((t - t0) / d))
      by (apply Qmult_le_compat_r; lra).
    assert (d * ((t - t0) / d) == t - t0) by (field; lra); lra.
Qed.

(** ★★ LOCAL CYLINDER INVARIANCE (REMOVING GLOBAL [is_bounded_auto]!):
       Whenever M * T <= b, picard_step_cyl maps [y0 - b, y0 + b] into itself,
       so ALL iterates y^(n)_N stay inside [y0 - b, y0 + b] for ALL n, N! *)
Theorem picard_step_cyl_maps_into_band :
  forall (C : CauchyCylinder) (y : Q -> Q) (N : nat),
  in_cyl_band C y ->
  in_cyl_band C (fun t => picard_step_cyl C y t N).
Proof.
  intros C y N Hy t Ht1 Ht2; unfold picard_step_cyl.
  setoid_replace (cc_y0 C + integral_process (fun s => cc_f C s (y s)) (cc_t0 C) t N - cc_y0 C)
    with (integral_process (fun s => cc_f C s (y s)) (cc_t0 C) t N) by ring.
  unfold integral_process.
  pose proof (inject_Z_Sn_pos N) as Hd.
  assert (Hst : 0 <= integral_step (cc_t0 C) t N)
    by (unfold integral_step; apply Qle_shift_div_l; lra).
  eapply Qle_trans.
  - apply (riemann_sum_abs_bound (fun s => cc_f C s (y s))
             (cc_t0 C) (integral_step (cc_t0 C) t N) (S N) (cc_M C)).
    + intros k Hk; cbv beta.
      destruct (walk_point_t0_range (cc_t0 C) t N k Ht1 ltac:(lia)) as [W1 W2].
      apply cc_local_bound; [exact W1 | lra | apply Hy; lra].
    + exact Hst.
    + apply cc_M_nonneg.
  - unfold integral_step.
    set (d := inject_Z (Z.of_nat (S N))) in *.
    assert (Eq : cc_M C * d * ((t - cc_t0 C) / d) == cc_M C * (t - cc_t0 C)) by (field; lra).
    rewrite Eq.
    eapply Qle_trans; [apply qmult_le_compat_l; [| apply cc_M_nonneg]; instantiate (1 := cc_T C); lra |].
    apply cc_cone_fit.
Qed.

Theorem picard_iter_cyl_in_band :
  forall (C : CauchyCylinder) (n N : nat),
  in_cyl_band C (fun t => picard_iter_cyl C n t N).
Proof.
  intros C n N; induction n as [|m IH].
  - intros t _ _; cbn [picard_iter_cyl].
    setoid_replace (cc_y0 C - cc_y0 C) with 0 by ring.
    change (Qabs 0) with 0; pose proof (cc_b_pos C); lra.
  - cbn [picard_iter_cyl]; apply picard_step_cyl_maps_into_band; exact IH.
Qed.

(** Contraction of picard_step_cyl ON THE LOCAL CYLINDER (using only local Lipschitz!) *)
Theorem picard_step_cyl_contraction :
  forall (C : CauchyCylinder) (y z : Q -> Q) (D t : Q) (N : nat),
  in_cyl_band C y -> in_cyl_band C z ->
  cc_t0 C <= t -> t <= cc_t0 C + cc_T C -> 0 <= D ->
  (forall s, cc_t0 C <= s -> s <= t -> Qabs (y s - z s) <= D) ->
  Qabs (picard_step_cyl C y t N - picard_step_cyl C z t N) <=
    (cc_L C * (t - cc_t0 C)) * D.
Proof.
  intros C y z D t N Hy Hz Ht1 Ht2 HD Hyz.
  unfold picard_step_cyl, integral_process.
  pose proof (riemann_sum_sub (fun s => cc_f C s (y s)) (fun s => cc_f C s (z s))
                (cc_t0 C) (integral_step (cc_t0 C) t N) (S N)) as HS.
  cbv beta in HS.
  assert (E : cc_y0 C + riemann_sum (fun s => cc_f C s (y s)) (cc_t0 C) (integral_step (cc_t0 C) t N) (S N) -
              (cc_y0 C + riemann_sum (fun s => cc_f C s (z s)) (cc_t0 C) (integral_step (cc_t0 C) t N) (S N)) ==
              riemann_sum (fun s => cc_f C s (y s) - cc_f C s (z s)) (cc_t0 C) (integral_step (cc_t0 C) t N) (S N))
    by (rewrite HS; ring).
  rewrite E.
  pose proof (inject_Z_Sn_pos N) as Hd.
  pose proof (cc_L_pos C) as HL.
  assert (Hst : 0 <= integral_step (cc_t0 C) t N)
    by (unfold integral_step; apply Qle_shift_div_l; lra).
  eapply Qle_trans.
  - apply (riemann_sum_abs_bound (fun s => cc_f C s (y s) - cc_f C s (z s))
             (cc_t0 C) (integral_step (cc_t0 C) t N) (S N) (cc_L C * D)).
    + intros k Hk; cbv beta.
      destruct (walk_point_t0_range (cc_t0 C) t N k Ht1 ltac:(lia)) as [W1 W2].
      pose proof (cc_local_lip C _ _ (y _) (z _) W1 ltac:(lra) W1 ltac:(lra)
                    (Hy _ W1 ltac:(lra)) (Hz _ W1 ltac:(lra))) as Hlip.
      setoid_replace (walk_point (cc_t0 C) (integral_step (cc_t0 C) t N) k -
                      walk_point (cc_t0 C) (integral_step (cc_t0 C) t N) k) with 0 in Hlip by ring.
      change (Qabs 0) with 0 in Hlip.
      pose proof (Hyz _ W1 W2) as Hdiff.
      assert (cc_L C * Qabs (y (walk_point (cc_t0 C) (integral_step (cc_t0 C) t N) k) -
                             z (walk_point (cc_t0 C) (integral_step (cc_t0 C) t N) k)) <= cc_L C * D)
        by (apply qmult_le_compat_l; lra).
      lra.
    + exact Hst.
    + apply Qmult_le_0_compat; lra.
  - unfold integral_step; set (d := inject_Z (Z.of_nat (S N))) in *.
    assert (Eq : cc_L C * D * d * ((t - cc_t0 C) / d) == (cc_L C * (t - cc_t0 C)) * D) by (field; lra).
    lra.
Qed.

(** Geometric iteration gap on the local cylinder: |y^(n+1)_N - y^(n)_N| <= (L T)^n * (M T) *)
Theorem picard_iter_cyl_gap :
  forall (C : CauchyCylinder) (N n : nat) (t : Q),
  cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
  Qabs (picard_iter_cyl C (S n) t N - picard_iter_cyl C n t N) <=
    Qpow (cc_L C * cc_T C) n * (cc_M C * cc_T C).
Proof.
  intros C N n.
  pose proof (cc_T_pos C) as HT; pose proof (cc_M_nonneg C) as HM; pose proof (cc_L_pos C) as HL.
  assert (HLT : 0 <= cc_L C * cc_T C) by (apply Qmult_le_0_compat; lra).
  assert (HMT : 0 <= cc_M C * cc_T C) by (apply Qmult_le_0_compat; lra).
  induction n as [|m IH]; intros t Ht1 Ht2.
  - cbn [Qpow picard_iter_cyl]; rewrite Qmult_1_l.
    unfold picard_step_cyl.
    setoid_replace (cc_y0 C + integral_process (fun s => cc_f C s (cc_y0 C)) (cc_t0 C) t N - cc_y0 C)
      with (integral_process (fun s => cc_f C s (cc_y0 C)) (cc_t0 C) t N) by ring.
    unfold integral_process.
    pose proof (inject_Z_Sn_pos N) as Hd.
    assert (Hst : 0 <= integral_step (cc_t0 C) t N)
      by (unfold integral_step; apply Qle_shift_div_l; lra).
    eapply Qle_trans.
    + apply (riemann_sum_abs_bound (fun s => cc_f C s (cc_y0 C))
               (cc_t0 C) (integral_step (cc_t0 C) t N) (S N) (cc_M C)).
      * intros k Hk; cbv beta.
        destruct (walk_point_t0_range (cc_t0 C) t N k Ht1 ltac:(lia)) as [W1 W2].
        apply cc_local_bound; [exact W1 | lra |].
        setoid_replace (cc_y0 C - cc_y0 C) with 0 by ring; change (Qabs 0) with 0.
        pose proof (cc_b_pos C); lra.
      * exact Hst.
      * exact HM.
    + unfold integral_step; set (d := inject_Z (Z.of_nat (S N))) in *.
      assert (Eq : cc_M C * d * ((t - cc_t0 C) / d) == cc_M C * (t - cc_t0 C)) by (field; lra).
      rewrite Eq; apply qmult_le_compat_l; lra.
  - change (picard_iter_cyl C (S (S m)) t N)
      with (picard_step_cyl C (fun s => picard_iter_cyl C (S m) s N) t N).
    change (picard_iter_cyl C (S m) t N)
      with (picard_step_cyl C (fun s => picard_iter_cyl C m s N) t N).
    assert (HD : 0 <= Qpow (cc_L C * cc_T C) m * (cc_M C * cc_T C))
      by (apply Qmult_le_0_compat; [apply SeriesConvergence.Qpow_nonneg; exact HLT | exact HMT]).
    eapply Qle_trans.
    + apply (picard_step_cyl_contraction C _ _ (Qpow (cc_L C * cc_T C) m * (cc_M C * cc_T C)) t N
               (picard_iter_cyl_in_band C (S m) N) (picard_iter_cyl_in_band C m N) Ht1 Ht2 HD).
      intros s Hs1 Hs2; apply IH; lra.
    + cbn [Qpow].
      assert (HLt : cc_L C * (t - cc_t0 C) <= cc_L C * cc_T C)
        by (apply qmult_le_compat_l; lra).
      assert (Hm : (cc_L C * (t - cc_t0 C)) * (Qpow (cc_L C * cc_T C) m * (cc_M C * cc_T C)) <=
                   (cc_L C * cc_T C) * (Qpow (cc_L C * cc_T C) m * (cc_M C * cc_T C)))
        by (apply Qmult_le_compat_r; assumption).
      lra.
Qed.

(** Composition s |-> f(s, y(s)) is (Kt + L * Cy)-Lipschitz on [t0, t0 + T] *)
Lemma cyl_integrand_lipschitz :
  forall (C : CauchyCylinder) (y : Q -> Q) (Cy : Q),
  in_cyl_band C y ->
  lipschitz_on y Cy (cc_t0 C) (cc_t0 C + cc_T C) ->
  lipschitz_on (fun s => cc_f C s (y s)) (cc_Kt C + cc_L C * Cy) (cc_t0 C) (cc_t0 C + cc_T C).
Proof.
  intros C y Cy Hy [HCy [Ht0T Hlip_y]].
  pose proof (cc_Kt_nonneg C) as HKt; pose proof (cc_L_pos C) as HL.
  split; [assert (0 <= cc_L C * Cy) by (apply Qmult_le_0_compat; lra); lra |].
  split; [exact Ht0T |].
  intros s1 s2 Hs1a Hs1b Hs2a Hs2b; cbv beta.
  eapply Qle_trans; [apply cc_local_lip; try assumption; apply Hy; assumption |].
  pose proof (Hlip_y s1 s2 Hs1a Hs1b Hs2a Hs2b) as Hy12.
  assert (cc_L C * Qabs (y s1 - y s2) <= cc_L C * (Cy * Qabs (s1 - s2)))
    by (apply qmult_le_compat_l; lra).
  lra.
Qed.

(** Temporal Lipschitz mapping law of picard_step_cyl:
    Cy |-> M + T * (Kt + L * Cy), uniformly in N! *)
Lemma picard_step_cyl_lipschitz_map :
  forall (C : CauchyCylinder) (y : Q -> Q) (Cy : Q) (N : nat),
  in_cyl_band C y ->
  lipschitz_on y Cy (cc_t0 C) (cc_t0 C + cc_T C) ->
  lipschitz_on (fun t => picard_step_cyl C y t N)
    (cc_M C + cc_T C * (cc_Kt C + cc_L C * Cy)) (cc_t0 C) (cc_t0 C + cc_T C).
Proof.
  intros C y Cy N Hy Hlip_y.
  pose proof (cyl_integrand_lipschitz C y Cy Hy Hlip_y) as Hlip_g.
  set (Kg := cc_Kt C + cc_L C * Cy) in *.
  destruct Hlip_g as [HKg [Ht0T Hlip_gb]].
  pose proof (lipschitz_implies_ucont _ Kg _ _ (conj HKg (conj Ht0T Hlip_gb))) as Hu_g.
  pose proof (cc_M_nonneg C) as HM; pose proof (cc_T_pos C) as HT.
  assert (HCnew : 0 <= cc_M C + cc_T C * Kg)
    by (assert (0 <= cc_T C * Kg) by (apply Qmult_le_0_compat; lra); lra).
  split; [exact HCnew | split; [exact Ht0T |]].
  assert (Hord : forall t1 t2,
    cc_t0 C <= t1 -> t1 <= t2 -> t2 <= cc_t0 C + cc_T C ->
    Qabs (picard_step_cyl C y t2 N - picard_step_cyl C y t1 N) <=
      (cc_M C + cc_T C * Kg) * (t2 - t1)).
  { intros t1 t2 Ht1 Ht12 Ht2.
    unfold picard_step_cyl, integral_process, integral_step.
    set (g := fun s => cc_f C s (y s)).
    set (d := inject_Z (Z.of_nat (S N))).
    pose proof (inject_Z_Sn_pos N) as Hd; fold d in Hd.
    set (s1 := (t1 - cc_t0 C) / d); set (s2 := (t2 - cc_t0 C) / d).
    pose proof (ucont_subinterval g (cc_t0 C) (cc_t0 C + cc_T C) (cc_t0 C) t1 Hu_g ltac:(lra) Ht1 ltac:(lra)) as Hu1.
    pose proof (ucont_subinterval g (cc_t0 C) (cc_t0 C + cc_T C) (cc_t0 C) t2 Hu_g ltac:(lra) ltac:(lra) Ht2) as Hu2.
    pose proof (riemann_sum_grid_pt_eq g (cc_t0 C) t1 (S N) Hu1 ltac:(lia)) as E1.
    pose proof (riemann_sum_grid_pt_eq g (cc_t0 C) t2 (S N) Hu2 ltac:(lia)) as E2.
    cbn zeta in E1, E2; fold d s1 in E1; fold d s2 in E2.
    assert (Hdec :
      (cc_y0 C + riemann_sum g (cc_t0 C) s2 (S N)) -
      (cc_y0 C + riemann_sum g (cc_t0 C) s1 (S N)) ==
      (s2 - s1) * q_sum (fun i => g (grid_pt (cc_t0 C) s2 i)) (S N) +
      s1 * q_sum (fun i => g (grid_pt (cc_t0 C) s2 i) - g (grid_pt (cc_t0 C) s1 i)) (S N)).
    { rewrite E1, E2, q_sum_minus; ring. }
    rewrite (Qabs_wd _ _ Hdec).
    eapply Qle_trans; [apply Qabs_triangle |].
    assert (Hs1_nn : 0 <= s1) by (unfold s1; apply Qle_shift_div_l; lra).
    assert (Hs21_nn : 0 <= s2 - s1).
    { assert (Es21 : s2 - s1 == (t2 - t1) / d) by (unfold s1, s2; field; lra).
      rewrite Es21; apply Qle_shift_div_l; lra. }
    rewrite !Qabs_Qmult, (Qabs_pos (s2 - s1) Hs21_nn), (Qabs_pos s1 Hs1_nn).
    assert (B1 : Qabs (q_sum (fun i => g (grid_pt (cc_t0 C) s2 i)) (S N)) <= d * cc_M C).
    { apply q_sum_abs_bound; [exact HM | intros i Hi].
      destruct (grid_pt_in_interval (cc_t0 C) t2 (S N) i ltac:(lra) ltac:(lia) ltac:(lia)) as [G1 G2].
      fold d s2 in G1, G2; unfold g.
      apply cc_local_bound; [exact G1 | lra | apply Hy; lra]. }
    assert (B2 : Qabs (q_sum (fun i => g (grid_pt (cc_t0 C) s2 i) - g (grid_pt (cc_t0 C) s1 i)) (S N)) <=
                 d * (Kg * (t2 - t1))).
    { apply q_sum_abs_bound; [apply Qmult_le_0_compat; lra | intros i Hi].
      destruct (grid_pt_in_interval (cc_t0 C) t2 (S N) i ltac:(lra) ltac:(lia) ltac:(lia)) as [G1 G2].
      destruct (grid_pt_in_interval (cc_t0 C) t1 (S N) i ltac:(lra) ltac:(lia) ltac:(lia)) as [G3 G4].
      fold d s2 in G1, G2; fold d s1 in G3, G4.
      eapply Qle_trans; [apply (Hlip_gb _ _ G1 ltac:(lra) G3 ltac:(lra)) |].
      apply qmult_le_compat_l; [| exact HKg].
      unfold grid_pt.
      setoid_replace ((cc_t0 C + inject_Z (Z.of_nat i) * s2) -
                      (cc_t0 C + inject_Z (Z.of_nat i) * s1))
        with (inject_Z (Z.of_nat i) * (s2 - s1)) by ring.
      pose proof (inject_Z_of_nat_nonneg i) as Hi0.
      pose proof (inject_Z_of_nat_le i (S N) ltac:(lia)) as HiN; fold d in HiN.
      rewrite Qabs_Qmult, (Qabs_pos (inject_Z (Z.of_nat i)) Hi0), (Qabs_pos (s2 - s1) Hs21_nn).
      eapply Qle_trans; [apply Qmult_le_compat_r; [exact HiN | exact Hs21_nn] |].
      assert (Ed : d * (s2 - s1) == t2 - t1) by (unfold s1, s2; field; lra).
      lra. }
    assert (P1 : (s2 - s1) * Qabs (q_sum (fun i => g (grid_pt (cc_t0 C) s2 i)) (S N)) <=
                 cc_M C * (t2 - t1)).
    { eapply Qle_trans; [apply qmult_le_compat_l; [exact B1 | exact Hs21_nn] |].
      assert (E : (s2 - s1) * (d * cc_M C) == cc_M C * (t2 - t1)) by (unfold s1, s2; field; lra).
      lra. }
    assert (P2 : s1 * Qabs (q_sum (fun i => g (grid_pt (cc_t0 C) s2 i) - g (grid_pt (cc_t0 C) s1 i)) (S N)) <=
                 (cc_T C * Kg) * (t2 - t1)).
    { eapply Qle_trans; [apply qmult_le_compat_l; [exact B2 | exact Hs1_nn] |].
      assert (E : s1 * (d * (Kg * (t2 - t1))) == (t1 - cc_t0 C) * (Kg * (t2 - t1)))
        by (unfold s1; field; lra).
      rewrite E.
      assert (0 <= Kg * (t2 - t1)) by (apply Qmult_le_0_compat; lra).
      assert ((t1 - cc_t0 C) * (Kg * (t2 - t1)) <= cc_T C * (Kg * (t2 - t1)))
        by (apply Qmult_le_compat_r; lra).
      lra. }
    lra. }
  intros x1 x2 Hx1a Hx1b Hx2a Hx2b.
  destruct (Qlt_le_dec x1 x2) as [Hlt | Hge].
  - rewrite (Qabs_Qminus x1 x2), (Qabs_pos (x2 - x1)) by lra.
    rewrite Qabs_Qminus; apply Hord; lra.
  - rewrite (Qabs_pos (x1 - x2)) by lra.
    apply Hord; lra.
Qed.

(** Uniform temporal Lipschitz constants independent of BOTH n and N when L * T < 1! *)
Definition Cy_star (C : CauchyCylinder) : Q :=
  (cc_M C + cc_T C * cc_Kt C) / (1 - cc_L C * cc_T C).

Definition Kg_star (C : CauchyCylinder) : Q :=
  cc_Kt C + cc_L C * Cy_star C.

Lemma Cy_Kg_star_nonneg : forall C : CauchyCylinder,
  cc_L C * cc_T C < 1 ->
  0 <= Cy_star C /\ 0 <= Kg_star C.
Proof.
  intros C Hrate.
  pose proof (cc_M_nonneg C); pose proof (cc_T_pos C);
  pose proof (cc_Kt_nonneg C); pose proof (cc_L_pos C).
  assert (Hnum : 0 <= cc_M C + cc_T C * cc_Kt C)
    by (assert (0 <= cc_T C * cc_Kt C) by (apply Qmult_le_0_compat; lra); lra).
  assert (HCy : 0 <= Cy_star C) by (unfold Cy_star; apply Qle_shift_div_l; lra).
  split; [exact HCy |].
  unfold Kg_star; assert (0 <= cc_L C * Cy_star C) by (apply Qmult_le_0_compat; lra); lra.
Qed.

(** ★★ UNIFORM TEMPORAL LIPSCHITZ INVARIANT ACROSS ALL n AND N:
       Every Picard iterate y^(n)_N is Cy_star-Lipschitz in t, and every
       Picard integrand s |-> f(s, y^(n)_N(s)) is Kg_star-Lipschitz in s! *)
Theorem picard_iter_uniform_t_lipschitz :
  forall (C : CauchyCylinder),
  cc_L C * cc_T C < 1 ->
  forall (n N : nat),
    lipschitz_on (fun t => picard_iter_cyl C n t N) (Cy_star C)
      (cc_t0 C) (cc_t0 C + cc_T C) /\
    lipschitz_on (fun s => cc_f C s (picard_iter_cyl C n s N)) (Kg_star C)
      (cc_t0 C) (cc_t0 C + cc_T C).
Proof.
  intros C Hrate n N.
  destruct (Cy_Kg_star_nonneg C Hrate) as [HCy HKg].
  pose proof (cc_T_pos C) as HT.
  assert (Hy_n : lipschitz_on (fun t => picard_iter_cyl C n t N) (Cy_star C)
                   (cc_t0 C) (cc_t0 C + cc_T C)).
  { induction n as [|m IH].
    - split; [exact HCy | split; [lra |]].
      intros x1 x2 _ _ _ _; cbn [picard_iter_cyl].
      setoid_replace (cc_y0 C - cc_y0 C) with 0 by ring; change (Qabs 0) with 0.
      apply Qmult_le_0_compat; [exact HCy | apply Qabs_nonneg].
    - cbn [picard_iter_cyl].
      pose proof (picard_step_cyl_lipschitz_map C (fun s => picard_iter_cyl C m s N)
                    (Cy_star C) N (picard_iter_cyl_in_band C m N) IH) as Hstep.
      destruct Hstep as [_ [Ht0T Hbd]].
      assert (Efix : cc_M C + cc_T C * (cc_Kt C + cc_L C * Cy_star C) == Cy_star C)
        by (unfold Cy_star; field; lra).
      split; [exact HCy | split; [exact Ht0T |]].
      intros x1 x2 H1 H2 H3 H4.
      eapply Qle_trans; [apply (Hbd x1 x2 H1 H2 H3 H4) |].
      assert (E : (cc_M C + cc_T C * (cc_Kt C + cc_L C * Cy_star C)) * Qabs (x1 - x2) ==
                  Cy_star C * Qabs (x1 - x2)) by (rewrite Efix; ring).
      lra. }
  split; [exact Hy_n |].
  unfold Kg_star; apply cyl_integrand_lipschitz; [apply picard_iter_cyl_in_band | exact Hy_n].
Qed.

(** ★★ CROSS-STAGE CONVERGENCE OF PICARD ITERATES (CLOSING CH. 8.1 FOOTNOTE [^9], PART 1!):
       At ANY two Riemann stages N1, N2 and ANY iteration n, the iterates draw
       together uniformly on [t0, t0 + T] at explicit rate O(1/(N1+1) + 1/(N2+1))! *)
Theorem picard_cross_stage_bound :
  forall (C : CauchyCylinder),
  cc_L C * cc_T C < 1 ->
  forall (n N1 N2 : nat) (t : Q),
    cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
    Qabs (picard_iter_cyl C n t N1 - picard_iter_cyl C n t N2) <=
      ((Kg_star C * cc_T C * cc_T C * (1#2)) / (1 - cc_L C * cc_T C)) *
      (1 / inject_Z (Z.of_nat (S N1)) + 1 / inject_Z (Z.of_nat (S N2))).
Proof.
  intros C Hrate n N1 N2.
  destruct (Cy_Kg_star_nonneg C Hrate) as [HCy HKg].
  pose proof (cc_T_pos C) as HT; pose proof (cc_L_pos C) as HL.
  pose proof (inject_Z_Sn_pos N1) as HN1; pose proof (inject_Z_Sn_pos N2) as HN2.
  set (r := cc_L C * cc_T C).
  set (eta := (Kg_star C * cc_T C * cc_T C * (1#2)) *
              (1 / inject_Z (Z.of_nat (S N1)) + 1 / inject_Z (Z.of_nat (S N2)))).
  assert (Hr0 : 0 <= r) by (unfold r; apply Qmult_le_0_compat; lra).
  assert (Hr1 : r < 1) by (unfold r; exact Hrate).
  assert (Heta_nn : 0 <= eta).
  { unfold eta; pose proof (inv_Sn_pos N1); pose proof (inv_Sn_pos N2).
    apply Qmult_le_0_compat; [| lra].
    apply Qmult_le_0_compat; [| lra].
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
  assert (Heta_div_nn : 0 <= eta / (1 - r))
    by (apply Qle_shift_div_l; [lra | clearbody eta r; lra]).
  (* Prove inductive bound D_n = (eta / (1 - r)) * (1 - r^n) <= eta / (1 - r) *)
  assert (Hind : forall m t,
    cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
    Qabs (picard_iter_cyl C m t N1 - picard_iter_cyl C m t N2) <=
      (eta / (1 - r)) * (1 - Qpow r m)).
  { induction m as [|m IH]; intros t Ht1 Ht2.
    - cbn [picard_iter_cyl Qpow].
      setoid_replace (cc_y0 C - cc_y0 C) with 0 by ring.
      setoid_replace ((eta / (1 - r)) * (1 - 1)) with 0 by ring.
      change (Qabs 0) with 0; lra.
    - change (picard_iter_cyl C (S m) t N1)
        with (picard_step_cyl C (fun s => picard_iter_cyl C m s N1) t N1).
      change (picard_iter_cyl C (S m) t N2)
        with (picard_step_cyl C (fun s => picard_iter_cyl C m s N2) t N2).
      set (mid := picard_step_cyl C (fun s => picard_iter_cyl C m s N2) t N1).
      assert (Htri :
        Qabs (picard_step_cyl C (fun s => picard_iter_cyl C m s N1) t N1 -
              picard_step_cyl C (fun s => picard_iter_cyl C m s N2) t N2) <=
        Qabs (picard_step_cyl C (fun s => picard_iter_cyl C m s N1) t N1 - mid) +
        Qabs (mid - picard_step_cyl C (fun s => picard_iter_cyl C m s N2) t N2)).
      { setoid_replace
          (picard_step_cyl C (fun s => picard_iter_cyl C m s N1) t N1 -
           picard_step_cyl C (fun s => picard_iter_cyl C m s N2) t N2)
        with ((picard_step_cyl C (fun s => picard_iter_cyl C m s N1) t N1 - mid) +
              (mid - picard_step_cyl C (fun s => picard_iter_cyl C m s N2) t N2)) by ring.
        apply Qabs_triangle. }
      assert (HDm : 0 <= (eta / (1 - r)) * (1 - Qpow r m)).
      { apply Qmult_le_0_compat; [exact Heta_div_nn |].
        pose proof (FixedPoint.qpow_le_mono r 0 m Hr0 ltac:(clearbody r; lra) ltac:(lia)) as Hpm.
        cbn [Qpow] in Hpm; lra. }
      assert (B1 :
        Qabs (picard_step_cyl C (fun s => picard_iter_cyl C m s N1) t N1 - mid) <=
        r * ((eta / (1 - r)) * (1 - Qpow r m))).
      { unfold mid; eapply Qle_trans.
        - apply (picard_step_cyl_contraction C _ _ ((eta / (1 - r)) * (1 - Qpow r m)) t N1
                   (picard_iter_cyl_in_band C m N1) (picard_iter_cyl_in_band C m N2) Ht1 Ht2 HDm).
          intros s Hs1 Hs2; apply IH; lra.
        - apply Qmult_le_compat_r; [| exact HDm].
          unfold r; apply qmult_le_compat_l; lra. }
      assert (B2 :
        Qabs (mid - picard_step_cyl C (fun s => picard_iter_cyl C m s N2) t N2) <= eta).
      { unfold mid, picard_step_cyl.
        setoid_replace
          ((cc_y0 C + integral_process (fun s => cc_f C s (picard_iter_cyl C m s N2)) (cc_t0 C) t N1) -
           (cc_y0 C + integral_process (fun s => cc_f C s (picard_iter_cyl C m s N2)) (cc_t0 C) t N2))
        with (integral_process (fun s => cc_f C s (picard_iter_cyl C m s N2)) (cc_t0 C) t N1 -
              integral_process (fun s => cc_f C s (picard_iter_cyl C m s N2)) (cc_t0 C) t N2) by ring.
        destruct (picard_iter_uniform_t_lipschitz C Hrate m N2) as [_ Hlip_gm].
        pose proof (lipschitz_subinterval _ (Kg_star C) (cc_t0 C) (cc_t0 C + cc_T C)
                      (cc_t0 C) t Hlip_gm ltac:(lra) Ht1 Ht2) as Hlip_sub.
        eapply Qle_trans; [apply (lipschitz_riemann_rate_le _ (Kg_star C) (cc_t0 C) t N1 N2 Ht1 Hlip_sub) |].
        unfold eta; apply Qmult_le_compat_r.
        - apply Qmult_le_compat_r; [| lra].
          assert ((t - cc_t0 C) * (t - cc_t0 C) <= cc_T C * cc_T C)
            by (apply Qmult_le_compat_nonneg; split; lra).
          assert (Kg_star C * ((t - cc_t0 C) * (t - cc_t0 C)) <= Kg_star C * (cc_T C * cc_T C))
            by (apply qmult_le_compat_l; [exact H | exact HKg]).
          lra.
        - pose proof (inv_Sn_pos N1); pose proof (inv_Sn_pos N2); lra. }
      cbn [Qpow].
      assert (Estep : r * ((eta / (1 - r)) * (1 - Qpow r m)) + eta ==
                      (eta / (1 - r)) * (1 - r * Qpow r m))
        by (clearbody eta r; field; lra).
      rewrite <- Estep; clearbody eta r; lra. }
  intros t Ht1 Ht2.
  eapply Qle_trans; [apply (Hind n t Ht1 Ht2) |].
  assert (Hpow_nn : 0 <= Qpow r n) by (apply SeriesConvergence.Qpow_nonneg; exact Hr0).
  assert (Hle1 : (eta / (1 - r)) * (1 - Qpow r n) <= (eta / (1 - r)) * 1)
    by (apply qmult_le_compat_l; [lra | exact Heta_div_nn]).
  eapply Qle_trans; [exact Hle1 |].
  assert (E : (eta / (1 - r)) * 1 ==
              ((Kg_star C * cc_T C * cc_T C * (1#2)) / (1 - cc_L C * cc_T C)) *
              (1 / inject_Z (Z.of_nat (S N1)) + 1 / inject_Z (Z.of_nat (S N2))))
    by (unfold eta, r; field; lra).
  rewrite E; apply Qle_refl.
Qed.

(** Canonical Diagonal ODE Solution Process Y(t)(k) := picard_iter_cyl C k t k *)
Definition picard_diag (C : CauchyCylinder) (t : Q) : RealProcess :=
  fun k => picard_iter_cyl C k t k.

(** ★★ JOINT (m, N1)-(n, N2) & DIAGONAL UNIFORM CAUCHY CONVERGENCE ON [t0, t0 + T] *)
Theorem picard_joint_and_diag_cauchy :
  forall (C : CauchyCylinder),
  cc_L C * cc_T C < 1 ->
  (* 1. Joint convergence across BOTH iteration index and Riemann stage *)
  (forall eps, 0 < eps ->
     exists K0 : nat, forall m n N1 N2 : nat,
       (K0 <= m)%nat -> (K0 <= n)%nat -> (K0 <= N1)%nat -> (K0 <= N2)%nat ->
       forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
         Qabs (picard_iter_cyl C m t N1 - picard_iter_cyl C n t N2) < eps) /\
  (* 2. Uniform Cauchy property of picard_diag on [t0, t0 + T] *)
  (forall eps, 0 < eps ->
     exists K0 : nat, forall m n : nat,
       (K0 <= m)%nat -> (K0 <= n)%nat ->
       forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
         Qabs (picard_diag C t m - picard_diag C t n) < eps) /\
  (* 3. Pointwise RealProcess Cauchy property & cylinder containment *)
  (forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
     is_Cauchy (picard_diag C t) /\
     (forall k, Qabs (picard_diag C t k - cc_y0 C) <= cc_b C)).
Proof.
  intros C Hrate.
  pose proof (cc_T_pos C) as HT; pose proof (cc_M_nonneg C) as HM; pose proof (cc_L_pos C) as HL.
  destruct (Cy_Kg_star_nonneg C Hrate) as [HCy HKg].
  assert (HLT : 0 <= cc_L C * cc_T C) by (apply Qmult_le_0_compat; lra).
  assert (HMT : 0 <= cc_M C * cc_T C) by (apply Qmult_le_0_compat; lra).
  assert (Hjoint : forall eps, 0 < eps ->
     exists K0 : nat, forall m n N1 N2 : nat,
       (K0 <= m)%nat -> (K0 <= n)%nat -> (K0 <= N1)%nat -> (K0 <= N2)%nat ->
       forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
         Qabs (picard_iter_cyl C m t N1 - picard_iter_cyl C n t N2) < eps).
  { intros eps Heps.
    assert (Heps2 : 0 < eps * (1#2)) by lra.
    destruct (geom_gap_modulus (cc_L C * cc_T C) (cc_M C * cc_T C) (eps * (1#2))
                HLT Hrate HMT Heps2) as [Ki HKi].
    set (A := (Kg_star C * cc_T C * cc_T C * (1#2)) / (1 - cc_L C * cc_T C)).
    assert (HA_nn : 0 <= A).
    { unfold A, Qdiv; apply Qmult_le_0_compat; [| apply Qlt_le_weak, Qinv_lt_0_compat; lra].
      apply Qmult_le_0_compat; [| lra].
      apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
    destruct (ladder_archimedean (2 * A) (eps * (1#2)) Heps2) as [Ks HKs].
    exists (Nat.max Ki Ks).
    intros m n N1 N2 Hm Hn HN1 HN2 t Ht1 Ht2.
    assert (B_iter : Qabs (picard_iter_cyl C m t N1 - picard_iter_cyl C n t N1) < eps * (1#2)).
    { apply (HKi (fun j => picard_iter_cyl C j t N1)); [| lia | lia].
      intro j; apply picard_iter_cyl_gap; assumption. }
    assert (B_stage : Qabs (picard_iter_cyl C n t N1 - picard_iter_cyl C n t N2) < eps * (1#2)).
    { eapply Qle_lt_trans; [apply (picard_cross_stage_bound C Hrate n N1 N2 t Ht1 Ht2) |].
      fold A.
      pose proof (inv_Sn_antitone Ks N1 ltac:(lia)) as I1.
      pose proof (inv_Sn_antitone Ks N2 ltac:(lia)) as I2.
      assert (Hsum_le : A * (1 / inject_Z (Z.of_nat (S N1)) + 1 / inject_Z (Z.of_nat (S N2))) <=
                        (2 * A) * (1 / inject_Z (Z.of_nat (S Ks)))).
      { assert (E : (2 * A) * (1 / inject_Z (Z.of_nat (S Ks))) ==
                    A * (1 / inject_Z (Z.of_nat (S Ks)) + 1 / inject_Z (Z.of_nat (S Ks)))) by ring.
        rewrite E; apply qmult_le_compat_l; [lra | exact HA_nn]. }
      eapply Qle_lt_trans; [exact Hsum_le |].
      pose proof (inject_Z_Sn_pos Ks) as HKsq.
      assert (HKs_lt : 2 * A < inject_Z (Z.of_nat (S Ks)) * (eps * (1#2))).
      { eapply Qlt_le_trans; [exact HKs |].
        apply Qmult_le_compat_r; [apply inject_Z_of_nat_le; lia | lra]. }
      assert (Hdiv : (2 * A) * (1 / inject_Z (Z.of_nat (S Ks))) ==
                     (2 * A) / inject_Z (Z.of_nat (S Ks))) by (unfold Qdiv; ring).
      rewrite Hdiv; apply Qlt_shift_div_r; [exact HKsq | lra]. }
    assert (Htri :
      Qabs (picard_iter_cyl C m t N1 - picard_iter_cyl C n t N2) <=
      Qabs (picard_iter_cyl C m t N1 - picard_iter_cyl C n t N1) +
      Qabs (picard_iter_cyl C n t N1 - picard_iter_cyl C n t N2)).
    { setoid_replace (picard_iter_cyl C m t N1 - picard_iter_cyl C n t N2)
        with ((picard_iter_cyl C m t N1 - picard_iter_cyl C n t N1) +
              (picard_iter_cyl C n t N1 - picard_iter_cyl C n t N2)) by ring.
      apply Qabs_triangle. }
    lra. }
  split; [exact Hjoint | split].
  - intros eps Heps; destruct (Hjoint eps Heps) as [K0 HK0].
    exists K0; intros m n Hm Hn t Ht1 Ht2; unfold picard_diag.
    apply HK0; assumption.
  - intros t Ht1 Ht2; split.
    + intros eps Heps; destruct (Hjoint eps Heps) as [K0 HK0].
      exists K0; intros m n Hm Hn; unfold picard_diag; apply HK0; assumption.
    + intro k; unfold picard_diag; apply picard_iter_cyl_in_band; assumption.
Qed.


(* ===================================================================== *)
(*  PART III: VOLTERRA FIXED-POINT LAW, FTC-1 DIFFERENTIAL EQUATION      *)
(*            VERIFICATION Y'(t) = f(t, Y(t)), & VOLTERRA UNIQUENESS     *)
(* ===================================================================== *)

(** ★★ VOLTERRA INTEGRAL RESIDUAL OF THE DIAGONAL SOLUTION PROCESS:
       At stage k, picard_step_cyl(Y_k) IS picard_iter_cyl(k+1)_k, so the
       Volterra residual vanishes geometrically at rate (L * T)^k * (M * T)! *)
Theorem picard_diag_volterra_residual :
  forall (C : CauchyCylinder) (k : nat) (t : Q),
  cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
  Qabs (picard_diag C t k -
        picard_step_cyl C (fun s => picard_diag C s k) t k) <=
    Qpow (cc_L C * cc_T C) k * (cc_M C * cc_T C).
Proof.
  intros C k t Ht1 Ht2; unfold picard_diag.
  change (picard_step_cyl C (fun s => picard_iter_cyl C k s k) t k)
    with (picard_iter_cyl C (S k) t k).
  rewrite Qabs_Qminus; apply picard_iter_cyl_gap; assumption.
Qed.

(** Bidirectional increment approximation for any K-Lipschitz integrand g *)
Lemma integral_increment_lip_bound :
  forall (g : Q -> Q) (K t0 T t h : Q) (N : nat),
  0 <= T ->
  t0 <= t -> t <= t0 + T ->
  t0 <= t + h -> t + h <= t0 + T ->
  lipschitz_on g K t0 (t0 + T) ->
  Qabs ((integral_process g t0 (t + h) N - integral_process g t0 t N) - g t * h) <=
    K * h * h + (2 * K * T * T) / inject_Z (Z.of_nat (S N)).
Proof.
  intros g K t0 T t h N HT Ht1 Ht2 Hth1 Hth2 Hlip.
  destruct (Qlt_le_dec h 0) as [Hneg | Hnn].
  - pose proof (lipschitz_riemann_additivity_rate g K t0 T (t + h) t N
                  HT Hth1 ltac:(lra) Ht2 Hlip) as Badd.
    pose proof (short_interval_lip_approx g K t0 T (t + h) t t N
                  Hth1 ltac:(lra) Ht2 ltac:(lra) ltac:(lra) Hlip) as Bmean.
    assert (Hdec :
      (integral_process g t0 (t + h) N - integral_process g t0 t N) - g t * h ==
      - ((integral_process g t0 t N - integral_process g t0 (t + h) N) -
         integral_process g (t + h) t N) +
      - (integral_process g (t + h) t N - g t * (t - (t + h)))) by ring.
    rewrite (Qabs_wd _ _ Hdec).
    eapply Qle_trans; [apply Qabs_triangle |].
    rewrite !Qabs_opp.
    assert (Esq : K * (t - (t + h)) * (t - (t + h)) == K * h * h) by ring.
    rewrite Esq in Bmean; lra.
  - pose proof (lipschitz_riemann_additivity_rate g K t0 T t (t + h) N
                  HT Ht1 ltac:(lra) Hth2 Hlip) as Badd.
    pose proof (short_interval_lip_approx g K t0 T t (t + h) t N
                  Ht1 ltac:(lra) Hth2 ltac:(lra) ltac:(lra) Hlip) as Bmean.
    assert (Hdec :
      (integral_process g t0 (t + h) N - integral_process g t0 t N) - g t * h ==
      ((integral_process g t0 (t + h) N - integral_process g t0 t N) -
       integral_process g t (t + h) N) +
      (integral_process g t (t + h) N - g t * ((t + h) - t))) by ring.
    rewrite (Qabs_wd _ _ Hdec).
    eapply Qle_trans; [apply Qabs_triangle |].
    assert (Esq : K * ((t + h) - t) * ((t + h) - t) == K * h * h) by ring.
    rewrite Esq in Bmean; lra.
Qed.

Lemma qabs_div_sub : forall X G h : Q,
  0 < Qabs h -> Qabs (X / h - G) == Qabs (X - G * h) / Qabs h.
Proof.
  intros X G h Hh.
  assert (Hne : ~ h == 0).
  { intro Hz; rewrite (Qabs_wd _ _ Hz) in Hh; change (Qabs 0) with 0 in Hh; lra. }
  assert (E : X / h - G == (X - G * h) * / h) by (field; exact Hne).
  rewrite (Qabs_wd _ _ E), Qabs_Qmult, Qabs_Qinv; unfold Qdiv; reflexivity.
Qed.

Lemma qabs_sq_eq : forall h : Q, h * h == Qabs h * Qabs h.
Proof.
  intro h; rewrite <- Qabs_Qmult; symmetry; apply Qabs_pos, Qsq_nonneg.
Qed.

(** ★★ QUANTITATIVE DIFFERENCE-QUOTIENT DEFECT OF picard_diag:
       Explicit rational bound on |(Y_k(t+h) - Y_k(t))/h - f(t, Y_k(t))|! *)
Theorem picard_diag_ode_quotient_bound :
  forall (C : CauchyCylinder),
  cc_L C * cc_T C < 1 ->
  forall (k : nat) (t h : Q),
    cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
    cc_t0 C <= t + h -> t + h <= cc_t0 C + cc_T C ->
    0 < Qabs h ->
    Qabs ((picard_diag C (t + h) k - picard_diag C t k) / h -
          cc_f C t (picard_diag C t k)) <=
      Kg_star C * Qabs h +
      (2 * Qpow (cc_L C * cc_T C) k * (cc_M C * cc_T C) +
       (2 * Kg_star C * cc_T C * cc_T C) / inject_Z (Z.of_nat (S k))) / Qabs h.
Proof.
  intros C Hrate k t h Ht1 Ht2 Hth1 Hth2 Hh.
  pose proof (cc_T_pos C) as HT.
  destruct (picard_iter_uniform_t_lipschitz C Hrate k k) as [_ Hlip_gk].
  set (Gk := fun s => cc_f C s (picard_diag C s k)).
  change (lipschitz_on Gk (Kg_star C) (cc_t0 C) (cc_t0 C + cc_T C)) in Hlip_gk.
  set (Yt_th := picard_step_cyl C (fun s => picard_diag C s k) (t + h) k).
  set (Yt_t := picard_step_cyl C (fun s => picard_diag C s k) t k).
  pose proof (picard_diag_volterra_residual C k (t + h) Hth1 Hth2) as Rth.
  pose proof (picard_diag_volterra_residual C k t Ht1 Ht2) as Rt.
  fold Yt_th in Rth; fold Yt_t in Rt.
  pose proof (integral_increment_lip_bound Gk (Kg_star C) (cc_t0 C) (cc_T C)
                t h k ltac:(lra) Ht1 Ht2 Hth1 Hth2 Hlip_gk) as Binc.
  assert (EYt : Yt_th - Yt_t ==
                integral_process Gk (cc_t0 C) (t + h) k - integral_process Gk (cc_t0 C) t k)
    by (unfold Yt_th, Yt_t, picard_step_cyl, Gk; ring).
  assert (Hnum :
    Qabs ((picard_diag C (t + h) k - picard_diag C t k) -
          cc_f C t (picard_diag C t k) * h) <=
    Kg_star C * (Qabs h * Qabs h) +
    (2 * Qpow (cc_L C * cc_T C) k * (cc_M C * cc_T C) +
     (2 * Kg_star C * cc_T C * cc_T C) / inject_Z (Z.of_nat (S k)))).
  { assert (Hdec :
      (picard_diag C (t + h) k - picard_diag C t k) - cc_f C t (picard_diag C t k) * h ==
      (picard_diag C (t + h) k - Yt_th) +
      (- (picard_diag C t k - Yt_t) +
       ((integral_process Gk (cc_t0 C) (t + h) k - integral_process Gk (cc_t0 C) t k) -
        Gk t * h))).
    { rewrite <- EYt; unfold Gk; ring. }
    rewrite (Qabs_wd _ _ Hdec).
    eapply Qle_trans; [apply Qabs_triangle |].
    eapply Qle_trans; [apply Qplus_le_compat; [apply Qle_refl | apply Qabs_triangle] |].
    rewrite Qabs_opp.
    assert (Ehh : Kg_star C * h * h == Kg_star C * (Qabs h * Qabs h))
      by (rewrite <- qabs_sq_eq; ring).
    rewrite Ehh in Binc; lra. }
  rewrite (qabs_div_sub _ _ h Hh).
  set (Rrem := 2 * Qpow (cc_L C * cc_T C) k * (cc_M C * cc_T C) +
               (2 * Kg_star C * cc_T C * cc_T C) / inject_Z (Z.of_nat (S k))) in *.
  apply Qle_trans with ((Kg_star C * (Qabs h * Qabs h) + Rrem) / Qabs h).
  - unfold Qdiv; apply Qmult_le_compat_r; [exact Hnum | apply Qlt_le_weak, Qinv_lt_0_compat; exact Hh].
  - assert (E : (Kg_star C * (Qabs h * Qabs h) + Rrem) / Qabs h ==
                Kg_star C * Qabs h + Rrem / Qabs h)
      by (field; lra).
    rewrite E; apply Qle_refl.
Qed.

(** ★★ THE DIAGONAL SOLUTION PROCESS TRULY SOLVES y'(t) = f(t, y(t))!
       Directly closes the second half of Chapter 8.1 Footnote [^9] with 0 axioms,
       with delta > 0 uniform across ALL t in [t0, t0 + T]! *)
Theorem picard_diag_solves_ode :
  forall (C : CauchyCylinder),
  cc_L C * cc_T C < 1 ->
  forall eps : Q, 0 < eps ->
  exists delta : Q, 0 < delta /\
    forall t h : Q,
      cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
      cc_t0 C <= t + h -> t + h <= cc_t0 C + cc_T C ->
      0 < Qabs h -> Qabs h < delta ->
      exists K0 : nat, forall k : nat, (K0 <= k)%nat ->
        Qabs ((picard_diag C (t + h) k - picard_diag C t k) / h -
              cc_f C t (picard_diag C t k)) < eps.
Proof.
  intros C Hrate eps Heps.
  destruct (Cy_Kg_star_nonneg C Hrate) as [HCy HKg].
  pose proof (cc_T_pos C) as HT; pose proof (cc_M_nonneg C) as HM; pose proof (cc_L_pos C) as HL.
  set (delta := (eps * (1#2)) / (Kg_star C + 1)).
  assert (Hd_pos : 0 < delta)
    by (unfold delta, Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; lra]).
  exists delta; split; [exact Hd_pos |].
  intros t h Ht1 Ht2 Hth1 Hth2 Hh_pos Hh_lt.
  assert (B1 : Kg_star C * Qabs h < eps * (1#2)).
  { apply Qle_lt_trans with ((Kg_star C + 1) * Qabs h).
    - pose proof (Qabs_nonneg h); lra.
    - assert (Hmul : (Kg_star C + 1) * Qabs h < (Kg_star C + 1) * delta)
        by (apply Qmult_lt_l; lra).
      assert (Ed : (Kg_star C + 1) * delta == eps * (1#2)) by (unfold delta; field; lra).
      lra. }
  set (eta := (eps * (1#4)) * Qabs h).
  assert (Heta_pos : 0 < eta) by (unfold eta; apply Qmult_lt_0_compat; lra).
  assert (HLT : 0 <= cc_L C * cc_T C) by (apply Qmult_le_0_compat; lra).
  assert (HMT : 0 <= cc_M C * cc_T C) by (apply Qmult_le_0_compat; lra).
  assert (Ht1_pos : 0 < eta / (2 * cc_M C * cc_T C + 1)).
  { unfold Qdiv; apply Qmult_lt_0_compat; [exact Heta_pos | apply Qinv_lt_0_compat; lra]. }
  destruct (Qpow_limit_zero (cc_L C * cc_T C) HLT Hrate _ Ht1_pos) as [K1 HK1].
  destruct (ladder_archimedean (2 * Kg_star C * cc_T C * cc_T C) eta Heta_pos) as [K2 HK2].
  exists (Nat.max K1 K2); intros k Hk.
  eapply Qle_lt_trans;
    [apply (picard_diag_ode_quotient_bound C Hrate k t h Ht1 Ht2 Hth1 Hth2 Hh_pos) |].
  assert (R1 : 2 * Qpow (cc_L C * cc_T C) k * (cc_M C * cc_T C) < eta).
  { pose proof (HK1 k ltac:(lia)) as Hpk.
    pose proof (SeriesConvergence.Qpow_nonneg (cc_L C * cc_T C) k HLT) as Hp0.
    assert (Hm1 : Qpow (cc_L C * cc_T C) k * (2 * cc_M C * cc_T C) <=
                  Qpow (cc_L C * cc_T C) k * (2 * cc_M C * cc_T C + 1))
      by (apply qmult_le_compat_l; lra).
    assert (Hm2 : Qpow (cc_L C * cc_T C) k * (2 * cc_M C * cc_T C + 1) <
                  (eta / (2 * cc_M C * cc_T C + 1)) * (2 * cc_M C * cc_T C + 1))
      by (apply Qmult_lt_compat_r; [lra | exact Hpk]).
    assert (E : (eta / (2 * cc_M C * cc_T C + 1)) * (2 * cc_M C * cc_T C + 1) == eta)
      by (field; lra).
    assert (E2 : 2 * Qpow (cc_L C * cc_T C) k * (cc_M C * cc_T C) ==
                 Qpow (cc_L C * cc_T C) k * (2 * cc_M C * cc_T C)) by ring.
    lra. }
  assert (R2 : (2 * Kg_star C * cc_T C * cc_T C) / inject_Z (Z.of_nat (S k)) < eta).
  { pose proof (inject_Z_Sn_pos k) as HSk.
    apply Qlt_shift_div_r; [exact HSk |].
    eapply Qlt_le_trans; [exact HK2 |].
    rewrite (Qmult_comm eta _); apply Qmult_le_compat_r;
      [apply inject_Z_of_nat_le; lia | lra]. }
  assert (Rdiv :
    (2 * Qpow (cc_L C * cc_T C) k * (cc_M C * cc_T C) +
     (2 * Kg_star C * cc_T C * cc_T C) / inject_Z (Z.of_nat (S k))) / Qabs h < eps * (1#2)).
  { apply Qlt_shift_div_r; [exact Hh_pos |].
    assert (E : (eps * (1#2)) * Qabs h == 2 * eta) by (unfold eta; ring).
    lra. }
  lra.
Qed.

(** ★★ CONSTRUCTIVE VOLTERRA PROCESS UNIQUENESS ON THE CYLINDER (2b-BOOTSTRAP):
       Any two cylinder-valued process families U, V with uniformly vanishing
       Volterra residuals are process-equivalent (U t ~~ V t) on [t0, t0 + T] —
       without computing any supremum over infinitely many rationals! *)
Theorem volterra_process_unique :
  forall (C : CauchyCylinder) (U V : Q -> RealProcess),
  cc_L C * cc_T C < 1 ->
  (forall k, in_cyl_band C (fun t => U t k)) ->
  (forall k, in_cyl_band C (fun t => V t k)) ->
  (forall eps, 0 < eps ->
     exists KU : nat, forall k, (KU <= k)%nat ->
       forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
         Qabs (U t k - picard_step_cyl C (fun s => U s k) t k) <= eps) ->
  (forall eps, 0 < eps ->
     exists KV : nat, forall k, (KV <= k)%nat ->
       forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
         Qabs (V t k - picard_step_cyl C (fun s => V s k) t k) <= eps) ->
  forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
    U t ~~ V t.
Proof.
  intros C U V Hrate HUb HVb HUres HVres t Ht1 Ht2 eps Heps.
  pose proof (cc_T_pos C) as HT; pose proof (cc_b_pos C) as Hb; pose proof (cc_L_pos C) as HL.
  set (r := cc_L C * cc_T C).
  assert (Hr0 : 0 <= r) by (unfold r; apply Qmult_le_0_compat; lra).
  assert (Hr1 : r < 1) by (unfold r; exact Hrate).
  (* Step 1: 2b-bootstrapped m-step contraction bound at fixed stage k *)
  assert (Hboot : forall (k : nat) (eta : Q),
    0 <= eta ->
    (forall s, cc_t0 C <= s -> s <= cc_t0 C + cc_T C ->
       Qabs (U s k - picard_step_cyl C (fun tau => U tau k) s k) <= eta) ->
    (forall s, cc_t0 C <= s -> s <= cc_t0 C + cc_T C ->
       Qabs (V s k - picard_step_cyl C (fun tau => V tau k) s k) <= eta) ->
    forall (m : nat) (s : Q),
      cc_t0 C <= s -> s <= cc_t0 C + cc_T C ->
      Qabs (U s k - V s k) <= Qpow r m * (2 * cc_b C) + (2 * eta) / (1 - r)).
  { intros k eta Heta HUr HVr m.
    assert (H2eta_nn : 0 <= (2 * eta) / (1 - r))
      by (unfold Qdiv; apply Qmult_le_0_compat; [lra | apply Qlt_le_weak, Qinv_lt_0_compat; clearbody r; lra]).
    induction m as [|m IH]; intros s Hs1 Hs2.
    - cbn [Qpow]; rewrite Qmult_1_l.
      pose proof (HUb k s Hs1 Hs2) as B1; pose proof (HVb k s Hs1 Hs2) as B2.
      cbn beta in B1, B2.
      assert (Htri : Qabs (U s k - V s k) <= Qabs (U s k - cc_y0 C) + Qabs (V s k - cc_y0 C)).
      { setoid_replace (U s k - V s k) with ((U s k - cc_y0 C) + - (V s k - cc_y0 C)) by ring.
        eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
      set (q0 := (2 * eta) / (1 - r)) in *; clearbody q0; lra.
    - set (Dm := Qpow r m * (2 * cc_b C) + (2 * eta) / (1 - r)).
      assert (HDm : 0 <= Dm).
      { unfold Dm; pose proof (SeriesConvergence.Qpow_nonneg r m Hr0).
        assert (0 <= Qpow r m * (2 * cc_b C)) by (apply Qmult_le_0_compat; lra).
        set (q0 := (2 * eta) / (1 - r)) in *; clearbody q0; lra. }
      pose proof (picard_step_cyl_contraction C (fun tau => U tau k) (fun tau => V tau k)
                    Dm s k (HUb k) (HVb k) Hs1 Hs2 HDm
                    (fun tau H1 H2 => IH tau H1 ltac:(lra))) as Hcon.
      pose proof (HUr s Hs1 Hs2) as Ru; pose proof (HVr s Hs1 Hs2) as Rv.
      assert (Htri :
        Qabs (U s k - V s k) <=
        Qabs (U s k - picard_step_cyl C (fun tau => U tau k) s k) +
        (Qabs (picard_step_cyl C (fun tau => U tau k) s k -
               picard_step_cyl C (fun tau => V tau k) s k) +
         Qabs (V s k - picard_step_cyl C (fun tau => V tau k) s k))).
      { setoid_replace (U s k - V s k)
          with ((U s k - picard_step_cyl C (fun tau => U tau k) s k) +
                ((picard_step_cyl C (fun tau => U tau k) s k -
                  picard_step_cyl C (fun tau => V tau k) s k) +
                 - (V s k - picard_step_cyl C (fun tau => V tau k) s k))) by ring.
        eapply Qle_trans; [apply Qabs_triangle |].
        apply Qplus_le_compat; [lra |].
        eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
      assert (Hcon_r : (cc_L C * (s - cc_t0 C)) * Dm <= r * Dm)
        by (apply Qmult_le_compat_r; [unfold r; apply qmult_le_compat_l; lra | exact HDm]).
      cbn [Qpow].
      assert (Ealg : 2 * eta + r * Dm == r * Qpow r m * (2 * cc_b C) + (2 * eta) / (1 - r))
        by (unfold Dm; clearbody r; field; lra).
      eapply Qle_trans; [exact Htri |].
      apply Qle_trans with (2 * eta + r * Dm); [lra | rewrite Ealg; apply Qle_refl]. }
  (* Step 2: Choose m large, then choose stage K0 *)
  assert (Hpow_tgt : 0 < (eps * (1#2)) / (2 * cc_b C + 1))
    by (unfold Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; lra]).
  destruct (Qpow_limit_zero r Hr0 Hr1 _ Hpow_tgt) as [m Hm].
  pose proof (Hm m ltac:(lia)) as Hpm.
  assert (B_m : Qpow r m * (2 * cc_b C) < eps * (1#2)).
  { pose proof (SeriesConvergence.Qpow_nonneg r m Hr0).
    assert (Qpow r m * (2 * cc_b C) <= Qpow r m * (2 * cc_b C + 1))
      by (apply qmult_le_compat_l; lra).
    assert (Qpow r m * (2 * cc_b C + 1) < ((eps * (1#2)) / (2 * cc_b C + 1)) * (2 * cc_b C + 1))
      by (apply Qmult_lt_compat_r; [lra | exact Hpm]).
    assert (((eps * (1#2)) / (2 * cc_b C + 1)) * (2 * cc_b C + 1) == eps * (1#2)) by (field; lra).
    lra. }
  set (eta := (eps * (1#4)) * (1 - r)).
  assert (Heta_pos : 0 < eta) by (unfold eta; apply Qmult_lt_0_compat; clearbody r; lra).
  destruct (HUres eta Heta_pos) as [KU HKU].
  destruct (HVres eta Heta_pos) as [KV HKV].
  exists (Nat.max KU KV); intros k Hk.
  eapply Qle_lt_trans;
    [apply (Hboot k eta ltac:(lra) (HKU k ltac:(lia)) (HKV k ltac:(lia)) m t Ht1 Ht2) |].
  assert (Eeta : (2 * eta) / (1 - r) == eps * (1#2))
    by (unfold eta; clearbody r; field; lra).
  rewrite Eeta; lra.
Qed.

(* ===================================================================== *)
(*  PART IV: NON-AUTONOMOUS LOCAL-CYLINDER EULER POLYGONS, EQUIVALENCE   *)
(*           Euler ~~ Picard, AND BENCHMARK SHOWCASES (y'=y & RICCATI)   *)
(* ===================================================================== *)

Fixpoint euler_cyl (C : CauchyCylinder) (d : Q) (k : nat) : Q :=
  match k with
  | O => cc_y0 C
  | S m =>
      let ym := euler_cyl C d m in
      ym + d * cc_f C (cc_t0 C + inject_Z (Z.of_nat m) * d) ym
  end.

(** ★★ LOCAL CYLINDER INVARIANCE OF NON-AUTONOMOUS EULER POLYGONS:
       Whenever k * d <= T (and M * T <= b), euler_cyl stays inside [y0-b, y0+b]
       without ANY global bound on f! *)
Theorem euler_cyl_in_band :
  forall (C : CauchyCylinder) (d : Q) (k : nat),
  0 <= d -> inject_Z (Z.of_nat k) * d <= cc_T C ->
  Qabs (euler_cyl C d k - cc_y0 C) <= inject_Z (Z.of_nat k) * d * cc_M C /\
  Qabs (euler_cyl C d k - cc_y0 C) <= cc_b C.
Proof.
  intros C d k Hd Hkd.
  pose proof (cc_M_nonneg C) as HM; pose proof (cc_cone_fit C) as Hcone.
  assert (H1 : Qabs (euler_cyl C d k - cc_y0 C) <= inject_Z (Z.of_nat k) * d * cc_M C).
  { induction k as [|m IH].
    - cbn [euler_cyl]; change (inject_Z (Z.of_nat 0)) with 0.
      setoid_replace (cc_y0 C - cc_y0 C) with 0 by ring; change (Qabs 0) with 0; lra.
    - cbn [euler_cyl]; cbv zeta.
      pose proof (inj_S m) as HSm; pose proof (inject_Z_of_nat_nonneg m) as Hm0.
      assert (Hmd_le : inject_Z (Z.of_nat m) * d <= inject_Z (Z.of_nat (S m)) * d)
        by (apply Qmult_le_compat_r; [apply inject_Z_of_nat_le; lia | exact Hd]).
      assert (Hmd_T : inject_Z (Z.of_nat m) * d <= cc_T C) by lra.
      specialize (IH Hmd_T).
      assert (Hym_b : Qabs (euler_cyl C d m - cc_y0 C) <= cc_b C).
      { eapply Qle_trans; [exact IH |].
        eapply Qle_trans; [apply Qmult_le_compat_r; [exact Hmd_T | exact HM] | lra]. }
      assert (Ht_in1 : cc_t0 C <= cc_t0 C + inject_Z (Z.of_nat m) * d)
        by (assert (0 <= inject_Z (Z.of_nat m) * d) by (apply Qmult_le_0_compat; lra); lra).
      assert (Ht_in2 : cc_t0 C + inject_Z (Z.of_nat m) * d <= cc_t0 C + cc_T C) by lra.
      pose proof (cc_local_bound C _ (euler_cyl C d m) Ht_in1 Ht_in2 Hym_b) as Hfb.
      assert (Htri :
        Qabs ((euler_cyl C d m + d * cc_f C (cc_t0 C + inject_Z (Z.of_nat m) * d) (euler_cyl C d m)) - cc_y0 C) <=
        Qabs (euler_cyl C d m - cc_y0 C) +
        Qabs (d * cc_f C (cc_t0 C + inject_Z (Z.of_nat m) * d) (euler_cyl C d m))).
      { setoid_replace
          ((euler_cyl C d m + d * cc_f C (cc_t0 C + inject_Z (Z.of_nat m) * d) (euler_cyl C d m)) - cc_y0 C)
        with ((euler_cyl C d m - cc_y0 C) +
              d * cc_f C (cc_t0 C + inject_Z (Z.of_nat m) * d) (euler_cyl C d m)) by ring.
        apply Qabs_triangle. }
      rewrite Qabs_Qmult, (Qabs_pos d Hd) in Htri.
      assert (HdM : d * Qabs (cc_f C (cc_t0 C + inject_Z (Z.of_nat m) * d) (euler_cyl C d m)) <= d * cc_M C)
        by (apply qmult_le_compat_l; [exact Hfb | exact Hd]).
      assert (E : inject_Z (Z.of_nat (S m)) * d * cc_M C ==
                  inject_Z (Z.of_nat m) * d * cc_M C + d * cc_M C)
        by (rewrite HSm; ring).
      lra. }
  split; [exact H1 |].
  eapply Qle_trans; [exact H1 |].
  eapply Qle_trans; [apply Qmult_le_compat_r; [exact Hkd | exact HM] | lra].
Qed.

Lemma euler_cyl_step_wd :
  forall (C : CauchyCylinder) (d1 d2 : Q) (k : nat),
  0 <= d1 -> inject_Z (Z.of_nat k) * d1 <= cc_T C ->
  d1 == d2 -> euler_cyl C d1 k == euler_cyl C d2 k.
Proof.
  intros C d1 d2 k Hd1 Hkd Ed; induction k as [|m IH]; [reflexivity |].
  assert (Hm_le : inject_Z (Z.of_nat m) * d1 <= cc_T C).
  { eapply Qle_trans; [| exact Hkd].
    apply Qmult_le_compat_r; [apply inject_Z_of_nat_le; lia | exact Hd1]. }
  assert (Hd2 : 0 <= d2) by lra.
  assert (Hm_le2 : inject_Z (Z.of_nat m) * d2 <= cc_T C)
    by (setoid_replace d2 with d1 by (symmetry; exact Ed); exact Hm_le).
  destruct (euler_cyl_in_band C d1 m Hd1 Hm_le) as [_ B1].
  destruct (euler_cyl_in_band C d2 m Hd2 Hm_le2) as [_ B2].
  pose proof (IH Hm_le) as Eym.
  cbn [euler_cyl]; cbv zeta.
  apply Qplus_comp; [exact Eym |].
  apply Qmult_comp; [exact Ed |].
  pose proof (inject_Z_of_nat_nonneg m) as Hm0.
  assert (0 <= inject_Z (Z.of_nat m) * d1) by (apply Qmult_le_0_compat; lra).
  assert (0 <= inject_Z (Z.of_nat m) * d2) by (apply Qmult_le_0_compat; lra).
  apply cc_f_wd_in_cyl;
    [lra | lra | lra | lra | exact B1 | exact B2 | rewrite Ed; reflexivity | exact Eym].
Qed.

(** Non-autonomous step-halving defect constant Ke = Kt + L * M *)
Definition K_eul (C : CauchyCylinder) : Q :=
  cc_Kt C + cc_L C * cc_M C.

Lemma K_eul_nonneg : forall C : CauchyCylinder, 0 <= K_eul C.
Proof.
  intro C; unfold K_eul.
  pose proof (cc_Kt_nonneg C); pose proof (cc_L_pos C); pose proof (cc_M_nonneg C).
  assert (0 <= cc_L C * cc_M C) by (apply Qmult_le_0_compat; lra); lra.
Qed.

Fixpoint eul_refine_bound (L Ke d : Q) (k : nat) : Q :=
  match k with
  | O => 0
  | S m => (1 + 2 * L * d) * eul_refine_bound L Ke d m + Ke * d * d
  end.

Lemma euler_cyl_refine_step :
  forall (C : CauchyCylinder) (d t a b0 : Q),
  0 <= d ->
  cc_t0 C <= t -> t + 2 * d <= cc_t0 C + cc_T C ->
  Qabs (a - cc_y0 C) <= cc_b C ->
  Qabs (b0 - cc_y0 C) <= cc_b C ->
  Qabs ((b0 + d * cc_f C t b0) - cc_y0 C) <= cc_b C ->
  Qabs ((a + (2 * d) * cc_f C t a) -
        ((b0 + d * cc_f C t b0) + d * cc_f C (t + d) (b0 + d * cc_f C t b0))) <=
    (1 + 2 * cc_L C * d) * Qabs (a - b0) + K_eul C * d * d.
Proof.
  intros C d t a b0 Hd Ht1 Ht2 Ha Hb0 Hb1.
  pose proof (cc_L_pos C) as HL; pose proof (cc_Kt_nonneg C) as HKt; pose proof (cc_M_nonneg C) as HM.
  set (b1 := b0 + d * cc_f C t b0) in *.
  pose proof (cc_local_bound C t b0 Ht1 ltac:(lra) Hb0) as Hfb0.
  assert (Hlip1 : Qabs (cc_f C t a - cc_f C t b0) <= cc_L C * Qabs (a - b0)).
  { pose proof (cc_local_lip C t t a b0 Ht1 ltac:(lra) Ht1 ltac:(lra) Ha Hb0) as Hl.
    setoid_replace (t - t) with 0 in Hl by ring; change (Qabs 0) with 0 in Hl; lra. }
  assert (Hab1 : Qabs (a - b1) <= Qabs (a - b0) + d * cc_M C).
  { unfold b1; setoid_replace (a - (b0 + d * cc_f C t b0))
      with ((a - b0) + - (d * cc_f C t b0)) by ring.
    eapply Qle_trans; [apply Qabs_triangle |].
    rewrite Qabs_opp, Qabs_Qmult, (Qabs_pos d Hd).
    assert (d * Qabs (cc_f C t b0) <= d * cc_M C) by (apply qmult_le_compat_l; lra); lra. }
  assert (Hlip2 : Qabs (cc_f C t a - cc_f C (t + d) b1) <=
                  cc_Kt C * d + cc_L C * (Qabs (a - b0) + d * cc_M C)).
  { eapply Qle_trans; [apply (cc_local_lip C t (t + d) a b1 Ht1 ltac:(lra) ltac:(lra) ltac:(lra) Ha Hb1) |].
    setoid_replace (t - (t + d)) with (- d) by ring.
    rewrite Qabs_opp, (Qabs_pos d Hd).
    assert (cc_L C * Qabs (a - b1) <= cc_L C * (Qabs (a - b0) + d * cc_M C))
      by (apply qmult_le_compat_l; lra); lra. }
  assert (Hdec :
    (a + (2 * d) * cc_f C t a) - (b1 + d * cc_f C (t + d) b1) ==
    (a - b0) + (d * (cc_f C t a - cc_f C t b0) + d * (cc_f C t a - cc_f C (t + d) b1)))
    by (unfold b1; ring).
  rewrite (Qabs_wd _ _ Hdec).
  eapply Qle_trans; [apply Qabs_triangle |].
  eapply Qle_trans; [apply Qplus_le_compat; [apply Qle_refl | apply Qabs_triangle] |].
  rewrite !Qabs_Qmult, (Qabs_pos d Hd).
  assert (P1 : d * Qabs (cc_f C t a - cc_f C t b0) <= d * (cc_L C * Qabs (a - b0)))
    by (apply qmult_le_compat_l; lra).
  assert (P2 : d * Qabs (cc_f C t a - cc_f C (t + d) b1) <=
               d * (cc_Kt C * d + cc_L C * (Qabs (a - b0) + d * cc_M C)))
    by (apply qmult_le_compat_l; lra).
  unfold K_eul; lra.
Qed.

Theorem euler_cyl_refine_bound :
  forall (C : CauchyCylinder) (d : Q) (k : nat),
  0 <= d -> inject_Z (Z.of_nat (2 * k)) * d <= cc_T C ->
  Qabs (euler_cyl C (2 * d) k - euler_cyl C d (2 * k)) <=
    eul_refine_bound (cc_L C) (K_eul C) d k.
Proof.
  intros C d k Hd; induction k as [|m IH]; intro Hkd.
  - cbn [Nat.mul euler_cyl eul_refine_bound].
    setoid_replace (cc_y0 C - cc_y0 C) with 0 by ring; change (Qabs 0) with 0; lra.
  - assert (Hm_le : inject_Z (Z.of_nat (2 * m)) * d <= cc_T C).
    { eapply Qle_trans; [| exact Hkd].
      apply Qmult_le_compat_r; [apply inject_Z_of_nat_le; lia | exact Hd]. }
    specialize (IH Hm_le).
    replace (2 * S m)%nat with (S (S (2 * m))) in * by lia.
    assert (Hc_m : inject_Z (Z.of_nat m) * (2 * d) <= cc_T C).
    { assert (E : inject_Z (Z.of_nat m) * (2 * d) == inject_Z (Z.of_nat (2 * m)) * d)
        by (rewrite inject_Z_of_nat_mul; change (inject_Z (Z.of_nat 2)) with 2; ring).
      lra. }
    assert (Hf_2m : inject_Z (Z.of_nat (2 * m)) * d <= cc_T C) by exact Hm_le.
    assert (Hf_S2m : inject_Z (Z.of_nat (S (2 * m))) * d <= cc_T C).
    { eapply Qle_trans; [| exact Hkd].
      apply Qmult_le_compat_r; [apply inject_Z_of_nat_le; lia | exact Hd]. }
    destruct (euler_cyl_in_band C (2 * d) m ltac:(lra) Hc_m) as [_ Ba].
    destruct (euler_cyl_in_band C d (2 * m) Hd Hf_2m) as [_ Bb0].
    destruct (euler_cyl_in_band C d (S (2 * m)) Hd Hf_S2m) as [_ Bb1].
    cbn [euler_cyl eul_refine_bound] in *.
    cbv zeta in *.
    set (t := cc_t0 C + inject_Z (Z.of_nat (2 * m)) * d).
    assert (Et_coarse : cc_t0 C + inject_Z (Z.of_nat m) * (2 * d) == t)
      by (unfold t; rewrite inject_Z_of_nat_mul; change (inject_Z (Z.of_nat 2)) with 2; ring).
    assert (Et_fine1 : cc_t0 C + inject_Z (Z.of_nat (S (2 * m))) * d == t + d)
      by (unfold t; rewrite (inj_S (2 * m)); ring).
    pose proof (inject_Z_of_nat_nonneg (2 * m)) as H2m0.
    assert (Ht1 : cc_t0 C <= t)
      by (unfold t; assert (0 <= inject_Z (Z.of_nat (2 * m)) * d) by (apply Qmult_le_0_compat; lra); lra).
    assert (Ht2 : t + 2 * d <= cc_t0 C + cc_T C).
    { unfold t; assert (E : inject_Z (Z.of_nat (S (S (2 * m)))) * d ==
                            inject_Z (Z.of_nat (2 * m)) * d + 2 * d)
        by (rewrite !inj_S; ring).
      lra. }
    assert (Eca : cc_f C (cc_t0 C + inject_Z (Z.of_nat m) * (2 * d)) (euler_cyl C (2 * d) m) ==
                  cc_f C t (euler_cyl C (2 * d) m)).
    { apply cc_f_wd_in_cyl;
        [lra | lra | exact Ht1 | lra | exact Ba | exact Ba | exact Et_coarse | reflexivity]. }
    assert (Efb1 : cc_f C (cc_t0 C + inject_Z (Z.of_nat (S (2 * m))) * d)
                     (euler_cyl C d (2 * m) + d * cc_f C t (euler_cyl C d (2 * m))) ==
                   cc_f C (t + d)
                     (euler_cyl C d (2 * m) + d * cc_f C t (euler_cyl C d (2 * m)))).
    { fold t in Bb1; apply cc_f_wd_in_cyl;
        [lra | lra | lra | lra | exact Bb1 | exact Bb1 | exact Et_fine1 | reflexivity]. }
    fold t in Bb1; fold t.
    assert (Ediff :
      (euler_cyl C (2 * d) m + 2 * d * cc_f C (cc_t0 C + inject_Z (Z.of_nat m) * (2 * d)) (euler_cyl C (2 * d) m)) -
      (euler_cyl C d (2 * m) + d * cc_f C t (euler_cyl C d (2 * m)) +
       d * cc_f C (cc_t0 C + inject_Z (Z.of_nat (S (2 * m))) * d)
             (euler_cyl C d (2 * m) + d * cc_f C t (euler_cyl C d (2 * m)))) ==
      (euler_cyl C (2 * d) m + (2 * d) * cc_f C t (euler_cyl C (2 * d) m)) -
      ((euler_cyl C d (2 * m) + d * cc_f C t (euler_cyl C d (2 * m))) +
       d * cc_f C (t + d) (euler_cyl C d (2 * m) + d * cc_f C t (euler_cyl C d (2 * m)))))
      by (rewrite Eca, Efb1; ring).
    rewrite (Qabs_wd _ _ Ediff).
    eapply Qle_trans; [apply (euler_cyl_refine_step C d t _ _ Hd Ht1 Ht2 Ba Bb0 Bb1) |].
    pose proof (cc_L_pos C) as HL.
    assert (0 <= 1 + 2 * cc_L C * d) by (assert (0 <= cc_L C * d) by (apply Qmult_le_0_compat; lra); lra).
    assert ((1 + 2 * cc_L C * d) * Qabs (euler_cyl C (2 * d) m - euler_cyl C d (2 * m)) <=
            (1 + 2 * cc_L C * d) * eul_refine_bound (cc_L C) (K_eul C) d m)
      by (apply qmult_le_compat_l; assumption).
    lra.
Qed.

Lemma qpow_ge_1_local : forall (b : Q) (n : nat), 1 <= b -> 1 <= qpow b n.
Proof.
  intros b n Hb; induction n as [|n IH]; cbn [qpow]; [lra |].
  apply Qle_trans with (1 * qpow b n); [lra | apply Qmult_le_compat_r; lra].
Qed.

Lemma eul_refine_bound_le : forall (L Ke d : Q) (k : nat),
  0 <= L -> 0 <= Ke -> 0 <= d ->
  eul_refine_bound L Ke d k <=
    inject_Z (Z.of_nat k) * (Ke * d * d) * qpow (1 + 2 * L * d) k.
Proof.
  intros L Ke d k HL HKe Hd.
  assert (Hc : 0 <= Ke * d * d)
    by (apply Qmult_le_0_compat; [apply Qmult_le_0_compat; assumption | exact Hd]).
  assert (Hq1 : 1 <= 1 + 2 * L * d)
    by (assert (0 <= L * d) by (apply Qmult_le_0_compat; assumption); lra).
  induction k as [|m IH].
  - cbn [eul_refine_bound qpow]; change (inject_Z (Z.of_nat 0)) with 0; lra.
  - cbn [eul_refine_bound qpow]; rewrite (inj_S m).
    pose proof (inject_Z_of_nat_nonneg m) as Hm0.
    pose proof (qpow_ge_1_local (1 + 2 * L * d) m Hq1) as HP1.
    set (q := 1 + 2 * L * d) in *; set (c := Ke * d * d) in *; set (P := qpow q m) in *.
    assert (H1 : q * eul_refine_bound L Ke d m <= q * (inject_Z (Z.of_nat m) * c * P))
      by (apply qmult_le_compat_l; [exact IH | lra]).
    assert (HqP : 1 <= q * P)
      by (apply Qle_trans with (1 * P); [lra | apply Qmult_le_compat_r; lra]).
    assert (H2 : c * 1 <= c * (q * P)) by (apply qmult_le_compat_l; assumption).
    assert (E : (inject_Z (Z.of_nat m) + 1) * c * (q * P) ==
                q * (inject_Z (Z.of_nat m) * c * P) + c * (q * P)) by ring.
    rewrite E; lra.
Qed.

(** Non-autonomous dyadic Euler polygon at elapsed time tau in [0, T] *)
Definition euler_cyl_dyadic (C : CauchyCylinder) (tau : Q) (j : nat) : Q :=
  euler_cyl C (tau * qpow (1 # 2) j) (2 ^ j).

Lemma pow2_half_local : forall j : nat,
  inject_Z (Z.of_nat (2 ^ j)) * qpow (1 # 2) j == 1.
Proof.
  induction j as [|j IH]; [vm_compute; reflexivity |].
  cbn [qpow]; rewrite Nat.pow_succ_r', Nat2Z.inj_mul, inject_Z_mult.
  change (inject_Z (Z.of_nat 2)) with 2.
  assert (E : 2 * inject_Z (Z.of_nat (2 ^ j)) * ((1 # 2) * qpow (1 # 2) j) ==
              inject_Z (Z.of_nat (2 ^ j)) * qpow (1 # 2) j) by ring.
  rewrite E; exact IH.
Qed.

Lemma half_pow_pos_local : forall j : nat, 0 < qpow (1 # 2) j.
Proof. intro j; apply qpow_pos; lra. Qed.

Lemma half_pow_antitone_local : forall n m : nat,
  (n <= m)%nat -> qpow (1 # 2) m <= qpow (1 # 2) n.
Proof.
  intros n m H; induction H as [|m H IH]; [lra |].
  cbn [qpow]; pose proof (half_pow_pos_local m); lra.
Qed.

(** ★★ NON-AUTONOMOUS LOCAL-CYLINDER EULER CONVERGENCE (CLOSING CH. 8.3 FOOTNOTE [^10]!):
       No autonomous restriction, no global boundedness |g| <= M, and NO L * T < 1
       restriction: holds for EVERY 0 <= tau <= T inside the cylinder! *)
Theorem euler_cyl_dyadic_is_Cauchy :
  forall (C : CauchyCylinder) (tau : Q),
  0 <= tau -> tau <= cc_T C ->
  is_Cauchy (euler_cyl_dyadic C tau).
Proof.
  intros C tau Htau0 HtauT eps Heps.
  pose proof (cc_L_pos C) as HL; pose proof (K_eul_nonneg C) as HKe.
  assert (Hs : 0 <= cc_L C * tau) by (apply Qmult_le_0_compat; lra).
  destruct (ladder_archimedean (cc_L C * tau) 1 ltac:(lra)) as [K0 HK0].
  assert (Hk0 : cc_L C * tau < inject_Z (Z.of_nat (S K0))) by (rewrite inj_S; lra).
  set (Bcap := 1 / qpow (1 - (cc_L C * tau) / inject_Z (Z.of_nat (S K0))) (S K0)).
  assert (HBcap_ge1 : 1 <= Bcap).
  { unfold Bcap.
    pose proof (expt_bounded (cc_L C * tau) 0 K0 Hs Hk0) as H1.
    pose proof (expt_lower (cc_L C * tau) 0 Hs) as H2; lra. }
  set (Kconst := (K_eul C * tau * tau * (1 # 4)) * Bcap).
  assert (HKc_nn : 0 <= Kconst).
  { unfold Kconst; apply Qmult_le_0_compat; [| lra].
    apply Qmult_le_0_compat; [| lra].
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
  (* Step-to-step bound: |E_j - E_{j+1}| <= Kconst * (1/2)^j *)
  assert (Hstep_j : forall j : nat,
    Qabs (euler_cyl_dyadic C tau j - euler_cyl_dyadic C tau (S j)) <=
      Kconst * qpow (1 # 2) j).
  { intro j; unfold euler_cyl_dyadic.
    set (d := tau * qpow (1 # 2) (S j)).
    pose proof (half_pow_pos_local (S j)) as HpS.
    assert (Hd : 0 <= d) by (unfold d; apply Qmult_le_0_compat; lra).
    assert (Hlen : inject_Z (Z.of_nat (2 * 2 ^ j)) * d <= cc_T C).
    { replace (2 * 2 ^ j)%nat with (2 ^ (S j))%nat by (cbn [Nat.pow]; lia).
      unfold d.
      assert (E : inject_Z (Z.of_nat (2 ^ S j)) * (tau * qpow (1 # 2) (S j)) ==
                  tau * (inject_Z (Z.of_nat (2 ^ S j)) * qpow (1 # 2) (S j))) by ring.
      rewrite E, (pow2_half_local (S j)); lra. }
    assert (Ecoarse : euler_cyl C (tau * qpow (1 # 2) j) (2 ^ j) ==
                      euler_cyl C (2 * d) (2 ^ j)).
    { apply euler_cyl_step_wd.
      - apply Qmult_le_0_compat; [lra | apply Qlt_le_weak, half_pow_pos_local].
      - assert (E : inject_Z (Z.of_nat (2 ^ j)) * (tau * qpow (1 # 2) j) ==
                    tau * (inject_Z (Z.of_nat (2 ^ j)) * qpow (1 # 2) j)) by ring.
        rewrite E, (pow2_half_local j); lra.
      - unfold d; cbn [qpow]; ring. }
    rewrite Ecoarse, Nat.pow_succ_r'.
    eapply Qle_trans; [apply (euler_cyl_refine_bound C d (2 ^ j) Hd Hlen) |].
    eapply Qle_trans; [apply (eul_refine_bound_le (cc_L C) (K_eul C) d (2 ^ j) ltac:(lra) HKe Hd) |].
    (* Bound qpow (1 + 2 L d) (2^j) <= Bcap *)
    assert (Hpos_2j : (0 < 2 ^ j)%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    assert (Hpow_cap : qpow (1 + 2 * cc_L C * d) (2 ^ j) <= Bcap).
    { remember (2 ^ j)%nat as m eqn:Em in *.
      destruct m as [|m']; [lia |].
      pose proof (inj_pos (S m') ltac:(lia)) as Hdm.
      pose proof (pow2_half_local j) as Hpj; rewrite <- Em in Hpj.
      assert (Ehp : qpow (1 # 2) j == 1 / inject_Z (Z.of_nat (S m'))).
      { assert (X : qpow (1 # 2) j ==
                    (inject_Z (Z.of_nat (S m')) * qpow (1 # 2) j) / inject_Z (Z.of_nat (S m')))
          by (field; lra).
        rewrite Hpj in X; exact X. }
      assert (Ebase : 1 + 2 * cc_L C * d ==
                      1 + (cc_L C * tau) / inject_Z (Z.of_nat (S m'))).
      { unfold d; cbn [qpow]; rewrite Ehp; field; lra. }
      rewrite (qpow_wd _ _ (S m') Ebase); unfold Bcap.
      exact (expt_bounded (cc_L C * tau) m' K0 Hs Hk0). }
    assert (Hc0 : 0 <= inject_Z (Z.of_nat (2 ^ j)) * (K_eul C * d * d)).
    { apply Qmult_le_0_compat; [apply inject_Z_of_nat_nonneg |].
      apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
    eapply Qle_trans; [apply qmult_le_compat_l; [exact Hpow_cap | exact Hc0] |].
    assert (Ealg :
      inject_Z (Z.of_nat (2 ^ j)) * (K_eul C * d * d) * Bcap ==
      Kconst * qpow (1 # 2) j * (inject_Z (Z.of_nat (2 ^ j)) * qpow (1 # 2) j)).
    { unfold d, Kconst; cbn [qpow]; ring. }
    rewrite Ealg, (pow2_half_local j); lra. }
  (* Telescope for n <= m: |E_m - E_n| <= 2 * Kconst * (1/2^n - 1/2^m) *)
  assert (Htel : forall n m : nat, (n <= m)%nat ->
    Qabs (euler_cyl_dyadic C tau m - euler_cyl_dyadic C tau n) <=
      2 * Kconst * (qpow (1 # 2) n - qpow (1 # 2) m)).
  { intros n m; induction m as [|m IH]; intro Hnm.
    - assert (n = 0%nat) by lia; subst n.
      setoid_replace (euler_cyl_dyadic C tau 0 - euler_cyl_dyadic C tau 0) with 0 by ring.
      setoid_replace (2 * Kconst * (qpow (1 # 2) 0 - qpow (1 # 2) 0)) with 0 by ring.
      change (Qabs 0) with 0; lra.
    - destruct (Nat.eq_dec n (S m)) as [Heq | Hne].
      + subst n.
        setoid_replace (euler_cyl_dyadic C tau (S m) - euler_cyl_dyadic C tau (S m)) with 0 by ring.
        setoid_replace (2 * Kconst * (qpow (1 # 2) (S m) - qpow (1 # 2) (S m))) with 0 by ring.
        change (Qabs 0) with 0; lra.
      + specialize (IH ltac:(lia)).
        pose proof (Hstep_j m) as Hsm; rewrite Qabs_Qminus in Hsm.
        assert (Htri :
          Qabs (euler_cyl_dyadic C tau (S m) - euler_cyl_dyadic C tau n) <=
          Qabs (euler_cyl_dyadic C tau (S m) - euler_cyl_dyadic C tau m) +
          Qabs (euler_cyl_dyadic C tau m - euler_cyl_dyadic C tau n)).
        { setoid_replace (euler_cyl_dyadic C tau (S m) - euler_cyl_dyadic C tau n)
            with ((euler_cyl_dyadic C tau (S m) - euler_cyl_dyadic C tau m) +
                  (euler_cyl_dyadic C tau m - euler_cyl_dyadic C tau n)) by ring.
          apply Qabs_triangle. }
        cbn [qpow] in *; clearbody Kconst; lra. }
  assert (Ht_pos : 0 < eps / (2 * Kconst + 1))
    by (unfold Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; lra]).
  destruct (Qpow_limit_zero (1 # 2) ltac:(lra) ltac:(lra) _ Ht_pos) as [J HJ].
  assert (qpow_eq : forall k, qpow (1 # 2) k == Qpow (1 # 2) k)
    by (induction k as [|k IHk]; cbn [qpow Qpow]; [reflexivity | rewrite IHk; reflexivity]).
  exists J.
  assert (Hord : forall a b : nat, (J <= b)%nat -> (b <= a)%nat ->
    Qabs (euler_cyl_dyadic C tau a - euler_cyl_dyadic C tau b) < eps).
  { intros a b Hb Hba.
    eapply Qle_lt_trans; [apply (Htel b a Hba) |].
    pose proof (half_pow_pos_local a) as Ha0; pose proof (half_pow_pos_local b) as Hb0.
    pose proof (HJ b Hb) as HJb; rewrite <- qpow_eq in HJb.
    assert (2 * Kconst * (qpow (1 # 2) b - qpow (1 # 2) a) <= 2 * Kconst * qpow (1 # 2) b)
      by (apply qmult_le_compat_l; [lra | clearbody Kconst; lra]).
    assert (2 * Kconst * qpow (1 # 2) b <= (2 * Kconst + 1) * qpow (1 # 2) b)
      by (apply Qmult_le_compat_r; lra).
    assert ((2 * Kconst + 1) * qpow (1 # 2) b < (2 * Kconst + 1) * (eps / (2 * Kconst + 1)))
      by (apply Qmult_lt_l; [clearbody Kconst; lra | exact HJb]).
    assert ((2 * Kconst + 1) * (eps / (2 * Kconst + 1)) == eps)
      by (clearbody Kconst; field; lra).
    clearbody Kconst; lra. }
  intros m n Hm Hn; destruct (Nat.le_ge_cases n m);
    [apply Hord; assumption | rewrite Qabs_Qminus; apply Hord; assumption].
Qed.

(* ---- Bernoulli Bound & Grand Equivalence: Euler ~~ Picard ----------- *)

Lemma bernoulli_lower_sub : forall (a : Q) (n : nat),
  0 <= a -> a <= 1 ->
  1 - inject_Z (Z.of_nat n) * a <= Qpow (1 - a) n.
Proof.
  intros a n Ha0 Ha1; induction n as [|m IH]; cbn [Qpow].
  - change (inject_Z (Z.of_nat 0)) with 0; lra.
  - rewrite (inj_S m).
    pose proof (inject_Z_of_nat_nonneg m) as Hm0.
    assert (Hmul : (1 - a) * (1 - inject_Z (Z.of_nat m) * a) <= (1 - a) * Qpow (1 - a) m)
      by (apply qmult_le_compat_l; [exact IH | lra]).
    assert (Hma2 : 0 <= inject_Z (Z.of_nat m) * (a * a))
      by (apply Qmult_le_0_compat; [exact Hm0 | apply Qsq_nonneg]).
    assert (E : (1 - a) * (1 - inject_Z (Z.of_nat m) * a) ==
                1 - (inject_Z (Z.of_nat m) + 1) * a + inject_Z (Z.of_nat m) * (a * a)) by ring.
    lra.
Qed.

Lemma qpow_prod_one_minus_sq : forall (a : Q) (n : nat),
  0 <= a -> a <= 1 ->
  Qpow (1 + a) n * Qpow (1 - a) n <= 1.
Proof.
  intros a n Ha0 Ha1; induction n as [|m IH]; cbn [Qpow]; [lra |].
  assert (E : (1 + a) * Qpow (1 + a) m * ((1 - a) * Qpow (1 - a) m) ==
              (1 - a * a) * (Qpow (1 + a) m * Qpow (1 - a) m)) by ring.
  rewrite E.
  assert (H1a2 : 0 <= 1 - a * a).
  { assert (E2 : 1 - a * a == (1 - a) * (1 + a)) by ring; rewrite E2.
    apply Qmult_le_0_compat; lra. }
  assert (Hle1 : 1 - a * a <= 1) by (pose proof (Qsq_nonneg a); lra).
  pose proof (SeriesConvergence.Qpow_nonneg (1 + a) m ltac:(lra)).
  pose proof (SeriesConvergence.Qpow_nonneg (1 - a) m ltac:(lra)).
  apply Qle_trans with ((1 - a * a) * 1); [apply qmult_le_compat_l; lra | lra].
Qed.

Lemma one_plus_x_over_m_pow_bound : forall (x : Q) (m : nat),
  (0 < m)%nat -> 0 <= x -> x < 1 ->
  Qpow (1 + x / inject_Z (Z.of_nat m)) m <= 1 / (1 - x).
Proof.
  intros x m Hm Hx0 Hx1.
  pose proof (inject_Z_of_nat_pos m Hm) as Hmq.
  pose proof (inject_Z_of_nat_le 1 m ltac:(lia)) as Hm1; change (inject_Z (Z.of_nat 1)) with 1 in Hm1.
  set (a := x / inject_Z (Z.of_nat m)).
  assert (Ha0 : 0 <= a)
    by (unfold a, Qdiv; apply Qmult_le_0_compat; [lra | apply Qlt_le_weak, Qinv_lt_0_compat; lra]).
  assert (Ha1 : a <= 1) by (unfold a; apply Qle_shift_div_r; [exact Hmq | lra]).
  pose proof (bernoulli_lower_sub a m Ha0 Ha1) as Hbern.
  assert (Ema : inject_Z (Z.of_nat m) * a == x) by (unfold a; field; lra).
  rewrite Ema in Hbern.
  pose proof (qpow_prod_one_minus_sq a m Ha0 Ha1) as Hprod.
  pose proof (SeriesConvergence.Qpow_nonneg (1 + a) m ltac:(lra)) as Hp_nn.
  assert (Hmul : Qpow (1 + a) m * (1 - x) <= Qpow (1 + a) m * Qpow (1 - a) m)
    by (apply qmult_le_compat_l; [exact Hbern | exact Hp_nn]).
  apply Qle_shift_div_l; [lra | lra].
Qed.

Lemma Qpow_ge_1 : forall (q : Q) (n : nat), 1 <= q -> 1 <= Qpow q n.
Proof.
  intros q n Hq; induction n as [|m IH]; cbn [Qpow]; [lra |].
  apply Qle_trans with (1 * Qpow q m); [lra | apply Qmult_le_compat_r; lra].
Qed.

Lemma gronwall_zero_start_le :
  forall (d : nat -> Q) (q beta : Q) (M : nat),
  1 <= q -> 0 <= beta -> d 0%nat <= 0 ->
  (forall i, (i < M)%nat -> d (S i) <= q * d i + beta) ->
  d M <= inject_Z (Z.of_nat M) * beta * Qpow q M.
Proof.
  intros d q beta M Hq Hbeta Hd0 Hstep; induction M as [|m IH].
  - change (inject_Z (Z.of_nat 0)) with 0; cbn [Qpow]; lra.
  - specialize (IH (fun i Hi => Hstep i ltac:(lia))).
    pose proof (Hstep m ltac:(lia)) as Hm.
    pose proof (inj_S m) as HSm.
    pose proof (Qpow_ge_1 q (S m) Hq) as HqSm.
    assert (H1 : q * d m <= q * (inject_Z (Z.of_nat m) * beta * Qpow q m))
      by (apply qmult_le_compat_l; [exact IH | lra]).
    assert (H2 : beta * 1 <= beta * Qpow q (S m))
      by (apply qmult_le_compat_l; [exact HqSm | exact Hbeta]).
    cbn [Qpow] in *.
    assert (E : inject_Z (Z.of_nat (S m)) * beta * (q * Qpow q m) ==
                q * (inject_Z (Z.of_nat m) * beta * Qpow q m) + beta * (q * Qpow q m))
      by (rewrite HSm; ring).
    lra.
Qed.

(** ★★ GRAND EQUIVALENCE OF ODE PROCESSES ON THE CYLINDER:
       The non-autonomous dyadic Euler polygon process and the diagonal Picard
       process converge to the EXACT SAME ODE SOLUTION:
         euler_cyl_dyadic C tau ~~ picard_diag C (cc_t0 C + tau)! *)
Theorem euler_eq_picard_on_cylinder :
  forall (C : CauchyCylinder) (tau : Q),
  cc_L C * cc_T C < 1 ->
  0 <= tau -> tau <= cc_T C ->
  euler_cyl_dyadic C tau ~~ picard_diag C (cc_t0 C + tau).
Proof.
  intros C tau Hrate Htau0 HtauT.
  destruct (Qeq_dec tau 0) as [Etau0 | Hnetau0].
  - (* Degenerate tau == 0: both processes are identically cc_y0 C *)
    intros eps Heps; exists 0%nat; intros n _.
    assert (Ee : euler_cyl_dyadic C tau n == cc_y0 C).
    { unfold euler_cyl_dyadic.
      assert (Ed0 : tau * qpow (1 # 2) n == 0) by (rewrite Etau0; ring).
      assert (Hz : forall k, euler_cyl C 0 k == cc_y0 C)
        by (induction k as [|k IHk]; cbn [euler_cyl]; [reflexivity | cbv zeta; rewrite IHk at 1; ring]).
      transitivity (euler_cyl C 0 (2 ^ n)).
      - apply euler_cyl_step_wd;
          [apply Qmult_le_0_compat; [lra | apply Qlt_le_weak, half_pow_pos_local]
          | assert (E : inject_Z (Z.of_nat (2 ^ n)) * (tau * qpow (1 # 2) n) ==
                        tau * (inject_Z (Z.of_nat (2 ^ n)) * qpow (1 # 2) n)) by ring;
            rewrite E, (pow2_half_local n); pose proof (cc_T_pos C); lra
          | exact Ed0].
      - apply Hz. }
    assert (Ep : picard_diag C (cc_t0 C + tau) n == cc_y0 C).
    { destruct n as [|m]; [reflexivity |].
      unfold picard_diag; cbn [picard_iter_cyl]; unfold picard_step_cyl.
      rewrite (integral_process_degenerate _ (cc_t0 C) (cc_t0 C + tau) (S m) ltac:(lra)); ring. }
    rewrite Ee, Ep; setoid_replace (cc_y0 C - cc_y0 C) with 0 by ring;
      change (Qabs 0) with 0; exact Heps.
  - (* Genuine positive elapsed time 0 < tau <= T *)
    assert (Htau_pos : 0 < tau) by lra.
    pose proof (euler_cyl_dyadic_is_Cauchy C tau Htau0 HtauT) as HCE.
    destruct (proj2 (proj2 (picard_joint_and_diag_cauchy C Hrate))
                (cc_t0 C + tau) ltac:(lra) ltac:(lra)) as [HCP _].
    intros eps Heps.
    assert (Heps3 : 0 < eps / 3)
      by (unfold Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; lra]).
    assert (Heps9 : 0 < eps / 9)
      by (unfold Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; lra]).
    destruct (HCE (eps / 3) Heps3) as [NE HNE].
    destruct (HCP (eps / 3) Heps3) as [NP HNP].
    destruct (Cy_Kg_star_nonneg C Hrate) as [HCy HKg].
    pose proof (cc_T_pos C) as HT; pose proof (cc_L_pos C) as HL; pose proof (cc_M_nonneg C) as HM.
    set (r := cc_L C * cc_T C).
    assert (Hr0 : 0 <= r) by (unfold r; apply Qmult_le_0_compat; lra).
    assert (Hr1 : r < 1) by (unfold r; exact Hrate).
    (* Core discrete Gronwall bridge at ANY (j, k) *)
    assert (Hbridge : forall j k : nat,
      Qabs (euler_cyl_dyadic C tau j - picard_diag C (cc_t0 C + tau) k) <=
        ((Kg_star C * tau * tau) / (1 - r)) * qpow (1 # 2) j +
        (1 + (cc_L C * tau) / (1 - r)) * (Qpow r k * (cc_M C * cc_T C)) +
        ((inject_Z (Z.of_nat (2 ^ j)) * 2 * Kg_star C * cc_T C * cc_T C) / (1 - r)) *
          (1 / inject_Z (Z.of_nat (S k)))).
    { intros j k.
      set (Mst := (2 ^ j)%nat).
      assert (HMst_pos : (0 < Mst)%nat) by (unfold Mst; apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
      pose proof (inject_Z_of_nat_pos Mst HMst_pos) as HMstq.
      set (h := tau * qpow (1 # 2) j).
      pose proof (half_pow_pos_local j) as Hhj.
      assert (Hh_pos : 0 < h) by (unfold h; apply Qmult_lt_0_compat; lra).
      assert (EMh : inject_Z (Z.of_nat Mst) * h == tau).
      { unfold Mst, h.
        assert (E : inject_Z (Z.of_nat (2 ^ j)) * (tau * qpow (1 # 2) j) ==
                    tau * (inject_Z (Z.of_nat (2 ^ j)) * qpow (1 # 2) j)) by ring.
        rewrite E, (pow2_half_local j); ring. }
      set (Yk := fun s => picard_diag C s k).
      set (Ytil := fun t => picard_step_cyl C Yk t k).
      set (Gk := fun s => cc_f C s (Yk s)).
      destruct (picard_iter_uniform_t_lipschitz C Hrate k k) as [_ Hlip_Gk].
      change (lipschitz_on Gk (Kg_star C) (cc_t0 C) (cc_t0 C + cc_T C)) in Hlip_Gk.
      set (ti := fun i : nat => cc_t0 C + inject_Z (Z.of_nat i) * h).
      set (di := fun i : nat => Qabs (euler_cyl C h i - Ytil (ti i))).
      set (beta := Kg_star C * h * h +
                   cc_L C * h * (Qpow r k * (cc_M C * cc_T C)) +
                   (2 * Kg_star C * cc_T C * cc_T C) / inject_Z (Z.of_nat (S k))).
      assert (Hbeta_nn : 0 <= beta).
      { unfold beta; pose proof (SeriesConvergence.Qpow_nonneg r k Hr0);
        pose proof (inject_Z_Sn_pos k).
        assert (0 <= Kg_star C * h * h)
          by (apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]).
        assert (0 <= cc_L C * h * (Qpow r k * (cc_M C * cc_T C))).
        { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra |].
          apply Qmult_le_0_compat; [lra | apply Qmult_le_0_compat; lra]. }
        assert (0 <= (2 * Kg_star C * cc_T C * cc_T C) / inject_Z (Z.of_nat (S k))).
        { unfold Qdiv; apply Qmult_le_0_compat; [| apply Qlt_le_weak, Qinv_lt_0_compat; lra].
          apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
        lra. }
      assert (Hd0 : di 0%nat <= 0).
      { unfold di, ti; cbn [euler_cyl]; change (inject_Z (Z.of_nat 0)) with 0.
        unfold Ytil, picard_step_cyl.
        rewrite (integral_process_degenerate _ (cc_t0 C) (cc_t0 C + 0 * h) k ltac:(ring)).
        setoid_replace (cc_y0 C - (cc_y0 C + 0)) with 0 by ring;
          change (Qabs 0) with 0; lra. }
      assert (Hd_step : forall i, (i < Mst)%nat -> di (S i) <= (1 + cc_L C * h) * di i + beta).
      { intros i Hi; unfold di.
        assert (Hi_le : inject_Z (Z.of_nat i) * h <= tau).
        { rewrite <- EMh; apply Qmult_le_compat_r; [apply inject_Z_of_nat_le; lia | lra]. }
        assert (HSi_le : inject_Z (Z.of_nat (S i)) * h <= tau).
        { rewrite <- EMh; apply Qmult_le_compat_r; [apply inject_Z_of_nat_le; lia | lra]. }
        pose proof (inject_Z_of_nat_nonneg i) as Hi0.
        assert (Hti1 : cc_t0 C <= ti i)
          by (unfold ti; assert (0 <= inject_Z (Z.of_nat i) * h) by (apply Qmult_le_0_compat; lra); lra).
        assert (Hti2 : ti i <= cc_t0 C + cc_T C) by (unfold ti; lra).
        assert (EtSi : ti (S i) == ti i + h)
          by (unfold ti; rewrite (inj_S i); ring).
        assert (HtSi1 : cc_t0 C <= ti (S i)) by lra.
        assert (HtSi2 : ti (S i) <= cc_t0 C + cc_T C) by (unfold ti; lra).
        destruct (euler_cyl_in_band C h i ltac:(lra) ltac:(lra)) as [_ Bei].
        pose proof (picard_iter_cyl_in_band C k k (ti i) Hti1 Hti2) as BYk.
        change (Qabs (Yk (ti i) - cc_y0 C) <= cc_b C) in BYk.
        (* Ytil (ti (S i)) == Ytil (ti i + h) *)
        assert (EYtil_Si : Ytil (ti (S i)) == Ytil (ti i + h)).
        { unfold Ytil, picard_step_cyl; fold Gk.
          apply Qplus_comp; [reflexivity |].
          apply (integral_process_eq_endpoints Gk (Kg_star C) (cc_t0 C) (cc_T C)
                   (cc_t0 C) (ti (S i)) (cc_t0 C) (ti i + h) k
                   Hlip_Gk ltac:(lra) HtSi1 HtSi2 (Qeq_refl _) EtSi). }
        pose proof (integral_increment_lip_bound Gk (Kg_star C) (cc_t0 C) (cc_T C)
                      (ti i) h k ltac:(lra) Hti1 Hti2 ltac:(lra) ltac:(lra) Hlip_Gk) as Binc.
        assert (EYtil_inc :
          (Ytil (ti (S i)) - Ytil (ti i)) - Gk (ti i) * h ==
          (integral_process Gk (cc_t0 C) (ti i + h) k - integral_process Gk (cc_t0 C) (ti i) k) -
          Gk (ti i) * h).
        { rewrite EYtil_Si; unfold Ytil, picard_step_cyl, Gk; ring. }
        assert (Binc' :
          Qabs ((Ytil (ti (S i)) - Ytil (ti i)) - Gk (ti i) * h) <=
          Kg_star C * h * h + (2 * Kg_star C * cc_T C * cc_T C) / inject_Z (Z.of_nat (S k)))
          by (rewrite (Qabs_wd _ _ EYtil_inc); exact Binc).
        pose proof (cc_local_lip C (ti i) (ti i) (euler_cyl C h i) (Yk (ti i))
                      Hti1 Hti2 Hti1 Hti2 Bei BYk) as Blip.
        setoid_replace (ti i - ti i) with 0 in Blip by ring; change (Qabs 0) with 0 in Blip.
        pose proof (picard_diag_volterra_residual C k (ti i) Hti1 Hti2) as Bres.
        change (Qabs (Yk (ti i) - Ytil (ti i)) <= Qpow r k * (cc_M C * cc_T C)) in Bres.
        assert (Be_yk : Qabs (euler_cyl C h i - Yk (ti i)) <=
                        Qabs (euler_cyl C h i - Ytil (ti i)) + Qpow r k * (cc_M C * cc_T C)).
        { setoid_replace (euler_cyl C h i - Yk (ti i))
            with ((euler_cyl C h i - Ytil (ti i)) + - (Yk (ti i) - Ytil (ti i))) by ring.
          eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
        cbn [euler_cyl]; cbv zeta; fold (ti i).
        assert (Hdec :
          (euler_cyl C h i + h * cc_f C (ti i) (euler_cyl C h i)) - Ytil (ti (S i)) ==
          (euler_cyl C h i - Ytil (ti i)) +
          (h * (cc_f C (ti i) (euler_cyl C h i) - Gk (ti i)) +
           - ((Ytil (ti (S i)) - Ytil (ti i)) - Gk (ti i) * h))) by ring.
        rewrite (Qabs_wd _ _ Hdec).
        eapply Qle_trans; [apply Qabs_triangle |].
        eapply Qle_trans; [apply Qplus_le_compat; [apply Qle_refl | apply Qabs_triangle] |].
        rewrite Qabs_opp, Qabs_Qmult, (Qabs_pos h) by lra.
        assert (P1 : h * Qabs (cc_f C (ti i) (euler_cyl C h i) - Gk (ti i)) <=
                     cc_L C * h * Qabs (euler_cyl C h i - Ytil (ti i)) +
                     cc_L C * h * (Qpow r k * (cc_M C * cc_T C))).
        { unfold Gk.
          assert (h * Qabs (cc_f C (ti i) (euler_cyl C h i) - cc_f C (ti i) (Yk (ti i))) <=
                  h * (cc_L C * Qabs (euler_cyl C h i - Yk (ti i))))
            by (apply qmult_le_compat_l; lra).
          assert (h * (cc_L C * Qabs (euler_cyl C h i - Yk (ti i))) <=
                  h * (cc_L C * (Qabs (euler_cyl C h i - Ytil (ti i)) + Qpow r k * (cc_M C * cc_T C)))).
          { apply qmult_le_compat_l; [apply qmult_le_compat_l; lra | lra]. }
          lra. }
        unfold beta; lra. }
      assert (Hq_ge1 : 1 <= 1 + cc_L C * h)
        by (assert (0 <= cc_L C * h) by (apply Qmult_le_0_compat; lra); lra).
      pose proof (gronwall_zero_start_le di (1 + cc_L C * h) beta Mst
                    Hq_ge1 Hbeta_nn Hd0 Hd_step) as Hgron.
      (* Bound Qpow (1 + cc_L C * h) Mst <= 1 / (1 - r) *)
      assert (HLtau_nn : 0 <= cc_L C * tau) by (apply Qmult_le_0_compat; lra).
      assert (HLtau_lt1 : cc_L C * tau < 1).
      { assert (cc_L C * tau <= cc_L C * cc_T C) by (apply qmult_le_compat_l; lra); lra. }
      assert (Eh_div : cc_L C * h == (cc_L C * tau) / inject_Z (Z.of_nat Mst))
        by (rewrite <- EMh; field; lra).
      assert (Hpow_bd : Qpow (1 + cc_L C * h) Mst <= 1 / (1 - r)).
      { assert (Hqpow_wd : forall a b n, a == b -> Qpow a n == Qpow b n)
          by (intros a b n E; induction n as [|n IHn]; cbn [Qpow]; [reflexivity | rewrite IHn, E; reflexivity]).
        assert (Epow : Qpow (1 + cc_L C * h) Mst ==
                       Qpow (1 + (cc_L C * tau) / inject_Z (Z.of_nat Mst)) Mst)
          by (apply Hqpow_wd; rewrite Eh_div; reflexivity).
        rewrite Epow.
        eapply Qle_trans; [apply (one_plus_x_over_m_pow_bound (cc_L C * tau) Mst HMst_pos HLtau_nn HLtau_lt1) |].
        apply Qle_shift_div_r; [lra |].
        assert (Hsub : 1 - r <= 1 - cc_L C * tau)
          by (unfold r; assert (cc_L C * tau <= cc_L C * cc_T C) by (apply qmult_le_compat_l; lra); lra).
        setoid_replace 1 with ((1 / (1 - r)) * (1 - r)) at 1 by (clearbody r; field; lra).
        apply qmult_le_compat_l;
          [exact Hsub | unfold Qdiv; apply Qmult_le_0_compat;
                         [lra | apply Qlt_le_weak, Qinv_lt_0_compat; clearbody r; lra]]. }
      assert (HMbeta_nn : 0 <= inject_Z (Z.of_nat Mst) * beta)
        by (apply Qmult_le_0_compat; [apply inject_Z_of_nat_nonneg | exact Hbeta_nn]).
      assert (HdM : di Mst <= (inject_Z (Z.of_nat Mst) * beta) * (1 / (1 - r))).
      { eapply Qle_trans; [exact Hgron | apply qmult_le_compat_l; [exact Hpow_bd | exact HMbeta_nn]]. }
      assert (EYtil_end : Ytil (ti Mst) == Ytil (cc_t0 C + tau)).
      { unfold Ytil, picard_step_cyl; fold Gk; apply Qplus_comp; [reflexivity |].
        apply (integral_process_eq_endpoints Gk (Kg_star C) (cc_t0 C) (cc_T C)
                 (cc_t0 C) (ti Mst) (cc_t0 C) (cc_t0 C + tau) k
                 Hlip_Gk ltac:(lra) ltac:(unfold ti; lra) ltac:(unfold ti; lra)
                 (Qeq_refl _) ltac:(unfold ti; rewrite EMh; ring)). }
      pose proof (picard_diag_volterra_residual C k (cc_t0 C + tau) ltac:(lra) ltac:(lra)) as Bres_end.
      change (Qabs (Yk (cc_t0 C + tau) - Ytil (cc_t0 C + tau)) <= Qpow r k * (cc_M C * cc_T C)) in Bres_end.
      assert (Htri_end :
        Qabs (euler_cyl_dyadic C tau j - picard_diag C (cc_t0 C + tau) k) <=
        di Mst + Qpow r k * (cc_M C * cc_T C)).
      { change (Qabs (euler_cyl C h Mst - Yk (cc_t0 C + tau)) <=
                Qabs (euler_cyl C h Mst - Ytil (ti Mst)) + Qpow r k * (cc_M C * cc_T C)).
        assert (Ed : euler_cyl C h Mst - Yk (cc_t0 C + tau) ==
                     (euler_cyl C h Mst - Ytil (ti Mst)) +
                     - (Yk (cc_t0 C + tau) - Ytil (cc_t0 C + tau)))
          by (rewrite EYtil_end; ring).
        rewrite (Qabs_wd _ _ Ed).
        eapply Qle_trans; [apply Qabs_triangle | rewrite Qabs_opp; lra]. }
      assert (Eexpand :
        (inject_Z (Z.of_nat Mst) * beta) * (1 / (1 - r)) + Qpow r k * (cc_M C * cc_T C) ==
        ((Kg_star C * tau * tau) / (1 - r)) * qpow (1 # 2) j +
        (1 + (cc_L C * tau) / (1 - r)) * (Qpow r k * (cc_M C * cc_T C)) +
        ((inject_Z (Z.of_nat (2 ^ j)) * 2 * Kg_star C * cc_T C * cc_T C) / (1 - r)) *
          (1 / inject_Z (Z.of_nat (S k)))).
      { unfold beta.
        assert (EMhh : inject_Z (Z.of_nat Mst) * (Kg_star C * h * h) ==
                       Kg_star C * tau * tau * qpow (1 # 2) j).
        { transitivity (Kg_star C * (inject_Z (Z.of_nat Mst) * h) * h); [ring |].
          rewrite EMh; unfold h; ring. }
        assert (EMLh : inject_Z (Z.of_nat Mst) * (cc_L C * h * (Qpow r k * (cc_M C * cc_T C))) ==
                       (cc_L C * tau) * (Qpow r k * (cc_M C * cc_T C))).
        { transitivity (cc_L C * (inject_Z (Z.of_nat Mst) * h) * (Qpow r k * (cc_M C * cc_T C))); [ring |].
          rewrite EMh; ring. }
        pose proof (inject_Z_Sn_pos k) as HSk.
        transitivity
          ((Kg_star C * tau * tau * qpow (1 # 2) j +
            (cc_L C * tau) * (Qpow r k * (cc_M C * cc_T C)) +
            inject_Z (Z.of_nat Mst) * ((2 * Kg_star C * cc_T C * cc_T C) / inject_Z (Z.of_nat (S k)))) *
           (1 / (1 - r)) + Qpow r k * (cc_M C * cc_T C));
          [rewrite <- EMhh, <- EMLh; ring | unfold Mst in *; clearbody r h; field; split; lra]. }
      eapply Qle_trans; [exact Htri_end |].
      eapply Qle_trans; [apply Qplus_le_compat; [exact HdM | apply Qle_refl] |].
      rewrite Eexpand; apply Qle_refl. }
    (* Choose j0 >= NE so term 1 < eps / 9 *)
    set (C1 := (Kg_star C * tau * tau) / (1 - r)).
    assert (HC1_nn : 0 <= C1).
    { unfold C1, Qdiv; apply Qmult_le_0_compat; [| apply Qlt_le_weak, Qinv_lt_0_compat; clearbody r; lra].
      apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
    assert (Ht_j : 0 < (eps / 9) / (C1 + 1)).
    { unfold Qdiv at 1; apply Qmult_lt_0_compat;
        [exact Heps9 | apply Qinv_lt_0_compat; clearbody C1; lra]. }
    destruct (Qpow_limit_zero (1 # 2) ltac:(lra) ltac:(lra) _ Ht_j) as [J1 HJ1].
    set (j0 := Nat.max NE J1).
    assert (qpow_eq : forall m, qpow (1 # 2) m == Qpow (1 # 2) m)
      by (induction m as [|m IHm]; cbn [qpow Qpow]; [reflexivity | rewrite IHm; reflexivity]).
    assert (B_t1 : C1 * qpow (1 # 2) j0 < eps / 9).
    { pose proof (HJ1 j0 ltac:(unfold j0; lia)) as Hj0; rewrite <- qpow_eq in Hj0.
      pose proof (half_pow_pos_local j0) as Hhj0.
      assert (C1 * qpow (1 # 2) j0 <= (C1 + 1) * qpow (1 # 2) j0)
        by (apply Qmult_le_compat_r; [clearbody C1; lra | lra]).
      assert ((C1 + 1) * qpow (1 # 2) j0 < (C1 + 1) * ((eps / 9) / (C1 + 1)))
        by (apply Qmult_lt_l; [clearbody C1; lra | exact Hj0]).
      assert ((C1 + 1) * ((eps / 9) / (C1 + 1)) == eps / 9) by (clearbody C1; field; lra).
      clearbody C1; lra. }
    (* With j0 FIXED, choose k0 >= NP so term 2 < eps / 9 AND term 3 < eps / 9 *)
    set (C2 := (1 + (cc_L C * tau) / (1 - r)) * (cc_M C * cc_T C)).
    assert (HC2_nn : 0 <= C2).
    { unfold C2; apply Qmult_le_0_compat; [| apply Qmult_le_0_compat; lra].
      assert (Hq0 : 0 <= (cc_L C * tau) / (1 - r)).
      { unfold Qdiv; apply Qmult_le_0_compat;
          [apply Qmult_le_0_compat; lra | apply Qlt_le_weak, Qinv_lt_0_compat; clearbody r; lra]. }
      set (q0 := (cc_L C * tau) / (1 - r)) in *; clearbody q0; lra. }
    assert (Ht_k2 : 0 < (eps / 9) / (C2 + 1)).
    { unfold Qdiv at 1; apply Qmult_lt_0_compat;
        [exact Heps9 | apply Qinv_lt_0_compat; clearbody C2; lra]. }
    destruct (Qpow_limit_zero r Hr0 Hr1 _ Ht_k2) as [K2 HK2].
    set (C3 := (inject_Z (Z.of_nat (2 ^ j0)) * 2 * Kg_star C * cc_T C * cc_T C) / (1 - r)).
    assert (HC3_nn : 0 <= C3).
    { unfold C3, Qdiv; apply Qmult_le_0_compat; [| apply Qlt_le_weak, Qinv_lt_0_compat; clearbody r; lra].
      apply Qmult_le_0_compat; [| lra].
      apply Qmult_le_0_compat; [| lra].
      apply Qmult_le_0_compat; [| exact HKg].
      apply Qmult_le_0_compat; [apply inject_Z_of_nat_nonneg | lra]. }
    destruct (ladder_archimedean C3 (eps / 9) Heps9) as [K3 HK3].
    set (k0 := Nat.max NP (Nat.max K2 K3)).
    assert (B_t2 : (1 + (cc_L C * tau) / (1 - r)) * (Qpow r k0 * (cc_M C * cc_T C)) < eps / 9).
    { pose proof (HK2 k0 ltac:(unfold k0; lia)) as Hrk0.
      pose proof (SeriesConvergence.Qpow_nonneg r k0 Hr0) as Hrk0_nn.
      assert (Ec2 : (1 + (cc_L C * tau) / (1 - r)) * (Qpow r k0 * (cc_M C * cc_T C)) ==
                    C2 * Qpow r k0) by (unfold C2; ring).
      rewrite Ec2.
      assert (C2 * Qpow r k0 <= (C2 + 1) * Qpow r k0)
        by (apply Qmult_le_compat_r; [clearbody C2; lra | exact Hrk0_nn]).
      assert ((C2 + 1) * Qpow r k0 < (C2 + 1) * ((eps / 9) / (C2 + 1)))
        by (apply Qmult_lt_l; [clearbody C2; lra | exact Hrk0]).
      assert ((C2 + 1) * ((eps / 9) / (C2 + 1)) == eps / 9) by (clearbody C2; field; lra).
      clearbody C2; lra. }
    assert (B_t3 : C3 * (1 / inject_Z (Z.of_nat (S k0))) < eps / 9).
    { pose proof (inject_Z_Sn_pos k0) as HSk0.
      assert (Ed : C3 * (1 / inject_Z (Z.of_nat (S k0))) == C3 / inject_Z (Z.of_nat (S k0)))
        by (unfold Qdiv; ring).
      rewrite Ed; apply Qlt_shift_div_r; [exact HSk0 |].
      eapply Qlt_le_trans; [exact HK3 |].
      rewrite (Qmult_comm (eps / 9) _); apply Qmult_le_compat_r;
        [apply inject_Z_of_nat_le; unfold k0; lia | exact (Qlt_le_weak _ _ Heps9)]. }
    assert (B_mid : Qabs (euler_cyl_dyadic C tau j0 - picard_diag C (cc_t0 C + tau) k0) < eps / 3).
    { eapply Qle_lt_trans; [apply (Hbridge j0 k0) |].
      fold C1 C3; clearbody C1 C3 r;
      assert (eps / 9 + eps / 9 + eps / 9 == eps / 3) by field; lra. }
    exists (Nat.max NE NP); intros n Hn.
    pose proof (HNE n j0 ltac:(lia) ltac:(unfold j0; lia)) as Be_n.
    pose proof (HNP k0 n ltac:(unfold k0; lia) ltac:(lia)) as Bp_n.
    assert (Htri :
      Qabs (euler_cyl_dyadic C tau n - picard_diag C (cc_t0 C + tau) n) <=
      Qabs (euler_cyl_dyadic C tau n - euler_cyl_dyadic C tau j0) +
      (Qabs (euler_cyl_dyadic C tau j0 - picard_diag C (cc_t0 C + tau) k0) +
       Qabs (picard_diag C (cc_t0 C + tau) k0 - picard_diag C (cc_t0 C + tau) n))).
    { setoid_replace (euler_cyl_dyadic C tau n - picard_diag C (cc_t0 C + tau) n)
        with ((euler_cyl_dyadic C tau n - euler_cyl_dyadic C tau j0) +
              ((euler_cyl_dyadic C tau j0 - picard_diag C (cc_t0 C + tau) k0) +
               (picard_diag C (cc_t0 C + tau) k0 - picard_diag C (cc_t0 C + tau) n))) by ring.
      eapply Qle_trans; [apply Qabs_triangle | apply Qplus_le_compat; [lra | apply Qabs_triangle]]. }
    assert (eps / 3 + (eps / 3 + eps / 3) == eps) by field; lra.
Qed.

(* ---- Benchmark Showcases: y' = y AND Nonlinear Riccati y' = t + y^2 - *)

(** Showcase 1: Linear Exponential y' = y, y(0) = 1 on [0, 1/2] x [0, 2]
    (Explicitly excluded by global boundedness in ProcessPicard.v & ProcessEulerRefinement.v!) *)
Definition lin_exp_cyl : CauchyCylinder.
Proof.
  refine (mkCauchyCylinder
            (fun _ y => y) 0 1 (1 # 2) 1 2 0 1
            ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) _ _).
  - intros t y _ _ Hy; apply Qabs_Qle_condition in Hy; apply Qabs_Qle_condition; split; lra.
  - intros t1 t2 y1 y2 _ _ _ _ _ _; lra.
Defined.

Theorem lin_exp_cylinder_complete :
  (forall tau, 0 <= tau -> tau <= 1 # 2 ->
     is_Cauchy (picard_diag lin_exp_cyl tau) /\
     is_Cauchy (euler_cyl_dyadic lin_exp_cyl tau) /\
     euler_cyl_dyadic lin_exp_cyl tau ~~ picard_diag lin_exp_cyl tau).
Proof.
  intros tau H0 H1.
  assert (Hrate : cc_L lin_exp_cyl * cc_T lin_exp_cyl < 1) by (cbn; lra).
  split.
  - apply (proj1 (proj2 (proj2 (picard_joint_and_diag_cauchy lin_exp_cyl Hrate)) tau
                    ltac:(cbn; lra) ltac:(cbn; lra))).
  - split.
    + apply (euler_cyl_dyadic_is_Cauchy lin_exp_cyl tau H0 H1).
    + eapply process_equiv_trans.
      * apply (euler_eq_picard_on_cylinder lin_exp_cyl tau Hrate H0 H1).
      * intros eps Heps; exists 0%nat; intros k _; unfold picard_diag;
        change (cc_t0 lin_exp_cyl) with 0.
        destruct (picard_iter_uniform_t_lipschitz lin_exp_cyl Hrate k k) as [[_ [_ Hlip]] _].
        pose proof (Hlip (0 + tau) tau ltac:(cbn; lra) ltac:(cbn; lra) ltac:(cbn; lra) ltac:(cbn; lra)) as H0t.
        setoid_replace ((0 + tau) - tau) with 0 in H0t by ring; change (Qabs 0) with 0 in H0t.
        pose proof (Qabs_nonneg (picard_iter_cyl lin_exp_cyl k (0 + tau) k -
                                 picard_iter_cyl lin_exp_cyl k tau k)) as Habs.
        assert (Hz : Cy_star lin_exp_cyl * 0 == 0) by ring.
        rewrite Hz in H0t; lra.
Qed.

(** Showcase 2: Non-Autonomous Nonlinear Riccati ODE y' = t + y^2, y(0) = 0
    on the local cylinder [0, 1/3] x [-1/3, 1/3] (M = 4/9, Kt = 1, L = 2/3, L*T = 2/9 < 1):
    Neither autonomous, nor globally bounded, nor globally Lipschitz — and has
    no elementary closed-form solution! *)
Definition riccati_vf : VectorField := fun t y => t + y * y.

Definition riccati_cyl : CauchyCylinder.
Proof.
  refine (mkCauchyCylinder
            riccati_vf 0 0 (1 # 3) (1 # 3) (4 # 9) 1 (2 # 3)
            ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) _ _).
  - intros t y Ht1 Ht2 Hy; unfold riccati_vf.
    setoid_replace (y - 0) with y in Hy by ring.
    apply Qabs_Qle_condition in Hy.
    assert (Hy2 : 0 <= y * y /\ y * y <= (1 # 9)).
    { split; [apply Qsq_nonneg |].
      assert (0 <= ((1 # 3) - y) * ((1 # 3) + y)) by (apply Qmult_le_0_compat; lra).
      assert (((1 # 3) - y) * ((1 # 3) + y) == (1 # 9) - y * y) by ring; lra. }
    apply Qabs_Qle_condition; split; lra.
  - intros t1 t2 y1 y2 _ _ _ _ Hy1 Hy2; unfold riccati_vf.
    setoid_replace (y1 - 0) with y1 in Hy1 by ring.
    setoid_replace (y2 - 0) with y2 in Hy2 by ring.
    assert (Hdec : (t1 + y1 * y1) - (t2 + y2 * y2) == (t1 - t2) + (y1 + y2) * (y1 - y2)) by ring.
    rewrite (Qabs_wd _ _ Hdec).
    eapply Qle_trans; [apply Qabs_triangle |].
    rewrite Qabs_Qmult.
    assert (Hsum : Qabs (y1 + y2) <= 2 # 3).
    { eapply Qle_trans; [apply Qabs_triangle | lra]. }
    assert (Qabs (y1 + y2) * Qabs (y1 - y2) <= (2 # 3) * Qabs (y1 - y2))
      by (apply Qmult_le_compat_r; [exact Hsum | apply Qabs_nonneg]).
    lra.
Defined.

(** Concrete rational checkpoints on the nonlinear Riccati cylinder via vm_compute *)
Lemma riccati_computational_checkpoints :
  euler_cyl_dyadic riccati_cyl (1 # 3) 0%nat == 0 /\
  euler_cyl_dyadic riccati_cyl (1 # 3) 1%nat == (1 # 36) /\
  picard_diag riccati_cyl (1 # 3) 1%nat == (1 # 36).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** ★★ COMPLETE 0-AXIOM SOLUTION OF THE NONLINEAR RICCATI EQUATION y' = t + y^2 *)
Theorem riccati_nonlinear_complete_solution :
  (* 1. All Picard iterates stay inside [-1/3, 1/3] on [0, 1/3] *)
  (forall k t, 0 <= t -> t <= 1 # 3 -> Qabs (picard_diag riccati_cyl t k) <= 1 # 3) /\
  (* 2. Both Picard diagonal and dyadic Euler polygons are Cauchy and equivalent! *)
  (forall tau, 0 <= tau -> tau <= 1 # 3 ->
     is_Cauchy (picard_diag riccati_cyl tau) /\
     is_Cauchy (euler_cyl_dyadic riccati_cyl tau) /\
     euler_cyl_dyadic riccati_cyl tau ~~ picard_diag riccati_cyl tau) /\
  (* 3. The diagonal process genuinely solves Y'(t) = t + Y(t)^2 on [0, 1/3]! *)
  (forall eps, 0 < eps ->
     exists delta, 0 < delta /\
       forall t h, 0 <= t -> t <= 1 # 3 -> 0 <= t + h -> t + h <= 1 # 3 ->
         0 < Qabs h -> Qabs h < delta ->
         exists K0, forall k, (K0 <= k)%nat ->
           Qabs ((picard_diag riccati_cyl (t + h) k - picard_diag riccati_cyl t k) / h -
                 (t + picard_diag riccati_cyl t k * picard_diag riccati_cyl t k)) < eps).
Proof.
  assert (Hrate : cc_L riccati_cyl * cc_T riccati_cyl < 1) by (cbn; lra).
  split; [| split].
  - intros k t Ht1 Ht2.
    pose proof (picard_iter_cyl_in_band riccati_cyl k k t ltac:(cbn; lra) ltac:(cbn; lra)) as Hb.
    cbn [cc_y0 cc_b riccati_cyl] in Hb; unfold picard_diag.
    setoid_replace (picard_iter_cyl riccati_cyl k t k)
      with (picard_iter_cyl riccati_cyl k t k - 0) by ring; exact Hb.
  - intros tau H0 H1; split.
    + apply (proj1 (proj2 (proj2 (picard_joint_and_diag_cauchy riccati_cyl Hrate)) tau
                      ltac:(cbn; lra) ltac:(cbn; lra))).
    + split.
      * apply (euler_cyl_dyadic_is_Cauchy riccati_cyl tau H0 H1).
      * eapply process_equiv_trans.
        -- apply (euler_eq_picard_on_cylinder riccati_cyl tau Hrate H0 H1).
        -- intros eps Heps; exists 0%nat; intros k _; unfold picard_diag;
           change (cc_t0 riccati_cyl) with 0.
           destruct (picard_iter_uniform_t_lipschitz riccati_cyl Hrate k k) as [[_ [_ Hlip]] _].
           pose proof (Hlip (0 + tau) tau ltac:(cbn; lra) ltac:(cbn; lra) ltac:(cbn; lra) ltac:(cbn; lra)) as H0t.
           setoid_replace ((0 + tau) - tau) with 0 in H0t by ring; change (Qabs 0) with 0 in H0t.
           pose proof (Qabs_nonneg (picard_iter_cyl riccati_cyl k (0 + tau) k -
                                    picard_iter_cyl riccati_cyl k tau k)) as Habs.
           assert (Hz : Cy_star riccati_cyl * 0 == 0) by ring.
           rewrite Hz in H0t; lra.
  - intros eps Heps.
    destruct (picard_diag_solves_ode riccati_cyl Hrate eps Heps) as [delta [Hd Hode]].
    exists delta; split; [exact Hd |].
    intros t h Ht1 Ht2 Hth1 Hth2 Hhp Hhl.
    apply (Hode t h ltac:(cbn; lra) ltac:(cbn; lra) ltac:(cbn; lra) ltac:(cbn; lra) Hhp Hhl).
Qed.

(** Cylinder-valued Volterra solution process predicate *)
Definition is_volterra_cyl_process (C : CauchyCylinder) (U : Q -> RealProcess) : Prop :=
  (forall k, in_cyl_band C (fun t => U t k)) /\
  (forall eps, 0 < eps ->
     exists KU : nat, forall k, (KU <= k)%nat ->
       forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
         Qabs (U t k - picard_step_cyl C (fun s => U s k) t k) <= eps).

Lemma picard_diag_is_volterra_cyl_process :
  forall C : CauchyCylinder,
    cc_L C * cc_T C < 1 ->
    is_volterra_cyl_process C (picard_diag C).
Proof.
  intros C Hrate; split.
  - intros k t Ht1 Ht2; unfold picard_diag; apply picard_iter_cyl_in_band; assumption.
  - intros eps Heps.
    pose proof (cc_L_pos C) as HL; pose proof (cc_T_pos C) as HT; pose proof (cc_M_nonneg C) as HM.
    set (r := cc_L C * cc_T C).
    assert (Hr0 : 0 <= r) by (unfold r; apply Qmult_le_0_compat; lra).
    assert (Hr1 : r < 1) by (unfold r; exact Hrate).
    assert (HMt : 0 <= cc_M C * cc_T C) by (apply Qmult_le_0_compat; lra).
    assert (Htgt : 0 < eps / (cc_M C * cc_T C + 1))
      by (unfold Qdiv; apply Qmult_lt_0_compat; [exact Heps | apply Qinv_lt_0_compat; lra]).
    destruct (Qpow_limit_zero r Hr0 Hr1 _ Htgt) as [K0 HK0].
    exists K0; intros k Hk t Ht1 Ht2.
    eapply Qle_trans; [apply (picard_diag_volterra_residual C k t Ht1 Ht2) |].
    fold r; pose proof (HK0 k Hk) as Hrk.
    pose proof (SeriesConvergence.Qpow_nonneg r k Hr0) as Hrknn.
    assert (Qpow r k * (cc_M C * cc_T C) <= Qpow r k * (cc_M C * cc_T C + 1))
      by (apply qmult_le_compat_l; lra).
    assert (Qpow r k * (cc_M C * cc_T C + 1) < (eps / (cc_M C * cc_T C + 1)) * (cc_M C * cc_T C + 1))
      by (apply Qmult_lt_compat_r; [lra | exact Hrk]).
    assert ((eps / (cc_M C * cc_T C + 1)) * (cc_M C * cc_T C + 1) == eps) by (field; lra).
    lra.
Qed.

(** ★★★ GRAND SYNTHESIS OF CAUCHY–PICARD–EULER ON AN INVARIANT CYLINDER (P1.6) *)
Theorem cauchy_cylinder_ode_synthesis :
  forall C : CauchyCylinder,
    cc_L C * cc_T C < 1 ->
    (* 1. Invariant band confinement across all Picard iterates and Riemann stages *)
    (forall n N t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
       Qabs (picard_iter_cyl C n t N - cc_y0 C) <= cc_b C) /\
    (* 2. Pointwise Cauchy convergence of diagonal Picard AND dyadic Euler + equivalence *)
    (forall tau, 0 <= tau -> tau <= cc_T C ->
       is_Cauchy (picard_diag C (cc_t0 C + tau)) /\
       is_Cauchy (euler_cyl_dyadic C tau) /\
       euler_cyl_dyadic C tau ~~ picard_diag C (cc_t0 C + tau)) /\
    (* 3. Uniform-delta satisfaction of the differential equation Y'(t) = f(t, Y(t)) *)
    (forall eps, 0 < eps ->
       exists delta, 0 < delta /\
         forall t h,
           cc_t0 C <= t -> t <= cc_t0 C + cc_T C ->
           cc_t0 C <= t + h -> t + h <= cc_t0 C + cc_T C ->
           0 < Qabs h -> Qabs h < delta ->
           exists K0, forall k, (K0 <= k)%nat ->
             Qabs ((picard_diag C (t + h) k - picard_diag C t k) / h -
                   cc_f C t (picard_diag C t k)) < eps) /\
    (* 4. Canonical Volterra membership + constructive 2b-bootstrapped uniqueness *)
    is_volterra_cyl_process C (picard_diag C) /\
    (forall U V : Q -> RealProcess,
       is_volterra_cyl_process C U ->
       is_volterra_cyl_process C V ->
       forall t, cc_t0 C <= t -> t <= cc_t0 C + cc_T C -> U t ~~ V t).
Proof.
  intros C Hrate; split; [| split; [| split; [| split]]].
  - exact (picard_iter_cyl_in_band C).
  - intros tau H0 H1; split; [| split].
    + apply (proj1 (proj2 (proj2 (picard_joint_and_diag_cauchy C Hrate)) (cc_t0 C + tau)
                      ltac:(lra) ltac:(lra))).
    + exact (euler_cyl_dyadic_is_Cauchy C tau H0 H1).
    + exact (euler_eq_picard_on_cylinder C tau Hrate H0 H1).
  - exact (picard_diag_solves_ode C Hrate).
  - exact (picard_diag_is_volterra_cyl_process C Hrate).
  - intros U V [HUb HUr] [HVb HVr]; exact (volterra_process_unique C U V Hrate HUb HVb HUr HVr).
Qed.
