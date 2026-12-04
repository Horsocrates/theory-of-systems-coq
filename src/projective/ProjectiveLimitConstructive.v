(** * ProjectiveLimitConstructive.v — The Fréchet distance of a projective limit
      WITHOUT classic; an instance of the metric tower; the arcs of the circle
      as a projective system whose threads are Cauchy points
      (Part XII, chapters 2 and 6: "Manifold as a process", the projective limit)

    Elements: stages — the objects of a tower; a thread — a compatible family
              of stage elements; the n-th term of the Fréchet distance,
              (1/2)^n d_n(x_n, y_n) — a rational number; an arc of stage n of
              the circle — its index k (the parameters between k 2^(-n) - 1
              and (k+1) 2^(-n) - 1).
    Roles:    the partial sum of the Fréchet series = role-distance between
              threads at finite resolution; the projection = role-coarsening
              (an arc of stage n+1 goes to the arc of stage n containing it);
              a thread of arcs = role-address of a point of the circle.
    Rules:    every term is non-negative and at most (1/2)^n; the projection
              halves the index; a thread is a sequence of binary choices.

    ============ E/R/R разбор ============
      Rules (L5): член ряда неотрицателен и не больше (1/2)^n; проекция башни
                  дуг — дуга предыдущей стадии, содержащая данную; нить —
                  последовательность двоичных выборов.
      Roles (L4): частичная сумма — роль-расстояние на конечном разрешении;
                  проекция — роль-огрубление; нить дуг — роль-адрес точки
                  окружности.
      Elements  : конечные данные (L1 + P4): рациональные члены ряда, номера
                  дуг, левые концы дуг — рациональные параметры.
    ДИАГНОСТИКА P4: фундаментальность частичных сумм расстояния Фреше в файле
    [ProjectiveLimit.v] до 01.12.2026 выводилась из общей леммы о монотонной
    ограниченной последовательности и стояла на classic; с 01.12.2026 она
    доказана там прямой оценкой хвоста геометрической прогрессией. Здесь тот
    же довод записан для всякого ряда и дан явный модуль: выбора между
    «сходится» и «не сходится» нет, и аксиома не нужна. Тем же способом нить
    башни дуг есть процесс Коши с модулем 2^(-n) — точка окружности задана
    как процесс, а не взята из готового континуума.

    PROVED (all closed under the global context):
      - a series of non-negative terms dominated by (1/2)^n has Cauchy partial
        sums, with the explicit tail bound
        ([geometric_tail], [dominated_series_cauchy_constructive]);
      - ★ the explicit modulus of the Fréchet partial sums: the tail beyond
        stage N is at most (1/2)^N ([frechet_tail_modulus]); the Cauchy
        property itself is [ProjectiveLimit.frechet_partials_cauchy], since
        2026-12-01 without axioms;
      - an instance of [MetricProjSys] (the earlier files have none): the
        constant tower over Q with the distance min(|x - y|, 1)
        ([Q_metric_tower]);
      - ★ the arcs of the circle form a projective system ([arc_tower]); every
        sequence of binary choices is a thread ([arc_thread]); the arcs of a
        thread are nested, stay inside [-1, 1] and their left ends form a
        Cauchy process with modulus 2^(-n) ([thread_arcs_nested],
        [thread_param_range], [thread_is_cauchy_point]).

    NOT claimed: completeness of the projective limit (every Cauchy sequence
    of threads converges); that the limit of the tower of arcs IS the circle
    as a topological space; a projective system of triangulated surfaces.

    STATUS: 12 Qed, 2 Defined, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith ZArith Lia List Lqa PeanoNat Qabs Bool Qminmax.
From ToS Require Import CauchyReal SeriesConvergence.
From ToS Require Import projective.ProjectiveSystem projective.ProjectiveLimit.
From ToS Require Import geometry.ManifoldAsLimit.
Open Scope Q_scope.

(* ===================================================================== *)
(*  1. Расстояние Фреше: явная оценка хвоста, без classic                   *)
(* ===================================================================== *)

Lemma Qpow_half_le : forall N n, (N <= n)%nat -> Qpow (1 # 2) n <= Qpow (1 # 2) N.
Proof.
  intros N n H. induction H.
  - apply Qle_refl.
  - eapply Qle_trans; [ apply Qpow_monotone_dec; lra | exact IHle ].
Qed.

(* the tail of a series dominated by the geometric one: explicit bound *)
Lemma geometric_tail : forall a : nat -> Q,
  (forall n, 0 <= a n) -> (forall n, a n <= Qpow (1 # 2) n) ->
  forall l d, 0 <= partial_sum a (l + d) - partial_sum a l
              /\ partial_sum a (l + d) - partial_sum a l <= Qpow (1 # 2) l - Qpow (1 # 2) (l + d).
Proof.
  intros a H0 H1 l d. induction d.
  - rewrite Nat.add_0_r. split; lra.
  - rewrite Nat.add_succ_r. simpl.
    pose proof (H0 (S (l + d))) as Ha0. pose proof (H1 (S (l + d))) as Ha1.
    simpl in Ha1. destruct IHd as [I1 I2]. split; lra.
Qed.

Theorem dominated_series_cauchy_constructive : forall a : nat -> Q,
  (forall n, 0 <= a n) -> (forall n, a n <= Qpow (1 # 2) n) ->
  is_cauchy (partial_sum a).
Proof.
  intros a H0 H1 eps Heps.
  destruct (Qpow_vanish (1 # 2) eps) as [N HN]; [ lra | lra | exact Heps | ].
  exists N. intros m n Hm Hn.
  assert (Hpos : forall k, 0 <= Qpow (1 # 2) k) by (intro k; apply Qpow_nonneg; lra).
  apply Qabs_Qlt_condition.
  destruct (Nat.le_ge_cases n m) as [Hnm | Hmn].
  - replace m with (n + (m - n))%nat by lia.
    destruct (geometric_tail a H0 H1 n (m - n)) as [T1 T2].
    pose proof (Qpow_half_le N n Hn). pose proof (Hpos (n + (m - n))%nat). split; lra.
  - replace n with (m + (n - m))%nat by lia.
    destruct (geometric_tail a H0 H1 m (n - m)) as [T1 T2].
    pose proof (Qpow_half_le N m Hm). pose proof (Hpos (m + (n - m))%nat). split; lra.
Qed.

(* the Cauchy property of the Fréchet partial sums is
   ProjectiveLimit.frechet_partials_cauchy (since 2026-12-01 without axioms);
   it is also an instance of the general theorem above *)
Corollary frechet_partials_dominated :
  forall (M : MetricProjSys) (x y : ProjElem (mps_sys M)),
  (forall n, 0 <= proj_dist_term M x y n) /\
  (forall n, proj_dist_term M x y n <= Qpow (1 # 2) n) /\
  is_cauchy (partial_sum (proj_dist_term M x y)).
Proof.
  intros M x y.
  assert (H0 : forall n, 0 <= proj_dist_term M x y n) by (intro n; apply proj_dist_term_nonneg).
  assert (H1 : forall n, proj_dist_term M x y n <= Qpow (1 # 2) n)
    by (intro n; apply proj_dist_term_bounded).
  split; [ exact H0 | split; [ exact H1 | ] ].
  apply dominated_series_cauchy_constructive; assumption.
Qed.

(* ★ the explicit modulus: the tail beyond stage N is at most (1/2)^N *)
Theorem frechet_tail_modulus :
  forall (M : MetricProjSys) (x y : ProjElem (mps_sys M)) (N k : nat), (N <= k)%nat ->
  0 <= proj_dist_partial M x y k - proj_dist_partial M x y N /\
  proj_dist_partial M x y k - proj_dist_partial M x y N <= Qpow (1 # 2) N.
Proof.
  intros M x y N k Hk. unfold proj_dist_partial.
  replace k with (N + (k - N))%nat by lia.
  destruct (geometric_tail (proj_dist_term M x y)
              (fun n => proj_dist_term_nonneg M x y n)
              (fun n => proj_dist_term_bounded M x y n) N (k - N)) as [T1 T2].
  assert (Hpos : 0 <= Qpow (1 # 2) (N + (k - N))) by (apply Qpow_nonneg; lra).
  split; lra.
Qed.

(* ===================================================================== *)
(*  2. Экземпляр метрической башни                                          *)
(* ===================================================================== *)

(* the distance |x - y| capped at 1 *)
Definition capd (x y : Q) : Q := Qmin (Qabs (x - y)) 1.

Lemma capd_cases : forall x y,
  (Qabs (x - y) <= 1 /\ capd x y == Qabs (x - y)) \/ (1 <= Qabs (x - y) /\ capd x y == 1).
Proof.
  intros x y. unfold capd. destruct (Q.min_spec (Qabs (x - y)) 1) as [[H1 H2] | [H1 H2]].
  - left. split; [ lra | exact H2 ].
  - right. split; [ exact H1 | exact H2 ].
Qed.

Lemma capd_triangle : forall x y z, capd x z <= capd x y + capd y z.
Proof.
  intros x y z.
  assert (T : Qabs (x - z) <= Qabs (x - y) + Qabs (y - z)).
  { setoid_replace (x - z) with ((x - y) + (y - z)) by ring. apply Qabs_triangle. }
  pose proof (Qabs_nonneg (x - y)) as N1. pose proof (Qabs_nonneg (y - z)) as N2.
  destruct (capd_cases x z) as [[A1 A2] | [A1 A2]];
  destruct (capd_cases x y) as [[B1 B2] | [B1 B2]];
  destruct (capd_cases y z) as [[C1 C2] | [C1 C2]]; lra.
Qed.

(* ★ the constant tower over Q is a metric projective system *)
Definition Q_metric_tower : MetricProjSys.
Proof.
  refine (mkMetricProjSys Q_tower (fun _ x y => capd x y) _ _ _ _ _ _ _).
  - intros n x y. pose proof (Qabs_nonneg (x - y)).
    destruct (capd_cases x y) as [[A1 A2] | [A1 A2]]; lra.
  - intros n x y. unfold capd.
    setoid_replace (y - x) with (- (x - y)) by ring. rewrite Qabs_opp. reflexivity.
  - intros n x. unfold capd. setoid_replace (x - x) with 0 by ring. reflexivity.
  - intros n x y z. apply capd_triangle.
  - intros n x1 x2 y1 y2 Hx Hy. simpl in Hx, Hy. unfold capd. rewrite Hx, Hy. reflexivity.
  - intros n x y. simpl. apply Qle_refl.
  - intros n x y. destruct (capd_cases x y) as [[A1 A2] | [A1 A2]]; lra.
Defined.

(* the Fréchet partial sums of this tower are Cauchy — an instance of
   ProjectiveLimit.frechet_partials_cauchy *)
Corollary Q_metric_tower_frechet_cauchy : forall x y : ProjElem (mps_sys Q_metric_tower),
  is_cauchy (proj_dist_partial Q_metric_tower x y).
Proof. intros x y. apply frechet_partials_cauchy. Qed.

(* ===================================================================== *)
(*  3. Дуги окружности как проективная система                              *)
(* ===================================================================== *)

(* stage n: the index k of an arc of stage n (between the parameters
   k * 2^(-n) - 1 and (k+1) * 2^(-n) - 1); the projection sends an arc of
   stage n+1 to the arc of stage n that contains it *)
Definition arc_tower : ProjSys :=
  mkProjSys (fun _ => nat) (fun _ => @eq nat)
    (fun _ x => eq_refl) (fun _ x y H => eq_sym H)
    (fun _ x y z H1 H2 => eq_trans H1 H2)
    (fun _ k => Nat.div2 k) (fun _ x y H => f_equal Nat.div2 H).

Definition arc_bit (b : nat -> bool) (n : nat) : nat := if b n then 1%nat else 0%nat.

Fixpoint arc_idx (b : nat -> bool) (n : nat) : nat :=
  match n with
  | O => arc_bit b O
  | S k => (2 * arc_idx b k + arc_bit b (S k))%nat
  end.

(* every sequence of binary choices is a compatible thread of the tower *)
Definition arc_thread (b : nat -> bool) : ProjElem arc_tower.
Proof.
  refine (@mkProjElem arc_tower (arc_idx b) _).
  intro n. simpl. unfold arc_bit. destruct (b (S n)).
  - replace (arc_idx b n + (arc_idx b n + 0) + 1)%nat with (S (2 * arc_idx b n)) by lia.
    apply Nat.div2_succ_double.
  - replace (arc_idx b n + (arc_idx b n + 0) + 0)%nat with (2 * arc_idx b n)%nat by lia.
    apply Nat.div2_double.
Defined.

(* the left end of the arc, as a parameter of the circle *)
Definition tpar (b : nat -> bool) (n : nat) : Q :=
  inject_Z (Z.of_nat (arc_idx b n)) * half_pow n - 1.

(* the arcs of a thread are nested ... *)
Theorem thread_arcs_nested : forall b n,
  tpar b n <= tpar b (S n) /\
  tpar b (S n) + half_pow (S n) <= tpar b n + half_pow n.
Proof.
  intros b n. unfold tpar.
  change (arc_idx b (S n)) with (2 * arc_idx b n + arc_bit b (S n))%nat.
  change (half_pow (S n)) with ((1 # 2) * half_pow n).
  pose proof (half_pow_pos n) as Hh.
  rewrite Nat2Z.inj_add, Nat2Z.inj_mul, inject_Z_plus, inject_Z_mult.
  change (inject_Z (Z.of_nat 2)) with 2.
  set (K := inject_Z (Z.of_nat (arc_idx b n))). set (h := half_pow n) in *.
  unfold arc_bit. destruct (b (S n)).
  - change (inject_Z (Z.of_nat 1)) with 1.
    setoid_replace ((2 * K + 1) * ((1 # 2) * h)) with (K * h + (1 # 2) * h) by ring.
    split; lra.
  - change (inject_Z (Z.of_nat 0)) with 0.
    setoid_replace ((2 * K + 0) * ((1 # 2) * h)) with (K * h) by ring.
    split; lra.
Qed.

Lemma thread_within : forall b k n,
  tpar b n <= tpar b (n + k) /\ tpar b (n + k) + half_pow (n + k) <= tpar b n + half_pow n.
Proof.
  intros b k n. induction k as [ | k IH ].
  - rewrite Nat.add_0_r. split; apply Qle_refl.
  - rewrite Nat.add_succ_r. destruct IH as [I1 I2].
    destruct (thread_arcs_nested b (n + k)) as [N1 N2]. split; lra.
Qed.

(* ... stay inside the parameter segment [-1, 1] of the right half-circle ... *)
Theorem thread_param_range : forall b n, -1 <= tpar b n /\ tpar b n + half_pow n <= 1.
Proof.
  intros b n. destruct (thread_within b n 0) as [I1 I2]. simpl in I1, I2.
  assert (H0 : tpar b 0 == -1 \/ tpar b 0 == 0).
  { unfold tpar. simpl. unfold arc_bit. destruct (b 0%nat); [ right | left ]; vm_compute; reflexivity. }
  change (half_pow 0) with 1 in I2.
  destruct H0 as [ H0 | H0 ]; rewrite H0 in I1, I2; split; lra.
Qed.

(* ... and shrink: the thread is a Cauchy process of parameters, i.e. a point of the arc *)
Theorem thread_is_cauchy_point : forall b n m, (n <= m)%nat ->
  0 <= tpar b m - tpar b n /\ tpar b m - tpar b n <= half_pow n.
Proof.
  intros b n m H. replace m with (n + (m - n))%nat by lia.
  destruct (thread_within b (m - n) n) as [I1 I2].
  pose proof (half_pow_pos (n + (m - n))). split; lra.
Qed.
