(** * ReggeDeficit.v — The Regge deficit of a vertex in units of pi; its total
      over a lattice in closed form; the Gauss–Bonnet theorem for the lattice
      (Part XII, chapters 2 and 5: "Regge curvature as discrete gravity")

    Elements: a vertex of valence k (the number of equilateral triangles
              meeting there); a lattice of K vertices with a valence function;
              the counts E and F of edges and triangles.
    Roles:    the deficit of a vertex ([ProcessRegge.deficit_angle]) =
              role-curvature at the vertex, written in the file with the
              approximation pi ~ 22/7; the same deficit in units of pi =
              the rational number 2 - k/3; the sum of the valences =
              role-count of the corners of all triangles.
    Rules:    deficit = 2 pi - k (pi / 3); every triangle has three corners
              (the valences sum to 3F) and three sides, every edge borders two
              triangles (2E = 3F).

    ============ E/R/R разбор ============
      Rules (L5): дефект вершины валентности k равен 2π − k·π/3; сумма
                  валентностей равна 3F; 2E = 3F.
      Roles (L4): дефект — роль-кривизна в вершине; его значение в единицах π
                  — рациональное число 2 − k/3; сумма валентностей — роль-счёт
                  углов всех треугольников.
      Elements  : конечные данные (L1 + P4): число вершин, функция валентностей,
                  числа рёбер и треугольников.
    ДИАГНОСТИКА P4: приближение π ≈ 22/7, вписанное в определения файла
    `ProcessRegge.v`, вынесено за скобку: дефект равен приближению π, умноженному
    на рациональное число 2 − k/3, и это число есть дефект главы 12.2
    (`DiscreteGaussBonnet.vertex_defect_pi`). Два определения дефекта, стоявшие в
    формализации раздельно, связаны теоремой. Содержательное утверждение — о
    рациональном числе 2 − k/3; значение π в него не входит.

    PROVED (all closed under the global context):
      - the deficit is pi_approx * (2 - k/3) ([deficit_in_units_of_pi_approx]);
        it is not the number 1/3 itself for valence 5
        ([deficit_5_is_not_one_third]);
      - ★ the deficit of [ProcessRegge.v] is pi_approx times the vertex defect
        of [DiscreteGaussBonnet.v] ([regge_deficit_is_gauss_bonnet_defect]);
      - the deficit vanishes iff the valence is 6, is positive iff the valence
        is below 6 ([deficit_zero_iff_valence_6], [deficit_pos_iff_valence_lt_6]);
      - the total deficit in closed form ([total_deficit_closed_form]);
      - ★ Gauss–Bonnet for the lattice: if the valences sum to 3F and
        2E = 3F, the total deficit is two_pi_approx * (K - E + F)
        ([regge_gauss_bonnet]); the icosahedron ([icosahedron_total_deficit],
        [icosahedron_regge_vs_gauss_bonnet]);
      - zero total deficit does not mean a flat lattice: valences 5 and 7
        ([zero_total_deficit_not_flat], [zero_action_not_flat]).

    NOT claimed: that a record [ReggeLattice] comes from a triangulation (the
    two counting premises are taken as premises); the area of a triangle as a
    rational number (the file uses the approximation sqrt 3 / 4 ~ 433/1000);
    the analogy of the Regge action with the Einstein–Hilbert action; the
    value of pi.

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lqa Lia ZArith List PeanoNat.
Import ListNotations.
From ToS Require Import process.ProcessCore.
From ToS Require Import process.ProcessRegge.
From ToS Require Import process.ProcessReggeVariation.
From ToS Require geometry.DiscreteGaussBonnet.
Module GB := DiscreteGaussBonnet.
Open Scope Q_scope.

(* ===================================================================== *)
(*  1. Дефект вершины в единицах π                                         *)
(* ===================================================================== *)

(* Дефект файла записан с приближением pi ~ 22/7; в единицах этого
       приближения он равен 2 - k/3 (как в geometry/DiscreteGaussBonnet.v). *)
Lemma deficit_in_units_of_pi_approx : forall k,
  deficit_angle k == pi_approx * (2 - inject_Z (Z.of_nat k) / 3).
Proof.
  intro k. unfold deficit_angle, two_pi_approx, equilateral_angle, pi_approx. field.
Qed.

Lemma deficit_5_is_not_one_third : ~ deficit_angle 5 == 1 # 3.
Proof. rewrite deficit_5. unfold Qeq. simpl. lia. Qed.

(* Обе стороны: дефект вершины нулевой <=> валентность 6; положителен <=> меньше 6. *)
Theorem deficit_zero_iff_valence_6 : forall k, deficit_angle k == 0 <-> k = 6%nat.
Proof.
  intro k. split.
  - intro H. destruct (lt_eq_lt_dec k 6) as [[Hlt | Heq] | Hgt].
    + pose proof (deficit_positive k Hlt). lra.
    + exact Heq.
    + pose proof (deficit_negative k Hgt). lra.
  - intros ->. apply deficit_flat.
Qed.

Theorem deficit_pos_iff_valence_lt_6 : forall k, 0 < deficit_angle k <-> (k < 6)%nat.
Proof.
  intro k. split.
  - intro H. destruct (lt_eq_lt_dec k 6) as [[Hlt | Heq] | Hgt].
    + exact Hlt.
    + subst k. pose proof deficit_flat. lra.
    + pose proof (deficit_negative k Hgt). lra.
  - apply deficit_positive.
Qed.

(* ===================================================================== *)
(*  2. Сумма дефектов решётки; теорема Гаусса — Бонне                         *)
(* ===================================================================== *)

(* Сумма дефектов в замкнутом виде и дискретная теорема Гаусса — Бонне
       для всякой решётки записи ReggeLattice, происходящей из замкнутой
       триангуляции (сумма валентностей 3F, 2E = 3F): сумма дефектов = 2 pi (V - E + F). *)
Definition valence_sum (K : nat) (val : nat -> nat) : nat :=
  fold_left (fun acc v => (acc + val v)%nat) (seq 0 K) 0%nat.

Lemma valence_sum_S : forall K val,
  valence_sum (S K) val = (valence_sum K val + val K)%nat.
Proof. intros. unfold valence_sum. rewrite seq_S, fold_left_app. simpl. reflexivity. Qed.

Lemma total_deficit_sum_S : forall K val,
  total_deficit_sum (S K) val == total_deficit_sum K val + deficit_angle (val K).
Proof.
  intros. unfold total_deficit_sum. rewrite seq_S, fold_left_app. simpl. reflexivity.
Qed.

Theorem total_deficit_closed_form : forall K val,
  total_deficit_sum K val ==
  inject_Z (Z.of_nat K) * two_pi_approx
  - inject_Z (Z.of_nat (valence_sum K val)) * equilateral_angle.
Proof.
  induction K as [|K IH]; intro val.
  - unfold total_deficit_sum, valence_sum. simpl. ring.
  - rewrite total_deficit_sum_S, valence_sum_S, IH. unfold deficit_angle.
    rewrite Nat2Z.inj_succ, Nat2Z.inj_add. unfold Z.succ. rewrite !inject_Z_plus.
    change (inject_Z 1) with 1. ring.
Qed.

Theorem regge_gauss_bonnet : forall (K E F : nat) (val : nat -> nat),
  (2 * E = 3 * F)%nat -> valence_sum K val = (3 * F)%nat ->
  total_deficit_sum K val ==
  two_pi_approx * (inject_Z (Z.of_nat K) - inject_Z (Z.of_nat E) + inject_Z (Z.of_nat F)).
Proof.
  intros K E F val HE HV. rewrite total_deficit_closed_form, HV.
  assert (HE' : inject_Z (Z.of_nat (2 * E)) == inject_Z (Z.of_nat (3 * F)))
    by (rewrite HE; reflexivity).
  rewrite !Nat2Z.inj_mul, !inject_Z_mult in HE'.
  rewrite Nat2Z.inj_mul, inject_Z_mult.
  change (inject_Z (Z.of_nat 2)) with 2 in HE'.
  change (inject_Z (Z.of_nat 3)) with 3 in HE' |- *.
  unfold two_pi_approx, equilateral_angle.
  set (k := inject_Z (Z.of_nat K)) in *. set (e := inject_Z (Z.of_nat E)) in *.
  set (f := inject_Z (Z.of_nat F)) in *. lra.
Qed.

(* Пример: икосаэдр — 12 вершин валентности 5, E = 30, F = 20: сумма дефектов 2*(44/7). *)
Lemma icosahedron_total_deficit :
  total_deficit_sum 12 (fun _ => 5%nat) == two_pi_approx * 2.
Proof.
  rewrite (regge_gauss_bonnet 12 30 20) by reflexivity.
  vm_compute. reflexivity.
Qed.

(* «Плоское => нуль» — одна сторона: нулевое действие не означает плоской решётки. *)
Definition val57 (v : nat) : nat := match v with O => 5%nat | _ => 7%nat end.

Lemma zero_total_deficit_not_flat :
  total_deficit_sum 2 val57 == 0 /\ val57 0%nat <> 6%nat /\ val57 1%nat <> 6%nat.
Proof. split; [ vm_compute; reflexivity | split; discriminate ]. Qed.

Lemma zero_action_not_flat : forall ell Hpos,
  regge_action (mkRegge 2 val57 ell Hpos) == 0.
Proof.
  intros ell Hpos. unfold regge_action.
  assert (H : total_deficit (mkRegge 2 val57 ell Hpos) == 0) by (vm_compute; reflexivity).
  rewrite H. ring.
Qed.

(* ===================================================================== *)
(*  3. Связь с дефектом главы 12.2                                         *)
(* ===================================================================== *)

Lemma regge_deficit_is_gauss_bonnet_defect : forall k,
  deficit_angle k == pi_approx * GB.vertex_defect_pi k GB.tri_angle.
Proof.
  intro k. unfold deficit_angle, two_pi_approx, equilateral_angle, pi_approx,
    GB.vertex_defect_pi, GB.tri_angle. ring.
Qed.

Lemma icosahedron_regge_vs_gauss_bonnet :
  total_deficit_sum 12 (fun _ => 5%nat) == pi_approx * GB.total_defect_pi 12 5 GB.tri_angle.
Proof. vm_compute. reflexivity. Qed.
