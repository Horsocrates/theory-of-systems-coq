(** * GeometricGalerkinCayleyNS.v — Geometric 2D & 3D Leray-Helmholtz Projectors,
      Derivation of Zero 2D Vortex Stretching for Arbitrary Mode Truncations,
      Triad-Selected 3D Small-Data Invariant Region, and Unconditionally Stable
      Crank-Nicolson-Cayley Integrator over Q (Part IX, chapter 5)

    Elements: lattice wavevectors k in Z^2 \ {0} and Z^3 \ {0}; rational velocity
              and vorticity mode amplitudes a_k, omega_k; 3D triad-filtered
              couplings; strictly coercive K x K rational matrices M = I + (dt/2)(nu D - L).
    Roles:    [leray2], [leray3] = role-incompressibility projectors eliminating
              pressure gradients; [B_geo2d], [B_vort2d] = role-2D Euler-Kraichnan
              and Biot-Savart vorticity couplings; [nl_triad_sel] = role-resonant
              triad filter l + m = k; [cn_cayley_step] = role-defect-free
              semi-implicit time step.
    Rules:    (1) Rational Helmholtz-Leray orthogonal split v = P(k)v + p_k k
                  with 1 polarization in 2D (streamfunction) vs 2 orthogonal
                  polarizations in 3D (enabling genuine vortex stretching);
              (2) Cyclic determinant + algebraic identities (l-m)+(m-i)+(i-l)=0
                  and i(l-m)+l(m-i)+m(i-l)=0 derive BOTH energy conservation AND
                  stretch_2D == 0 geometrically for EVERY K and wavevector list;
              (3) Partial-fraction identity sum_{l=1}^{k-1} 1/(l(k-l)) = 2 H_{k-1}/k
                  with 2 H_{k-1} <= k closes the 3D small-data trap |a_k| <= nu/(C_B k);
              (4) Schur-complement preservation of strict coercivity <v, Mv> >= ||v||^2
                  gives a total pivotless Q-solver for Crank-Nicolson-Cayley with
                  EXACT discrete Leray energy equality E^{n+1} + 2 nu dt Omega = E^n
                  for ALL dt >= 0 and ALL K, unconditionally feeding discrete Markov.

    ============ E/R/R разбор ============
      Rules (L5): ортогональное разложение Гельмгольца–Лере v = P(k)v + p_k k;
                  циклическое тождество детерминанта на резонансных триадах
                  k_i + k_l + k_m = 0 даёт и сохранение энергии, и нулевое
                  вытяжение энстрофии в 2D при любом K; разложение на простые
                  дроби 1/(l(k-l)) = (1/k)(1/l + 1/(k-l)) и 2 H_{k-1} <= k
                  замыкают 3D-ловушку малых данных; сохранение коэрцитивности
                  дополнением Шура даёт точное дискретное равенство энергии
                  Кранка–Николсона–Кэли при всех dt >= 0 и K.
      Roles (L4): leray2 / leray3 — роль-проектор несжимаемости (исключение
                  давления); 1 поляризация в 2D vs 2 ортогональные поляризации
                  в 3D — роль-геометрический источник вытяжения вихря;
                  nl_triad_sel — роль-правило отбора резонансных триад;
                  cn_cayley_step — роль-бездефектный полунеявный шаг по времени.
      Elements  : целочисленные волновые векторы Z^2 \ {0}, Z^3 \ {0},
                  рациональные модальные состояния и конечные коэрцитивные
                  матрицы на каждом конечном шаге (L1 + P4).
    ДИАГНОСТИКА P4: вся динамика разворачивается над Q на конечном числе мод K
    и конечном числе шагов n; непрерывный предел K -> infinity, dt -> 0, слабые
    решения Лере–Хопфа в L^2 / Соболеве и проблема тысячелетия остаются честным
    роль-пределом и открытой границей.

    NOT claimed: unconditional 3D regularity for arbitrary initial data (the
    Clay Millennium Problem remains open); passage to the K -> infinity, dt -> 0
    continuum limit in Sobolev / L^2 function spaces; emptiness of the singular
    time set in the continuum (only the finite-sample Markov measure bound
    dt * count_large <= E(a0) / (2 nu M) is proved).

    STATUS: 69 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Qabs Lia ZArith Lqa PeanoNat Bool.
From ToS Require Import navier_stokes.GridFunction.
From ToS Require Import navier_stokes.GalerkinSystem.
From ToS Require Import navier_stokes.EnergyEstimate.
From ToS Require Import navier_stokes.TriadicInteraction.
From ToS Require Import navier_stokes.PerModeBound.
From ToS Require Import navier_stokes.InvariantRegion.
From ToS Require Import navier_stokes.FatouRegularity.
From ToS Require Import navier_stokes.GalerkinAdvection.
From ToS Require Import navier_stokes.GalerkinEnergyEstimate.
From ToS Require Import navier_stokes.GalerkinEnstrophyRegion.
From ToS Require navier_stokes.Vorticity.

Open Scope Q_scope.

(* ===================================================================== *)
(*  PART I: GEOMETRIC 2D & 3D LERAY-HELMHOLTZ PROJECTORS, PRESSURE       *)
(*          ELIMINATION, AND DIMENSIONAL POLARIZATION CONTRAST OVER Q    *)
(* ===================================================================== *)

(* ---- Section 1A: 2D Lattice Wavevectors, Leray Projector, & Streamfunction *)

Definition ZVec2 := (Z * Z)%type.
Definition QVec2 := (Q * Q)%type.

Definition qvec2_eq (u v : QVec2) : Prop :=
  fst u == fst v /\ snd u == snd v.

Definition qvec2_add (u v : QVec2) : QVec2 :=
  (fst u + fst v, snd u + snd v).

Definition qvec2_sub (u v : QVec2) : QVec2 :=
  (fst u - fst v, snd u - snd v).

Definition qvec2_scale (c : Q) (u : QVec2) : QVec2 :=
  (c * fst u, c * snd u).

Definition qdot2 (u v : QVec2) : Q :=
  fst u * fst v + snd u * snd v.

Definition qnorm2_sq (u : QVec2) : Q := qdot2 u u.

Definition zvec2_to_Q (k : ZVec2) : QVec2 :=
  (inject_Z (fst k), inject_Z (snd k)).

Definition zvec2_norm2 (k : ZVec2) : Q :=
  qnorm2_sq (zvec2_to_Q k).

Definition zvec2_nonzero (k : ZVec2) : Prop :=
  (fst k <> 0 \/ snd k <> 0)%Z.

Lemma z_pos_to_Q : forall z : Z, (0 < z)%Z -> 0 < inject_Z z.
Proof. intros z Hz; unfold Qlt, inject_Z; simpl; lia. Qed.

Lemma z_nonneg_to_Q : forall z : Z, (0 <= z)%Z -> 0 <= inject_Z z.
Proof. intros z Hz; unfold Qle, inject_Z; simpl; lia. Qed.

Lemma zvec2_norm2_eq_Z : forall k : ZVec2,
  zvec2_norm2 k == inject_Z (fst k * fst k + snd k * snd k)%Z.
Proof.
  intros [k1 k2]; unfold zvec2_norm2, qnorm2_sq, qdot2, zvec2_to_Q; cbn [fst snd].
  rewrite inject_Z_plus, !inject_Z_mult; reflexivity.
Qed.

Lemma zvec2_norm2_nonneg : forall k : ZVec2, 0 <= zvec2_norm2 k.
Proof.
  intros [k1 k2]; rewrite zvec2_norm2_eq_Z; cbn [fst snd].
  apply z_nonneg_to_Q; nia.
Qed.

Lemma zvec2_norm2_pos : forall k : ZVec2,
  zvec2_nonzero k -> 0 < zvec2_norm2 k.
Proof.
  intros [k1 k2] Hnz; rewrite zvec2_norm2_eq_Z; cbn [fst snd] in *.
  unfold zvec2_nonzero in Hnz; cbn [fst snd] in Hnz.
  apply z_pos_to_Q; nia.
Qed.

(** Fourier-mode pressure coefficient p_k = (k . v) / |k|^2 and 2D Leray projector *)
Definition pressure_mode2 (k : ZVec2) (v : QVec2) : Q :=
  qdot2 (zvec2_to_Q k) v / zvec2_norm2 k.

Definition leray2 (k : ZVec2) (v : QVec2) : QVec2 :=
  qvec2_sub v (qvec2_scale (pressure_mode2 k v) (zvec2_to_Q k)).

(** ★★ 2D HELMHOLTZ-LERAY PROJECTOR & PRESSURE ELIMINATION (0 AXIOMS) *)
Theorem leray2_properties : forall (k : ZVec2) (v w : QVec2) (p : Q),
  zvec2_nonzero k ->
  (* 1. Divergence-free (incompressibility k . P(k)v == 0) *)
  qdot2 (zvec2_to_Q k) (leray2 k v) == 0 /\
  (* 2. Idempotence P(k)(P(k)v) == P(k)v *)
  qvec2_eq (leray2 k (leray2 k v)) (leray2 k v) /\
  (* 3. Symmetry <P(k)v, w> == <v, P(k)w> *)
  qdot2 (leray2 k v) w == qdot2 v (leray2 k w) /\
  (* 4. Exact pressure-gradient elimination P(k)(p * k) == (0, 0) *)
  qvec2_eq (leray2 k (qvec2_scale p (zvec2_to_Q k))) (0, 0) /\
  (* 5. Orthogonal Helmholtz energy split ||v||^2 == ||P(k)v||^2 + |k|^2 p_k^2 *)
  qnorm2_sq v == qnorm2_sq (leray2 k v) + zvec2_norm2 k * (pressure_mode2 k v * pressure_mode2 k v).
Proof.
  intros [k1 k2] [v1 v2] [w1 w2] p Hnz.
  pose proof (zvec2_norm2_pos (k1, k2) Hnz) as Hpos.
  unfold leray2, pressure_mode2, zvec2_norm2, qnorm2_sq, qdot2,
         qvec2_eq, qvec2_sub, qvec2_scale, zvec2_to_Q in *;
    cbn [fst snd] in *.
  set (kq1 := inject_Z k1) in *; set (kq2 := inject_Z k2) in *.
  split; [| split; [| split; [| split]]].
  - field; lra.
  - split; field; lra.
  - field; lra.
  - split; field; lra.
  - field; lra.
Qed.

(** ★★ 2D STREAMFUNCTION PARAMETRIZATION (1 DEGREE OF FREEDOM PER MODE):
       For k != (0,0), k . u == 0 IFF u == (-k_2 * psi, k_1 * psi) for a
       rational streamfunction mode psi = (-k_2 u_1 + k_1 u_2) / |k|^2! *)
Definition stream_perp2 (k : ZVec2) (psi : Q) : QVec2 :=
  (- inject_Z (snd k) * psi, inject_Z (fst k) * psi).

Theorem incomp2_iff_streamfunction : forall (k : ZVec2) (u : QVec2),
  zvec2_nonzero k ->
  (qdot2 (zvec2_to_Q k) u == 0 <->
   exists psi : Q, qvec2_eq u (stream_perp2 k psi)).
Proof.
  intros [k1 k2] [u1 u2] Hnz.
  pose proof (zvec2_norm2_pos (k1, k2) Hnz) as Hpos.
  unfold zvec2_norm2, qnorm2_sq, qdot2, qvec2_eq, stream_perp2, zvec2_to_Q in *;
    cbn [fst snd] in *.
  set (kq1 := inject_Z k1) in *; set (kq2 := inject_Z k2) in *.
  split.
  - intro Hdiv.
    exists ((- kq2 * u1 + kq1 * u2) / (kq1 * kq1 + kq2 * kq2)).
    split.
    + apply Qeq_trans with (((kq1 * kq1 + kq2 * kq2) * u1 - kq1 * (kq1 * u1 + kq2 * u2)) /
                            (kq1 * kq1 + kq2 * kq2));
        [rewrite Hdiv; field; lra | field; lra].
    + apply Qeq_trans with (((kq1 * kq1 + kq2 * kq2) * u2 - kq2 * (kq1 * u1 + kq2 * u2)) /
                            (kq1 * kq1 + kq2 * kq2));
        [rewrite Hdiv; field; lra | field; lra].
  - intros [psi [Hu1 Hu2]]. rewrite Hu1, Hu2; ring.
Qed.

(* ---- Section 1B: 3D Lattice Wavevectors, Leray Projector, & 2 Polarizations *)

Definition ZVec3 := (Z * Z * Z)%type.
Definition QVec3 := (Q * Q * Q)%type.

Definition q3_x (u : QVec3) : Q := fst (fst u).
Definition q3_y (u : QVec3) : Q := snd (fst u).
Definition q3_z (u : QVec3) : Q := snd u.

Definition z3_x (k : ZVec3) : Z := fst (fst k).
Definition z3_y (k : ZVec3) : Z := snd (fst k).
Definition z3_z (k : ZVec3) : Z := snd k.

Definition qvec3_eq (u v : QVec3) : Prop :=
  q3_x u == q3_x v /\ q3_y u == q3_y v /\ q3_z u == q3_z v.

Definition qvec3_sub (u v : QVec3) : QVec3 :=
  (q3_x u - q3_x v, q3_y u - q3_y v, q3_z u - q3_z v).

Definition qvec3_scale (c : Q) (u : QVec3) : QVec3 :=
  (c * q3_x u, c * q3_y u, c * q3_z u).

Definition qdot3 (u v : QVec3) : Q :=
  q3_x u * q3_x v + q3_y u * q3_y v + q3_z u * q3_z v.

Definition qnorm3_sq (u : QVec3) : Q := qdot3 u u.

Definition zvec3_to_Q (k : ZVec3) : QVec3 :=
  (inject_Z (z3_x k), inject_Z (z3_y k), inject_Z (z3_z k)).

Definition zvec3_norm2 (k : ZVec3) : Q := qnorm3_sq (zvec3_to_Q k).

Definition zvec3_nonzero (k : ZVec3) : Prop :=
  (z3_x k <> 0 \/ z3_y k <> 0 \/ z3_z k <> 0)%Z.

Lemma zvec3_norm2_pos : forall k : ZVec3,
  zvec3_nonzero k -> 0 < zvec3_norm2 k.
Proof.
  intros [[k1 k2] k3] Hnz.
  unfold zvec3_nonzero, zvec3_norm2, qnorm3_sq, qdot3, zvec3_to_Q,
         q3_x, q3_y, q3_z, z3_x, z3_y, z3_z in *; cbn [fst snd] in *.
  assert (Heq : inject_Z k1 * inject_Z k1 + inject_Z k2 * inject_Z k2 +
                inject_Z k3 * inject_Z k3 ==
                inject_Z (k1 * k1 + k2 * k2 + k3 * k3)%Z)
    by (rewrite !inject_Z_plus, !inject_Z_mult; ring).
  pose proof (z_pos_to_Q (k1 * k1 + k2 * k2 + k3 * k3)%Z ltac:(nia)); lra.
Qed.

Definition pressure_mode3 (k : ZVec3) (v : QVec3) : Q :=
  qdot3 (zvec3_to_Q k) v / zvec3_norm2 k.

Definition leray3 (k : ZVec3) (v : QVec3) : QVec3 :=
  qvec3_sub v (qvec3_scale (pressure_mode3 k v) (zvec3_to_Q k)).

(** ★★ 3D HELMHOLTZ-LERAY PROJECTOR & PRESSURE ELIMINATION (0 AXIOMS) *)
Theorem leray3_properties : forall (k : ZVec3) (v w : QVec3) (p : Q),
  zvec3_nonzero k ->
  qdot3 (zvec3_to_Q k) (leray3 k v) == 0 /\
  qvec3_eq (leray3 k (leray3 k v)) (leray3 k v) /\
  qdot3 (leray3 k v) w == qdot3 v (leray3 k w) /\
  qvec3_eq (leray3 k (qvec3_scale p (zvec3_to_Q k))) (0, 0, 0) /\
  qnorm3_sq v == qnorm3_sq (leray3 k v) + zvec3_norm2 k * (pressure_mode3 k v * pressure_mode3 k v).
Proof.
  intros [[k1 k2] k3] [[v1 v2] v3] [[w1 w2] w3] p Hnz.
  pose proof (zvec3_norm2_pos (k1, k2, k3) Hnz) as Hpos.
  unfold leray3, pressure_mode3, zvec3_norm2, qnorm3_sq, qdot3,
         qvec3_eq, qvec3_sub, qvec3_scale, zvec3_to_Q,
         q3_x, q3_y, q3_z, z3_x, z3_y, z3_z in *; cbn [fst snd] in *.
  set (kq1 := inject_Z k1) in *; set (kq2 := inject_Z k2) in *; set (kq3 := inject_Z k3) in *.
  split; [| split; [| split; [| split]]].
  - field; lra.
  - split; [field; lra | split; field; lra].
  - field; lra.
  - split; [field; lra | split; field; lra].
  - field; lra.
Qed.

(** Two explicit rational orthogonal divergence-free polarizations for every k != 0 in Z^3! *)
Definition pol3_e1 (k : ZVec3) : QVec3 :=
  if ((z3_x k =? 0)%Z && (z3_y k =? 0)%Z)
  then (1, 0, 0)
  else (- inject_Z (z3_y k), inject_Z (z3_x k), 0).

Definition pol3_e2 (k : ZVec3) : QVec3 :=
  if ((z3_x k =? 0)%Z && (z3_y k =? 0)%Z)
  then (0, 1, 0)
  else (- inject_Z (z3_x k) * inject_Z (z3_z k),
        - inject_Z (z3_y k) * inject_Z (z3_z k),
        inject_Z (z3_x k) * inject_Z (z3_x k) + inject_Z (z3_y k) * inject_Z (z3_y k)).

(** ★★ 3D TWO-POLARIZATION THEOREM (WHY 3D DIFFERS FROM 2D):
       Every nonzero wavevector k in Z^3 admits TWO nonzero, mutually orthogonal,
       divergence-free rational velocity polarizations e1(k), e2(k) in Q^3! *)
Theorem incomp3_two_orthogonal_polarizations : forall k : ZVec3,
  zvec3_nonzero k ->
  0 < qnorm3_sq (pol3_e1 k) /\
  0 < qnorm3_sq (pol3_e2 k) /\
  qdot3 (zvec3_to_Q k) (pol3_e1 k) == 0 /\
  qdot3 (zvec3_to_Q k) (pol3_e2 k) == 0 /\
  qdot3 (pol3_e1 k) (pol3_e2 k) == 0.
Proof.
  intros [[k1 k2] k3] Hnz.
  unfold zvec3_nonzero, pol3_e1, pol3_e2, zvec3_to_Q, qnorm3_sq, qdot3,
         q3_x, q3_y, q3_z, z3_x, z3_y, z3_z in *; cbn [fst snd] in *.
  destruct ((k1 =? 0)%Z && (k2 =? 0)%Z) eqn:Ez; cbn [fst snd].
  - apply Bool.andb_true_iff in Ez; destruct Ez as [Ek1 Ek2].
    apply Z.eqb_eq in Ek1; apply Z.eqb_eq in Ek2; subst k1 k2.
    change (inject_Z 0) with 0.
    split; [lra | split; [lra | split; [ring | split; ring]]].
  - apply Bool.andb_false_iff in Ez.
    assert (H12_Z : (0 < k1 * k1 + k2 * k2)%Z)
      by (destruct Ez as [E|E]; apply Z.eqb_neq in E; nia).
    assert (H123_Z : (0 < k1 * k1 + k2 * k2 + k3 * k3)%Z) by nia.
    assert (H12 : 0 < inject_Z k1 * inject_Z k1 + inject_Z k2 * inject_Z k2).
    { pose proof (z_pos_to_Q _ H12_Z); rewrite inject_Z_plus, !inject_Z_mult in *; lra. }
    assert (H123 : 0 < inject_Z k1 * inject_Z k1 + inject_Z k2 * inject_Z k2 +
                       inject_Z k3 * inject_Z k3).
    { pose proof (z_pos_to_Q _ H123_Z); rewrite !inject_Z_plus, !inject_Z_mult in *; lra. }
    split; [nra | split; [| split; [ring | split; ring]]].
    assert (He2 :
      (- inject_Z k1 * inject_Z k3) * (- inject_Z k1 * inject_Z k3) +
      (- inject_Z k2 * inject_Z k3) * (- inject_Z k2 * inject_Z k3) +
      (inject_Z k1 * inject_Z k1 + inject_Z k2 * inject_Z k2) *
      (inject_Z k1 * inject_Z k1 + inject_Z k2 * inject_Z k2) ==
      (inject_Z k1 * inject_Z k1 + inject_Z k2 * inject_Z k2) *
      (inject_Z k1 * inject_Z k1 + inject_Z k2 * inject_Z k2 + inject_Z k3 * inject_Z k3))
      by ring.
    nra.
Qed.

(* ===================================================================== *)
(*  PART II: GEOMETRIC 2D EULER-KRAICHNAN GALERKIN SYSTEM & DERIVATION   *)
(*           OF stretch_2D == 0 FOR ARBITRARY K (CLOSING GAP IX-B.1)     *)
(* ===================================================================== *)

(* ---- Section 2A: General K-Mode 2D Kraichnan & Biot-Savart Couplings  *)

Definition zvec2_sum_zero (p q r : ZVec2) : bool :=
  ((fst p + fst q + fst r =? 0)%Z && (snd p + snd q + snd r =? 0)%Z).

Definition zcross2 (q r : ZVec2) : Q :=
  inject_Z (fst q * snd r - snd q * fst r)%Z.

Lemma zcross2_antisym : forall q r : ZVec2,
  zcross2 r q == - zcross2 q r.
Proof.
  intros [q1 q2] [r1 r2]; unfold zcross2; cbn [fst snd].
  rewrite <- inject_Z_opp.
  replace (- (q1 * r2 - q2 * r1))%Z with (r1 * q2 - r2 * q1)%Z by lia.
  reflexivity.
Qed.

(** Cyclic & skew symmetries of the 2D cross product on resonant triads p + q + r = 0 *)
Lemma zvec2_sum_zero_sym_ml : forall p q r : ZVec2,
  zvec2_sum_zero p q r = zvec2_sum_zero r q p.
Proof.
  intros [p1 p2] [q1 q2] [r1 r2]; unfold zvec2_sum_zero; cbn [fst snd].
  replace (r1 + q1 + p1)%Z with (p1 + q1 + r1)%Z by lia.
  replace (r2 + q2 + p2)%Z with (p2 + q2 + r2)%Z by lia.
  reflexivity.
Qed.

Lemma zvec2_sum_zero_sym_lm : forall p q r : ZVec2,
  zvec2_sum_zero p q r = zvec2_sum_zero p r q.
Proof.
  intros [p1 p2] [q1 q2] [r1 r2]; unfold zvec2_sum_zero; cbn [fst snd].
  replace (p1 + r1 + q1)%Z with (p1 + q1 + r1)%Z by lia.
  replace (p2 + r2 + q2)%Z with (p2 + q2 + r2)%Z by lia.
  reflexivity.
Qed.

Lemma zvec2_sum_zero_cyc : forall p q r : ZVec2,
  zvec2_sum_zero p q r = zvec2_sum_zero q r p.
Proof.
  intros [p1 p2] [q1 q2] [r1 r2]; unfold zvec2_sum_zero; cbn [fst snd].
  replace (q1 + r1 + p1)%Z with (p1 + q1 + r1)%Z by lia.
  replace (q2 + r2 + p2)%Z with (p2 + q2 + r2)%Z by lia.
  reflexivity.
Qed.

Lemma zcross2_resonant_cyc : forall p q r : ZVec2,
  zvec2_sum_zero p q r = true ->
  zcross2 q r == zcross2 r p /\ zcross2 q r == zcross2 p q.
Proof.
  intros [p1 p2] [q1 q2] [r1 r2] Hsum.
  unfold zvec2_sum_zero in Hsum; cbn [fst snd] in Hsum.
  apply Bool.andb_true_iff in Hsum; destruct Hsum as [H1 H2].
  apply Z.eqb_eq in H1; apply Z.eqb_eq in H2.
  unfold zcross2; cbn [fst snd].
  assert (E1 : (q1 * r2 - q2 * r1 = r1 * p2 - r2 * p1)%Z) by nia.
  assert (E2 : (q1 * r2 - q2 * r1 = p1 * q2 - p2 * q1)%Z) by nia.
  rewrite E1 at 1; rewrite E2; split; reflexivity.
Qed.

(** True 2D Geometric Euler-Kraichnan Velocity Coupling for ANY mode list modes : nat -> ZVec2 *)
Definition B_geo2d (modes : nat -> ZVec2) (i l m : nat) : Q :=
  if zvec2_sum_zero (modes i) (modes l) (modes m)
  then zcross2 (modes l) (modes m) * (zvec2_norm2 (modes l) - zvec2_norm2 (modes m))
  else 0.

(** Exact 2D Fourier-Biot-Savart Vorticity Coupling for ANY mode list modes : nat -> ZVec2:
    u_hat(k) = i k^perp omega_hat(k) / |k|^2 gives rational factor 1/|k_l|^2 - 1/|k_m|^2! *)
Definition B_vort2d (modes : nat -> ZVec2) (i l m : nat) : Q :=
  if zvec2_sum_zero (modes i) (modes l) (modes m)
  then zcross2 (modes l) (modes m) *
       (1 / zvec2_norm2 (modes l) - 1 / zvec2_norm2 (modes m))
  else 0.

Lemma sum3_cyc : forall K (h : nat -> nat -> nat -> Q),
  sum_Q_ns (fun i => sum_Q_ns (fun l => sum_Q_ns (fun m => h i l m) K) K) K ==
  sum_Q_ns (fun i => sum_Q_ns (fun l => sum_Q_ns (fun m => h m i l) K) K) K.
Proof.
  intros K h.
  transitivity (sum_Q_ns (fun l => sum_Q_ns (fun i => sum_Q_ns (fun m => h i l m) K) K) K).
  - apply (sum_ns_swap K K (fun i l => sum_Q_ns (fun m => h i l m) K)).
  - transitivity (sum_Q_ns (fun l => sum_Q_ns (fun m => sum_Q_ns (fun i => h i l m) K) K) K).
    + apply sum_ns_ext; intros l _; apply (sum_ns_swap K K (fun i m => h i l m)).
    + apply Qeq_refl.
Qed.

Lemma sum3_add : forall K (f g : nat -> nat -> nat -> Q),
  sum_Q_ns (fun i => sum_Q_ns (fun l => sum_Q_ns (fun m => f i l m + g i l m) K) K) K ==
  sum_Q_ns (fun i => sum_Q_ns (fun l => sum_Q_ns (fun m => f i l m) K) K) K +
  sum_Q_ns (fun i => sum_Q_ns (fun l => sum_Q_ns (fun m => g i l m) K) K) K.
Proof.
  intros K f g.
  transitivity (sum_Q_ns (fun i =>
    sum_Q_ns (fun l => sum_Q_ns (fun m => f i l m) K) K +
    sum_Q_ns (fun l => sum_Q_ns (fun m => g i l m) K) K) K).
  - apply sum_ns_ext; intros i _.
    transitivity (sum_Q_ns (fun l =>
      sum_Q_ns (fun m => f i l m) K + sum_Q_ns (fun m => g i l m) K) K).
    + apply sum_ns_ext; intros l _; apply sum_ns_add.
    + apply sum_ns_add.
  - apply sum_ns_add.
Qed.

(** Master cyclic vanishing lemma: if h i l m + h l m i + h m i l == 0, triple sum == 0 *)
Lemma sum3_cyc_zero : forall K (h : nat -> nat -> nat -> Q),
  (forall i l m, h i l m + (h l m i + h m i l) == 0) ->
  sum_Q_ns (fun i => sum_Q_ns (fun l => sum_Q_ns (fun m => h i l m) K) K) K == 0.
Proof.
  intros K h Hcyc.
  set (S := sum_Q_ns (fun i => sum_Q_ns (fun l => sum_Q_ns (fun m => h i l m) K) K) K).
  assert (Hc1 : S == sum_Q_ns (fun i => sum_Q_ns (fun l => sum_Q_ns (fun m => h m i l) K) K) K)
    by apply sum3_cyc.
  assert (Hc2 : S == sum_Q_ns (fun i => sum_Q_ns (fun l => sum_Q_ns (fun m => h l m i) K) K) K).
  { rewrite Hc1 at 1. apply (sum3_cyc K (fun i l m => h m i l)). }
  assert (H3S : 3 * S ==
    sum_Q_ns (fun i => sum_Q_ns (fun l =>
      sum_Q_ns (fun m => h i l m + (h l m i + h m i l)) K) K) K).
  { rewrite !sum3_add, <- Hc1, <- Hc2; unfold S; ring. }
  assert (Hzero :
    sum_Q_ns (fun i => sum_Q_ns (fun l =>
      sum_Q_ns (fun m => h i l m + (h l m i + h m i l)) K) K) K == 0).
  { transitivity (sum_Q_ns (fun _ => 0) K); [| apply sum_ns_zero_fn].
    apply sum_ns_ext; intros i _.
    transitivity (sum_Q_ns (fun _ => 0) K); [| apply sum_ns_zero_fn].
    apply sum_ns_ext; intros l _.
    transitivity (sum_Q_ns (fun _ => 0) K); [| apply sum_ns_zero_fn].
    apply sum_ns_ext; intros m _; apply Hcyc. }
  lra.
Qed.

(** ★★ GEOMETRIC 2D ENERGY CONSERVATION FOR ALL K AND ALL WAVEVECTOR SETS *)
Theorem b2d_energy_conserving : forall (modes : nat -> ZVec2) (K : nat),
  energy_conserving (B_geo2d modes) K.
Proof.
  intros modes K a. unfold nl.
  transitivity (sum_Q_ns (fun i => sum_Q_ns (fun l =>
    sum_Q_ns (fun m => B_geo2d modes i l m * a i * a l * a m) K) K) K).
  { apply sum_ns_ext; intros i _; rewrite <- sum_ns_scale.
    apply sum_ns_ext; intros l _; rewrite <- sum_ns_scale.
    apply sum_ns_ext; intros m _; ring. }
  apply sum3_cyc_zero; intros i l m; unfold B_geo2d.
  pose proof (zvec2_sum_zero_cyc (modes i) (modes l) (modes m)) as Ec1.
  pose proof (zvec2_sum_zero_cyc (modes l) (modes m) (modes i)) as Ec2.
  rewrite <- Ec1 in Ec2; rewrite <- Ec1, <- Ec2.
  destruct (zvec2_sum_zero (modes i) (modes l) (modes m)) eqn:Eres; [| ring].
  destruct (zcross2_resonant_cyc (modes i) (modes l) (modes m) Eres) as [Ex1 Ex2].
  rewrite <- Ex1, <- Ex2; ring.
Qed.

(** ★★ GEOMETRIC DERIVATION OF ZERO 2D VORTEX STRETCHING FOR ALL K!
       Unlike Vorticity.stretching_2d := 0 (a definition), here enstrophy
       stretching sum_{|k_i|^2 * a_i * nl_i} is DERIVED to vanish identically
       from 2D incompressibility + Fourier triad resonance p + q + r = 0! *)
Theorem b2d_stretch_vanishes_general : forall (modes : nat -> ZVec2) (K : nat) (a : nat -> Q),
  sum_Q_ns (fun i => zvec2_norm2 (modes i) * a i * nl (B_geo2d modes) K a i) K == 0.
Proof.
  intros modes K a. unfold nl.
  transitivity (sum_Q_ns (fun i => sum_Q_ns (fun l =>
    sum_Q_ns (fun m => zvec2_norm2 (modes i) * B_geo2d modes i l m * a i * a l * a m) K) K) K).
  { apply sum_ns_ext; intros i _; rewrite <- sum_ns_scale.
    apply sum_ns_ext; intros l _; rewrite <- sum_ns_scale.
    apply sum_ns_ext; intros m _; ring. }
  apply sum3_cyc_zero; intros i l m; unfold B_geo2d.
  pose proof (zvec2_sum_zero_cyc (modes i) (modes l) (modes m)) as Ec1.
  pose proof (zvec2_sum_zero_cyc (modes l) (modes m) (modes i)) as Ec2.
  rewrite <- Ec1 in Ec2; rewrite <- Ec1, <- Ec2.
  destruct (zvec2_sum_zero (modes i) (modes l) (modes m)) eqn:Eres; [| ring].
  destruct (zcross2_resonant_cyc (modes i) (modes l) (modes m) Eres) as [Ex1 Ex2].
  rewrite <- Ex1, <- Ex2; ring.
Qed.

(** ★★ EXACT 2D BIOT-SAVART VORTICITY CONSERVATION OF BOTH ENSTROPHY & ENERGY *)
Theorem bvort2d_enstrophy_and_energy_conserving :
  forall (modes : nat -> ZVec2) (K : nat) (omega : nat -> Q),
  (* 1. 2D enstrophy stretching sum_i omega_i * nl(omega)_i == 0 *)
  sum_Q_ns (fun i => omega i * nl (B_vort2d modes) K omega i) K == 0 /\
  (* 2. 2D kinetic energy transfer sum_i (omega_i / |k_i|^2) * nl(omega)_i == 0 *)
  sum_Q_ns (fun i => (1 / zvec2_norm2 (modes i)) * omega i * nl (B_vort2d modes) K omega i) K == 0.
Proof.
  intros modes K omega; split.
  - unfold nl.
    transitivity (sum_Q_ns (fun i => sum_Q_ns (fun l =>
      sum_Q_ns (fun m => B_vort2d modes i l m * omega i * omega l * omega m) K) K) K).
    { apply sum_ns_ext; intros i _; rewrite <- sum_ns_scale.
      apply sum_ns_ext; intros l _; rewrite <- sum_ns_scale.
      apply sum_ns_ext; intros m _; ring. }
    apply sum3_cyc_zero; intros i l m; unfold B_vort2d.
    pose proof (zvec2_sum_zero_cyc (modes i) (modes l) (modes m)) as Ec1.
    pose proof (zvec2_sum_zero_cyc (modes l) (modes m) (modes i)) as Ec2.
    rewrite <- Ec1 in Ec2; rewrite <- Ec1, <- Ec2.
    destruct (zvec2_sum_zero (modes i) (modes l) (modes m)) eqn:Eres; [| ring].
    destruct (zcross2_resonant_cyc (modes i) (modes l) (modes m) Eres) as [Ex1 Ex2].
    rewrite <- Ex1, <- Ex2; ring.
  - unfold nl.
    transitivity (sum_Q_ns (fun i => sum_Q_ns (fun l =>
      sum_Q_ns (fun m => (1 / zvec2_norm2 (modes i)) *
                         B_vort2d modes i l m * omega i * omega l * omega m) K) K) K).
    { apply sum_ns_ext; intros i _; rewrite <- sum_ns_scale.
      apply sum_ns_ext; intros l _; rewrite <- sum_ns_scale.
      apply sum_ns_ext; intros m _; ring. }
    apply sum3_cyc_zero; intros i l m; unfold B_vort2d.
    pose proof (zvec2_sum_zero_cyc (modes i) (modes l) (modes m)) as Ec1.
    pose proof (zvec2_sum_zero_cyc (modes l) (modes m) (modes i)) as Ec2.
    rewrite <- Ec1 in Ec2; rewrite <- Ec1, <- Ec2.
    destruct (zvec2_sum_zero (modes i) (modes l) (modes m)) eqn:Eres; [| ring].
    destruct (zcross2_resonant_cyc (modes i) (modes l) (modes m) Eres) as [Ex1 Ex2].
    rewrite <- Ex1, <- Ex2; ring.
Qed.

(* ---- Section 2B: 3-4-5 Pythagorean Fourier Triad Bridge to GalerkinEnstrophyRegion *)

Definition pyth5_modes (i : nat) : ZVec2 :=
  match i with
  | 0%nat => (1, 0)%Z
  | 1%nat => (2, 0)%Z
  | 2%nat => (3, 0)%Z
  | 3%nat => (0, 4)%Z
  | 4%nat => (-3, -4)%Z
  | _ => (Z.of_nat (S i), 0)%Z
  end.

Lemma pyth5_nonzero : forall i : nat, zvec2_nonzero (pyth5_modes i).
Proof.
  intro i; destruct i as [|[|[|[|[|i']]]]]; unfold pyth5_modes, zvec2_nonzero;
    cbn [fst snd]; lia.
Qed.

(** Every mode i in pyth5_modes has exact squared lattice norm |k_i|^2 == (i+1)^2 = wgt i! *)
Lemma pyth5_norm2_eq_wgt : forall i : nat,
  zvec2_norm2 (pyth5_modes i) == wgt i.
Proof.
  intro i; destruct i as [|[|[|[|[|i']]]]]; try (vm_compute; reflexivity).
  remember (S (S (S (S (S i'))))) as m eqn:Em.
  assert (Hm : (m >= 5)%nat) by lia.
  clear Em i'.
  destruct m as [|[|[|[|[|m']]]]]; try lia.
  unfold pyth5_modes, zvec2_norm2, qnorm2_sq, qdot2, zvec2_to_Q, wgt; cbn [fst snd].
  replace (S (S (S (S (S m')))) + 1)%nat with (S (S (S (S (S (S m')))))) by lia.
  rewrite Nat2Z.inj_mul, inject_Z_mult.
  change (inject_Z 0) with 0; ring.
Qed.

(** Because |k_i|^2 == wgt i for ALL i, GalerkinEnstrophyRegion.stretch vanishes for ALL K! *)
Theorem pyth5_stretch_zero : forall (K : nat) (a : nat -> Q),
  stretch (B_geo2d pyth5_modes) K a == 0.
Proof.
  intros K a; unfold stretch.
  transitivity (sum_Q_ns (fun k =>
    zvec2_norm2 (pyth5_modes k) * a k * nl (B_geo2d pyth5_modes) K a k) K).
  - apply sum_ns_ext; intros k _. rewrite (pyth5_norm2_eq_wgt k); reflexivity.
  - apply b2d_stretch_vanishes_general.
Qed.

Definition a_pyth : modal_state :=
  fun i => match i with 2%nat => 1 | 3%nat => 1 | 4%nat => 1 | _ => 0 end.

(** Nontrivial 2D resonant Fourier triad cascade on modes 2, 3, 4:
    k_2=(3,0) + k_3=(0,4) + k_4=(-3,-4) = (0,0) with cross product 12 != 0! *)
Lemma pyth5_cascade_nonzero :
  nl (B_geo2d pyth5_modes) 5 a_pyth 2%nat == - (216) /\
  nl (B_geo2d pyth5_modes) 5 a_pyth 3%nat == 384 /\
  nl (B_geo2d pyth5_modes) 5 a_pyth 4%nat == - (168).
Proof.
  split; [vm_compute; reflexivity | split; vm_compute; reflexivity].
Qed.

Lemma pyth5_bound_5 : forall k l m : nat,
  (k < 5)%nat -> (l < 5)%nat -> (m < 5)%nat ->
  Qabs (B_geo2d pyth5_modes k l m) <= 192.
Proof.
  intros k l m Hk Hl Hm.
  destruct k as [|[|[|[|[|?]]]]]; try lia;
  destruct l as [|[|[|[|[|?]]]]]; try lia;
  destruct m as [|[|[|[|[|?]]]]]; try lia;
  vm_compute; discriminate.
Qed.

(** ★★ GEOMETRIC 2D TRAJECTORY REGULARITY (CLOSING NOT-CLAIMED OF GalerkinEnstrophyRegion.v):
       A genuine 2D lattice Fourier-Galerkin system where both energy conservation
       AND zero vortex stretching are DERIVED from 2D wavevector geometry, directly
       discharging [no_stretching_traj_apriori]! *)
Theorem pyth5_2d_traj_regular : forall nu dt (a0 : modal_state),
  0 <= nu -> 0 <= dt ->
  2 * dt * nu * 25 <= 1 ->
  4 * dt * (192 * 192) * (5 * 5 * 5) * 25 * modal_energy 5 a0 <= nu ->
  energy_decreasing 5 (gtraj nu (B_geo2d pyth5_modes) 5 dt a0) /\
  enstrophy_decreasing 5 (gtraj nu (B_geo2d pyth5_modes) 5 dt a0) /\
  (forall n,
     energy_at 5 (gtraj nu (B_geo2d pyth5_modes) 5 dt a0) n
       <= energy_at 5 (gtraj nu (B_geo2d pyth5_modes) 5 dt a0) 0 /\
     enstrophy_at 5 (gtraj nu (B_geo2d pyth5_modes) 5 dt a0) n
       <= enstrophy_at 5 (gtraj nu (B_geo2d pyth5_modes) 5 dt a0) 0).
Proof.
  intros nu dt a0 Hnu Hdt Hc1 Hc2.
  exact (no_stretching_traj_apriori nu (B_geo2d pyth5_modes) 5 dt 192 a0
           (b2d_energy_conserving pyth5_modes 5)
           (pyth5_stretch_zero 5)
           Hnu Hdt pyth5_bound_5 Hc1 Hc2).
Qed.

(* ---- Section 2C: 3D Divergence-Free Resonant Triad WITH Vortex Stretching *)

Definition zvec3_sum_zero (p q r : ZVec3) : bool :=
  ((z3_x p + z3_x q + z3_x r =? 0)%Z &&
   (z3_y p + z3_y q + z3_y r =? 0)%Z &&
   (z3_z p + z3_z q + z3_z r =? 0)%Z).

(** Exact 3D Fourier directional-advection raw coupling:
    T(i, l, m) = 1_{k_i + k_l + k_m = 0} (e_i . e_m) (e_l . k_m) *)
Definition T_geo3d (modes : nat -> ZVec3) (pols : nat -> QVec3) (i l m : nat) : Q :=
  if zvec3_sum_zero (modes i) (modes l) (modes m)
  then qdot3 (pols i) (pols m) * qdot3 (pols l) (zvec3_to_Q (modes m))
  else 0.

Definition modes3_stretch (i : nat) : ZVec3 :=
  match i with
  | 0%nat => (1, 0, 0)%Z
  | 1%nat => (0, 1, 0)%Z
  | 2%nat => (-1, -1, 0)%Z
  | _ => (1, 0, 0)%Z
  end.

(** Notice pols3_stretch uses BOTH 3D polarizations:
    mode 0 has in-plane shear polarization (0,1,0), while modes 1 and 2 carry
    out-of-plane vertical polarization (0,0,1) — impossible in 2D! *)
Definition pols3_stretch (i : nat) : QVec3 :=
  match i with
  | 0%nat => (0, 1, 0)
  | 1%nat => (0, 0, 1)
  | 2%nat => (0, 0, 1)
  | _ => (0, 1, 0)
  end.

(** ★★ 2D vs 3D DIMENSIONAL DICHOTOMY WITNESS:
       In 3D, divergence-free unit polarizations on a resonant wavevector triad
       p + q + r = 0 conserve kinetic energy identically, YET produce strictly
       positive vortex stretching (+2 > 0 geometrically, +10 > 0 in wgt)! *)
Theorem geo3d_conserves_energy_but_stretches_enstrophy :
  let B3 := adv (T_geo3d modes3_stretch pols3_stretch) in
  (* 1. Every wavevector i < 3 is nonzero, divergence-free (k_i . e_i == 0), and unit-norm *)
  (forall i, (i < 3)%nat ->
     zvec3_nonzero (modes3_stretch i) /\
     qdot3 (zvec3_to_Q (modes3_stretch i)) (pols3_stretch i) == 0 /\
     qnorm3_sq (pols3_stretch i) == 1) /\
  (* 2. Kinetic energy is conserved identically for ALL modal states *)
  energy_conserving B3 3 /\
  (* 3. True 3D geometric enstrophy stretching sum |k_i|^2 a_i nl_i == +2 > 0 on a_unit *)
  sum_Q_ns (fun i => zvec3_norm2 (modes3_stretch i) * a_unit i * nl B3 3 a_unit i) 3 == 2 /\
  (* 4. Standard wgt-enstrophy stretching stretch B3 3 a_unit == +10 > 0 *)
  stretch B3 3 a_unit == 10.
Proof.
  cbv zeta; split; [| split; [| split]].
  - intros [|[|[|i]]] Hi; try lia;
      (split; [unfold modes3_stretch, zvec3_nonzero, z3_x, z3_y, z3_z; cbn [fst snd]; lia
              | split; vm_compute; reflexivity]).
  - apply adv_energy_conserving.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.

(* ===================================================================== *)
(*  PART III: TRIAD-SELECTED 3D SMALL-DATA INVARIANT REGION (l + m = k)  *)
(*            CLOSING THE GAP BETWEEN InvariantRegion & GalerkinEnstrophy *)
(* ===================================================================== *)

Fixpoint sum_1_to (f : nat -> Q) (n : nat) : Q :=
  match n with
  | O => 0
  | S m => sum_1_to f m + f (S m)
  end.

Lemma sum_1_to_ext : forall (f g : nat -> Q) (n : nat),
  (forall l, (1 <= l)%nat -> (l <= n)%nat -> f l == g l) ->
  sum_1_to f n == sum_1_to g n.
Proof.
  intros f g n Hext; induction n as [|m IH].
  - reflexivity.
  - cbn [sum_1_to].
    rewrite IH by (intros l H1 H2; apply Hext; lia).
    rewrite (Hext (S m) ltac:(lia) ltac:(lia)); reflexivity.
Qed.

Lemma sum_1_to_add : forall (f g : nat -> Q) (n : nat),
  sum_1_to (fun l => f l + g l) n == sum_1_to f n + sum_1_to g n.
Proof.
  intros f g n; induction n as [|m IH]; cbn [sum_1_to]; [ring | rewrite IH; ring].
Qed.

Lemma sum_1_to_scale : forall (c : Q) (f : nat -> Q) (n : nat),
  sum_1_to (fun l => c * f l) n == c * sum_1_to f n.
Proof.
  intros c f n; induction n as [|m IH]; cbn [sum_1_to]; [ring | rewrite IH; ring].
Qed.

Lemma sum_1_to_le : forall (f g : nat -> Q) (n : nat),
  (forall l, (1 <= l)%nat -> (l <= n)%nat -> f l <= g l) ->
  sum_1_to f n <= sum_1_to g n.
Proof.
  intros f g n Hle; induction n as [|m IH]; cbn [sum_1_to]; [lra |].
  pose proof (IH (fun l H1 H2 => Hle l H1 ltac:(lia))).
  pose proof (Hle (S m) ltac:(lia) ltac:(lia)); lra.
Qed.

Lemma sum_1_to_abs_le : forall (f : nat -> Q) (n : nat),
  Qabs (sum_1_to f n) <= sum_1_to (fun l => Qabs (f l)) n.
Proof.
  intros f n; induction n as [|m IH]; cbn [sum_1_to].
  - change (Qabs 0) with 0; lra.
  - eapply Qle_trans; [apply Qabs_triangle | lra].
Qed.

Lemma sum_1_to_zero : forall (f : nat -> Q) (n : nat),
  (forall l, (1 <= l)%nat -> (l <= n)%nat -> f l == 0) ->
  sum_1_to f n == 0.
Proof.
  intros f n Hz; induction n as [|m IH]; cbn [sum_1_to]; [reflexivity |].
  rewrite IH by (intros l H1 H2; apply Hz; lia).
  rewrite (Hz (S m) ltac:(lia) ltac:(lia)); ring.
Qed.

Lemma sum_1_to_single : forall (f : nat -> Q) (n l0 : nat),
  (1 <= l0)%nat -> (l0 <= n)%nat ->
  (forall l, (1 <= l)%nat -> (l <= n)%nat -> l <> l0 -> f l == 0) ->
  sum_1_to f n == f l0.
Proof.
  intros f n l0 Hl1 Hln Hz; induction n as [|m IH].
  - lia.
  - cbn [sum_1_to]. destruct (Nat.eq_dec l0 (S m)) as [Heq | Hneq].
    + subst l0. rewrite sum_1_to_zero by (intros l H1 H2; apply Hz; lia); ring.
    + rewrite IH by (try lia; intros l H1 H2 Hne; apply Hz; lia).
      rewrite (Hz (S m) ltac:(lia) ltac:(lia) ltac:(lia)); ring.
Qed.

Lemma sum_1_to_shift : forall (g : nat -> Q) (n : nat),
  sum_1_to g (S n) == g 1%nat + sum_1_to (fun l => g (S l)) n.
Proof.
  intros g n; induction n as [|m IH]; cbn [sum_1_to]; [ring | rewrite IH; ring].
Qed.

Lemma sum_1_to_rev : forall (f : nat -> Q) (n : nat),
  sum_1_to (fun l => f (S n - l)%nat) n == sum_1_to f n.
Proof.
  intros f n; revert f; induction n as [|m IH]; intro f.
  - reflexivity.
  - rewrite (sum_1_to_shift (fun l => f (S (S m) - l)%nat) m).
    cbn [sum_1_to].
    replace (S (S m) - 1)%nat with (S m) by lia.
    assert (Hext : sum_1_to (fun l => f (S (S m) - S l)%nat) m ==
                   sum_1_to (fun l => f (S m - l)%nat) m)
      by (apply sum_1_to_ext; intros l _ _; reflexivity).
    rewrite Hext, (IH f); ring.
Qed.

Lemma sum_1_to_harmonic : forall n : nat,
  sum_1_to (fun l => 1 / inject_Z (Z.of_nat l)) n == harmonic_sum n.
Proof.
  induction n as [|m IH]; cbn [sum_1_to harmonic_sum]; [reflexivity | rewrite IH; reflexivity].
Qed.

(** ★★ EXACT PARTIAL-FRACTION CONVOLUTION IDENTITY:
       sum_{l=1}^{k-1} 1 / (l * (k - l)) == 2 * H_{k-1} / k == convolution_sum k! *)
Theorem partial_fraction_convolution_exact : forall k : nat,
  (2 <= k)%nat ->
  sum_1_to (fun l => 1 / (inject_Z (Z.of_nat l) * inject_Z (Z.of_nat (k - l)))) (k - 1)
  == convolution_sum k.
Proof.
  intros k Hk.
  set (kq := inject_Z (Z.of_nat k)).
  assert (Hkpos : 0 < kq) by (unfold kq; apply z_pos_to_Q; lia).
  transitivity (sum_1_to (fun l =>
    (1 / kq) * (1 / inject_Z (Z.of_nat l) + 1 / inject_Z (Z.of_nat (k - l)))) (k - 1)).
  - apply sum_1_to_ext; intros l Hl1 Hlk.
    set (lq := inject_Z (Z.of_nat l)).
    set (mq := inject_Z (Z.of_nat (k - l))).
    assert (Hlpos : 0 < lq) by (unfold lq; apply z_pos_to_Q; lia).
    assert (Hmpos : 0 < mq) by (unfold mq; apply z_pos_to_Q; lia).
    assert (Hsum : kq == lq + mq).
    { unfold kq, lq, mq.
      replace k with (l + (k - l))%nat at 1 by lia.
      rewrite Nat2Z.inj_add, inject_Z_plus; reflexivity. }
    transitivity ((lq + mq) / (kq * lq * mq)).
    + rewrite <- Hsum; field; split; [lra | split; lra].
    + field; split; [lra | split; lra].
  - rewrite sum_1_to_scale, sum_1_to_add, sum_1_to_harmonic.
    assert (Hrev : sum_1_to (fun l => 1 / inject_Z (Z.of_nat (k - l))) (k - 1)
                   == harmonic_sum (k - 1)).
    { transitivity (sum_1_to (fun l => 1 / inject_Z (Z.of_nat (S (k - 1) - l))) (k - 1)).
      - apply sum_1_to_ext; intros l Hl1 Hlk.
        replace (S (k - 1) - l)%nat with (k - l)%nat by lia; reflexivity.
      - rewrite (sum_1_to_rev (fun m => 1 / inject_Z (Z.of_nat m)) (k - 1)).
        apply sum_1_to_harmonic. }
    rewrite Hrev; unfold convolution_sum; unfold kq in *; field; lra.
Qed.

(** Resonant forward-triad nonlinear operator (l + m = k with l, m >= 1) *)
Definition nl_triad_sel (B : nat -> nat -> nat -> Q) (a : modal_state) (k : nat) : Q :=
  if (k <=? 1)%nat then 0
  else sum_1_to (fun l => B k l (k - l)%nat * a l * a (k - l)%nat) (k - 1).

(** Equivalence to the full double sum over 1 <= l, m <= K under triad selection l + m = k *)
Lemma nl_triad_sel_eq_double_sum : forall B K (a : modal_state) k,
  (1 <= k)%nat -> (k <= K)%nat ->
  (forall l m, (1 <= l)%nat -> (l <= K)%nat -> (1 <= m)%nat -> (m <= K)%nat ->
     (l + m <> k)%nat -> B k l m == 0) ->
  sum_1_to (fun l => sum_1_to (fun m => B k l m * a l * a m) K) K ==
  nl_triad_sel B a k.
Proof.
  intros B K a k Hk1 HkK Hsel; unfold nl_triad_sel.
  destruct (Nat.leb_spec k 1) as [Hle1 | Hgt1].
  - assert (Hk : k = 1%nat) by lia; subst k.
    apply sum_1_to_zero; intros l Hl1 HlK.
    apply sum_1_to_zero; intros m Hm1 HmK.
    rewrite (Hsel l m Hl1 HlK Hm1 HmK ltac:(lia)); ring.
  - (* Split outer sum 1..K into 1..(k-1) where m = k - l, and k..K where 0 *)
    assert (Hsplit : forall (g : nat -> Q) n1 n2,
      (n1 <= n2)%nat ->
      (forall l, (n1 < l)%nat -> (l <= n2)%nat -> g l == 0) ->
      sum_1_to g n2 == sum_1_to g n1).
    { intros g n1 n2 H12 Hz; induction n2 as [|m IH].
      - assert (n1 = 0%nat) by lia; subst; reflexivity.
      - destruct (Nat.eq_dec n1 (S m)) as [Heq | Hne].
        + subst; reflexivity.
        + cbn [sum_1_to]; rewrite IH by (try lia; intros l H1 H2; apply Hz; lia).
          rewrite (Hz (S m) ltac:(lia) ltac:(lia)); ring. }
    rewrite (Hsplit _ (k - 1)%nat K ltac:(lia)).
    + apply sum_1_to_ext; intros l Hl1 Hlk.
      apply (sum_1_to_single (fun m => B k l m * a l * a m) K (k - l)%nat ltac:(lia) ltac:(lia)).
      intros m Hm1 HmK Hne; rewrite (Hsel l m Hl1 ltac:(lia) Hm1 HmK ltac:(lia)); ring.
    + intros l Hgt HlK; apply sum_1_to_zero; intros m Hm1 HmK.
      rewrite (Hsel l m ltac:(lia) HlK Hm1 HmK ltac:(lia)); ring.
Qed.

(** ★★ TRIAD-SELECTED FORCING IS BOUNDED BY forcing_in_region & boundary_damping:
       Directly resolves [forcing_in_region_not_a_bound] of GalerkinEnstrophyRegion.v:
       once the Fourier triad selection rule l + m = k is imposed, forcing_in_region
       IS an exact upper bound on |nl_triad_sel B b k| for EVERY mode 1 <= k <= K! *)
Theorem triad_selected_le_forcing_in_region :
  forall (nsc : NSCoupling) (B : nat -> nat -> nat -> Q) (nu : Q) (K : nat) (b : modal_state),
  0 < nu ->
  (forall k l, (2 <= k)%nat -> (1 <= l)%nat -> (l < k)%nat ->
     Qabs (B k l (k - l)%nat) <= @C_B nsc * inject_Z (Z.of_nat k)) ->
  @in_region nsc nu K b ->
  forall k, (1 <= k)%nat -> (k <= K)%nat ->
    Qabs (nl_triad_sel B b k) <= @forcing_in_region nsc nu k.
Proof.
  intros nsc B nu K b Hnu HB Hin k Hk1 HkK.
  unfold nl_triad_sel.
  destruct (Nat.leb_spec k 1) as [Hle1 | Hgt1].
  - change (Qabs 0) with 0.
    apply (@forcing_in_region_nonneg nsc nu k Hnu Hk1).
  - assert (Hk2 : (2 <= k)%nat) by lia.
    eapply Qle_trans; [apply sum_1_to_abs_le |].
    set (C := @C_B nsc * inject_Z (Z.of_nat k) * @A_inv nsc nu * @A_inv nsc nu).
    pose proof (@C_B_positive nsc) as HCB.
    pose proof (@A_inv_positive nsc nu Hnu) as HA.
    assert (Hkpos : 0 < inject_Z (Z.of_nat k)) by (apply z_pos_to_Q; lia).
    apply Qle_trans with
      (sum_1_to (fun l => C * (1 / (inject_Z (Z.of_nat l) * inject_Z (Z.of_nat (k - l))))) (k - 1)).
    + apply sum_1_to_le; intros l Hl1 Hlk.
      assert (Hl_in := Hin l Hl1 ltac:(lia)).
      assert (Hm_in := Hin (k - l)%nat ltac:(lia) ltac:(lia)).
      assert (HBkl := HB k l Hk2 Hl1 ltac:(lia)).
      assert (Hlpos : 0 < inject_Z (Z.of_nat l)) by (apply z_pos_to_Q; lia).
      assert (Hmpos : 0 < inject_Z (Z.of_nat (k - l))) by (apply z_pos_to_Q; lia).
      rewrite !Qabs_Qmult.
      assert (H1 : Qabs (B k l (k - l)%nat) * Qabs (b l) <=
                   (@C_B nsc * inject_Z (Z.of_nat k)) * (@A_inv nsc nu / inject_Z (Z.of_nat l))).
      { apply Qmult_le_compat_nonneg.
        - split; [apply Qabs_nonneg | exact HBkl].
        - split; [apply Qabs_nonneg | exact Hl_in]. }
      assert (H2 : (Qabs (B k l (k - l)%nat) * Qabs (b l)) * Qabs (b (k - l)%nat) <=
                   ((@C_B nsc * inject_Z (Z.of_nat k)) * (@A_inv nsc nu / inject_Z (Z.of_nat l))) *
                   (@A_inv nsc nu / inject_Z (Z.of_nat (k - l)))).
      { apply Qmult_le_compat_nonneg.
        - split; [apply Qmult_le_0_compat; apply Qabs_nonneg | exact H1].
        - split; [apply Qabs_nonneg | exact Hm_in]. }
      assert (Heq :
        ((@C_B nsc * inject_Z (Z.of_nat k)) * (@A_inv nsc nu / inject_Z (Z.of_nat l))) *
        (@A_inv nsc nu / inject_Z (Z.of_nat (k - l))) ==
        C * (1 / (inject_Z (Z.of_nat l) * inject_Z (Z.of_nat (k - l)))))
        by (unfold C; field; split; lra).
      lra.
    + rewrite sum_1_to_scale, (partial_fraction_convolution_exact k Hk2).
      unfold forcing_in_region, C; lra.
Qed.

(** ★★ SMALL-DATA TRAP INVARIANCE FOR THE FORWARD-TRIAD MODAL SYSTEM (finite Galerkin):
       Combines [triad_selected_le_forcing_in_region], [boundary_flow_all_modes],
       and [region_invariant_iter] WITHOUT any external assumption on Nl!
       What the statement is about: scalar modal amplitudes a_k with a mode number
       k : nat and the forward-triad nonlinearity [nl_triad_sel] (l + m = k) under
       |B k l (k - l)| <= C_B * k. No space dimension enters the statement; the "3D"
       of the section title is the motivating reading (the trap closes without the 2D
       conservation laws), not a hypothesis or a conclusion. Named
       small_data_3d_triad_global_regularity before 04.12.2026. *)
Theorem small_data_forward_triad_trap_invariant :
  forall (nsc : NSCoupling) (B : nat -> nat -> nat -> Q)
         (nu dt : Q) (K : nat) (a0 : modal_state),
  0 < nu -> 0 <= dt ->
  dt * nu * inject_Z (Z.of_nat (K * K)) <= 1 ->
  (forall k l, (2 <= k)%nat -> (1 <= l)%nat -> (l < k)%nat ->
     Qabs (B k l (k - l)%nat) <= @C_B nsc * inject_Z (Z.of_nat k)) ->
  @in_region nsc nu K a0 ->
  (* 1. Every time step n remains inside the per-mode trap |a_k| <= nu / (C_B k) *)
  (forall n, @in_region nsc nu K (giter nu dt (nl_triad_sel B) a0 n)) /\
  (* 2. Uniform per-mode enstrophy k^2 a_k(n)^2 <= (nu / C_B)^2 for ALL n and k <= K *)
  (forall n k, (1 <= k)%nat -> (k <= K)%nat ->
     inject_Z (Z.of_nat (k * k)) *
       (giter nu dt (nl_triad_sel B) a0 n k * giter nu dt (nl_triad_sel B) a0 n k)
     <= @A_inv nsc nu * @A_inv nsc nu).
Proof.
  intros nsc B nu dt K a0 Hnu Hdt Hcfl HB Hin.
  assert (HN : forall b, @in_region nsc nu K b ->
    forall k, (1 <= k)%nat -> (k <= K)%nat ->
      Qabs (nl_triad_sel B b k) <= @boundary_damping nsc nu k).
  { intros b Hb k Hk1 HkK.
    eapply Qle_trans; [apply (triad_selected_le_forcing_in_region nsc B nu K b Hnu HB Hb k Hk1 HkK) |].
    apply (@boundary_flow_all_modes nsc nu k Hnu Hk1). }
  split.
  - apply (region_invariant_iter nsc nu dt K (nl_triad_sel B) a0 Hnu Hdt Hcfl HN Hin).
  - apply (region_iter_mode_enstrophy nsc nu dt K (nl_triad_sel B) a0 Hnu Hdt Hcfl HN Hin).
Qed.

(** Concrete nontrivial forward-cascade coupling B_fwd3d with |B k l (k-l)| = l <= 1 * k *)
Definition B_fwd3d (k l m : nat) : Q :=
  if ((1 <=? l)%nat && (1 <=? m)%nat && (l + m =? k)%nat)
  then inject_Z (Z.of_nat l)
  else 0.

Definition a_small_witness : modal_state :=
  fun k => match k with 1%nat => 1#2 | 2%nat => 1#4 | _ => 0 end.

Theorem fwd3d_nontrivial_trapped_trajectory :
  (* 1. Nonzero forward-cascade forcing into mode 2 (unlike B_coeff == 0) *)
  nl_triad_sel B_fwd3d a_small_witness 2%nat == 1#4 /\
  (* 2. Initial state lies in the small-data trap for nu = 1, C_B = 1, K = 3 *)
  @in_region ex_coupling 1 3 a_small_witness /\
  (* 3. Whole trajectory stays inside the trap for dt = 1/9 *)
  (forall n, @in_region ex_coupling 1 3 (giter 1 (1#9) (nl_triad_sel B_fwd3d) a_small_witness n)).
Proof.
  assert (Hbd : forall k l, (2 <= k)%nat -> (1 <= l)%nat -> (l < k)%nat ->
    Qabs (B_fwd3d k l (k - l)%nat) <= @C_B ex_coupling * inject_Z (Z.of_nat k)).
  { intros k l Hk2 Hl1 Hlk; unfold B_fwd3d, ex_coupling; cbn [C_B].
    assert (Ec : ((1 <=? l)%nat && (1 <=? (k - l)%nat) && (l + (k - l) =? k)%nat) = true).
    { apply Bool.andb_true_iff; split; [apply Bool.andb_true_iff; split |].
      - apply Nat.leb_le; lia.
      - apply Nat.leb_le; lia.
      - apply Nat.eqb_eq; lia. }
    rewrite Ec, Qmult_1_l, Qabs_pos by (apply inject_nat_nonneg_ns).
    rewrite <- Zle_Qle; lia. }
  assert (Hin : @in_region ex_coupling 1 3 a_small_witness).
  { intros k Hk1 Hk3.
    assert (Hk : k = 1%nat \/ k = 2%nat \/ k = 3%nat) by lia.
    destruct Hk as [-> | [-> | ->]]; vm_compute; discriminate. }
  split; [vm_compute; reflexivity | split; [exact Hin |]].
  apply (proj1 (small_data_forward_triad_trap_invariant ex_coupling B_fwd3d 1 (1#9) 3 a_small_witness
                  ltac:(lra) ltac:(lra) ltac:(vm_compute; discriminate) Hbd Hin)).
Qed.

(* ===================================================================== *)
(*  PART IV: COERCIVE SCHUR-GAUSS SOLVER & UNCONDITIONALLY STABLE        *)
(*           CRANK-NICOLSON-CAYLEY INTEGRATOR OVER Q                     *)
(* ===================================================================== *)

(* ---- Section 4A: Strictly Coercive Matrices & Pivotless Schur Solver  *)

Definition qvec := nat -> Q.
Definition qmat := nat -> nat -> Q.

Definition qdot (K : nat) (u v : qvec) : Q :=
  sum_Q_ns (fun i => u i * v i) K.

Definition qmat_vec (K : nat) (M : qmat) (v : qvec) : qvec :=
  fun i => sum_Q_ns (fun j => M i j * v j) K.

Definition strictly_coercive (K : nat) (M : qmat) : Prop :=
  forall v : qvec, qdot K v v <= qdot K v (qmat_vec K M v).

Definition unit_vec (k : nat) : qvec :=
  fun i => if (i =? k)%nat then 1 else 0.

Lemma sum_ns_unit_r : forall (f : nat -> Q) (K k : nat),
  (k < K)%nat -> sum_Q_ns (fun i => f i * unit_vec k i) K == f k.
Proof.
  intros f K k Hk; induction K as [|m IH]; [lia |].
  cbn [sum_Q_ns]; unfold unit_vec at 2.
  destruct (Nat.eqb_spec m k) as [Heq | Hne].
  - subst m.
    transitivity (0 + f k * 1); [| ring].
    apply Qplus_comp; [| reflexivity].
    transitivity (sum_Q_ns (fun _ => 0) k); [| apply sum_ns_zero_fn].
    apply sum_ns_ext; intros i Hi; unfold unit_vec.
    destruct (Nat.eqb_spec i k); [lia | ring].
  - rewrite IH by lia; ring.
Qed.

Lemma sum_ns_unit_l : forall (f : nat -> Q) (K k : nat),
  (k < K)%nat -> sum_Q_ns (fun i => unit_vec k i * f i) K == f k.
Proof.
  intros f K k Hk.
  transitivity (sum_Q_ns (fun i => f i * unit_vec k i) K).
  - apply sum_ns_ext; intros i _; ring.
  - apply sum_ns_unit_r; exact Hk.
Qed.

(** Every diagonal entry of a strictly coercive matrix is >= 1 (hence strictly > 0)! *)
Lemma coercive_diag_ge_1 : forall K M k,
  strictly_coercive K M -> (k < K)%nat -> 1 <= M k k.
Proof.
  intros K M k Hco Hk.
  pose proof (Hco (unit_vec k)) as Hv.
  unfold qdot, qmat_vec in Hv.
  rewrite (sum_ns_unit_l (unit_vec k) K k Hk) in Hv.
  rewrite (sum_ns_unit_l (fun i => sum_Q_ns (fun j => M i j * unit_vec k j) K) K k Hk) in Hv.
  cbn beta in Hv.
  rewrite (sum_ns_unit_r (fun j => M k j) K k Hk) in Hv.
  unfold unit_vec in Hv; rewrite Nat.eqb_refl in Hv; exact Hv.
Qed.

(** Schur complement eliminating the last index k of an (S k) x (S k) matrix *)
Definition schur_last (k : nat) (M : qmat) : qmat :=
  fun i j => M i j - (M i k * M k j) / M k k.

Definition lift_last (k : nat) (M : qmat) (w : qvec) : qvec :=
  fun i => if (i =? k)%nat
           then - sum_Q_ns (fun j => M k j * w j) k / M k k
           else w i.

(** ★★ SCHUR COMPLEMENT PRESERVES STRICT COERCIVITY (NO PIVOTING NEEDED!) *)
Lemma schur_last_coercive : forall k M,
  strictly_coercive (S k) M -> strictly_coercive k (schur_last k M).
Proof.
  intros k M Hco w.
  pose proof (coercive_diag_ge_1 (S k) M k Hco ltac:(lia)) as Hpiv.
  set (v := lift_last k M w).
  pose proof (Hco v) as Hv.
  assert (Hv_lt : forall i, (i < k)%nat -> v i = w i).
  { intros i Hi; unfold v, lift_last.
    destruct (Nat.eqb_spec i k); [lia | reflexivity]. }
  assert (Hv_k : v k = - sum_Q_ns (fun j => M k j * w j) k / M k k).
  { unfold v, lift_last; rewrite Nat.eqb_refl; reflexivity. }
  assert (Hnorm : qdot k w w <= qdot (S k) v v).
  { unfold qdot; cbn [sum_Q_ns].
    assert (He1 : sum_Q_ns (fun i => v i * v i) k == sum_Q_ns (fun i => w i * w i) k)
      by (apply sum_ns_ext; intros i Hi; rewrite (Hv_lt i Hi); reflexivity).
    pose proof (Qsq_nonneg (v k)); lra. }
  assert (Hrow_k : qmat_vec (S k) M v k == 0).
  { unfold qmat_vec; cbn [sum_Q_ns].
    assert (He2 : sum_Q_ns (fun j => M k j * v j) k == sum_Q_ns (fun j => M k j * w j) k)
      by (apply sum_ns_ext; intros j Hj; rewrite (Hv_lt j Hj); reflexivity).
    rewrite He2, Hv_k; field; lra. }
  assert (Hrow_lt : forall i, (i < k)%nat ->
    qmat_vec (S k) M v i == qmat_vec k (schur_last k M) w i).
  { intros i Hi; unfold qmat_vec, schur_last; cbn [sum_Q_ns].
    assert (He3 : sum_Q_ns (fun j => M i j * v j) k == sum_Q_ns (fun j => M i j * w j) k)
      by (apply sum_ns_ext; intros j Hj; rewrite (Hv_lt j Hj); reflexivity).
    rewrite He3, Hv_k.
    transitivity (sum_Q_ns (fun j => M i j * w j - (M i k / M k k) * (M k j * w j)) k).
    - rewrite sum_ns_sub, sum_ns_scale; field; lra.
    - apply sum_ns_ext; intros j _; field; lra. }
  assert (Hquad : qdot (S k) v (qmat_vec (S k) M v) ==
                  qdot k w (qmat_vec k (schur_last k M) w)).
  { unfold qdot; cbn [sum_Q_ns]; rewrite Hrow_k.
    transitivity (sum_Q_ns (fun i => w i * qmat_vec k (schur_last k M) w i) k + 0); [| ring].
    apply Qplus_comp; [| ring].
    apply sum_ns_ext; intros i Hi; rewrite (Hv_lt i Hi), (Hrow_lt i Hi); reflexivity. }
  lra.
Qed.

(** Total executable rational Schur-Gauss linear solver for K x K coercive matrices *)
Fixpoint coercive_solve (K : nat) (M : qmat) (rhs : qvec) : qvec :=
  match K with
  | O => fun _ => 0
  | S k =>
      let M' := schur_last k M in
      let rhs' := fun i => rhs i - (M i k / M k k) * rhs k in
      let w := coercive_solve k M' rhs' in
      fun i => if (i =? k)%nat
               then (rhs k - sum_Q_ns (fun j => M k j * w j) k) / M k k
               else w i
  end.

(** ★★ EXACTNESS OF coercive_solve FOR ALL K IN NAT (0 AXIOMS) *)
Theorem coercive_solve_correct : forall K M rhs,
  strictly_coercive K M ->
  forall i, (i < K)%nat ->
    qmat_vec K M (coercive_solve K M rhs) i == rhs i.
Proof.
  induction K as [|k IH]; intros M rhs Hco i Hi; [lia |].
  pose proof (coercive_diag_ge_1 (S k) M k Hco ltac:(lia)) as Hpiv.
  pose proof (schur_last_coercive k M Hco) as Hco'.
  cbn [coercive_solve]; cbv zeta.
  set (rhs' := fun r => rhs r - (M r k / M k k) * rhs k).
  set (w := coercive_solve k (schur_last k M) rhs').
  set (x := fun r => if (r =? k)%nat
                     then (rhs k - sum_Q_ns (fun j => M k j * w j) k) / M k k
                     else w r).
  assert (Hx_lt : forall j, (j < k)%nat -> x j = w j).
  { intros j Hj; unfold x; destruct (Nat.eqb_spec j k); [lia | reflexivity]. }
  assert (Hx_k : x k = (rhs k - sum_Q_ns (fun j => M k j * w j) k) / M k k).
  { unfold x; rewrite Nat.eqb_refl; reflexivity. }
  unfold qmat_vec; cbn [sum_Q_ns].
  assert (Hsum_w : sum_Q_ns (fun j => M i j * x j) k == sum_Q_ns (fun j => M i j * w j) k)
    by (apply sum_ns_ext; intros j Hj; rewrite (Hx_lt j Hj); reflexivity).
  rewrite Hsum_w, Hx_k.
  destruct (Nat.eq_dec i k) as [Heq | Hne].
  - subst i; field; lra.
  - assert (Hi' : (i < k)%nat) by lia.
    pose proof (IH (schur_last k M) rhs' Hco' i Hi') as Hih.
    change (qmat_vec k (schur_last k M) w i == rhs i - (M i k / M k k) * rhs k) in Hih.
    unfold qmat_vec in Hih.
    assert (Hrew :
      sum_Q_ns (fun j => schur_last k M i j * w j) k ==
      sum_Q_ns (fun j => M i j * w j) k - (M i k / M k k) * sum_Q_ns (fun j => M k j * w j) k).
    { transitivity (sum_Q_ns (fun j => M i j * w j - (M i k / M k k) * (M k j * w j)) k).
      - apply sum_ns_ext; intros j _; unfold schur_last; field; lra.
      - rewrite sum_ns_sub, sum_ns_scale; reflexivity. }
    set (S0 := sum_Q_ns (fun j => schur_last k M i j * w j) k) in *.
    set (Sw := sum_Q_ns (fun j => M i j * w j) k) in *.
    set (Sk := sum_Q_ns (fun j => M k j * w j) k) in *.
    transitivity (Sw - (M i k / M k k) * Sk + (M i k / M k k) * rhs k).
    + field; lra.
    + lra.
Qed.

Lemma sum_ns_sq_zero : forall (v : qvec) (K : nat),
  sum_Q_ns (fun i => v i * v i) K <= 0 ->
  forall i, (i < K)%nat -> v i == 0.
Proof.
  intros v K; induction K as [|k IH]; intros Hle i Hi; [lia |].
  cbn [sum_Q_ns] in Hle.
  pose proof (sum_ns_sq_nonneg v k) as H1.
  pose proof (Qsq_nonneg (v k)) as H2.
  destruct (Nat.eq_dec i k) as [Heq | Hne].
  - subst i; nra.
  - apply IH; lra || lia.
Qed.

(** ★★ UNIQUENESS OF SOLUTIONS FOR STRICTLY COERCIVE SYSTEMS *)
Theorem coercive_solve_unique : forall K M rhs x y,
  strictly_coercive K M ->
  (forall i, (i < K)%nat -> qmat_vec K M x i == rhs i) ->
  (forall i, (i < K)%nat -> qmat_vec K M y i == rhs i) ->
  forall i, (i < K)%nat -> x i == y i.
Proof.
  intros K M rhs x y Hco Hx Hy i Hi.
  set (d := fun j => x j - y j).
  pose proof (Hco d) as Hd.
  assert (Hdz : qdot K d (qmat_vec K M d) == 0).
  { unfold qdot, qmat_vec.
    transitivity (sum_Q_ns (fun r => 0) K); [| apply sum_ns_zero_fn].
    apply sum_ns_ext; intros r Hr.
    assert (Hlin : sum_Q_ns (fun j => M r j * d j) K ==
                   sum_Q_ns (fun j => M r j * x j) K - sum_Q_ns (fun j => M r j * y j) K).
    { rewrite <- sum_ns_sub; apply sum_ns_ext; intros j _; unfold d; ring. }
    rewrite Hlin, (Hx r Hr), (Hy r Hr); ring. }
  unfold qdot in Hd; rewrite Hdz in Hd.
  pose proof (sum_ns_sq_zero d K Hd i Hi) as Hdi; unfold d in Hdi; lra.
Qed.

(* ---- Section 4B: General Semi-Implicit Crank-Nicolson-Cayley Engine   *)

Definition skew_mat (L : qmat) : Prop :=
  forall i j : nat, L i j == - L j i.

Lemma skew_mat_quad_zero : forall K L v,
  skew_mat L -> qdot K v (qmat_vec K L v) == 0.
Proof.
  intros K L v Hsk; unfold qdot, qmat_vec.
  transitivity (sum_Q_ns (fun i => sum_Q_ns (fun j => L i j * v i * v j) K) K).
  - apply sum_ns_ext; intros i _; rewrite <- sum_ns_scale.
    apply sum_ns_ext; intros j _; ring.
  - apply (antisym_quadratic_form_zero L K v Hsk).
Qed.

Definition weighted_norm (w : nat -> Q) (K : nat) (a : modal_state) : Q :=
  (1#2) * sum_Q_ns (fun k => w k * a k * a k) K.

Lemma weighted_norm_nonneg : forall w K a,
  (forall k, (k < K)%nat -> 0 <= w k) ->
  0 <= weighted_norm w K a.
Proof.
  intros w K a Hw; unfold weighted_norm.
  apply Qmult_le_0_compat; [lra |].
  induction K as [|k IH]; cbn [sum_Q_ns]; [lra |].
  pose proof (IH (fun i Hi => Hw i ltac:(lia))).
  pose proof (Hw k ltac:(lia)); pose proof (Qsq_nonneg (a k)); nra.
Qed.

(** Midpoint system matrix M = I + (dt/2) nu D_w - (dt/2) L *)
Definition cn_gen_matrix (nu : Q) (w : nat -> Q) (L : qmat) (dt : Q) : qmat :=
  fun i j => (if (i =? j)%nat then 1 + (1#2) * dt * nu * w i else 0)
             - (1#2) * dt * L i j.

Lemma cn_gen_matrix_coercive : forall nu w L K dt,
  0 <= nu -> 0 <= dt ->
  (forall i, (i < K)%nat -> 0 <= w i) ->
  skew_mat L ->
  strictly_coercive K (cn_gen_matrix nu w L dt).
Proof.
  intros nu w L K dt Hnu Hdt Hw Hsk v.
  assert (Hmv : forall i, (i < K)%nat ->
    qmat_vec K (cn_gen_matrix nu w L dt) v i ==
    (1 + (1#2) * dt * nu * w i) * v i - (1#2) * dt * qmat_vec K L v i).
  { intros i Hi; unfold qmat_vec, cn_gen_matrix.
    transitivity (sum_Q_ns (fun j =>
      ((1 + (1#2) * dt * nu * w i) * v j) * unit_vec i j -
      ((1#2) * dt) * (L i j * v j)) K).
    - apply sum_ns_ext; intros j _; unfold unit_vec.
      destruct (Nat.eqb_spec i j) as [Heq | Hne].
      + subst j; rewrite Nat.eqb_refl; ring.
      + destruct (Nat.eqb_spec j i); [lia | ring].
    - rewrite sum_ns_sub, sum_ns_scale.
      rewrite (sum_ns_unit_r (fun j => (1 + (1#2) * dt * nu * w i) * v j) K i Hi).
      reflexivity. }
  assert (Hqd : qdot K v (qmat_vec K (cn_gen_matrix nu w L dt) v) ==
                qdot K v v + dt * nu * weighted_norm w K v
                - (1#2) * dt * qdot K v (qmat_vec K L v)).
  { unfold qdot, weighted_norm.
    transitivity (sum_Q_ns (fun i =>
      (v i * v i + ((1#2) * dt * nu) * (w i * v i * v i)) -
      ((1#2) * dt) * (v i * qmat_vec K L v i)) K).
    - apply sum_ns_ext; intros i Hi; rewrite (Hmv i Hi); ring.
    - rewrite sum_ns_sub, sum_ns_add, !sum_ns_scale; ring. }
  rewrite Hqd, (skew_mat_quad_zero K L v Hsk).
  assert (Hdtnu : 0 <= dt * nu) by (apply Qmult_le_0_compat; lra).
  assert (Hterm : 0 <= (dt * nu) * weighted_norm w K v)
    by (apply Qmult_le_0_compat; [exact Hdtnu | apply (weighted_norm_nonneg w K v Hw)]).
  lra.
Qed.

Definition cn_gen_mid (nu : Q) (w : nat -> Q) (Lop : modal_state -> qmat)
  (K : nat) (dt : Q) (a : modal_state) : modal_state :=
  coercive_solve K (cn_gen_matrix nu w (Lop a) dt) a.

Definition cn_gen_step (nu : Q) (w : nat -> Q) (Lop : modal_state -> qmat)
  (K : nat) (dt : Q) (a : modal_state) : modal_state :=
  let mid := cn_gen_mid nu w Lop K dt a in
  fun k => 2 * mid k - a k.

Fixpoint cn_gen_traj (nu : Q) (w : nat -> Q) (Lop : modal_state -> qmat)
  (K : nat) (dt : Q) (a0 : modal_state) (n : nat) : modal_state :=
  match n with
  | O => a0
  | S m => cn_gen_step nu w Lop K dt (cn_gen_traj nu w Lop K dt a0 m)
  end.

(** Exact semi-implicit Crank-Nicolson midpoint ODE identity *)
Theorem cn_gen_midpoint_ode_spec : forall nu w Lop K dt a k,
  0 <= nu -> 0 <= dt ->
  (forall i, (i < K)%nat -> 0 <= w i) ->
  skew_mat (Lop a) ->
  (k < K)%nat ->
  let mid := cn_gen_mid nu w Lop K dt a in
  let a1 := cn_gen_step nu w Lop K dt a in
  (1#2) * (a k + a1 k) == mid k /\
  a1 k - a k == dt * (- nu * w k * mid k + qmat_vec K (Lop a) mid k).
Proof.
  intros nu w Lop K dt a k Hnu Hdt Hw Hsk Hk; cbv zeta.
  set (mid := cn_gen_mid nu w Lop K dt a).
  pose proof (cn_gen_matrix_coercive nu w (Lop a) K dt Hnu Hdt Hw Hsk) as Hco.
  pose proof (coercive_solve_correct K (cn_gen_matrix nu w (Lop a) dt) a Hco k Hk) as Hsol.
  change (qmat_vec K (cn_gen_matrix nu w (Lop a) dt) mid k == a k) in Hsol.
  assert (Hmv :
    qmat_vec K (cn_gen_matrix nu w (Lop a) dt) mid k ==
    (1 + (1#2) * dt * nu * w k) * mid k - (1#2) * dt * qmat_vec K (Lop a) mid k).
  { unfold qmat_vec, cn_gen_matrix.
    transitivity (sum_Q_ns (fun j =>
      ((1 + (1#2) * dt * nu * w k) * mid j) * unit_vec k j -
      ((1#2) * dt) * (Lop a k j * mid j)) K).
    - apply sum_ns_ext; intros j _; unfold unit_vec.
      destruct (Nat.eqb_spec k j) as [Heq | Hne].
      + subst j; rewrite Nat.eqb_refl; ring.
      + destruct (Nat.eqb_spec j k); [lia | ring].
    - rewrite sum_ns_sub, sum_ns_scale.
      rewrite (sum_ns_unit_r (fun j => (1 + (1#2) * dt * nu * w k) * mid j) K k Hk).
      reflexivity. }
  assert (Hak : a k ==
    (1 + (1#2) * dt * nu * w k) * mid k - (1#2) * dt * qmat_vec K (Lop a) mid k).
  { apply Qeq_trans with (qmat_vec K (cn_gen_matrix nu w (Lop a) dt) mid k);
      [symmetry; exact Hsol | exact Hmv]. }
  unfold cn_gen_step; fold mid.
  split; [ring | rewrite Hak; ring].
Qed.

(** ★★ MASTER EXACT DISCRETE CAYLEY ENERGY EQUALITY (ALL dt >= 0, ALL K!):
       Eliminates the +(1/2) dt^2 sum F_k^2 explicit-Euler energy defect! *)
Theorem cn_gen_energy_equality : forall nu w Lop K dt a,
  0 <= nu -> 0 <= dt ->
  (forall i, (i < K)%nat -> 0 <= w i) ->
  skew_mat (Lop a) ->
  modal_energy K (cn_gen_step nu w Lop K dt a)
  + 2 * nu * dt * weighted_norm w K (cn_gen_mid nu w Lop K dt a)
  == modal_energy K a.
Proof.
  intros nu w Lop K dt a Hnu Hdt Hw Hsk.
  set (mid := cn_gen_mid nu w Lop K dt a).
  set (a1 := cn_gen_step nu w Lop K dt a).
  assert (Hdiff : modal_energy K a1 - modal_energy K a ==
                  - (2 * nu * dt * weighted_norm w K mid)
                  + dt * qdot K mid (qmat_vec K (Lop a) mid)).
  { unfold modal_energy, weighted_norm, qdot.
    rewrite <- (sum_ns_scale (1#2) (fun k => a1 k * a1 k) K).
    rewrite <- (sum_ns_scale (1#2) (fun k => a k * a k) K).
    rewrite <- sum_ns_sub.
    transitivity (sum_Q_ns (fun k =>
      (- (nu * dt)) * (w k * mid k * mid k) +
      dt * (mid k * qmat_vec K (Lop a) mid k)) K).
    - apply sum_ns_ext; intros k Hk.
      destruct (cn_gen_midpoint_ode_spec nu w Lop K dt a k Hnu Hdt Hw Hsk Hk) as [Hm Hode].
      fold mid a1 in Hm, Hode.
      assert (Ealg : (1#2) * (a1 k * a1 k) - (1#2) * (a k * a k) ==
                     ((1#2) * (a k + a1 k)) * (a1 k - a k)) by ring.
      rewrite Ealg, Hm, Hode; ring.
    - rewrite sum_ns_add, !sum_ns_scale; ring. }
  assert (Hdt0 : dt * qdot K mid (qmat_vec K (Lop a) mid) == 0)
    by (rewrite (skew_mat_quad_zero K (Lop a) mid Hsk); ring).
  lra.
Qed.

(* ---- Section 4C: 3D Galerkin Navier-Stokes Cayley Integrator & Markov *)

(** Frozen-velocity linear advection matrix L_adv(a)_{km} = sum_l adv(T)_{klm} a_l *)
Definition L_adv (T : nat -> nat -> nat -> Q) (K : nat) (a : modal_state) : qmat :=
  fun k m => sum_Q_ns (fun l => adv T k l m * a l) K.

Lemma L_adv_skew : forall T K a, skew_mat (L_adv T K a).
Proof.
  intros T K a k m; unfold L_adv.
  rewrite <- sum_ns_neg; apply sum_ns_ext; intros l _.
  unfold adv; ring.
Qed.

(** Consistency: L_adv(a) acting on a itself equals the exact Galerkin advection nl (adv T)! *)
Lemma L_adv_consistency : forall T K a k,
  qmat_vec K (L_adv T K a) a k == nl (adv T) K a k.
Proof.
  intros T K a k; unfold qmat_vec, L_adv, nl.
  transitivity (sum_Q_ns (fun m => sum_Q_ns (fun l => adv T k l m * a l * a m) K) K).
  - apply sum_ns_ext; intros m _.
    transitivity (a m * sum_Q_ns (fun l => adv T k l m * a l) K); [ring |].
    rewrite <- sum_ns_scale; apply sum_ns_ext; intros l _; ring.
  - apply (sum_ns_swap K K (fun m l => adv T k l m * a l * a m)).
Qed.

Definition cn_cayley_mid (nu : Q) (T : nat -> nat -> nat -> Q)
  (K : nat) (dt : Q) (a : modal_state) : modal_state :=
  cn_gen_mid nu wgt (L_adv T K) K dt a.

Definition cn_cayley_step (nu : Q) (T : nat -> nat -> nat -> Q)
  (K : nat) (dt : Q) (a : modal_state) : modal_state :=
  cn_gen_step nu wgt (L_adv T K) K dt a.

Definition cn_cayley_traj (nu : Q) (T : nat -> nat -> nat -> Q)
  (K : nat) (dt : Q) (a0 : modal_state) (n : nat) : modal_state :=
  cn_gen_traj nu wgt (L_adv T K) K dt a0 n.

Lemma cn_cayley_traj_S : forall nu T K dt a0 n,
  cn_cayley_traj nu T K dt a0 (S n) =
  cn_cayley_step nu T K dt (cn_cayley_traj nu T K dt a0 n).
Proof. reflexivity. Qed.

Lemma weighted_norm_wgt_eq_enstrophy : forall K a,
  weighted_norm wgt K a == modal_enstrophy K a.
Proof.
  intros K a; unfold weighted_norm, modal_enstrophy, wgt; reflexivity.
Qed.

(** ★★ EXACT DISCRETE LERAY-HOPF ENERGY EQUALITY FOR GALERKIN NAVIER-STOKES:
       Holds unconditionally for ALL nu >= 0, ALL dt >= 0, ALL K, and ALL raw T! *)
Theorem cn_cayley_energy_equality : forall nu T K dt a,
  0 <= nu -> 0 <= dt ->
  modal_energy K (cn_cayley_step nu T K dt a)
  + 2 * nu * dt * modal_enstrophy K (cn_cayley_mid nu T K dt a)
  == modal_energy K a.
Proof.
  intros nu T K dt a Hnu Hdt.
  rewrite <- weighted_norm_wgt_eq_enstrophy.
  unfold cn_cayley_step, cn_cayley_mid.
  exact (cn_gen_energy_equality nu wgt (L_adv T K) K dt a
           Hnu Hdt (fun i _ => Qlt_le_weak _ _ (wgt_pos i)) (L_adv_skew T K a)).
Qed.

(** ★★ UNCONDITIONAL A PRIORI ENERGY BOUND & EXACT EULER CONSERVATION (nu = 0) *)
Theorem cn_cayley_unconditional_apriori : forall nu T K dt (a0 : modal_state),
  0 <= nu -> 0 <= dt ->
  (* 1. Energy decreases at every step without ANY dt <= O(K^{-5}) CFL restriction *)
  energy_decreasing K (cn_cayley_traj nu T K dt a0) /\
  (* 2. Energy bounded by initial energy for ALL n *)
  (forall n, modal_energy K (cn_cayley_traj nu T K dt a0 n) <= modal_energy K a0) /\
  (* 3. At zero viscosity (Euler), kinetic energy is conserved EXACTLY for ALL dt *)
  (forall n, modal_energy K (cn_cayley_traj 0 T K dt a0 n) == modal_energy K a0).
Proof.
  intros nu T K dt a0 Hnu Hdt.
  assert (Hdec : energy_decreasing K (cn_cayley_traj nu T K dt a0)).
  { intro n; unfold energy_at; rewrite cn_cayley_traj_S.
    set (an := cn_cayley_traj nu T K dt a0 n).
    pose proof (cn_cayley_energy_equality nu T K dt an Hnu Hdt) as Heq.
    pose proof (modal_enstrophy_nonneg K (cn_cayley_mid nu T K dt an)) as Hom.
    assert (H2nudt : 0 <= 2 * nu * dt)
      by (apply Qmult_le_0_compat; [lra | exact Hdt]).
    assert (Hdiss : 0 <= (2 * nu * dt) * modal_enstrophy K (cn_cayley_mid nu T K dt an))
      by (apply Qmult_le_0_compat; [exact H2nudt | exact Hom]).
    lra. }
  split; [exact Hdec | split].
  - apply energy_bounded_by_initial; exact Hdec.
  - induction n as [|m IH]; [reflexivity |].
    rewrite cn_cayley_traj_S.
    pose proof (cn_cayley_energy_equality 0 T K dt (cn_cayley_traj 0 T K dt a0 m)
                  ltac:(lra) Hdt) as Heq; lra.
Qed.

(** ★★ COMPUTATIONAL CONTRAST vs EXPLICIT EULER ([galerkin_euler_energy_can_grow]):
       On the exact same stiff test (nu = 1/100, dt = 1, K = 2, T_pair, a_unit),
       explicit Euler artificially blows up kinetic energy, whereas
       Crank-Nicolson-Cayley strictly dissipates kinetic energy! *)
Theorem cn_cayley_beats_euler_instability :
  modal_energy 2 a_unit < modal_energy 2 (gstep (1#100) (adv T_pair) 2 1 a_unit) /\
  modal_energy 2 (cn_cayley_step (1#100) T_pair 2 1 a_unit) < modal_energy 2 a_unit.
Proof.
  split; [apply galerkin_euler_energy_can_grow | vm_compute; reflexivity].
Qed.

(** Telescoping multi-step energy-dissipation identity over N steps *)
Lemma cn_cayley_telescope : forall nu T K dt a0 N,
  0 <= nu -> 0 <= dt ->
  modal_energy K (cn_cayley_traj nu T K dt a0 N)
  + 2 * nu * dt * sum_Q_ns (fun n =>
      modal_enstrophy K (cn_cayley_mid nu T K dt (cn_cayley_traj nu T K dt a0 n))) N
  == modal_energy K a0.
Proof.
  intros nu T K dt a0 N Hnu Hdt; induction N as [|m IH].
  - cbn [cn_cayley_traj cn_gen_traj sum_Q_ns]; ring.
  - cbn [sum_Q_ns]; rewrite cn_cayley_traj_S.
    pose proof (cn_cayley_energy_equality nu T K dt
                  (cn_cayley_traj nu T K dt a0 m) Hnu Hdt) as Hstep; lra.
Qed.

(** ★★ UNCONDITIONAL INTEGRATED ENSTROPHY & DISCRETE MARKOV BAD-TIME BOUND:
       Directly discharges [FatouRegularity.markov_large_set_bounded] on ACTUAL
       3D Galerkin trajectories (including stretching triads T_geo3d!) with a
       bound E(a0) / (2 nu M) completely independent of K, N, dt, and T! *)
Theorem cn_cayley_integrated_enstrophy_and_markov :
  forall nu T K dt (a0 : modal_state) (N : nat) (M : Q),
  0 < nu -> 0 < dt -> 0 < M ->
  let Om_mid := fun n =>
    modal_enstrophy K (cn_cayley_mid nu T K dt (cn_cayley_traj nu T K dt a0 n)) in
  (* 1. Time-integrated enstrophy <= E(a0) / (2 nu), uniform in K, N, dt, T *)
  sum_Q_ns (fun n => dt * Om_mid n) N <= integrated_enstrophy_bound (modal_energy K a0) nu /\
  (* 2. Total physical bad-time duration dt * #{n < N : Om_mid(n) > M} <= E(a0) / (2 nu M) *)
  dt * inject_Z (Z.of_nat (count_large Om_mid N M))
    <= large_enstrophy_fraction (modal_energy K a0) nu M.
Proof.
  intros nu T K dt a0 N M Hnu Hdt HM; cbv zeta.
  set (Om_mid := fun n =>
    modal_enstrophy K (cn_cayley_mid nu T K dt (cn_cayley_traj nu T K dt a0 n))).
  pose proof (cn_cayley_telescope nu T K dt a0 N ltac:(lra) ltac:(lra)) as Htel.
  fold Om_mid in Htel.
  pose proof (modal_energy_nonneg K (cn_cayley_traj nu T K dt a0 N)) as HEN.
  assert (Hsum_dt : sum_Q_ns (fun n => dt * Om_mid n) N <= modal_energy K a0 / (2 * nu)).
  { rewrite sum_ns_scale.
    assert (H2nu : 0 < 2 * nu) by lra.
    apply Qle_shift_div_l; [exact H2nu | lra]. }
  split.
  - unfold integrated_enstrophy_bound; exact Hsum_dt.
  - assert (Hsum_raw : sum_Q_ns Om_mid N <= (modal_energy K a0 / (2 * nu)) / dt).
    { apply Qle_shift_div_l; [exact Hdt |].
      assert (Hsc : sum_Q_ns Om_mid N * dt == sum_Q_ns (fun n => dt * Om_mid n) N)
        by (rewrite sum_ns_scale; ring).
      lra. }
    assert (Hnn : forall j, (j < N)%nat -> 0 <= Om_mid j)
      by (intros j _; apply modal_enstrophy_nonneg).
    pose proof (markov_large_set_bounded Om_mid N M
                  ((modal_energy K a0 / (2 * nu)) / dt) HM Hnn Hsum_raw) as Hmk.
    assert (Hmul : dt * inject_Z (Z.of_nat (count_large Om_mid N M)) <=
                   dt * (((modal_energy K a0 / (2 * nu)) / dt) / M))
      by (apply qmul_le_l; [exact Hmk | lra]).
    assert (Halg : dt * (((modal_energy K a0 / (2 * nu)) / dt) / M) ==
                   large_enstrophy_fraction (modal_energy K a0) nu M).
    { unfold large_enstrophy_fraction; field; split; [lra | split; lra]. }
    lra.
Qed.

(* ---- Section 4D: Unconditional 2D Vorticity Crank-Nicolson-Cayley     *)

(** Frozen-streamfunction 2D vorticity advection matrix:
    L_vort2d(omega)_{im} = sum_l 1_{k_i+k_l+k_m=0} ((k_l x k_m) / |k_l|^2) omega_l *)
Definition L_vort2d (modes : nat -> ZVec2) (K : nat) (omega : modal_state) : qmat :=
  fun i m => sum_Q_ns (fun l =>
    if zvec2_sum_zero (modes i) (modes l) (modes m)
    then (zcross2 (modes l) (modes m) / zvec2_norm2 (modes l)) * omega l
    else 0) K.

Lemma L_vort2d_skew : forall modes K omega, skew_mat (L_vort2d modes K omega).
Proof.
  intros modes K omega i m; unfold L_vort2d.
  rewrite <- sum_ns_neg; apply sum_ns_ext; intros l _.
  rewrite (zvec2_sum_zero_sym_ml (modes i) (modes l) (modes m)).
  destruct (zvec2_sum_zero (modes m) (modes l) (modes i)) eqn:Eres; [| ring].
  pose proof (zvec2_sum_zero_sym_ml (modes i) (modes l) (modes m)) as Esym.
  rewrite Eres in Esym.
  destruct (zcross2_resonant_cyc (modes i) (modes l) (modes m) Esym) as [_ Ex2].
  pose proof (zcross2_antisym (modes i) (modes l)) as Hanti.
  unfold Qdiv; rewrite Ex2, Hanti; ring.
Qed.

(** Consistency: L_vort2d(omega) omega == (1/2) nl (B_vort2d modes) K omega! *)
Lemma L_vort2d_consistency : forall modes K omega i,
  qmat_vec K (L_vort2d modes K omega) omega i ==
  (1#2) * nl (B_vort2d modes) K omega i.
Proof.
  intros modes K omega i; unfold qmat_vec, L_vort2d, nl.
  set (C := fun l m : nat =>
    if zvec2_sum_zero (modes i) (modes l) (modes m)
    then (zcross2 (modes l) (modes m) / zvec2_norm2 (modes l)) * omega l * omega m
    else 0).
  assert (HL : sum_Q_ns (fun m =>
    sum_Q_ns (fun l =>
      (if zvec2_sum_zero (modes i) (modes l) (modes m)
       then (zcross2 (modes l) (modes m) / zvec2_norm2 (modes l)) * omega l
       else 0)) K * omega m) K ==
    sum_Q_ns (fun l => sum_Q_ns (fun m => C l m) K) K).
  { transitivity (sum_Q_ns (fun m => sum_Q_ns (fun l => C l m) K) K).
    - apply sum_ns_ext; intros m _.
      transitivity (omega m * sum_Q_ns (fun l =>
        if zvec2_sum_zero (modes i) (modes l) (modes m)
        then (zcross2 (modes l) (modes m) / zvec2_norm2 (modes l)) * omega l
        else 0) K); [ring |].
      rewrite <- sum_ns_scale; apply sum_ns_ext; intros l _; unfold C.
      destruct (zvec2_sum_zero (modes i) (modes l) (modes m)); ring.
    - apply (sum_ns_swap K K (fun m l => C l m)). }
  rewrite HL.
  set (S := sum_Q_ns (fun l => sum_Q_ns (fun m => C l m) K) K).
  assert (Hswap : S == sum_Q_ns (fun l => sum_Q_ns (fun m => C m l) K) K)
    by apply (sum_ns_swap K K C).
  assert (H2S : 2 * S == sum_Q_ns (fun l => sum_Q_ns (fun m => C l m + C m l) K) K).
  { transitivity (S + S); [ring |].
    rewrite Hswap at 2; unfold S.
    rewrite <- sum_ns_add; apply sum_ns_ext; intros l _.
    rewrite <- sum_ns_add; reflexivity. }
  assert (Hsum_eq :
    sum_Q_ns (fun l => sum_Q_ns (fun m => C l m + C m l) K) K ==
    sum_Q_ns (fun l => sum_Q_ns (fun m => B_vort2d modes i l m * omega l * omega m) K) K).
  { apply sum_ns_ext; intros l _; apply sum_ns_ext; intros m _.
    unfold C, B_vort2d.
    rewrite (zvec2_sum_zero_sym_lm (modes i) (modes m) (modes l)).
    destruct (zvec2_sum_zero (modes i) (modes l) (modes m)); [| ring].
    rewrite (zcross2_antisym (modes l) (modes m)); unfold Qdiv; ring. }
  lra.
Qed.

Definition cn_vort2d_mid (nu : Q) (modes : nat -> ZVec2)
  (K : nat) (dt : Q) (omega : modal_state) : modal_state :=
  cn_gen_mid nu (fun i => zvec2_norm2 (modes i)) (L_vort2d modes K) K dt omega.

Definition cn_vort2d_step (nu : Q) (modes : nat -> ZVec2)
  (K : nat) (dt : Q) (omega : modal_state) : modal_state :=
  cn_gen_step nu (fun i => zvec2_norm2 (modes i)) (L_vort2d modes K) K dt omega.

Definition cn_vort2d_traj (nu : Q) (modes : nat -> ZVec2)
  (K : nat) (dt : Q) (omega0 : modal_state) (n : nat) : modal_state :=
  cn_gen_traj nu (fun i => zvec2_norm2 (modes i)) (L_vort2d modes K) K dt omega0 n.

Lemma cn_vort2d_traj_S : forall nu modes K dt w0 n,
  cn_vort2d_traj nu modes K dt w0 (S n) =
  cn_vort2d_step nu modes K dt (cn_vort2d_traj nu modes K dt w0 n).
Proof. reflexivity. Qed.

(** ★★ UNCONDITIONAL 2D VORTICITY ENSTROPHY-PALINSTROPHY EQUALITY & BOUND:
       For ANY lattice wavevector list in Z^2, ANY K, and ANY time step dt >= 0,
       2D enstrophy (1/2) sum omega_i^2 dissipates palinstrophy EXACTLY and
       never grows! *)
Theorem cn_vort2d_unconditional_enstrophy :
  forall nu (modes : nat -> ZVec2) K dt (omega0 : modal_state),
  0 <= nu -> 0 <= dt ->
  let palin2d := weighted_norm (fun i => zvec2_norm2 (modes i)) K in
  (* 1. Exact 2D enstrophy-palinstrophy balance over every step *)
  (forall omega,
     modal_energy K (cn_vort2d_step nu modes K dt omega)
     + 2 * nu * dt * palin2d (cn_vort2d_mid nu modes K dt omega)
     == modal_energy K omega) /\
  (* 2. Unconditional 2D enstrophy stability for ALL n and ALL dt >= 0 *)
  (forall n,
     modal_energy K (cn_vort2d_traj nu modes K dt omega0 n) <= modal_energy K omega0).
Proof.
  intros nu modes K dt omega0 Hnu Hdt; cbv zeta.
  assert (Hw : forall i, (i < K)%nat -> 0 <= zvec2_norm2 (modes i))
    by (intros i _; apply zvec2_norm2_nonneg).
  assert (Hstep : forall omega,
    modal_energy K (cn_vort2d_step nu modes K dt omega)
    + 2 * nu * dt * weighted_norm (fun i => zvec2_norm2 (modes i)) K
                      (cn_vort2d_mid nu modes K dt omega)
    == modal_energy K omega).
  { intro omega; unfold cn_vort2d_step, cn_vort2d_mid.
    exact (cn_gen_energy_equality nu (fun i => zvec2_norm2 (modes i))
             (L_vort2d modes K) K dt omega Hnu Hdt Hw (L_vort2d_skew modes K omega)). }
  split; [exact Hstep |].
  assert (Hdec : energy_decreasing K (cn_vort2d_traj nu modes K dt omega0)).
  { intro n; unfold energy_at; rewrite cn_vort2d_traj_S.
    set (wn := cn_vort2d_traj nu modes K dt omega0 n).
    pose proof (Hstep wn) as Heq.
    pose proof (weighted_norm_nonneg (fun i => zvec2_norm2 (modes i)) K
                  (cn_vort2d_mid nu modes K dt wn) Hw) as Hp.
    assert (H2nudt : 0 <= 2 * nu * dt)
      by (apply Qmult_le_0_compat; [lra | exact Hdt]).
    assert (Hdiss : 0 <= (2 * nu * dt) * weighted_norm (fun i => zvec2_norm2 (modes i)) K
                           (cn_vort2d_mid nu modes K dt wn))
      by (apply Qmult_le_0_compat; [exact H2nudt | exact Hp]).
    lra. }
  apply energy_bounded_by_initial; exact Hdec.
Qed.

(* ===================================================================== *)
(*  SYNTHESIS THEOREM FOR PART IX CHAPTER 5 (P1.5 GRAND SUMMARY)         *)
(* ===================================================================== *)

Theorem geometric_galerkin_cayley_ns_synthesis :
  (* 1. 2D & 3D Leray projectors eliminate pressure gradients over Q *)
  (forall k p, zvec2_nonzero k -> qvec2_eq (leray2 k (qvec2_scale p (zvec2_to_Q k))) (0, 0)) /\
  (forall k p, zvec3_nonzero k -> qvec3_eq (leray3 k (qvec3_scale p (zvec3_to_Q k))) (0, 0, 0)) /\
  (* 2. Geometric 2D Kraichnan coupling conserves energy AND has zero stretching for ALL K *)
  (forall modes K, energy_conserving (B_geo2d modes) K) /\
  (forall modes K a,
     sum_Q_ns (fun i => zvec2_norm2 (modes i) * a i * nl (B_geo2d modes) K a i) K == 0) /\
  (* 3. 3D resonant triad conserves energy YET stretches enstrophy (+2 > 0) *)
  (sum_Q_ns (fun i => zvec3_norm2 (modes3_stretch i) * a_unit i *
     nl (adv (T_geo3d modes3_stretch pols3_stretch)) 3 a_unit i) 3 == 2) /\
  (* 4. Exact partial-fraction convolution sum_{l=1}^{k-1} 1/(l(k-l)) == 2 H_{k-1} / k *)
  (forall k, (2 <= k)%nat ->
     sum_1_to (fun l => 1 / (inject_Z (Z.of_nat l) * inject_Z (Z.of_nat (k - l)))) (k - 1)
     == convolution_sum k) /\
  (* 5. Crank-Nicolson-Cayley satisfies exact Leray energy equality for ALL dt >= 0, ALL K *)
  (forall nu T K dt a, 0 <= nu -> 0 <= dt ->
     modal_energy K (cn_cayley_step nu T K dt a)
     + 2 * nu * dt * modal_enstrophy K (cn_cayley_mid nu T K dt a)
     == modal_energy K a).
Proof.
  split; [intros k p Hnz; apply (leray2_properties k (0,0) (0,0) p Hnz) |].
  split; [intros k p Hnz; apply (leray3_properties k (0,0,0) (0,0,0) p Hnz) |].
  split; [apply b2d_energy_conserving |].
  split; [apply b2d_stretch_vanishes_general |].
  split; [apply geo3d_conserves_energy_but_stretches_enstrophy |].
  split; [apply partial_fraction_convolution_exact |].
  apply cn_cayley_energy_equality.
Qed.
