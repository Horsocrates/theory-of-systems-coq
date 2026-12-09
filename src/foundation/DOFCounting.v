(** * DOFCounting.v — sin²θ_W = 3/13 as an integer DOF ratio: FORCED GIVEN (3,10), but 10 is a
       DATA-SELECTED rank — dropping the coupling constant C does NOT remove the free choice
    Elements: n_gauge=3, n_metric=10, n_total=13, sin²θ, κ, α_EM
    Roles:    the reading: L1 (equal weight per DOF) → mixing angle = integer ratio
    Rules:    NO g, g', C — just a/(a+b), the form of the definition; the form does not fix the rank b
    STATUS:   18 Qed, 0 Admitted, 0 new axioms (what the formulas hold: the closing note)
    Author:   Horsocrates | Date: March 2026  (rank-honesty rollback: June 2026)

    The "C cancels" framing was replaced by "there IS no C": sin²θ_W is written as the integer DOF
    ratio n_gauge/(n_gauge+n_metric) = 3/(3+10) = 3/13.  That IS genuinely cleaner — but it does NOT
    make the result parameter-free.  The free parameter did not disappear with C; it MOVED into the
    CHOICE of n_metric.  n_metric = 10 is D(D+1)/2 = the SYMMETRIC tensor rank of a 4D metric; the
    antisymmetric (6) and Riemann (20) ranks are equally geometric and give 1/3 and 3/23.  The rules
    admit all three; the datum 0.2312 selects 10.  So 3/13 is forced arithmetic GIVEN a data-selected
    rank — a postdiction with no continuous parameter, NOT a parameter-free derivation.

    ============ E/R/R разбор ============
      Elements : целые n_gauge=3 (числитель), n_metric=10 (знаменатель = сим. ранг 4D-метрики), отношение.
      Roles    : чтение: L1 — равный вес на DOF ⟹ угол = доля чисел; n_metric — «геом. сектор смешивания».
      Rules    : a/(a+b): форма определения (чтение: L1); b НЕ задан. {6,10,20} → {1/3, 3/13, 3/23}.
      ДИАГНОСТИКА (P4 + L4): «нет C ⟹ нет свободного параметра» — ложь, но и «свобода в выборе ранга» неточно.
      По L4 основание само-обосновано (ПОСТУЛАТ); по JustificationRegress обоснованное требует ≥1 постулат
      (grounded_needs_posit), «из ничего» — role-limit (from_nothing_ungrounded). Ранг сводится локальностью;
      неустранимые постулаты 3/13 — P1 + карта depth→gauge (②). forced(отношение при (3,10)) ⟂ posit(карта).
      Уровень: `новое-обрамление`. Честная задача — СЧИТАТЬ постулаты, не обнулять. Дом ранга: MetricDOFJustification.
*)

From Stdlib Require Import QArith Lia ZArith.
From Stdlib Require Import Lqa.

Open Scope Q_scope.

(* ================================================================== *)
(*  DOF COUNTING — NO COUPLING CONSTANTS                               *)
(* ================================================================== *)

Definition D : nat := 4%nat.
Definition n_metric : nat := (D * (D + 1) / 2)%nat.
Definition n_gauge : nat := (2 * 2 - 1)%nat.
Definition n_total : nat := (n_gauge + n_metric)%nat.

Definition sin2_from_DOF : Q :=
  inject_Z (Z.of_nat n_gauge) / inject_Z (Z.of_nat n_total).

Definition kappa_from_DOF : Q := 1 / inject_Z (Z.of_nat n_metric).

Definition alpha_EM_from_DOF : Q := sin2_from_DOF * kappa_from_DOF.

(* ================================================================== *)
(*  PROOFS — all FORCED arithmetic GIVEN the inputs (3, 10)            *)
(* ================================================================== *)

Lemma n_metric_is_10 : n_metric = 10%nat.
Proof. reflexivity. Qed.

Lemma n_gauge_is_3 : n_gauge = 3%nat.
Proof. reflexivity. Qed.

Lemma n_total_is_13 : n_total = 13%nat.
Proof. reflexivity. Qed.

Lemma sin2_is_3_over_13 : sin2_from_DOF == 3 # 13.
Proof. unfold sin2_from_DOF, n_gauge, n_total, n_metric, D.
  vm_compute. reflexivity. Qed.

Lemma kappa_is_1_over_10 : kappa_from_DOF == 1 # 10.
Proof. unfold kappa_from_DOF, n_metric, D.
  vm_compute. reflexivity. Qed.

Lemma alpha_EM_is_3_over_130 : alpha_EM_from_DOF == 3 # 130.
Proof. unfold alpha_EM_from_DOF, sin2_from_DOF, kappa_from_DOF,
  n_gauge, n_total, n_metric, D.
  vm_compute. reflexivity. Qed.

Lemma alpha_EM_inv_gt_43 : 130 # 3 > 43.
Proof. lra. Qed.

(** Match experiment: 3/13 - 0.2312 = -7/16250 (next: 7/16250 < 0.001) *)
Lemma sin2_match_experiment :
  sin2_from_DOF - (2312 # 10000) == -(7 # 16250).
Proof. unfold sin2_from_DOF, n_gauge, n_total, n_metric, D.
  vm_compute. reflexivity. Qed.

Lemma error_less_than_one_permille : (7 # 16250) < (1 # 1000).
Proof. unfold Qlt. simpl. lia. Qed.

(* ================================================================== *)
(*  THE DENOMINATOR RANK — three ranks, three different values         *)
(* ================================================================== *)

(** sin²θ as a function of the geometric-sector RANK, numerator fixed at n_gauge = 3.  The three
    numbers 6 / 10 / 20 are literals here; as counts of a 4D metric: MetricDOFJustification.v. *)
Definition sin2_at_rank (b : nat) : Q :=
  inject_Z (Z.of_nat n_gauge) / inject_Z (Z.of_nat (n_gauge + b)).

(** ★ The form does not fix the denominator RANK: {6,10,20} → {1/3, 3/13, 3/23}, pairwise
    distinct.  The ratio looks parameter-free; the form leaves the rank open.  The reading: given "U(1)
    geometric" it reduces via locality, and the datum confirms n_metric = 10 (not a free parameter). *)
Lemma rank_underdetermined_by_L1 :
  sin2_at_rank 6 == 1#3 /\ sin2_at_rank 10 == 3#13 /\ sin2_at_rank 20 == 3#23 /\
  ~ (1#3 == 3#13) /\ ~ (3#13 == 3#23).
Proof.
  repeat split; try (vm_compute; reflexivity); intro H; vm_compute in H; discriminate H.
Qed.

(* ================================================================== *)
(*  SYNTHESIS — forced GIVEN a data-selected rank, not parameter-free  *)
(* ================================================================== *)

(** The original arithmetic synthesis — every value FORCED GIVEN the inputs (3, 10). *)
Theorem DOF_counting_synthesis :
  n_metric = 10%nat /\
  n_gauge = 3%nat /\
  n_total = 13%nat /\
  sin2_from_DOF == 3 # 13 /\
  kappa_from_DOF == 1 # 10 /\
  alpha_EM_from_DOF == 3 # 130 /\
  (7 # 16250) < (1 # 1000).
Proof.
  split; [exact n_metric_is_10 |
  split; [exact n_gauge_is_3 |
  split; [exact n_total_is_13 |
  split; [exact sin2_is_3_over_13 |
  split; [exact kappa_is_1_over_10 |
  split; [exact alpha_EM_is_3_over_130 |
  exact error_less_than_one_permille]]]]]].
Qed.

(** ★ HONEST CAPSTONE: 3/13 is forced arithmetic GIVEN (n_gauge, n_metric) = (3, 10).  "No coupling
    constant" does NOT mean "no posit": by L4 (Law_of_SufficientReason) and JustificationRegress.v
    honest grounding needs ≥1 COUNTED posit (grounded_needs_posit), and "from nothing / zero" is the
    role-limit (from_nothing_ungrounded).  Pushed deep, 3/13's posits are P1 + the depth→gauge map
    (②); the rank reduces via locality — the reading.  COUNT posits, don't zero them. *)
Theorem sin2_3_13_is_forced_given_a_data_selected_rank :
  sin2_from_DOF == 3#13
  /\ (sin2_at_rank 6 == 1#3 /\ sin2_at_rank 20 == 3#23 /\ ~ (1#3 == 3#13))
  /\ n_metric = 10%nat.
Proof.
  split; [ exact sin2_is_3_over_13 | ].
  split.
  - repeat split; try (vm_compute; reflexivity); intro H; vm_compute in H; discriminate H.
  - exact n_metric_is_10.
Qed.

(* ================================================================== *)
(*  DECEMBER 2026: THE VALUE AND THE RANK FIX EACH OTHER              *)
(* ================================================================== *)

From Stdlib Require Import Qabs.

(** The value at rank b, as a fraction: 3/(3+b). *)
Lemma sin2_at_rank_frac : forall b : nat, sin2_at_rank b == 3 # Pos.of_nat (3 + b).
Proof.
  intro b. unfold sin2_at_rank. change n_gauge with 3%nat.
  rewrite (Qmake_Qdiv 3 (Pos.of_nat (3 + b))).
  assert (E : Z.pos (Pos.of_nat (3 + b)) = Z.of_nat (3 + b)).
  { rewrite <- positive_nat_Z. rewrite Nat2Pos.id by lia. reflexivity. }
  rewrite E. reflexivity.
Qed.

(** With content: different ranks give different values — for all ranks, not only for 6, 10, 20. *)
Theorem the_value_determines_the_rank : forall b1 b2 : nat,
  sin2_at_rank b1 == sin2_at_rank b2 -> b1 = b2.
Proof.
  intros b1 b2 H. rewrite !sin2_at_rank_frac in H. unfold Qeq in H. cbn [Qnum Qden] in H.
  assert (E : Z.pos (Pos.of_nat (3 + b1)) = Z.pos (Pos.of_nat (3 + b2))) by lia.
  apply Pos2Z.inj in E. apply Nat2Pos.inj in E; lia.
Qed.

(** So the value 3/13 stands at rank 10 and at no other rank. *)
Theorem three_thirteenths_exactly_at_rank_ten : forall b : nat,
  sin2_at_rank b == 3 # 13 <-> b = 10%nat.
Proof.
  intro b. split.
  - intro H. apply the_value_determines_the_rank. rewrite H. symmetry. vm_compute. reflexivity.
  - intro E. subst b. vm_compute. reflexivity.
Qed.

(** The tie of the two definitions: sin2_from_DOF is the value at the rank n_metric. *)
Theorem sin2_from_DOF_is_the_value_at_rank_n_metric : sin2_from_DOF == sin2_at_rank n_metric.
Proof. vm_compute. reflexivity. Qed.

(** The match with the datum, in one formula. *)
Theorem the_rank_ten_value_is_within_one_permille_of_the_datum :
  Qabs (sin2_from_DOF - (2312 # 10000)) < 1 # 1000.
Proof. rewrite sin2_match_experiment. vm_compute. reflexivity. Qed.

(** The tie of alpha_EM_inv_gt_43 to the definition. *)
Theorem the_inverse_of_alpha_from_DOF :
  / alpha_EM_from_DOF == 130 # 3 /\ 43 < / alpha_EM_from_DOF.
Proof.
  assert (E : / alpha_EM_from_DOF == 130 # 3) by (vm_compute; reflexivity).
  split; [ exact E | rewrite E; exact alpha_EM_inv_gt_43 ].
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (Audit of foundation, second reading, step 51, December 2026.)
    1. The numbers.  D = 4, n_metric = D(D+1)/2 = 10, n_gauge = 2*2-1 = 3 and n_total = 13 are
       definitions; the lemmas compute them.  sin2_from_DOF is n_gauge / n_total by its
       definition: the form a/(a+b) is written into the definition.  The law L1 is in no formula
       of this file; that L1 gives the form is the reading.
    2. kappa_from_DOF is 1 / n_metric and alpha_EM_from_DOF is the product of the two, both by
       definition.  alpha_EM_inv_gt_43 compares two literals; its tie to the definition:
       the_inverse_of_alpha_from_DOF.  A comparison with a measured value of alpha is in no
       formula.
    3. The datum.  sin2_match_experiment: the difference with 2312/10000 is -7/16250;
       error_less_than_one_permille compares two literals; in one formula:
       the_rank_ten_value_is_within_one_permille_of_the_datum.
    4. The rank.  sin2_at_rank b is 3/(3+b) (sin2_at_rank_frac), and sin2_from_DOF is its value at
       b = n_metric (sin2_from_DOF_is_the_value_at_rank_n_metric).  rank_underdetermined_by_L1:
       the literals 6, 10, 20 give 1/3, 3/13, 3/23; L1 is in its name only.  In general the value
       determines the rank (the_value_determines_the_rank), so 3/13 stands exactly at rank 10
       (three_thirteenths_exactly_at_rank_ten): the form with the numerator 3 has one integer
       dial, and the value 3/13 and the rank 10 fix each other.
    5. In no formula of this file: the numbers 6 and 20 as counts of a 4D metric and the
       selection by the datum among the three ranks (both stand in MetricDOFJustification.v:
       rank_underdetermined, only_symmetric_in_window), locality, and the count of posits
       (stdlib/JustificationRegress.v is not imported).  They are the reading.
    PRICE: all 18 statements are closed under the global context. *)
