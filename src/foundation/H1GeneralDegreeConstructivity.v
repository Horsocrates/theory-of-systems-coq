(** * H1GeneralDegreeConstructivity.v — H1's constructive half, DEGREE-UNIFORM: decidable at EVERY degree.
       H1ConstructivityDecidable (deg 2) and H1CubicConstructivity (deg 3) decided the Element/role-limit
       sort per degree.  This proves it at EVERY degree k at once: the integer perfect-(k+1)-th-power
       predicate `∃m:ℤ, mᵏ⁺¹ = D` is a CONSTRUCTIVE TOTAL DECIDER (0 axioms) for all k — so the LEM-instance
       is a THEOREM at every degree.  This matches GeneralRoot's degree-uniform BRIDGE engine (induction on
       k): the finitization boundary's constructive half is now machine-proved decidable degree-uniformly.

       The new work: an integer k-th-ROOT decider for arbitrary k (Stdlib has neither Z.sqrt-general nor
       Z.cbrt).  Any root m of mᵏ⁺¹ = D is bounded, |m| ≤ |D| (since |m| ≤ |m|ᵏ⁺¹ = |D|), so a symmetric
       bounded search over {±j : j ≤ |D|} is total and correct — parity-free (both signs are tested).

    WHAT THE REPO HAS (surveyed): GeneralRoot.v — `zpow` (integer k-th power), `perfect_kth_power_criterion`
    (reduced fraction with integer (k+1)-th power ⟹ perfect (k+1)-th power, by induction on k — the
    degree-uniform BRIDGE).  GeneralSqrt/GeneralCbrt — the ℚ↔ℤ bridges at k=2,3.  GAP: no DECIDER at general
    k (no k-th-root search, no degree-uniform LEM-instance).  This adds it (reusing GeneralRoot's `zpow`).

    ============ E/R/R разбор ============
      Elements : степень k+1, радиканд D:ℤ; целая k-я степень zpow m (S k); предикат ∃m:ℤ, zpow m (S k)=D.
      Roles    : Element = есть целый корень (терминирует) на степени k+1; role-limit = нет (ᵏ⁺¹√D нетерминирующий).
      Rules    : корень ограничен |m|≤|D| ⟹ симметричный конечный поиск ⟹ сорт вычислим, тотален, 0-акс ⟹
                 LEM-инстанс — ТЕОРЕМА на КАЖДОЙ степени (degree-uniform, как индукция GeneralRoot).
      ДИАГНОСТИКА (P4): конструктивная половина H1 разрешима DEGREE-UNIFORMLY — теорема ∀k, не наблюдение. ЧЕСТНО:
      целочисленный уровень ∀k; ℚ-мост связан на k=2,3 (GeneralSqrt/GeneralCbrt); общий-k ℚ-мост = механический
      лифт движка GeneralRoot. Уровень: `синтез` (k-й корень над ℤ ∀k ⊕ zpow GeneralRoot → degree-uniform decider).

    STATUS: 22 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralRoot; see the closing note)
    Author: Horsocrates (experiment) | Date: June 2026
*)

From Stdlib Require Import ZArith Lia List Bool.
From ToS Require Import stdlib.GeneralRoot.
Import ListNotations.

Open Scope Z_scope.

(* ===================================================================== *)
(*  zpow vs absolute value, and the root bound |m| <= |D|                   *)
(* ===================================================================== *)

(** Z.abs distributes over the integer k-th power. *)
Lemma zpow_abs : forall (m : Z) (k : nat), Z.abs (zpow m k) = zpow (Z.abs m) k.
Proof.
  intros m k. induction k as [| k IH].
  - reflexivity.
  - simpl. rewrite Z.abs_mul, IH. reflexivity.
Qed.

(** For a base ≥ 1, the (k+1)-th power dominates the base. *)
Lemma zpow_ge_base : forall (a : Z) (k : nat), 1 <= a -> a <= zpow a (S k).
Proof.
  intros a k Ha. induction k as [| k IH].
  - simpl. nia.
  - simpl. simpl in IH. nia.
Qed.

(** ★ Any (k+1)-th root m of D is bounded: |m| ≤ |D|. *)
Lemma root_abs_bound : forall (m : Z) (k : nat) (D : Z), zpow m (S k) = D -> Z.abs m <= Z.abs D.
Proof.
  intros m k D HD. rewrite <- HD, zpow_abs.
  destruct (Z.eq_dec (Z.abs m) 0) as [Hz | Hnz].
  - rewrite Hz. assert (H0 : zpow 0 (S k) = 0) by (simpl; ring). rewrite H0. lia.
  - apply zpow_ge_base. pose proof (Z.abs_nonneg m). lia.
Qed.

(* ===================================================================== *)
(*  The symmetric bounded candidate list, and membership of any root       *)
(* ===================================================================== *)

(** Candidates for a root of D: ±j for every j ≤ |D| (both signs — parity-free). *)
Definition root_cands (D : Z) : list Z :=
  map Z.of_nat (seq 0 (S (Z.to_nat (Z.abs D))))
  ++ map (fun j => - Z.of_nat j) (seq 0 (S (Z.to_nat (Z.abs D)))).

(** Every integer bounded by |D| in absolute value is a candidate. *)
Lemma In_root_cands : forall m D : Z, Z.abs m <= Z.abs D -> In m (root_cands D).
Proof.
  intros m D Hb. unfold root_cands. apply in_or_app.
  destruct (Z_le_dec 0 m) as [Hpos | Hneg].
  - left. apply in_map_iff. exists (Z.to_nat m). split.
    + apply Z2Nat.id. exact Hpos.
    + apply in_seq. split; [ lia | ].
      rewrite Z.abs_eq in Hb by exact Hpos.
      assert (Hle : (Z.to_nat m <= Z.to_nat (Z.abs D))%nat)
        by (apply Z2Nat.inj_le; [ exact Hpos | apply Z.abs_nonneg | exact Hb ]).
      lia.
  - right. apply in_map_iff. exists (Z.to_nat (- m)). split.
    + rewrite Z2Nat.id by lia. ring.
    + apply in_seq. split; [ lia | ].
      rewrite Z.abs_neq in Hb by lia.
      assert (Hle : (Z.to_nat (- m) <= Z.to_nat (Z.abs D))%nat)
        by (apply Z2Nat.inj_le; [ lia | apply Z.abs_nonneg | exact Hb ]).
      lia.
Qed.

(* ===================================================================== *)
(*  ★★★ THE DEGREE-UNIFORM DECISION PROCEDURE                              *)
(* ===================================================================== *)

(** The running degree-(k+1) perfect-power sort: search the bounded candidates. *)
Definition is_kth_power (k : nat) (D : Z) : bool :=
  existsb (fun m => Z.eqb (zpow m k) D) (root_cands D).

Lemma is_kth_power_correct : forall (k : nat) (D : Z),
  is_kth_power (S k) D = true <-> exists m : Z, zpow m (S k) = D.
Proof.
  intros k D. unfold is_kth_power. rewrite existsb_exists. split.
  - intros [m [_ Hm]]. exists m. apply Z.eqb_eq. exact Hm.
  - intros [m Hm]. exists m. split.
    + apply In_root_cands. apply (root_abs_bound m k D). exact Hm.
    + apply Z.eqb_eq. exact Hm.
Qed.

(** ★★★ At EVERY degree k+1, the integer Element/role-limit sort is a constructive total decider, 0 axioms. *)
Lemma decide_perfect_power : forall (k : nat) (D : Z),
  {exists m : Z, zpow m (S k) = D} + {~ exists m : Z, zpow m (S k) = D}.
Proof.
  intros k D. destruct (is_kth_power (S k) D) eqn:E.
  - left. apply is_kth_power_correct. exact E.
  - right. intro H. apply is_kth_power_correct in H. rewrite H in E. discriminate.
Qed.

(** ★★ Hence the LEM-instance is a THEOREM at every degree (0-axiom). *)
Lemma perfect_power_or_not : forall (k : nat) (D : Z),
  (exists m : Z, zpow m (S k) = D) \/ ~ (exists m : Z, zpow m (S k) = D).
Proof. intros k D. destruct (decide_perfect_power k D) as [H | H]; [ left | right ]; exact H. Qed.

(* ===================================================================== *)
(*  The running sort, degree-uniform (vm_compute on the atlas numbers)     *)
(* ===================================================================== *)

(** Degree 2 (k=1): 36 = 6² Element ; 5 role-limit. *)
Example pp_sq_36 : is_kth_power 2 36 = true.
Proof. vm_compute. reflexivity. Qed.

Example pp_sq_5 : is_kth_power 2 5 = false.
Proof. vm_compute. reflexivity. Qed.

(** Degree 3 (k=2): 8 = 2³ Element ; 2 role-limit (Delian) ; −8 = (−2)³ Element (sign handled). *)
Example pp_cube_8 : is_kth_power 3 8 = true.
Proof. vm_compute. reflexivity. Qed.

Example pp_cube_2 : is_kth_power 3 2 = false.
Proof. vm_compute. reflexivity. Qed.

Example pp_cube_neg8 : is_kth_power 3 (-8) = true.
Proof. vm_compute. reflexivity. Qed.

(** Degree 4 (k=3): 16 = 2⁴ Element ; 5 role-limit — a NEW degree beyond 2,3. *)
Example pp_quart_16 : is_kth_power 4 16 = true.
Proof. vm_compute. reflexivity. Qed.

Example pp_quart_5 : is_kth_power 4 5 = false.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** H1's constructive half, DEGREE-UNIFORM:
      (decidable)  at EVERY degree k+1 the integer perfect-power sort is a constructive total decider;
      (LEM = thm)  hence `(∃m, mᵏ⁺¹=D) ∨ ¬(…)` is a THEOREM at every degree, 0-axiom;
      (runs)       the sort executes: deg 2 (36 Element, 5 role-limit), deg 3 (8 Element; 2 role-limit),
                   deg 4 (16 Element) — by `vm_compute`; −8, and 5 at deg 4: pp_cube_neg8, pp_quart_5.
    So the Element side is constructively decidable degree-uniformly (the reading: the H8 stratification,
    all degrees at once; comparing degrees: the closing section).  Honest: INTEGER level; the ℚ-level
    link is established at k=2,3 (GeneralSqrt/GeneralCbrt bridges), and the general-k ℚ-bridge is the
    mechanical lift of GeneralRoot's `perfect_kth_power_criterion`. *)
Theorem H1_degree_uniform_decidable :
  (forall (k : nat) (D : Z), (exists m : Z, zpow m (S k) = D) \/ ~ (exists m : Z, zpow m (S k) = D))
  /\ is_kth_power 2 36 = true
  /\ is_kth_power 2 5 = false
  /\ is_kth_power 3 8 = true
  /\ is_kth_power 3 2 = false
  /\ is_kth_power 4 16 = true.
Proof.
  split. exact perfect_power_or_not.
  split. vm_compute; reflexivity.
  split. vm_compute; reflexivity.
  split. vm_compute; reflexivity.
  split. vm_compute; reflexivity.
  vm_compute; reflexivity.
Qed.

(* ===================================================================== *)
(*  DECEMBER 2026: HOW THE DEGREES COMPARE                               *)
(* ===================================================================== *)

Lemma zpow_add : forall (m : Z) (a b : nat), zpow m (a + b) = zpow m a * zpow m b.
Proof.
  intros m a b. induction a as [| a IH].
  - change (zpow m b = 1 * zpow m b). ring.
  - cbn [Nat.add zpow]. rewrite IH. ring.
Qed.

Lemma zpow_zpow : forall (m : Z) (a b : nat), zpow (zpow m a) b = zpow m (a * b).
Proof.
  intros m a b. induction b as [| b IH].
  - rewrite Nat.mul_0_r. reflexivity.
  - simpl. rewrite IH, Nat.mul_succ_r, (Nat.add_comm (a * b) a), zpow_add. reflexivity.
Qed.

(** Divisibility of degrees: a power of degree a*b is a power of degree b. *)
Theorem a_power_of_degree_a_times_b_is_a_power_of_degree_b :
  forall (a b : nat) (D : Z), (exists m : Z, zpow m (a * b) = D) -> exists m : Z, zpow m b = D.
Proof. intros a b D [m Hm]. exists (zpow m a). rewrite zpow_zpow. exact Hm. Qed.

(** Without divisibility: 9 is a square and not a cube, 8 is a cube and not a square (the decider
    of this file runs both ways).  Neither class contains the other. *)
Theorem the_classes_of_degrees_two_and_three_do_not_contain_each_other :
  ((exists m : Z, zpow m 2 = 9) /\ ~ (exists m : Z, zpow m 3 = 9))
  /\ ((exists m : Z, zpow m 3 = 8) /\ ~ (exists m : Z, zpow m 2 = 8)).
Proof.
  split; split.
  - apply is_kth_power_correct. vm_compute. reflexivity.
  - intro H. apply is_kth_power_correct in H. vm_compute in H. discriminate.
  - apply is_kth_power_correct. vm_compute. reflexivity.
  - intro H. apply is_kth_power_correct in H. vm_compute in H. discriminate.
Qed.

Lemma zpow_nonneg : forall (a : Z) (k : nat), 0 <= a -> 0 <= zpow a k.
Proof.
  intros a k Ha. induction k as [| k IH]; simpl; [ lia | apply Z.mul_nonneg_nonneg; assumption ].
Qed.

(** The parity fact that the two-sided search does not need: at an even degree a negative
    integer is not a power. *)
Theorem a_negative_integer_is_not_a_power_of_even_degree :
  forall (j : nat) (D : Z), D < 0 -> ~ (exists m : Z, zpow m (2 * S j) = D).
Proof.
  intros j D HD [m Hm]. rewrite <- zpow_zpow in Hm.
  assert (H0 : 0 <= zpow (zpow m 2) (S j)).
  { apply zpow_nonneg. simpl. rewrite Z.mul_1_r. apply Z.square_nonneg. }
  lia.
Qed.

(** Degree 1: every integer is a power, so the boundary begins at degree 2. *)
Theorem at_degree_one_every_integer_is_a_power : forall D : Z, exists m : Z, zpow m 1 = D.
Proof. intro D. exists D. simpl. apply Z.mul_1_r. Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, second reading, step 53, December 2026.)
    1. The decider.  A root of m^(k+1) = D is bounded by |D| (root_abs_bound), so the search over
       the candidates of both signs up to |D| is total (root_cands, In_root_cands), and
       is_kth_power_correct ties the boolean to the predicate at every degree k+1.  From it come
       decide_perfect_power and perfect_power_or_not.
    2. The capstone H1_degree_uniform_decidable holds the uniform excluded middle and five runs of
       the decider: 36 and 5 at degree 2, 8 and 2 at degree 3, 16 at degree 4.  The runs for -8 at
       degree 3 and for 5 at degree 4 are the separate examples pp_cube_neg8 and pp_quart_5.
    3. How the degrees compare.  A power of degree a*b is a power of degree b
       (a_power_of_degree_a_times_b_is_a_power_of_degree_b); at degrees 2 and 3 neither class
       contains the other (the_classes_of_degrees_two_and_three_do_not_contain_each_other).  The
       general converse (no inclusion without divisibility) is not stated.
    4. The edges.  At degree 1 every integer is a power
       (at_degree_one_every_integer_is_a_power): the boundary begins at degree 2.  At an even
       degree a negative integer is not a power
       (a_negative_integer_is_not_a_power_of_even_degree); the search needs no such case analysis.
    5. This file is the INTEGER level.  The link to the rationals at every degree is proved in
       H1RationalDegreeUniform.v (the comment of the capstone calls it the mechanical lift).
    6. In no formula of this file: H1, H8, Element, role-limit, stratification.  These words are the
       reading of the predicate exists m, zpow m (S k) = D and of its negation.
    PRICE: all 22 statements are closed under the global context. *)
