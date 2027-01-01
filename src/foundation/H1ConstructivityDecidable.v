(** * H1ConstructivityDecidable.v — turning the H1 flagship from OBSERVATION into a THEOREM on a class.
       H1 ("finitization boundary = constructivity boundary") is, by the project's own honest label, an
       OBSERVATION across instances, not a proven universal.  This file proves its CONSTRUCTIVE HALF as a
       genuine THEOREM on the master-valve class: the Element/role-limit sort, embodied by the reduction-
       atlas master gate "is the discriminant Δ a perfect square?" (= does the 2×2 have a rational
       eigenvalue = ∃r:ℚ, r²=Δ), is a CONSTRUCTIVE TOTAL DECISION PROCEDURE over ℚ — a sumbool, 0 axioms.

       Hence the relevant instance of the excluded middle, `ElementZ D ∨ role_limit D`, is a THEOREM
       (0-axiom), NOT an axiom.  THAT is exactly the "Element side is the constructive side" clause of H1,
       now machine-proved on this class: the constructivity boundary is localized to where LEM stops being
       a theorem and becomes an axiom (the completed continuum: uncountability / spectral dichotomy need
       `classic`).

    WHAT THE REPO HAS (surveyed): SortDecidable.v (H29) decides perfect-square over NAT (the class {√n :
    n:nat}); GeneralSqrt.v proves the ℚ↔ℤ bridge `rational_square_is_perfect` (a rational square is an
    integer perfect square).  GAP: neither gives a DECISION PROCEDURE at the ℚ / discriminant level — the
    actual atlas master valve `∃r:ℚ, r²=Δ` (`disc_is_square`, DimensionThreeAxes (removed on 2027-01-01)) was left UNDECIDED.  This
    lifts H29's nat-decider to the ℚ-discriminant valve via GeneralSqrt's bridge, and reads it as H1's
    constructive half made a theorem.

    THE CONSTRUCTION.  ElementZ D := ∃r:ℚ, r² = D (D:ℤ).  For D≥0, reduce to the nat perfect-square test
    (SortDecidable.decide_sqrt on Z.to_nat D): forward gives the rational witness inject_Z(√), backward
    uses GeneralSqrt.rational_square_is_perfect (a ℚ-square forces an integer square, contradicting the nat
    decider's "no").  For D<0, a ℚ-square would force D=m²≥0 (same bridge), impossible.  So the sort is a
    total sumbool, 0 axioms; the LEM-instance follows 0-axiom.

    ============ E/R/R разбор ============
      Elements : дискриминант D:ℤ (Δ=tr²−4det матрицы 2×2); предикат ElementZ D := ∃r:ℚ, r²=D.
      Roles    : ElementZ = роль x²=D реализуется рациональным свидетелем (Element, терминирует); role_limit =
                 роль не реализуется над ℚ (пустой предикат, нетерминирующий √D); сорт = D ↦ роль.
      Rules    : decide_elementZ — сорт вычислим (Nat.sqrt ⊕ мост ℚ↔ℤ), тотальный, 0-акс ⟹ LEM-инстанс
                 ElementZ∨role_limit — ТЕОРЕМА (0-акс), дихотомия исключающая/исчерпывающая.
      ДИАГНОСТИКА (P4): на классе целых дискриминантов вопрос «есть ли у D рациональный квадратный корень» задан
      о конечном данном и решается (decide_elementZ, 0-акс): здесь экземпляр LEM ДОКАЗУЕМ. Граница финитизации и
      граница конструктивности — ДВЕ линии (глава «Граница финитизации»): цена входит, когда тот же вопрос задают
      о ВСЯКОМ процессе сразу (QuestionsAboutANumber.v). ЧЕСТНО: квадратично-дискриминантный класс; НЕ общий сорт (halting),
      НЕ «role-limit требует РОВНО classic» (аксиом-бюджет/мета), НЕ степень>2 (H8-фронтир). Уровень: `синтез`.

    STATUS: 9 Qed, 0 Admitted, 0 axioms  (builds on foundation.SortDecidable + stdlib.GeneralSqrt)
    Author: Horsocrates (experiment) | Date: June 2026
*)

From Stdlib Require Import ZArith Lia QArith.
From ToS Require Import foundation.SortDecidable.
From ToS Require Import stdlib.GeneralSqrt.

Open Scope Z_scope.

(* ===================================================================== *)
(*  The Element / role-limit predicate on integer discriminants            *)
(* ===================================================================== *)

(** ElementZ D: the role x² = D is realized by a RATIONAL witness (Element, terminating).  For a 2×2
    integer matrix this is exactly "Δ = D is a perfect square" = "there is a rational eigenvalue". *)
Definition ElementZ (D : Z) : Prop := exists r : Q, (r * r == inject_Z D)%Q.

(** role_limit D: the role is NOT realized over ℚ (an empty predicate — the non-terminating √D). *)
Definition role_limit (D : Z) : Prop := ~ ElementZ D.

(* ===================================================================== *)
(*  ★★★ THE DECISION PROCEDURE: the sort is a constructive total decider   *)
(* ===================================================================== *)

(** ★★★ The Element/role-limit sort is a CONSTRUCTIVE TOTAL DECISION PROCEDURE over ℚ: for every integer
    discriminant D it returns a PROOF of which side of the finitization boundary D lies on — 0 axioms, no
    excluded middle.  (Lifts SortDecidable's nat-decider to the ℚ-discriminant valve via GeneralSqrt.) *)
Lemma decide_elementZ : forall D : Z, {ElementZ D} + {~ ElementZ D}.
Proof.
  intro D. destruct (Z_le_dec 0 D) as [Hpos | Hneg].
  - (* D >= 0: reduce to the nat perfect-square test (SortDecidable.decide_sqrt) *)
    destruct (decide_sqrt (Z.to_nat D)) as [Hsq | Hnsq].
    + (* perfect square: exhibit the rational witness inject_Z (Z.of_nat r) *)
      left. destruct Hsq as [r Hr]. exists (inject_Z (Z.of_nat r)).
      rewrite <- inject_Z_mult.
      assert (E : (Z.of_nat r * Z.of_nat r)%Z = D).
      { rewrite <- Nat2Z.inj_mul, Hr. apply Z2Nat.id. exact Hpos. }
      rewrite E. reflexivity.
    + (* not a perfect square: a ℚ-square would force an integer square (GeneralSqrt) — contradiction *)
      right. intros [q Hq].
      destruct (rational_square_is_perfect q D Hq) as [m Hm].
      apply Hnsq. exists (Z.to_nat (Z.abs m)).
      rewrite <- Z2Nat.inj_mul by apply Z.abs_nonneg.
      f_equal. rewrite <- Z.abs_mul, Z.abs_eq by nia. symmetry. exact Hm.
  - (* D < 0: a ℚ-square would force D = m² >= 0, impossible *)
    right. intros [q Hq].
    destruct (rational_square_is_perfect q D Hq) as [m Hm].
    assert (Hsq : (0 <= m * m)%Z) by nia. lia.
Qed.

(* ===================================================================== *)
(*  H1's CONSTRUCTIVE HALF, as a theorem: the LEM-instance is 0-axiom      *)
(* ===================================================================== *)

(** ★★ The excluded middle FOR THIS predicate is a THEOREM (0-axiom), not an axiom: every discriminant is
    Element OR role-limit, proved constructively via the decider.  This IS H1's "Element side = constructive
    side", localized — at the completed continuum the corresponding LEM-instance instead needs `classic`. *)
Lemma element_or_rolelimit : forall D : Z, ElementZ D \/ role_limit D.
Proof. intro D. destruct (decide_elementZ D) as [H | H]; [ left | right ]; exact H. Qed.

(** The two sides exclude each other by definition: role_limit D is ~ ElementZ D. *)
Lemma not_both : forall D : Z, ~ (ElementZ D /\ role_limit D).
Proof. intros D [HE HR]. apply HR. exact HE. Qed.

(* ===================================================================== *)
(*  Concrete: the atlas master-valve discriminants, now sorted by theorem  *)
(* ===================================================================== *)

(** Element: the integer 3-4-5 boost [[5,3],[3,5]] has Δ = tr²−4det = 100−64 = 36 = 6² — rational
    eigenvalues 8, 2.  ∃r:ℚ, r²=36 (r=6). *)
Lemma element_36 : ElementZ 36.
Proof. unfold ElementZ. exists (inject_Z 6). rewrite <- inject_Z_mult. reflexivity. Qed.

(** role-limit: the Fibonacci matrix [[1,1],[1,0]] has Δ = 1+4 = 5 — √5 (golden), no rational eigenvalue. *)
Lemma rolelimit_5 : role_limit 5.
Proof.
  unfold role_limit, ElementZ. apply not_perfect_square_irrational.
  intros m. apply (not_square_strict m 2 5); lia.
Qed.

(** role-limit: the Pell matrix [[3,4],[2,3]] has Δ = 36−4 = 32 — √32 = 4√2. *)
Lemma rolelimit_32 : role_limit 32.
Proof.
  unfold role_limit, ElementZ. apply not_perfect_square_irrational.
  intros m. apply (not_square_strict m 5 32); lia.
Qed.

(** role-limit: the order-6 elliptic matrix [[1,−1],[1,0]] has Δ = 1−4 = −3 < 0 — no real, a fortiori no
    rational, eigenvalue (the compact / internal side, DimensionTwoAxes (removed on 2027-01-01)). *)
Lemma rolelimit_neg3 : role_limit (-3).
Proof.
  unfold role_limit, ElementZ. intros [q Hq].
  destruct (rational_square_is_perfect q (-3) Hq) as [m Hm]. nia.
Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** H1's constructive half, made a theorem on the quadratic-discriminant class:
      (decidable)  the Element/role-limit sort is a constructive total decider (decide_elementZ);
      (LEM = thm)  hence `ElementZ D ∨ role_limit D` is a THEOREM, 0-axiom — H1's "Element = constructive";
      (exclusive)  the two sides exclude each other by definition (role_limit D is ~ ElementZ D);
      (Element)    Δ=36 (3-4-5 boost) has a rational root — Element;
      (role-limit) Δ=5 (√5), Δ=32 (√2 Pell), Δ=−3 (order-6) have none — role-limit.
    What the formula holds: on this class the sort is DECIDED, with no axiom — the LEM-instance is
    provable (no `classic`) and both sides are proved constructively here; the general sort is
    undecidable (halting), the "role-limit needs exactly classic" direction is the axiom-budget meta (not
    internalized), and degree > 2 remains observation (the H8 frontier). *)
Theorem H1_constructive_half_is_theorem :
  (forall D : Z, ElementZ D \/ role_limit D)
  /\ (forall D : Z, ~ (ElementZ D /\ role_limit D))
  /\ ElementZ 36
  /\ role_limit 5
  /\ role_limit 32
  /\ role_limit (-3).
Proof.
  split. exact element_or_rolelimit.
  split. exact not_both.
  split. exact element_36.
  split. exact rolelimit_5.
  split. exact rolelimit_32.
  exact rolelimit_neg3.
Qed.

(* ===================================================================== *)
(*  What the predicate is: D is the square of an integer                   *)
(* ===================================================================== *)

(** ElementZ D holds exactly when D is the square of an INTEGER: a rational square root of an integer
    is itself an integer (GeneralSqrt.rational_square_is_perfect).  The sort decided above is therefore
    the sort "perfect square / not a perfect square" on Z. *)
Lemma ElementZ_iff_integer_square : forall D : Z, ElementZ D <-> exists m : Z, m * m = D.
Proof.
  intro D. split.
  - intros [q Hq]. destruct (rational_square_is_perfect q D Hq) as [m Hm].
    exists m. symmetry. exact Hm.
  - intros [m Hm]. exists (inject_Z m). rewrite <- inject_Z_mult. rewrite Hm. reflexivity.
Qed.

Print Assumptions ElementZ_iff_integer_square.

(* ========================================================================= *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD (audit, 08.12.2026)    *)
(*                                                                           *)
(*  1. The statement of content is decide_elementZ: for every integer D the  *)
(*     question whether D is the square of a rational number is decided,     *)
(*     with no axiom. It stands on decide_sqrt (SortDecidable.v) and         *)
(*     rational_square_is_perfect (GeneralSqrt.v). element_or_rolelimit is   *)
(*     its propositional form.                                               *)
(*  2. On this class both sides are proved constructively: element_36,       *)
(*     rolelimit_5, rolelimit_32 and rolelimit_neg3 use no axiom. So the     *)
(*     formulas say: here the sort is decidable. The place where excluded    *)
(*     middle becomes an axiom is not stated by any formula of this file;    *)
(*     that part of H1 stands in the comments, and the header marks its      *)
(*     limits (not the general sort, not the exact price of the role-limit   *)
(*     side, not degree above 2).                                            *)
(*  3. not_both has the form ~ (A /\ ~ A): role_limit D is defined as ~      *)
(*     ElementZ D.                                                           *)
(*  4. The comments to the examples name 2x2 matrices; the lemmas are about  *)
(*     the numbers 36, 5, 32 and -3. The discriminant of a matrix enters     *)
(*     the formulas in H1ConstructivityComputable.v (mdiscZ, sort_matrix).   *)
(*     ElementZ_iff_integer_square says what the predicate is: D is the      *)
(*     square of an integer.                                                 *)
(*                                                                           *)
(*  PRICE: all 9 statements are closed (no axioms).                          *)
(* ========================================================================= *)
