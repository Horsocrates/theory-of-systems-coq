(** * LevelStructure.v — three counts of components at D = 4; the level of U(1) is a definition
    Elements: GeometricLevel, DOF_at_level, U1_level
    Roles:    U1_level := Level0_Pointwise (a definition; the reading: U(1)_Y acts pointwise)
    Rules:    n_ambient = 10 is the value of D(D+1)/2 at the written-in D = 4 and level 0
    STATUS:   7 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author:   Horsocrates | Date: March 2026
*)

From Stdlib Require Import Lia PeanoNat.

Inductive GeometricLevel :=
  | Level0_Pointwise
  | Level1_FirstDeriv
  | Level2_SecondDeriv.

Definition DOF_at_level (D : nat) (l : GeometricLevel) : nat :=
  match l with
  | Level0_Pointwise  => (D * (D + 1) / 2)%nat
  | Level1_FirstDeriv  => (D * D * (D + 1) / 2)%nat
  | Level2_SecondDeriv => (D * D * (D * D - 1) / 12)%nat
  end.

Definition U1_level : GeometricLevel := Level0_Pointwise.
Definition n_ambient : nat := DOF_at_level 4 U1_level.

Lemma level0_D4 : DOF_at_level 4 Level0_Pointwise = 10%nat.
Proof. reflexivity. Qed.

Lemma level2_D4 : DOF_at_level 4 Level2_SecondDeriv = 20%nat.
Proof. reflexivity. Qed.

Lemma U1_is_level0 : U1_level = Level0_Pointwise.
Proof. reflexivity. Qed.

Lemma n_ambient_is_10 : n_ambient = 10%nat.
Proof. reflexivity. Qed.

Theorem level_structure_synthesis :
  DOF_at_level 4 Level0_Pointwise = 10%nat /\
  DOF_at_level 4 Level2_SecondDeriv = 20%nat /\
  n_ambient = 10%nat.
Proof.
  split; [exact level0_D4 |
  split; [exact level2_D4 |
  exact n_ambient_is_10]].
Qed.

(** * What the number 10 stands on *)

(** (December 2026.)  At level 0 the count is 10 at D = 4 and only there. *)
Theorem ten_at_level0_iff_D_is_4 : forall D : nat,
  DOF_at_level D Level0_Pointwise = 10%nat <-> D = 4%nat.
Proof.
  intro D. unfold DOF_at_level. split.
  - intro H.
    destruct D as [| [| [| [| [| D]]]]];
      [ cbv in H; discriminate H | cbv in H; discriminate H
      | cbv in H; discriminate H | cbv in H; discriminate H
      | reflexivity | ].
    exfalso.
    assert (H15 :
      (15 <= S (S (S (S (S D)))) * (S (S (S (S (S D)))) + 1) / 2)%nat)
      by (apply Nat.div_le_lower_bound; lia).
    lia.
  - intro E. subst D. reflexivity.
Qed.

(** The middle level at D = 4: with another level the number is 40 or 20. *)
Lemma level1_D4 : DOF_at_level 4 Level1_FirstDeriv = 40%nat.
Proof. reflexivity. Qed.

(** * Closing note: what the formulas of this file hold *)

(** (Audit of foundation, second reading, step 41, December 2026.)
    1. DOF_at_level D l: three written-in formulas -- D(D+1)/2,
       D^2(D+1)/2, D^2(D^2-1)/12 (the counts of components of a symmetric
       tensor, of its first derivatives, of the Riemann tensor).
    2. U1_level := Level0_Pointwise is a definition; U1_is_level0 unfolds
       it.  That a local symmetry acts at level 0 is the reading.
    3. n_ambient = 10 is the value of the first formula at the written-in
       D = 4.
       At level 0 the count is 10 exactly at D = 4
       (ten_at_level0_iff_D_is_4); at the other levels the number at
       D = 4 is 40 and 20 (level1_D4, level2_D4).
    4. Which count is taken is not derived: three ranks -- 6, 10, 20 --
       are compared in MetricDOFJustification.v (rank_underdetermined),
       and the choice is made by data (only_symmetric_in_window).
    5. The levels of this file are orders of derivative.  They are not the
       levels of GaugeLevelSeparation.v: there the reading puts U(1) at
       Level2, here U1_level := Level0_Pointwise.  Two tables under one
       word.
    6. L5 is in no formula of this file.
    PRICE: all 7 statements are closed under the global context. *)
