(** * GaugePositReduction.v — closing weakness #1 for the SM gauge group: reduce the "partially
      interpretive" sprawl to a SMALL NAMED posit floor, and PROVE the missing uniqueness.

    The Part-C audit found: NestedDistinction.v derives [2,3,1] but the steps "L1 ⟹ depth-2 can't
    repeat the binary" and "L4 ⟹ take the minimum" live in COMMENTS, not Coq; `sm_satisfies_
    constraints` only CHECKS that [2,3,1] satisfies constraints built for it; and the header's claim
    that "[2,3,1] is the ONLY assignment" is NOT proved.  So the headline "SM gauge group from
    distinction" rides on a sprawl of partially-interpretive constraints.

    This file CLOSES that in the only honest sense (per JustificationRegress.grounded_needs_posit,
    zero-posit grounding is impossible — closing ≠ zeroing):
      (1) the interpretive steps are made EXPLICIT NAMED PRINCIPLES over nat (four definitions):
            primary_binary       (the primary distinction has 2 sides — a count; here a premise)
            no_repeat_binary     (a posit about counts: the role-count is not 2; L1 is not in it)
            L4_minimal_level1    (the reading of L4: take the MINIMUM role-count satisfying them)
            reflexive_terminal   (the terminal level is reflexive = 1 role = U(1) phase)
      (2) depth-2 = 3 becomes a THEOREM (`min_level1_is_3`), not a comment;
      (3) ★ UNIQUENESS is PROVED (`gauge_unique`): ANY f satisfying the named principles has
          decomposition exactly [2;3;1] — closing the pure-math gap (no new posit);
      (4) a justification tree is written by hand and its leaves are counted (`gauge_three_posits`):
          3 leaves — the conditions called posits here (mirroring weinberg_chain_three_posits).

    Net: [2,3,1] is the UNIQUE decomposition under the three named premises of gauge_unique; each
    is needed (the end of the file).  The first and the third number are premises word for word;
    the middle one is derived.  «Posit reduction atlas»: analogue of 68 role-limits → 5 engines.

    Elements: the named principles; the unique decomposition [2;3;1]; the counted posit tree
    Roles:    the named premises = the explicit floor for the role counts [2,3,1]; uniqueness = the
              closed pure-math gap
    Rules:    [2,3,1] is unique GIVEN {primary_binary, no-repeat (a posit), the least, reflexive};
              the hand-written tree of posits has 3 leaves; each premise of gauge_unique is needed

    ============ E/R/R разбор ============
      Rules (L5): закон закрытия — назвать no-rep/наименьшее/reflexive явными принципами; [2,3,1]
                  при них ЕДИНСТВЕННО; у дерева постулатов, набранного вручную, три листа.
      Roles (L4): три названных принципа = явный пол СМ-группы; теорема единственности = закрытый
                  чисто-математический пробел.
      Elements  : формализованные принципы; `gauge_unique`; счёт `n_posits = 3`.
    ДИАГНОСТИКА (P4): закрытие ≠ обнуление (`grounded_needs_posit`); сводим сыпь к названному полу +
    доказываем редуцируемую математику (единственность). Атлас постулатов = атлас role-limits для
    обоснований. Дно — названные посылки gauge_unique (итоговая заметка); файл замкнут, без аксиом.

    STATUS: 12 Qed, 0 Admitted, 0 axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import Arith Lia List.
Import ListNotations.

(* ===================================================================== *)
(*  The interpretive steps, made EXPLICIT NAMED PRINCIPLES (four)           *)
(* ===================================================================== *)

(** A nested distinction's role-counts, read at each depth (here depths 0,1,2). *)
Definition decomp3 (f : nat -> nat) : list nat := [f 0; f 1; f 2].

(** A genuine distinction needs >= 2 roles (two sides). *)
Definition genuine_distinction (m : nat) : Prop := 2 <= m.

(** No repetition (a posit about counts; L1 is not in the formula): the role-count is not 2. *)
Definition no_repeat_binary (m : nat) : Prop := m <> 2.

(** primary_binary: depth-0 is the primary binary distinction (exactly 2: two sides; a premise). *)
Definition primary_binary (f : nat -> nat) : Prop := f 0 = 2.

(** The least (the reading of L4): n is minimal w.r.t. P iff it satisfies P and is <= all that do. *)
Definition is_minimal (n : nat) (P : nat -> Prop) : Prop :=
  P n /\ (forall m, P m -> n <= m).

(** The least at depth 1: the role-count is the MINIMUM that is a genuine distinction AND is not
    the count 2.  (This is the "take the minimum" step, now a precise principle.) *)
Definition L4_minimal_level1 (f : nat -> nat) : Prop :=
  is_minimal (f 1) (fun m => genuine_distinction m /\ no_repeat_binary m).

(** The terminal level is reflexive self-distinction = 1 role (U(1) phase). *)
Definition reflexive_terminal (f : nat -> nat) : Prop := f 2 = 1.

(* ===================================================================== *)
(*  depth-2 = 3 is now a THEOREM (was a comment)                           *)
(* ===================================================================== *)

(** ★ The minimum genuine distinction that does not repeat the count 2 is 3 (SU(3): by a posit).
    This is the step «no repeat ⟹ depth-2 ≥ 3, the least ⟹ exactly 3», mechanically proved. *)
Lemma min_level1_is_3 (f : nat -> nat) :
  L4_minimal_level1 f -> f 1 = 3.
Proof.
  intros H. unfold L4_minimal_level1, is_minimal in H. destruct H as [HP Hmin].
  destruct HP as [Hge Hne].
  unfold genuine_distinction in Hge. unfold no_repeat_binary in Hne.
  assert (H3 : f 1 <= 3).
  { apply Hmin. split; [ unfold genuine_distinction; lia | unfold no_repeat_binary; lia ]. }
  lia.
Qed.

(* ===================================================================== *)
(*  ★ UNIQUENESS — the missing theorem (closes the pure-math gap)          *)
(* ===================================================================== *)

(** ★ ANY role-assignment satisfying the four named principles has decomposition EXACTLY [2;3;1].
    This is what `sm_satisfies_constraints` only CHECKED for the hand-built [2,3,1]; here it is
    PROVED for an arbitrary f — the list is UNIQUE GIVEN the premises, not merely consistent. *)
Theorem gauge_unique (f : nat -> nat) :
  primary_binary f -> L4_minimal_level1 f -> reflexive_terminal f ->
  decomp3 f = [2; 3; 1].
Proof.
  intros H0 H1 H2.
  unfold primary_binary in H0. unfold reflexive_terminal in H2. unfold decomp3.
  rewrite H0. rewrite (min_level1_is_3 f H1). rewrite H2. reflexivity.
Qed.

(* ===================================================================== *)
(*  The SM witness satisfies the principles -> its decomposition is forced  *)
(* ===================================================================== *)

Definition sm_f (d : nat) : nat := match d with 0 => 2 | 1 => 3 | _ => 1 end.

Lemma sm_primary : primary_binary sm_f.
Proof. reflexivity. Qed.

Lemma sm_reflexive : reflexive_terminal sm_f.
Proof. reflexivity. Qed.

Lemma sm_L4 : L4_minimal_level1 sm_f.
Proof.
  unfold L4_minimal_level1, is_minimal. split.
  - simpl. split; [ unfold genuine_distinction; lia | unfold no_repeat_binary; lia ].
  - intros m H. destruct H as [Hg Hn].
    unfold genuine_distinction in Hg. unfold no_repeat_binary in Hn. simpl. lia.
Qed.

(** The decomposition of sm_f is [2;3;1] via uniqueness; also by computation (numbers are in sm_f). *)
Corollary sm_decomp_forced : decomp3 sm_f = [2; 3; 1].
Proof. apply gauge_unique; [ exact sm_primary | exact sm_L4 | exact sm_reflexive ]. Qed.

(** Generator count: SU(n) has n²−1 generators, U(1) (1 role) has 1.  [2,3,1] -> 3+8+1 = 12. *)
Definition gens (roles : nat) : nat :=
  match roles with 1 => 1 | _ => roles * roles - 1 end.

Lemma sm_total_generators :
  gens (sm_f 0) + gens (sm_f 1) + gens (sm_f 2) = 12.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  The posit FLOOR, counted (replicated Just model, cites JustificationRegress) *)
(* ===================================================================== *)

(* Replicated from stdlib/JustificationRegress.v (Just/grounded/n_posits) to stay self-contained. *)
Inductive Just : Type := Posit | FromNothing | Derived (l r : Just).

Fixpoint grounded (j : Just) : Prop :=
  match j with Posit => True | FromNothing => False | Derived l r => grounded l /\ grounded r end.

Fixpoint n_posits (j : Just) : nat :=
  match j with Posit => 1 | FromNothing => 0 | Derived l r => n_posits l + n_posits r end.

Definition L1_posit   : Just := Posit.   (* no repetition of the count 2: a posit about counts *)
Definition L4_posit   : Just := Posit.   (* the least is taken (the reading of L4) *)
Definition refl_posit : Just := Posit.   (* reflexive terminal *)

(** A justification tree written by hand: leaves {no-repeat, the least} and {reflexive}. *)
Definition gauge_just : Just := Derived (Derived L1_posit L4_posit) refl_posit.

Lemma gauge_grounded : grounded gauge_just.
Proof. exact (conj (conj I I) I). Qed.

(** The tree has EXACTLY 3 leaves — the three conditions this file calls posits.  It is not tied
    to the premises of gauge_unique by a formula (see each_premise_of_gauge_unique_is_needed). *)
Lemma gauge_three_posits : n_posits gauge_just = 3.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  Capstone: weakness #1 closed for the gauge group (reduced to a named floor) *)
(* ===================================================================== *)

(** The posit reduction for the SM gauge group:
      (uniqueness)  any f obeying the named principles decomposes uniquely as [2;3;1];
      (depth-2)     the minimum non-repeating genuine distinction is 3 (theorem, was a comment);
      (witness)     the assignment sm_f has [2;3;1], giving the count 12;
      (floor)       the hand-written tree of its justification has 3 leaves.
    [2,3,1] is unique GIVEN a small set of NAMED premises — they are not hidden in comments. *)
Theorem gauge_posit_reduction :
  (forall f, primary_binary f -> L4_minimal_level1 f -> reflexive_terminal f -> decomp3 f = [2;3;1])
  /\ (forall f, L4_minimal_level1 f -> f 1 = 3)
  /\ decomp3 sm_f = [2;3;1]
  /\ (gens (sm_f 0) + gens (sm_f 1) + gens (sm_f 2) = 12)
  /\ (grounded gauge_just /\ n_posits gauge_just = 3).
Proof.
  split; [ exact gauge_unique | ].
  split; [ exact min_level1_is_3 | ].
  split; [ exact sm_decomp_forced | ].
  split; [ exact sm_total_generators | ].
  split; [ exact gauge_grounded | exact gauge_three_posits ].
Qed.

(* ===================================================================== *)
(*  WHAT THE COUNT OF PREMISES STANDS ON                                 *)
(* ===================================================================== *)

(** (December 2026.)  Each of the three premises of gauge_unique is needed:
    without it another decomposition passes the other two. *)
Theorem each_premise_of_gauge_unique_is_needed :
  (exists f, L4_minimal_level1 f /\ reflexive_terminal f /\ decomp3 f <> [2; 3; 1]) /\
  (exists f, primary_binary f /\ reflexive_terminal f /\ decomp3 f <> [2; 3; 1]) /\
  (exists f, primary_binary f /\ L4_minimal_level1 f /\ decomp3 f <> [2; 3; 1]).
Proof.
  split; [ | split ].
  - exists (fun d => match d with 0 => 5 | 1 => 3 | _ => 1 end).
    split; [ exact sm_L4 | split; [ reflexivity | ] ].
    intro H. vm_compute in H. discriminate H.
  - exists (fun d => match d with 0 => 2 | 1 => 4 | _ => 1 end).
    split; [ reflexivity | split; [ reflexivity | ] ].
    intro H. vm_compute in H. discriminate H.
  - exists (fun d => match d with 0 => 2 | 1 => 3 | _ => 5 end).
    split; [ reflexivity | split; [ exact sm_L4 | ] ].
    intro H. vm_compute in H. discriminate H.
Qed.

(** Inside the middle premise both conditions are needed for the number 3:
    without no_repeat_binary the least genuine distinction is 2; without
    genuine_distinction the least count other than 2 is 0. *)
Theorem the_middle_three_needs_both_conditions :
  is_minimal 2 genuine_distinction /\ is_minimal 0 no_repeat_binary.
Proof.
  unfold is_minimal, genuine_distinction, no_repeat_binary.
  split; split; try lia; intros m H; lia.
Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, step 38, December 2026.)
    1. gauge_unique: under three premises the list is [2;3;1].  The first
       and the third number are the premises primary_binary and
       reflexive_terminal word for word; the middle number is derived
       (min_level1_is_3).
       Each premise is needed (each_premise_of_gauge_unique_is_needed).
    2. The middle premise L4_minimal_level1 holds three conditions: at
       least two roles; not the count 2; the least such.
       Both of the first two are needed for the number 3: without «not
       the count 2» the least is 2
       (the_middle_three_needs_both_conditions).
       «Not the count 2» is a posit about role counts; the law L1 is not
       in the formula.  By the two variants of a new distinction
       (NestedDistinction.v, the end) two levels may both have two sides.
    3. gauge_just is a tree written by hand, and gauge_three_posits counts
       its leaves -- the three conditions this file calls posits (no
       repetition, the least, the reflexive level).  gauge_grounded is a
       conjunction of three True.  The tree is not tied to the premises of
       gauge_unique by a formula: primary_binary and genuine_distinction
       are not among its leaves.
    4. Outside this file: the premise «exactly three levels» (decomp3
       reads three numbers; for the record of NestedDistinction.v see
       four_premises_give_231 and depth_three_premise_is_needed in
       GaugeFromDistinctionSynthesis.v) and the map N roles -> SU(N)
       (gens is the count n*n - 1 with the separate value 1 at n = 1).
    5. sm_decomp_forced also holds by computation: the numbers are written
       into sm_f.
    PRICE: all 12 statements are closed under the global context; the
    file imports the standard library only. *)
