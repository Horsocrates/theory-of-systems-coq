(** * NestedDistinction.v — role counts [2,3,1] of a nested distinction; the map to SU(N) is a posit
    Elements: NestedDistinction, depth, roles_at, decomposition
    Roles:    depth 1 = binary, depth 2 = ternary, depth 3 = reflexive; SU(2), SU(3), U(1): by posit
    Rules:    sm_distinction passes three constraints, and so does [2,4,1]; gauge_generators n = n*n - 1
    Status:   Foundation File 10 of 14
    STATUS: 22 Qed, 0 Admitted, 0 new axioms; what the formulas hold: the closing note at the end
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import PeanoNat.

From ToS Require Import foundation.Distinction.
From ToS Require Import foundation.ERRFromDistinction.
From ToS Require Import foundation.LawsFromDistinction.

Local Close Scope Q_scope.

(** SM GAUGE GROUP FROM NESTED DISTINCTION — honest grounding status (L4 + JustificationRegress.v)

  Primary distinction: A | ¬A → 2 sides → 2 Roles → (posited) SU(2).
  WHY SU(3)? WHY U(1)? WHY [3,2,1]?  This file CONSISTENCY-checks [2,3,1] against three
  constraints (sm_satisfies_constraints); it does NOT uniquely force it.

  Level 1: A|¬A = 2 — two sides of a distinction; in the code: the constraint depth1_is_binary.
  Level 2: ≥2 roles and a count other than that of level 1 (a posit) ⟺ ≥3 — a LOWER BOUND only;
           "exactly 3 (minimal)" is a POSIT (L4-as-take-the-least; why not 4?).
  Level 3: self-distinction N=1 (reflexive) — POSIT (interpretive).
  Termination at depth 3 (why not 4?) — POSIT.  N roles → SU(N) (gauge_generators n = n²−1,
           with U(1) SPECIAL-CASED to 1 since n²−1 = 0 at n=1, so the pattern breaks) — the
           central physics POSIT, not derived.

  ⚠ NON-UNIQUENESS (constraints_do_not_force_231 below): [2,4,1] satisfies ALL THREE formalized
  constraints too, yet ≠ [2,3,1].  So "[2,3,1] is the ONLY assignment" is an OVERCLAIM — the
  formalized constraints do NOT pin depth-2 to exactly 3; only the unformalized minimality posit
  does.  sm_satisfies_constraints proves CONSISTENCY ([2,3,1] fits), NOT a derivation.

  By L4 these inputs are POSITS (self-grounding), not free choices; by JustificationRegress every
  grounded claim needs ≥1 posit while "derived from nothing" is the role-limit.  Honest status:
  [2,3,1] rests on a COUNTED posit set (minimality + reflexivity + termination + role→SU(N) +
  U(1)-special-case) atop two constraints (binary depth-1, no-repeat depth-2 ≥ 3).  Count them;
  do not brand the consistency check as a unique derivation.

  ============ E/R/R разбор ============
    Elements : счёты ролей [2,3,1]; предикаты-ограничения; карта n ↦ n²−1.
    Roles    : depth1=2 и ≥3 — ограничения (≥3: постулат, не L1); =3 / refl / терминация / n→SU(N) — ПОСТУЛАТЫ.
    Rules    : ограничения ДОПУСКАЮТ [2,4,1] (constraints_do_not_force_231) ⟹ не форсируют [2,3,1].
    ДИАГНОСТИКА (P4+L4): «★ выведено / ЕДИНСТВЕННОЕ ★» ложно; sm_satisfies_constraints = СОГЛАСОВАННОСТЬ,
    не вывод. Честно: [2,3,1] = счётный набор постулатов поверх 2 ограничений; ≥1 постулат нужен (JR),
    «из ничего» — role-limit. Уровень: `новое-обрамление` (честный счёт постулатов SM-карты). *)

(* ================================================================== *)
(*  ITERATED DISTINCTION                                               *)
(* ================================================================== *)

(** A distinction can be NESTED: distinguish within the distinguished *)
Record NestedDistinction := mkND {
  nd_depth : nat;                     (** how many levels *)
  nd_roles_at : nat -> nat;           (** roles at each level *)
}.

(** Primary distinction: depth 1, 2 roles *)
Definition primary_nd : NestedDistinction := mkND 1 (fun _ => 2).

Lemma primary_roles : nd_roles_at primary_nd 0 = 2%nat.
Proof. reflexivity. Qed.

(** ★ DECOMPOSITION: list of roles at each depth *)
Definition nd_decomposition (nd : NestedDistinction) : list nat :=
  map (nd_roles_at nd) (seq 0 (nd_depth nd)).

(** Total roles = sum of decomposition *)
Definition nd_total_roles (nd : NestedDistinction) : nat :=
  fold_left Nat.add (nd_decomposition nd) 0.

(** Primary: decomposition = [2], total = 2 *)
Lemma primary_decomp : nd_decomposition primary_nd = [2]%nat.
Proof. reflexivity. Qed.

Lemma primary_total : nd_total_roles primary_nd = 2%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  WHY [3, 2, 1]                                                      *)
(* ================================================================== *)

(** ★ CONSTRAINT 1: Depth 1 must be 2 (primary binary distinction) *)
(** The reading: a distinction has two sides; no lemma is called -- the constraint is a definition *)
(** Primary = EXACTLY 2 (A and ¬A, nothing else) *)
Definition depth1_is_binary (nd : NestedDistinction) : Prop :=
  nd_roles_at nd 0 = 2%nat.

(** ★ CONSTRAINT 2: Depth 2 must be >= 3 (no repetition) *)
(** Posit of this file: the role count of depth 2 is not that of depth 1 (L1 is not in the formulas) *)
(** Note: a distinction inside the already distinguished opens a NEW level (see the end) *)
(** Therefore: depth 2 >= 3 -- the bound is in the definition (depth2_no_repeat_is_two_premises) *)
(** The reading of L4: take the MINIMUM >= 3, so exactly 3 -- a posit; it is not in the definition *)
Definition depth2_no_repeat (nd : NestedDistinction) : Prop :=
  (1 < nd_depth nd)%nat -> (3 <= nd_roles_at nd 1)%nat.

(** ★ CONSTRAINT 3: Depth 3 = 1 (reflexive self-distinction) *)
(** At depth 3: element already fully identified *)
(** Self-distinction: distinguish from oneself = 1 role = U(1) phase *)
(** L4: no reason for more (element already identified) *)
Definition depth3_is_reflexive (nd : NestedDistinction) : Prop :=
  (2 < nd_depth nd)%nat -> nd_roles_at nd 2 = 1%nat.

(** ★ THE STANDARD MODEL DISTINCTION *)
Definition sm_distinction : NestedDistinction := mkND 3
  (fun d => match d with 0 => 2 | 1 => 3 | _ => 1 end).

Lemma sm_depth : nd_depth sm_distinction = 3%nat.
Proof. reflexivity. Qed.

Lemma sm_depth1 : nd_roles_at sm_distinction 0 = 2%nat.
Proof. reflexivity. Qed.

Lemma sm_depth2 : nd_roles_at sm_distinction 1 = 3%nat.
Proof. reflexivity. Qed.

Lemma sm_depth3 : nd_roles_at sm_distinction 2 = 1%nat.
Proof. reflexivity. Qed.

Lemma sm_decomp_is_231 :
  nd_decomposition sm_distinction = [2; 3; 1]%nat.
Proof. reflexivity. Qed.

(** Total roles = 6 *)
Lemma sm_total : nd_total_roles sm_distinction = 6%nat.
Proof. reflexivity. Qed.

(** SM satisfies all three constraints *)
Theorem sm_satisfies_constraints :
  depth1_is_binary sm_distinction /\
  depth2_no_repeat sm_distinction /\
  depth3_is_reflexive sm_distinction.
Proof.
  split; [|split].
  - unfold depth1_is_binary. reflexivity.
  - unfold depth2_no_repeat. intros _. simpl. lia.
  - unfold depth3_is_reflexive. intros _. reflexivity.
Qed.

(* ================================================================== *)
(*  NON-UNIQUENESS — the formalized constraints do NOT force [2,3,1]    *)
(* ================================================================== *)

(** An alternative nesting [2,4,1]: depth-2 carries 4 roles instead of 3. *)
Definition alt_distinction : NestedDistinction := mkND 3
  (fun d => match d with 0 => 2 | 1 => 4 | _ => 1 end).

(** ★ [2,4,1] satisfies ALL THREE constraints, yet differs from [2,3,1].  So
    sm_satisfies_constraints is a CONSISTENCY check, not a uniqueness proof — the constraints
    (depth-1 = 2, depth-2 ≥ 3, depth-3 = 1) do not pin depth-2 to exactly 3.  "[2,3,1] is the ONLY
    assignment" needs the EXTRA, unformalized minimality posit (L4-as-take-the-least). *)
Theorem constraints_do_not_force_231 :
  (depth1_is_binary alt_distinction /\ depth2_no_repeat alt_distinction
   /\ depth3_is_reflexive alt_distinction)
  /\ nd_decomposition alt_distinction <> nd_decomposition sm_distinction.
Proof.
  split.
  - split; [| split].
    + unfold depth1_is_binary. reflexivity.
    + unfold depth2_no_repeat. intros _. simpl. lia.
    + unfold depth3_is_reflexive. intros _. reflexivity.
  - intro H. vm_compute in H. discriminate H.
Qed.

(* ================================================================== *)
(*  WHY DEPTH = 3                                                      *)
(* ================================================================== *)

(** At depth 3: self-distinction (1 role). Nothing new to distinguish. *)
(** Deeper levels: would need to distinguish WITHIN self-distinction *)
(** But: self-distinction is TERMINAL (1 role = irreducible) *)
(** The reading of L4: no sufficient reason for depth 4 -- a posit; the depth 3 is an inscribed field *)

Definition depth_terminal (nd : NestedDistinction) (d : nat) : Prop :=
  nd_roles_at nd d = 1%nat.

Theorem sm_terminal_at_depth3 : depth_terminal sm_distinction 2.
Proof. unfold depth_terminal. reflexivity. Qed.

(** Beyond depth 3: all roles = 1 -- by the last branch of the hand-written function *)
Theorem sm_beyond_depth3 : forall d,
  (2 <= d)%nat -> nd_roles_at sm_distinction d = 1%nat.
Proof.
  intros d Hd.
  destruct d as [|[|d']]; try lia.
  reflexivity.
Qed.

(* ================================================================== *)
(*  GAUGE GROUP SIZES                                                  *)
(* ================================================================== *)

(** N roles → SU(N) is a posit; in the code: the count N²-1 *)
Definition gauge_generators (n_roles : nat) : nat :=
  (n_roles * n_roles - 1)%nat.

Lemma su3_gen : gauge_generators 3 = 8%nat.
Proof. reflexivity. Qed.

Lemma su2_gen : gauge_generators 2 = 3%nat.
Proof. reflexivity. Qed.

(** U(1): 1 role → special: 1 generator (phase) *)
Definition u1_generators : nat := 1%nat.

(** SM total generators = 8 + 3 + 1 = 12 *)
Lemma sm_generators :
  (gauge_generators 3 + gauge_generators 2 + u1_generators = 12)%nat.
Proof. reflexivity. Qed.

(** Generators from decomposition: levels 2 and 1; for U(1) the separate constant *)
Lemma sm_generators_from_decomp :
  (gauge_generators (nd_roles_at sm_distinction 1)
   + gauge_generators (nd_roles_at sm_distinction 0)
   + u1_generators = 12)%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  SUMMARY                                                            *)
(* ================================================================== *)

Theorem nested_distinction_summary :
  (* Depth 1: binary → SU(2) *)
  nd_roles_at sm_distinction 0 = 2%nat /\
  (* Depth 2: non-repetitive minimum → SU(3) *)
  nd_roles_at sm_distinction 1 = 3%nat /\
  (* Depth 3: reflexive → U(1) *)
  nd_roles_at sm_distinction 2 = 1%nat /\
  (* Total: 6 roles *)
  nd_total_roles sm_distinction = 6%nat /\
  (* Generators: 12 *)
  (gauge_generators 3 + gauge_generators 2 + u1_generators = 12)%nat.
Proof.
  repeat split; reflexivity.
Qed.

Definition nested_distinction_theorem_count := 22%nat.

(* ================================================================== *)
(*  WHAT THE BOUND OF CONSTRAINT 2 STANDS ON                          *)
(* ================================================================== *)

(** (December 2026.)  Given a binary first level and more than one level,
    the constraint depth2_no_repeat is exactly two premises about the second
    level: at least two roles, and not the role count of the first level. *)
Theorem depth2_no_repeat_is_two_premises : forall nd,
  depth1_is_binary nd -> (1 < nd_depth nd)%nat ->
  (depth2_no_repeat nd <->
   ((2 <= nd_roles_at nd 1)%nat /\ nd_roles_at nd 1 <> nd_roles_at nd 0)).
Proof.
  intros nd H0 Hd. unfold depth1_is_binary in H0. unfold depth2_no_repeat.
  rewrite H0. split.
  - intro H. specialize (H Hd). lia.
  - intros [H2 Hne] _. lia.
Qed.

(** The second premise alone does not give the bound: one role at the second
    level does not repeat the binary, and the constraint does not hold. *)
Theorem no_repeat_alone_does_not_give_the_bound :
  exists nd, depth1_is_binary nd /\ (1 < nd_depth nd)%nat /\
    nd_roles_at nd 1 <> nd_roles_at nd 0 /\ ~ depth2_no_repeat nd.
Proof.
  exists (mkND 2 (fun d => match d with 0 => 2 | _ => 1 end)).
  split; [ reflexivity | split; [ simpl; lia | split ] ].
  - simpl. lia.
  - unfold depth2_no_repeat. simpl. intro H.
    assert (Hlt : (1 < 2)%nat) by lia. specialize (H Hlt). lia.
Qed.

(* ================================================================== *)
(*  TWO VARIANTS OF A NEW DISTINCTION: EXAMPLES                       *)
(* ================================================================== *)

(** Слово автора (08.12.2026): «Два варианта нового различения: новое в
    рамках данной системы (различие новой планеты в рамках Солнечной
    Системы) или различие внутри уже различенного (различие внутри атома
    выводит на новый уровень)».  Two small examples on the natural numbers. *)

(** Variant 1: a new distinction within the given system.  A: n = 0.  The
    new one, B: n = 1, lies in not-A.  The same level now has three parts --
    A, B and the rest; nothing is left out, and the rest is not empty. *)
Theorem new_distinction_within_the_system_adds_a_part :
  (forall n : nat, n = 1%nat -> n <> 0%nat) /\
  (forall n : nat, n = 0%nat \/ n = 1%nat \/ (n <> 0%nat /\ n <> 1%nat)) /\
  (2 <> 0 /\ 2 <> 1)%nat.
Proof. split; [ lia | split; [ lia | lia ] ]. Qed.

(** Variant 2: a distinction inside the already distinguished.  A: even.
    Inside A: multiple of four | not.  It is not the first distinction once
    more: the first keeps 0 and 2 together, the second separates them.  Two
    levels, two sides at each. *)
Theorem distinction_inside_the_distinguished_is_new :
  (forall n : nat, (n mod 4 = 0)%nat -> Nat.even n = true) /\
  Nat.even 0 = Nat.even 2 /\
  ((0 mod 4 = 0)%nat /\ (2 mod 4 <> 0)%nat).
Proof.
  split; [ | split; [ reflexivity | split; [ reflexivity | ] ] ].
  - intros n H. apply Nat.even_spec. exists (2 * (n / 4))%nat.
    pose proof (Nat.div_mod_eq n 4) as E. lia.
  - intro H. vm_compute in H. discriminate H.
Qed.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (Audit of foundation, step 37, December 2026.)
    1. The numbers 2, 3, 1 and the depth 3 are written into sm_distinction.
       sm_depth, sm_depth1, sm_depth2, sm_depth3, sm_decomp_is_231, sm_total
       and nested_distinction_summary read them off (reflexivity).
    2. The three constraints are definitions.  depth1_is_binary: the first
       number is 2.  depth2_no_repeat: the second number is at least 3.
       By depth2_no_repeat_is_two_premises this bound is exactly two
       premises -- at least two roles, and not the number of the first
       level; the second premise alone does not give it
       (no_repeat_alone_does_not_give_the_bound).  The second premise is
       a posit about role counts.  By the two variants of a new
       distinction (the section above) a distinction inside the already
       distinguished opens a new level and is not the first one once more
       (distinction_inside_the_distinguished_is_new): two levels may both
       have two sides.  A new distinction within the same system adds a
       part on the same level
       (new_distinction_within_the_system_adds_a_part).
       The laws L1 and L4 are not in the formulas of this file, and no
       proof calls an imported lemma.
    3. sm_satisfies_constraints is a consistency check: [2,4,1] passes the
       same three constraints (constraints_do_not_force_231).  Exactly 3 at
       the second level is proved under the minimality premise in
       GaugePositReduction.v (min_level1_is_3, gauge_unique) and, for this
       record, in GaugeFromDistinctionSynthesis.v (four_premises_give_231).
    4. sm_terminal_at_depth3 is sm_depth3 unfolded.  sm_beyond_depth3 holds
       by the last branch of the hand-written function.  Termination at
       depth 3 is a posit, as the header says.
    5. gauge_generators is the count n*n - 1; for U(1) the separate constant
       u1_generators = 1 is taken (n*n - 1 = 0 at n = 1).  The groups are
       not in the file: N roles -> SU(N) is a posit.
    PRICE: all 22 statements are closed under the global context. *)
