(** * PrinciplesFromLaws.v — P1-P4 as properties of the kernel types (their derivation from L1-L5: the text)
    Elements: P1 (hierarchy), P2 (criterion precedence), P3 (identity), P4 (finite actuality)
    Roles:    each principle is stated as a property of a kernel type (Level, Criterion, System, nat -> Q)
    Rules:    four_principles_from_five_laws puts the four properties into one statement
    Status:   Foundation File 3 of 4; what the formulas hold -- the closing note at the end of the file
    STATUS: 20 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import Lia.

From ToS Require Import foundation.Distinction.
From ToS Require Import foundation.LawsFromDistinction.
From ToS Require Import TheoryOfSystems_Core_ERR.

Open Scope Q_scope.

(** ★★★ FOUR PRINCIPLES DERIVED FROM FIVE LAWS ★★★ -- the reading of the article
    Laws_of_Logic_Article.tex (P1 from L1 + L5, P2 from L5, P3 from L1 + L4, P4 from L5).
    In this file no law is a premise of a formula or a lemma of a proof: each
    principle is stated as a property of a kernel type.  What of the derivation
    is a theorem with the laws as premises (P1, with counter-models), and why
    P2, P3, P4 are not derived: PrinciplesFromLawsDerived.v. *)

(* ================================================================== *)
(*  P1: HIERARCHY — S ∉ S (from L1 + L5)                            *)
(* ================================================================== *)

(**
  PROOF (from article; as a theorem with premises: P1_from_L1_and_L5, PrinciplesFromLawsDerived.v):
  1. S organizes elements satisfying C
  2. "x ∈ S" means x is organized BY S
  3. If S ∈ S: S is simultaneously organizer AND organized
  4. By L1: S-as-organizer = S-as-organizer (determinate role)
  5. By L5: Level(organized) < Level(organizer)
  6. S ∈ S → Level(S) < Level(S) — self-reference
  7. By L5 (irreflexivity): ¬(Level(S) < Level(S))
  8. Contradiction. ∎
*)

(** The formula: irreflexivity of the order of levels (the formula of L5_hierarchy); membership is not in it *)
Theorem P1_from_L1_L5 : forall l : Level, ~ (l << l).
Proof. exact level_lt_irrefl. Qed.

(** The same formula under a second name (reading: no system contains itself) *)
Theorem P1_no_self_membership : forall l : Level, ~ (l << l).
Proof. exact P1_from_L1_L5. Qed.

(** The same formula under a third name.  Russell with membership in the statement: no_russell_collector (PrinciplesFromLawsDerived.v) *)
Theorem P1_blocks_russell : forall l : Level, ~ (l << l).
Proof. exact level_lt_irrefl. Qed.

(** P1 in action: L1 is below L2, and L2 is not below L1 *)
Theorem P1_concrete_L1_L2 : L1 << L2 /\ ~ (L2 << L1).
Proof.
  split.
  - exact L1_lt_L2.
  - intro H. simpl in H. exact H.
Qed.

(** Every level lies below its successor: l << LS l *)
Theorem P1_level_step : forall l : Level, l << LS l.
Proof.
  intro l. simpl. left. reflexivity.
Qed.

(** P1 asymmetry: l1 << l2 → ¬(l2 << l1) *)
Theorem P1_asymmetry : forall l1 l2 : Level,
  l1 << l2 -> ~ (l2 << l1).
Proof.
  intros l1 l2 H12 H21.
  assert (Hself : l1 << l1).
  { exact (level_lt_trans l1 l2 l1 H12 H21). }
  exact (level_lt_irrefl l1 Hself).
Qed.

(* ================================================================== *)
(*  P2: CRITERION PRECEDENCE — Define before query (from L5)         *)
(* ================================================================== *)

(**
  PROOF (from article; the argument of the text, not formalized in this file):
  1. By L5: operations presuppose operands
  2. "x ∈ S?" is an operation on S
  3. S must exist (be defined) before operation on it
  4. Therefore: definition ≺ membership query ∎
*)

(** The formula: the field crit_level_valid of the record Criterion (see the note below); L5 takes no part in the proof *)
Theorem P2_from_L5 : forall L (C : Criterion L), P2_valid L C.
Proof. exact P2_always_holds. Qed.

(** P2 is AUTOMATIC: built into the Criterion record.
    The crit_level_valid field REQUIRES level < L.
    You cannot even CONSTRUCT a criterion without proving precedence. *)

Theorem P2_structural : forall L (C : Criterion L),
  crit_level_witness L C << L.
Proof. intros L C. exact (crit_level_valid L C). Qed.

(** The level label of a criterion is never the level of the system itself (reading: no circular definitions) *)
Theorem P2_no_circularity : forall L,
  ~ exists C : Criterion L, crit_level_witness L C = L.
Proof.
  intros L [C Heq].
  assert (H : crit_level_witness L C << L) by exact (crit_level_valid L C).
  rewrite Heq in H. exact (level_lt_irrefl L H).
Qed.

(* ================================================================== *)
(*  P3: INTENSIONAL IDENTITY — Same criterion = same (from L1 + L4)  *)
(* ================================================================== *)

(**
  PROOF (from article; the argument of the text, not formalized in this file):
  1. By L1: S has determinate identity (S = S)
  2. By L4: identity requires sufficient ground
  3. Ground of S = its criterion C
  4. Same C → same ground → same identity (by L4)
  5. Different C → different ground → different identity ∎
*)

(** P3 reflexivity: every system equals itself -- three reflexivities of equality (reading: from L1) *)
Theorem P3_reflexivity : forall L (S : System L),
  systems_intensionally_equal S S.
Proof.
  intros L S. unfold systems_intensionally_equal.
  repeat split.
Qed.

(** P3 symmetry *)
Theorem P3_symmetry : forall L (S1 S2 : System L),
  systems_intensionally_equal S1 S2 ->
  systems_intensionally_equal S2 S1.
Proof.
  intros L S1 S2 [H1 [H2 H3]].
  unfold systems_intensionally_equal.
  repeat split; symmetry; assumption.
Qed.

(** P3 transitivity *)
Theorem P3_transitivity : forall L (S1 S2 S3 : System L),
  systems_intensionally_equal S1 S2 ->
  systems_intensionally_equal S2 S3 ->
  systems_intensionally_equal S1 S3.
Proof.
  intros L S1 S2 S3 [H1 [H2 H3]] [H4 [H5 H6]].
  unfold systems_intensionally_equal.
  repeat split; etransitivity; eassumption.
Qed.

(** Reading: P3 from L1+L4, identity is grounded in criterion.  The formula: three premises give their conjunction
    (the definition of intensional equality).  The criterion alone is not enough: same_criterion_not_enough. *)
Theorem P3_from_L1_L4 : forall L (S1 S2 : System L),
  sys_criterion L S1 = sys_criterion L S2 ->
  sys_pos_bound L S1 = sys_pos_bound L S2 ->
  sys_uniqueness L S1 = sys_uniqueness L S2 ->
  systems_intensionally_equal S1 S2.
Proof.
  intros L S1 S2 Hc Hp Hu.
  unfold systems_intensionally_equal.
  repeat split; assumption.
Qed.

(* ================================================================== *)
(*  P4: FINITE ACTUALITY — |S_t| < ∞ at each moment (from L5)       *)
(* ================================================================== *)

(**
  PROOF (from article; the argument of the text, not formalized in this file):
  1. By L5: process has sequential structure (stage by stage)
  2. At any stage t: finite number of steps completed
  3. Each step adds finitely many elements
  4. Finite steps × finite additions = finite total
  5. "Infinite set" = unbounded PROCESS, not completed object ∎
*)

(** Our formalization: RealProcess = nat → Q.
    At each n : nat, the value R n is a SINGLE Q number (finite).
    The process IS the sequence — never "completed" to an infinite object. *)

(** June 2026 honesty rollback: this stood as `exists q, R n = q` — VACUOUS (Coq
    functions are total; any closed term equals itself).  The honest rendering of
    P4 in this formalization: finite actuality holds BY TYPE-CONSTRUCTION — the
    codomain Q contains no infinite objects (every value IS a ratio of a finite
    integer and a finite positive), and the domain nat is discrete (every stage
    is the origin or a successor).  P4 is enforced by the CHOICE of nat -> Q
    (made in accordance with L5-sequentiality), not derived as a theorem; the
    substantive CONSTRUCTIVE content of P4 lives in L4_witness (ToS_Axioms). *)
Theorem P4_from_L5 : forall (R : nat -> Q) (n : nat),
  (exists (num : Z) (den : BinNums.positive), R n = num # den) /\
  (n = 0%nat \/ exists m : nat, n = S m).
Proof.
  intros R n. split.
  - destruct (R n) as [num den]. exists num, den. reflexivity.
  - destruct n as [| m]; [left; reflexivity | right; exists m; reflexivity].
Qed.

(** Every Q value is a ratio of two finite integers: true of every element of the type, by its constructor *)
Theorem P4_no_completed_infinity :
  forall q : Q, exists (n : Z) (d : BinNums.positive), q = n # d.
Proof.
  intro q. destruct q as [n d].
  exists n. exists d. reflexivity.
Qed.

(** P4 for processes: at each stage the value is DETERMINATE — equality of stage
    values is DECIDABLE (June 2026: was `R n == R n`, a vacuous reflexivity;
    determinacy made real as Qeq_dec — constructive, no classic needed). *)
Theorem P4_determinate_stages : forall (R : nat -> Q) (n m : nat),
  R n == R m \/ ~ R n == R m.
Proof.
  intros R n m. destruct (Qeq_dec (R n) (R m)); [left | right]; assumption.
Qed.

(** The same for a stage value R n (an instance of P4_no_completed_infinity) *)
Theorem P4_finite_at_each_stage : forall (R : nat -> Q) (n : nat),
  exists (num : Z) (den : BinNums.positive), R n = num # den.
Proof.
  intros R n.
  destruct (R n) as [num den].
  exists num. exists den. reflexivity.
Qed.

(** P4 connection to nat: the stage domain is DISCRETE — every natural number is
    the origin or a successor, i.e. built in finitely many steps (June 2026: was
    `exists m, n = m`, vacuous). *)
Theorem P4_nat_finite : forall n : nat,
  n = 0%nat \/ exists m : nat, n = S m.
Proof.
  intro n. destruct n as [| m]; [left; reflexivity | right; exists m; reflexivity].
Qed.

(* ================================================================== *)
(*  ALL FOUR PRINCIPLES — unified                                    *)
(* ================================================================== *)

(** ★ The four properties in one statement.  Reading (the text): the chain
    A = exists → Distinction → L1-L5 → P1-P4; no law is a premise of the formula below. *)

Theorem four_principles_from_five_laws :
  (* P1: no level is below itself *)
  (forall l : Level, ~ (l << l)) /\
  (* P2: the level label of a criterion lies below the level (a field of the record) *)
  (forall L (C : Criterion L), P2_valid L C) /\
  (* P3: intensional equality is reflexive *)
  (forall L (S : System L), systems_intensionally_equal S S) /\
  (* P4: finite actuality — by TYPE-construction (values are finite ratios);
     June 2026: was the vacuous `exists q, R n = q` *)
  (forall (R : nat -> Q) n,
     exists (num : Z) (den : BinNums.positive), R n = num # den).
Proof.
  split; [|split; [|split]].
  - exact level_lt_irrefl.
  - exact P2_always_holds.
  - intros L S. exact (P3_reflexivity L S).
  - exact P4_finite_at_each_stage.
Qed.

(** ★ The same statement under a second name; the marks "L → P" below are the reading of the text *)
Theorem derivation_chain :
  (* L5 → P1 *) (forall l : Level, ~ (l << l)) /\
  (* L5 → P2 *) (forall (L : Level) (C : Criterion L), P2_valid L C) /\
  (* L1+L4 → P3 (reflexivity) *) (forall (L : Level) (S : System L), systems_intensionally_equal S S) /\
  (* L5 → P4 (by type-construction; June 2026 honest form) *)
  (forall (R : nat -> Q) (n : nat),
     exists (num : Z) (den : BinNums.positive), R n = num # den).
Proof. exact four_principles_from_five_laws. Qed.

Definition principles_theorem_count := 20%nat.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (December 2026.  The note stands at the end so that the lines above
    keep their numbers: the tome cites them.)

    Every statement of this file is a property of a kernel type, proved
    without axioms.  No law L1-L5 is a premise of a formula here or a
    lemma of a proof; the files Distinction.v and LawsFromDistinction.v
    are imported and not used.

    P1.  P1_from_L1_L5, P1_no_self_membership, P1_blocks_russell are one
         formula: no level is below itself (level_lt_irrefl; the same
         formula as L5_hierarchy).  Systems, membership and Russell's
         construction are not in it.  The derivation with the laws as
         premises, the counter-models showing that each premise is
         needed, and Russell with membership in the statement:
         PrinciplesFromLawsDerived.v (P1_from_L1_and_L5, P1_needs_L1,
         P1_needs_L5, no_russell_collector).

    P2.  P2_from_L5 and P2_structural are the field crit_level_valid of
         the record Criterion: the precedence is written into the
         definition.  The label is independent of the content of the
         criterion: PrinciplesFromLawsDerived.v (level_label_is_free).

    P3.  P3_reflexivity, P3_symmetry, P3_transitivity: intensional
         equality is an equivalence -- it is equality of the records
         (PrinciplesFromLawsDerived.v, intensional_iff_eq).
         P3_from_L1_L4: three premises give their conjunction.

    P4.  P4_from_L5, P4_no_completed_infinity, P4_finite_at_each_stage,
         P4_nat_finite: every element of Q is a ratio of two integers and
         every element of nat is zero or a successor -- by the
         constructors of the types.  P4 is held by the CHOICE of the type
         nat -> Q (see the comment above P4_from_L5).
         P4_determinate_stages is the decidability of Qeq.

    four_principles_from_five_laws and derivation_chain are one formula:
    the conjunction of four of the properties above.  The derivation of
    the principles from the laws is the argument of the text; of it, P1
    is a theorem with premises (PrinciplesFromLawsDerived.v). *)
