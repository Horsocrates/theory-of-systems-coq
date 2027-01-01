(** * ERRProcessConstitution.v — Task #127: the Rule tier reformulated onto the PROCESS ontology.  In
      ToS the RELATING (Roles) is a PROCESS, not a static relation R; so a Constitution (a Rule) is a
      condition on a relating-PROCESS, not on a finished relation.  The static Constitution is the
      completed special case (read as a role-limit); process-Rules speak of the unfolding.

    Core_ERR has `Constitution := forall (D:Type)(R:D->D->Prop), Prop` — a condition on a STATIC
    relation R, and FunctionalSystem.fs_relations : D->D->Prop is a static relation.  But ToS's
    ontology is process-first (ProcessGeneral: GenProcess A := nat -> A; CauchyReal: RealProcess :=
    nat -> Q; ERRHilbertProcess, removed on 2027-01-01: Hilbert is a process): the RELATING is observed/settled over finite
    stages, never given as a finished static fact.  This file reformulates the Rule tier accordingly.

      ★ ProcRel D       — the relating as a PROCESS: nat -> D -> D -> Prop (= GenProcess (D->D->Prop)),
                          the relation as observed at each stage.
      ★ const_rel R     — a finished/static relation as a CONSTANT process (the already-completed
                          relating).
      ★ ProcConstitution — a Rule on the relating-PROCESS: forall D, ProcRel D -> Prop.
      ★ stagewise C     — lift a static Rule: it holds of the relation AT EACH STAGE.
      ★ stagewise_const — the static Constitution is RECOVERED: stagewise C on a finished relating <=>
                          the static C.  So this is a GENERALIZATION (nothing lost).
      ★ stagewise_preserves_refinement — the refinement order (cstronger, ERRCombinationCalculus)
                          lifts monotonically to process-Constitutions.
      ★ monotone_settling — a process-level Rule (the relating only grows; R5 / irreversible
                          settling): it separates two processes that both pass the trivial stagewise
                          test (monotone_is_process_level).
      ★ relating_genuinely_unfolds — an EXAMPLE of a monotone process: a pair unrelated at
                          stage 0, related at stage 1.

    ============================== E/R/R разбор ==============================
    Rules (the generative rule first):
      (1) a Rule (Constitution) is a condition on the RELATING, and relating is a PROCESS — so the Rule
          is a condition on a process-relation nat->D->D->Prop, not on a static R;
      (2) the static Constitution is the SPECIAL CASE of an already-completed (constant) relating;
      (3) process-Rules (monotone settling) speak of consecutive stages; the file separates one of them
          from the trivial stagewise test.  The static "completed Rule" is READ as the role-limit.
    Roles (L4): ProcRel (relating as process); stagewise (lift a static Rule to "holds at each stage");
      const_rel (finished relating = constant process); monotone_settling (a process-level Rule).
    Elements (L1+P4): the carrier D; the stages; the relations-at-each-stage.
    P4 diagnostic (could it be otherwise?):
      relating is NOT given as a finished static fact — it is observed at finite stages (P4); the
      static relation R is the completed object (role-limit).  A Rule holding stagewise is Element-side;
      the "Rule of the limit relation" demands the completed relating = actualization.  So the static
      Constitution forall (D)(R:D->D->Prop) is READ as the role-limit of the process-Constitution; the
      process version is taken as the primitive.
    Honesty wall:
      a reformulation of the Rule tier onto the process ontology (consistent with ERRHilbertProcess, removed on 2027-01-01, and
      ProcessGeneral).  The static Constitution is RECOVERED as the completed special case
      (stagewise_const) — nothing lost.  New here = a process-level Rule (monotone_settling), separated
      from the TRIVIAL stagewise test only, and an example of settling (relating_genuinely_unfolds).
      No notion of limit or convergence is defined in this file: "role-limit" is the frame.  0 axioms.

    STATUS: 5 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From ToS Require Import TheoryOfSystems_Core_ERR.        (* Constitution, TrivialConstitution *)
From ToS Require Import foundation.ERRCombinationCalculus. (* cstronger — the refinement order of rules *)

(* ===================================================================== *)
(*  ROLES AS A PROCESS, RULES AS CONDITIONS ON IT                         *)
(* ===================================================================== *)

(** The relating as a PROCESS: the relation as observed at each stage (= GenProcess (D->D->Prop)). *)
Definition ProcRel (D : Type) : Type := nat -> D -> D -> Prop.

(** A finished/static relation as a CONSTANT process — the already-completed relating. *)
Definition const_rel {D : Type} (R : D -> D -> Prop) : ProcRel D := fun _ => R.

(** A Rule on the relating-PROCESS (not on a static relation). *)
Definition ProcConstitution : Type := forall (D : Type), ProcRel D -> Prop.

(** Lift a static Rule: it holds of the relation AT EACH STAGE of the process. *)
Definition stagewise (C : Constitution) : ProcConstitution :=
  fun D Rp => forall n, C D (Rp n).

(** A process-level Rule: the relating only GROWS — once related, stays related (R5 /
    irreversible settling).  This speaks of CONSECUTIVE stages; a stagewise Rule checks each stage alone. *)
Definition monotone_settling : ProcConstitution :=
  fun D Rp => forall n x y, Rp n x y -> Rp (S n) x y.

(* ===================================================================== *)
(*  THE STATIC CORE IS THE COMPLETED SPECIAL CASE                         *)
(* ===================================================================== *)

(** ★★ The static Constitution is RECOVERED: on an already-finished relating (a constant process),
    the process-Rule equals the static Rule.  Process-Constitution GENERALIZES the static one. *)
Lemma stagewise_const : forall (C : Constitution) (D : Type) (R : D -> D -> Prop),
  stagewise C D (const_rel R) <-> C D R.
Proof.
  intros C D R. unfold stagewise, const_rel. split.
  - intro H. exact (H 0).
  - intros H n. exact H.
Qed.

(** ★ The refinement order (cstronger, ERRCombinationCalculus) lifts MONOTONICALLY to
    process-Constitutions: a stronger Rule, held stagewise, implies the weaker one held stagewise. *)
Lemma stagewise_preserves_refinement : forall (C1 C2 : Constitution),
  cstronger C1 C2 -> forall (D : Type) (Rp : ProcRel D), stagewise C1 D Rp -> stagewise C2 D Rp.
Proof.
  intros C1 C2 Hc D Rp H n. apply Hc. exact (H n).
Qed.

(* ===================================================================== *)
(*  GENUINELY PROCESS-LEVEL CONTENT                                        *)
(* ===================================================================== *)

(** ★★ monotone_settling carries information BEYOND the trivial stagewise test: two relating-
    processes both pass stagewise-Trivial (every stage accepted), yet one settles monotonically and
    the other un-settles.  A stagewise Rule constrains each stage in isolation; this links
    consecutive stages.  The same separation for EVERY static Rule is not proved in this file. *)
Lemma monotone_is_process_level :
  exists (D : Type) (Rp1 Rp2 : ProcRel D),
    stagewise TrivialConstitution D Rp1 /\ stagewise TrivialConstitution D Rp2
    /\ monotone_settling D Rp1 /\ ~ monotone_settling D Rp2.
Proof.
  exists unit, (fun _ _ _ => True),
         (fun n (_ _ : unit) => match n with O => True | S _ => False end).
  split; [ intro n; exact I | ].
  split; [ intro n; exact I | ].
  split.
  - intros n x y H. exact I.
  - intro H. exact (H 0 tt tt I).
Qed.

(** ★★ An EXAMPLE of settling: in one monotone process a pair UNRELATED at stage 0 is RELATED at
    stage 1.  The reading — relating is observed/settled across finite stages (P4), the static
    relation being its completed limit — is the frame of the file; no limit is defined here. *)
Lemma relating_genuinely_unfolds :
  exists (D : Type) (Rp : ProcRel D) (x y : D),
    monotone_settling D Rp /\ ~ Rp 0 x y /\ Rp 1 x y.
Proof.
  exists unit, (fun n (_ _ : unit) => match n with O => False | S _ => True end), tt, tt.
  split; [ | split ].
  - intros n a b H. destruct n; [ destruct H | exact I ].
  - simpl. intro H. exact H.
  - simpl. exact I.
Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** ★★★ THE RULE TIER ON THE PROCESS ONTOLOGY:
      (recovery)        the static Constitution = the completed (constant) special case;
      (order lifts)     the refinement order lifts monotonically to process-Constitutions;
      (process-level)   monotone settling separates two processes that pass the trivial stagewise test;
      (relating settles) an example: a pair unrelated at stage 0 and related at stage 1.
    So a Rule is a condition on the relating-PROCESS; the static `forall (D)(R:D->D->Prop)` is its
    completed special case, recovered exactly — nothing lost.  The role-limit reading is the frame. *)
Theorem err_process_constitution :
  (forall (C : Constitution) (D : Type) (R : D -> D -> Prop),
     stagewise C D (const_rel R) <-> C D R)
  /\ (forall (C1 C2 : Constitution),
        cstronger C1 C2 -> forall (D : Type) (Rp : ProcRel D), stagewise C1 D Rp -> stagewise C2 D Rp)
  /\ (exists (D : Type) (Rp1 Rp2 : ProcRel D),
        stagewise TrivialConstitution D Rp1 /\ stagewise TrivialConstitution D Rp2
        /\ monotone_settling D Rp1 /\ ~ monotone_settling D Rp2)
  /\ (exists (D : Type) (Rp : ProcRel D) (x y : D),
        monotone_settling D Rp /\ ~ Rp 0 x y /\ Rp 1 x y).
Proof.
  split; [ exact stagewise_const | ].
  split; [ exact stagewise_preserves_refinement | ].
  split; [ exact monotone_is_process_level | exact relating_genuinely_unfolds ].
Qed.

Print Assumptions err_process_constitution.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  5 Qed, 0 Admitted, 0 axioms.                                             *)
(*  Task #127: the Rule tier reformulated onto the PROCESS ontology.  ProcRel  *)
(*  (relating as a process nat->D->D->Prop = GenProcess), ProcConstitution     *)
(*  (Rule on it), stagewise (lift a static Rule to hold at each stage),        *)
(*  const_rel (finished relating = constant process).  stagewise_const: the    *)
(*  static Constitution is RECOVERED as the completed special case (a           *)
(*  generalization, nothing lost); stagewise_preserves_refinement: the         *)
(*  refinement order lifts monotonically.  monotone_settling: a                *)
(*  process-level Rule (links consecutive stages), beyond the trivial          *)
(*  stagewise test (monotone_is_process_level); relating_genuinely_unfolds:    *)
(*  an example of settling (unrelated at stage 0, related at stage 1).          *)
(*  Capstone err_process_constitution.  HONEST: reformulation onto the         *)
(*  process ontology (ProcessGeneral / ERRHilbertProcess, removed on 2027-01-01); static R as the *)
(*  role-limit is a reading: no limit is defined in this file.                *)
(* ========================================================================= *)
