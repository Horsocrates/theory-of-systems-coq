(** * KnowledgeAnswerExists.v — for a VALID question the ANSWER exists (L3) and a ROAD to it
      exists (R1); only the completed СВОД is never an object (¬∃∀).  The ontological
      complement to «указание ≠ доступ» (KnowledgeInquiry).

    Three facts, ONE structure — the ∀∃/∃∀ asymmetry shared with the wisdom теорема:

      (1) ANSWER EXISTS.  A VALID (well-founded) question points at a DIFFERENTIATED target;
          a differentiated target is determinate, so the answer exists — by Excluded Middle
          (L3 / classic).  Ontological, not epistemic: the fact is there whether or not anyone
          reaches it.

      (2) A ROAD EXISTS.  Every stage of a process is witnessed at some budget —
          KnowledgeProcess.along_the_way_holds (R1, ∀m ∃N), concretely budget (S m).  The formula
          speaks about stage numbers; a target is joined to it in the last section.

      (3) ONLY THE TOTALITY FAILS.  No budget witnesses all stages, for every process —
          KnowledgeProcess.as_object_fails (¬∃∀).  The SAME ∀∃/∃∀ asymmetry as the wisdom
          теорема: each stage reachable, the whole never all at once.

    The reading: the bound is NOT «no road» but «traversal is a process»: a finite witness from its срез
    reaches each answer along the way, never all of them at once (R4 budget_incomplete); a
    particular data-route may be severed (KnowledgeFailure) without making the answer
    unreachable in principle — the network is one connected whole.  This paragraph is prose.

    ============================== E/R/R разбор ==============================
    Rules (generative first):
      R-L3 (Excluded Middle): a differentiated target is determinate (content t \/ ~ content t)
            — so a valid question HAS an answer.
      R1 (along the way): every stage is witnessed at some budget (∀m ∃N).
      ¬∃∀: no budget witnesses all stages (the свод is never an object).
    Roles (L4): answer = the determinate side of the target-distinction; road = the witnessing
      budget that reaches the stage; свод = the never-objectified totality.
    Elements (L1+P4): the target t; its content (a sharp Prop); the process p; the budget N.
    P4 diagnostic (could it be otherwise?):
      The answer's EXISTENCE is forced by L3 — a differentiated предмет is determinate.  A VAGUE
      target (the heap, the borderline-bald man) is NOT a sharp distinction; there the «question»
      is not logically correct, and the indeterminacy is a defect of the QUESTION, not of reality
      (the Defective pseudo-paradoxes, ParadoxDissolution).  The road's existence is forced by R1.
      Only the completed totality is barred (¬∃∀) — that is the wisdom role-limit, not any single
      answer.
    Honesty wall:
      (1) rests on L3 (classic): the determinacy IS Excluded Middle in action — L3-dependent (a
      CORE axiom, not a new one).  «Answer exists» = a determinate fact for ONE sharp distinction;
      the totality of all facts about the target stays a role-limit (process, not object).
      content : T -> Prop MODELS the target as sharp; vagueness is not representable as a Coq Prop,
      so it is excluded by the modeling, not by the proof.  Existence (answer/road) is
      ONTOLOGICAL; a finite witness's actual traversal is bounded (R4) and a particular route may
      be severed (KnowledgeFailure) — neither makes the answer unreachable in principle.

    STATUS: 10 Qed, 0 Admitted, 1 axiom (classic = L3, a core axiom — not new): 3 use it, 7 are closed
    Author: Horsocrates | Date: June 2026
*)

From ToS Require Import foundation.Distinction.        (* classic — L3 (Excluded Middle) *)
From ToS Require Import foundation.KnowledgeInquiry.    (* well_founded_question (указание ≠ доступ) *)
From ToS Require Import foundation.KnowledgeProcess.    (* along_the_way_holds (R1), as_object_fails (¬∃∀),
                                                           process_not_wall_epistemic, every_stage_knowable,
                                                           known_along_the_way, known_as_object, GenProcess, witnessed *)

(* ===================================================================== *)
(*  PART I — the answer to a valid question EXISTS (L3)                    *)
(* ===================================================================== *)

Section AnswerExists.
Context {T : Type}.
Variable resolved delineable : T -> bool.
Variable content : T -> Prop.   (* the determinate fact-of-the-matter about t (a SHARP distinction) *)

(** The answer about t: which side of the content-distinction holds. *)
Definition has_answer (t : T) : Prop := content t \/ ~ content t.

(** ★★ Every sharp target has a determinate answer — Excluded Middle (L3). *)
Theorem answer_exists : forall t, has_answer t.
Proof. intros t. apply classic. Qed.

(** ★★★ In particular, every VALID (well-founded) question has an answer.  The validity
    hypothesis marks the SCOPE in words; the proof does not use it: answer_exists holds for every t. *)
Corollary valid_question_has_answer : forall t,
  well_founded_question resolved delineable t -> has_answer t.
Proof. intros t _. apply answer_exists. Qed.

(** ★★★ The triple in one place: (1) the answer EXISTS (L3); (2)+(3) a ROAD exists and only the
    TOTALITY fails — exactly process_not_wall_epistemic (∀∃ holds / ∃∀ fails), cited from
    KnowledgeProcess.  A conjunction: the first half reads t, the second reads stage numbers only. *)
Theorem answer_road_but_not_totality :
  (forall t, well_founded_question resolved delineable t -> has_answer t)
  /\ (forall (A : Type) (p : GenProcess A), known_along_the_way p /\ ~ known_as_object p).
Proof.
  split.
  - exact valid_question_has_answer.
  - intros A p. exact (process_not_wall_epistemic A p).
Qed.

End AnswerExists.

(* ===================================================================== *)
(*  PART II — the road is CONCRETE (R1): stage m is witnessed at budget    *)
(*  (S m); no stage is forever out of reach.                               *)
(* ===================================================================== *)

(** ★ The road is concrete: stage m is witnessed at budget (S m). *)
Theorem road_is_concrete : forall (A : Type) (p : GenProcess A) (m : nat),
  witnessed p (S m) m.
Proof. intros A p m. exact (every_stage_knowable A p m). Qed.

Print Assumptions valid_question_has_answer.
Print Assumptions answer_road_but_not_totality.
Print Assumptions road_is_concrete.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  10 Qed, 0 Admitted, 1 axiom (classic = L3, a CORE axiom — not new).       *)
(*  For a VALID question the answer EXISTS (answer_exists / valid_question_   *)
(*  has_answer, by L3 on the differentiated target) and a ROAD to it exists   *)
(*  (road_is_concrete / along_the_way_holds, R1 — every stage reached at      *)
(*  budget S m); only the completed СВОД is never an object (as_object_fails, *)
(*  ¬∃∀).  (1)+(2)+(3) = answer_road_but_not_totality, the same ∀∃/∃∀         *)
(*  asymmetry (process_not_wall_epistemic) as the wisdom теорема.  The bound  *)
(*  is «traversal is a process», never «no road».  Complements KnowledgeInquiry*)
(*  (указание ≠ доступ).  What the formulas hold: the CLOSING NOTE below.      *)
(* ========================================================================= *)

(* ===================================================================== *)
(*  WHAT THE WORDS PROMISE, AS FORMULAS (added 08.12.2026)                  *)
(* ===================================================================== *)

From ToS Require Import foundation.BinarityVsTotality.   (* L3_binarity, L2_constructive — no axioms *)

(** Without Excluded Middle two things hold of every target.
    The two sides exclude each other: the answer is ONE side (= L2_constructive). *)
Theorem answer_sides_exclusive :
  forall {T : Type} (content : T -> Prop) (t : T), ~ (content t /\ ~ content t).
Proof. intros T content t. exact (L2_constructive (content t)). Qed.

(** The absence of an answer is refutable: there is no third status (= L3_binarity). *)
Theorem answer_not_absent :
  forall {T : Type} (content : T -> Prop) (t : T), ~ ~ has_answer content t.
Proof. intros T content t. exact (L3_binarity (content t)). Qed.

(** What answer_exists adds is the totality — that one of the sides is PRESENT.  Taken for
    all contents, it is exactly Excluded Middle. *)
Theorem answer_exists_for_all_contents_iff_excluded_middle :
  (forall (T : Type) (content : T -> Prop) (t : T), has_answer content t)
  <-> (forall P : Prop, P \/ ~ P).
Proof.
  split.
  - intros H P. exact (H unit (fun _ => P) tt).
  - intros H T content t. exact (H (content t)).
Qed.

(** A content decided by a test: the answer is present without axioms, and the test names
    its side. *)
Theorem decided_content_has_answer :
  forall {T : Type} (content : T -> Prop) (test : T -> bool),
    (forall t, content t <-> test t = true) ->
    forall t, (test t = true /\ content t) \/ (test t = false /\ ~ content t).
Proof.
  intros T content test H t. destruct (test t) eqn:E.
  - left. split; [ reflexivity | apply H; exact E ].
  - right. split; [ reflexivity | ]. intros Hc. apply H in Hc. rewrite E in Hc. discriminate Hc.
Qed.

(** road_is_concrete speaks about stage numbers.  The road and the targets, joined: when the
    process meets every target, every target is witnessed at a finite budget.  The premise
    is a condition on the process. *)
Theorem every_met_target_is_witnessed :
  forall {T : Type} (p : GenProcess T),
    (forall t, exists m, p m = t) ->
    forall t, exists m, p m = t /\ witnessed p (S m) m.
Proof.
  intros T p Hall t. destruct (Hall t) as [m Hm]. exists m. split; [ exact Hm | ].
  exact (every_stage_knowable T p m).
Qed.

(** The premise can fail: no process of binary sequences meets them all (the diagonal). *)
Theorem no_process_meets_all_binary_targets :
  forall p : GenProcess (nat -> bool),
    exists t : nat -> bool, forall m, exists k, p m k <> t k.
Proof.
  intros p. exists (fun n => negb (p n n)). intros m. exists m.
  destruct (p m m); simpl; discriminate.
Qed.

(* ========================================================================= *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                        *)
(* ========================================================================= *)
(* 1. THE ANSWER.  has_answer content t is content t \/ ~ content t; answer_exists is
      Excluded Middle (classic) at content t.  The validity of the question (resolved,
      delineable) is not in the formula: valid_question_has_answer does not use its
      hypothesis and holds for every target.  That the target is sharp is the modeling
      (content : T -> Prop), as the honesty wall says.

   2. WITHOUT THE AXIOM.  The two sides exclude each other (answer_sides_exclusive =
      BinarityVsTotality.L2_constructive) and the absence of an answer is refutable
      (answer_not_absent = L3_binarity): the answer is binary, with no third status.
      That one of the sides is PRESENT is the totality: taken for all contents it is
      exactly Excluded Middle (answer_exists_for_all_contents_iff_excluded_middle).  For
      a content decided by a test the answer is present without axioms
      (decided_content_has_answer).

   3. THE ROAD.  road_is_concrete and known_along_the_way speak about stage numbers:
      m < S m.  They mention neither a target nor its answer, and the two halves of
      answer_road_but_not_totality have no common object.  Joined in the last section:
      when a process meets every target, every target is witnessed at a finite budget
      (every_met_target_is_witnessed).  That premise is a condition: no process of
      binary sequences meets them all (no_process_meets_all_binary_targets).

   4. THE TOTALITY.  known_as_object says that one stage number exceeds every stage
      number; it is false for every process (KnowledgeFinitization.as_object_counts_stages).
      "The свод is never an object" is this statement about the stages.

   5. IN THE PROSE.  "The network is one connected whole", "a severed route does not make
      the answer unreachable in principle", the vague target as a defect of the question,
      the link with the wisdom теорема: the formulas of the file do not hold these.

   PRICE (Print Assumptions): answer_exists, valid_question_has_answer and
   answer_road_but_not_totality rest on classic (Classical_Prop.classic); road_is_concrete
   and the six statements of the last section are closed (no axioms). *)
