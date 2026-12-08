(** * KnowledgeFinitization.v — the LEARNABILITY boundary of the Theory of Knowledge IS the
      FINITIZATION boundary (H1) the project marks across math / physics / CS / information

    The project flag H1: the finitization boundary (Element = finite / terminating / dyadic) vs the
    role-limit (a K->infinity process, never completed) = the constructivity boundary.  This file
    makes EXPLICIT that the Theory-of-Knowledge branch has lived on the SAME boundary throughout:

      * KnowledgeGap: Species I (bounded field -> completes) vs Species II (g>r -> diverges).
      * KnowledgeProcess: forall-exists holds (along the way) / exists-forall fails (completed object).
      * KnowledgeMutability: essence (fixed, a completed object) vs variant (a moving target).
      * KnowledgeShannon: the trit (log2 3 not in Q) is off the dyadic Element skeleton.

    Here they are put side by side: the Element side (bounded field) => LEARNABLE (knowledge
    completes); the role-limit side (outrunning field) => UNLEARNABLE-AS-TOTALITY (the deficit
    diverges).  Two one-way implications over two disjoint, non-exhaustive sides: the CLOSING NOTE.
    The trit is the role-limit anchor of the information thread, cited.  "Learnability =
    finitization = constructivity" is the reading of the two implications in the EPISTEMIC arena.

    ============================== E/R/R разбор ==============================
    Rules (the generative rule first):
      R-finitization (H1): a knowable on the Element side (bounded/finite field) COMPLETES; one on
                 the role-limit side (outrunning) never completes as totality; some are on neither.
      R3/R4 (the race, KnowledgeGap): acquisition rate vs field growth decides the side.
      R-diagonal: no stage number exceeds every stage number, for EVERY process (as_object_fails).
    Roles (L4): element_side = a bounded field (its pair is learnable); role_limit_side = a field
      outrunning acquisition (its deficit diverges); the trit = the cited role-limit anchor.
    Elements (L1+P4): field, known : nat -> nat; the rates r, g; the process p; the trit (3 configs).
    P4 diagnostic (could it be otherwise?):
      The reading: this is the boundary the project marks elsewhere (surds, halting, Tsirelson, the
      trit log2 3 not in Q) — here in the epistemic arena; of those threads the formulas of this
      file cite the trit only.  Bounded => completes; outrunning => diverges (counted,
      KnowledgeGap).  known_as_object is false for EVERY process: it counts the stages, not the
      field — the CLOSING NOTE, item 4.
    Honesty wall:
      This is a SYNTHESIS / observation of H1 class, NOT a new theorem (as H1 is tagged in HIGHLIGHTS).
      The load-bearing results (knowledge_completes_when_bounded, deficit_diverges, as_object_fails,
      log2_3_irrational) are CITED; the contribution is the connective reading
      learnability = finitization = constructivity.  No claim beyond the proven implications — a full
      Element-XOR-role-limit dichotomy does not hold (sides_not_exhaustive); asserted: two implications
      and the disjointness sides_exclusive.

    STATUS: 18 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import PeanoNat Lia.
From ToS Require Import foundation.KnowledgeGap.       (* knowledge_completes_when_bounded, deficit_diverges, field_ge_linear *)
From ToS Require Import foundation.KnowledgeProcess.   (* GenProcess, known_as_object, as_object_fails *)
From ToS Require Import stdlib.DyadicBits.             (* log2_3_irrational — the role-limit anchor *)

(* ===================================================================== *)
(*  The two sides of H1, in the epistemic arena                            *)
(* ===================================================================== *)

(** Element side: the knowable field is BOUNDED (finite). *)
Definition element_side (field : nat -> nat) : Prop := exists Fcap, forall n, field n <= Fcap.

(** Role-limit side: the field OUTRUNS acquisition (grows >= g/step, acquired <= r/step, r < g). *)
Definition role_limit_side (field known : nat -> nat) (r g : nat) : Prop :=
  (forall n, known (S n) <= known n + r) /\ (forall n, field n + g <= field (S n)) /\ r < g.

(** Learnable: knowledge catches the field at ONE stage (the stable notion: caught_for_good below). *)
Definition learnable (field known : nat -> nat) : Prop := exists N, field N <= known N.

(** Unlearnable as a totality: the deficit exceeds every bound (it diverges). *)
Definition unlearnable_as_totality (field known : nat -> nat) : Prop :=
  forall B, exists n, known n + B < field n.

(* ===================================================================== *)
(*  The two implications, the disjointness, and the two citations          *)
(* ===================================================================== *)

(** ★ ELEMENT side => LEARNABLE: a bounded (finite) knowable with steady acquisition COMPLETES.
    (= KnowledgeGap.knowledge_completes_when_bounded, Species I.) *)
Theorem element_side_learnable : forall field known,
  element_side field -> (forall n, n <= known n) -> learnable field known.
Proof.
  intros field known [Fcap Hb] Hs. unfold learnable.
  apply (knowledge_completes_when_bounded field known Fcap Hb Hs).
Qed.

(** ★ ROLE-LIMIT side => UNLEARNABLE as a totality: an outrunning field DIVERGES.
    (= KnowledgeGap.deficit_diverges, Species II.) *)
Theorem role_limit_unlearnable : forall field known r g,
  role_limit_side field known r g -> known 0 <= field 0 -> unlearnable_as_totality field known.
Proof.
  intros field known r g [Hacq [Hfg Hrg]] H0. unfold unlearnable_as_totality.
  apply (deficit_diverges field known r g Hacq Hfg Hrg H0).
Qed.

(** ★ The two sides are DISJOINT: a bounded field cannot also outrun acquisition unboundedly. *)
Theorem sides_exclusive : forall field known r g,
  element_side field -> role_limit_side field known r g -> False.
Proof.
  intros field known r g [Fcap Hb] [_ [Hfg Hrg]].
  pose proof (field_ge_linear field g Hfg (S Fcap)) as Hf.
  pose proof (Hb (S Fcap)) as Hbn.
  assert (Hg1 : 1 <= g) by lia.
  nia.
Qed.

(** ★ No process is known as an object: no stage number exceeds every stage number.  Holds for EVERY
    process, over a bounded field too (= KnowledgeProcess.as_object_fails: N is not below N). *)
Theorem totality_is_role_limit : forall (A : Type) (p : GenProcess A), ~ known_as_object p.
Proof. intros A p. apply as_object_fails. Qed.

(** ★ The concrete role-limit anchor shared with the information and mathematics threads: a TRIT
    (3 equally-likely configurations) is off the dyadic Element skeleton — no whole number of binary
    distinctions yields it (the case b = 1 of DyadicBits.log2_3_irrational). *)
Theorem trit_is_role_limit : ~ (exists n, (2 ^ n)%nat = 3%nat).
Proof.
  intros [n H]. apply log2_3_irrational. exists n, 1%nat. split; [ lia | ].
  simpl. exact H.
Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** ★★★ The four statements together; the reading: the learnability boundary is the finitization
    boundary (H1) in the epistemic arena.  Element-side (bounded) knowledge COMPLETES; role-limit-side
    (outrunning) knowledge DIVERGES; no process is known as an object; 3 is not a power of two.
    A conjunction: the "=" of the reading is not a statement of the file — see the CLOSING NOTE. *)
Theorem learnability_is_finitization :
  (forall field known, element_side field -> (forall n, n <= known n) -> learnable field known)
  /\ (forall field known r g, role_limit_side field known r g -> known 0 <= field 0 ->
        unlearnable_as_totality field known)
  /\ (forall (A : Type) (p : GenProcess A), ~ known_as_object p)
  /\ (~ exists n, (2 ^ n)%nat = 3%nat).
Proof.
  split; [ exact element_side_learnable | ].
  split; [ exact role_limit_unlearnable | ].
  split; [ exact totality_is_role_limit | exact trit_is_role_limit ].
Qed.

Print Assumptions learnability_is_finitization.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  18 Qed, 0 Admitted, 0 axioms.                                            *)
(*  The reading: the Theory-of-Knowledge LEARNABILITY boundary is the H1      *)
(*  FINITIZATION boundary, in the epistemic arena.  The formulas: bounded     *)
(*  field => knowledge COMPLETES (element_side_learnable, Species I);         *)
(*  role-limit-side / outrunning field => DIVERGES (role_limit_unlearnable,   *)
(*  Species II); the two sides are disjoint (sides_exclusive); no process     *)
(*  is known as an object (totality_is_role_limit = as_object_fails: about    *)
(*  the stages, for every process); 3 is not a power of two                   *)
(*  (trit_is_role_limit, from log2_3_irrational).  Synthesis (H1 class),      *)
(*  not a new theorem; machinery cited from KnowledgeGap / KnowledgeProcess / *)
(*  DyadicBits.  What the formulas hold: the CLOSING NOTE below.             *)
(* ========================================================================= *)

(* ===================================================================== *)
(*  WHAT THE WORDS PROMISE, AS FORMULAS (added 08.12.2026)                  *)
(* ===================================================================== *)

(** The two sides are disjoint (sides_exclusive) and do NOT cover all pairs: a field that
    grows exactly as fast as it is acquired is on neither side. *)
Theorem sides_not_exhaustive :
  exists field known : nat -> nat,
    ~ element_side field /\ (forall r g, ~ role_limit_side field known r g).
Proof.
  exists (fun n => n), (fun n => n). split.
  - intros [Fcap Hb]. specialize (Hb (S Fcap)). simpl in Hb. lia.
  - intros r g [Hacq [Hfg Hrg]]. specialize (Hacq 0). specialize (Hfg 0). simpl in Hacq, Hfg. lia.
Qed.

(** element_side_learnable does not reverse: an unbounded field can be caught. *)
Theorem learnable_beyond_element_side :
  exists field known : nat -> nat,
    (forall n, n <= known n) /\ learnable field known /\ ~ element_side field.
Proof.
  exists (fun n => n), (fun n => n). split; [ intros n; lia | split ].
  - exists 0. simpl. lia.
  - intros [Fcap Hb]. specialize (Hb (S Fcap)). simpl in Hb. lia.
Qed.

(** role_limit_unlearnable does not reverse: the deficit can diverge off the role-limit side. *)
Theorem unlearnable_beyond_role_limit_side :
  exists field known : nat -> nat,
    unlearnable_as_totality field known /\ (forall r g, ~ role_limit_side field known r g).
Proof.
  exists (fun n => n * n), (fun n => n). split.
  - intros B. exists (B + 2). nia.
  - intros r g [Hacq [Hfg Hrg]]. specialize (Hacq 0). specialize (Hfg 0). simpl in Hacq, Hfg. lia.
Qed.

(** learnable is ONE touch: field N <= known N at some stage.  On the role-limit side it can
    hold at the start only. *)
Theorem role_limit_caught_only_at_start :
  forall field known r g,
    role_limit_side field known r g -> known 0 <= field 0 ->
    forall N, field N <= known N -> N = 0.
Proof.
  intros field known r g [Hacq [Hfg Hrg]] H0 N HN.
  pose proof (known_le_linear known r Hacq N) as Hk.
  pose proof (field_ge_linear field g Hfg N) as Hf.
  destruct N as [|N]; [ reflexivity | exfalso; nia ].
Qed.

Theorem role_limit_strict_start_not_learnable :
  forall field known r g,
    role_limit_side field known r g -> known 0 < field 0 -> ~ learnable field known.
Proof.
  intros field known r g Hs H0 [N HN].
  assert (HN0 : N = 0).
  { apply (role_limit_caught_only_at_start field known r g Hs); [ lia | exact HN ]. }
  subst N. lia.
Qed.

(** So learnable and unlearnable_as_totality are not opposites: a role-limit pair that starts
    with equality satisfies both. *)
Theorem learnable_is_one_touch :
  exists (field known : nat -> nat) (r g : nat),
    role_limit_side field known r g /\ known 0 <= field 0
    /\ learnable field known /\ unlearnable_as_totality field known.
Proof.
  exists (fun n => 2 * n), (fun n => n), 1, 2.
  assert (Hs : role_limit_side (fun n => 2 * n) (fun n => n) 1 2).
  { split; [ intros n; lia | split; [ intros n; lia | lia ] ]. }
  split; [ exact Hs | split; [ simpl; lia | split ] ].
  - exists 0. simpl. lia.
  - apply (role_limit_unlearnable _ _ 1 2 Hs). simpl. lia.
Qed.

(** The stable notion: the field is caught from some stage on. *)
Definition caught_for_good (field known : nat -> nat) : Prop :=
  exists N, forall n, N <= n -> field n <= known n.

Theorem caught_for_good_learnable :
  forall field known, caught_for_good field known -> learnable field known.
Proof. intros field known [N H]. exists N. apply H. lia. Qed.

(** The Element side gives the stable notion: a bounded field is caught and stays caught. *)
Theorem element_side_caught_for_good :
  forall field known,
    element_side field -> (forall n, n <= known n) -> caught_for_good field known.
Proof.
  intros field known [Fcap Hb] Hs. exists Fcap. intros n Hn.
  specialize (Hb n). specialize (Hs n). lia.
Qed.

(** A finite prefix of a field is bounded. *)
Lemma prefix_bounded :
  forall (field : nat -> nat) (N : nat), exists M, forall n, n < N -> field n <= M.
Proof.
  intros field N. induction N as [|N [M IH]].
  - exists 0. intros n Hn. lia.
  - exists (M + field N). intros n Hn.
    destruct (Nat.eq_dec n N) as [->|Hne]; [ lia | ].
    assert (Hlt : n < N) by lia. specialize (IH n Hlt). lia.
Qed.

(** The stable notion and the diverging deficit ARE opposites. *)
Theorem caught_for_good_excludes_divergence :
  forall field known, caught_for_good field known -> ~ unlearnable_as_totality field known.
Proof.
  intros field known [N H] Hu.
  destruct (prefix_bounded field N) as [M HM].
  destruct (Hu M) as [n Hn].
  destruct (Nat.lt_ge_cases n N) as [Hlt|Hge].
  - specialize (HM n Hlt). lia.
  - specialize (H n Hge). lia.
Qed.

(** The boundary of the file, with the stable notion: the Element side is caught for good,
    the role-limit side is never caught for good. *)
Theorem boundary_with_the_stable_notion :
  (forall field known, element_side field -> (forall n, n <= known n) ->
     caught_for_good field known /\ ~ unlearnable_as_totality field known)
  /\ (forall field known r g, role_limit_side field known r g -> known 0 <= field 0 ->
        unlearnable_as_totality field known /\ ~ caught_for_good field known).
Proof.
  split.
  - intros field known He Hs.
    pose proof (element_side_caught_for_good field known He Hs) as Hc.
    split; [ exact Hc | exact (caught_for_good_excludes_divergence field known Hc) ].
  - intros field known r g Hs H0.
    pose proof (role_limit_unlearnable field known r g Hs H0) as Hu.
    split; [ exact Hu | ].
    intros Hc. exact (caught_for_good_excludes_divergence field known Hc Hu).
Qed.

(** known_as_object does not read the process: it says that one stage number exceeds every
    stage number.  So totality_is_role_limit holds for EVERY process — a constant one, one
    over a bounded field — and speaks about the stages, not about the field. *)
Theorem as_object_counts_stages :
  forall (A : Type) (p : GenProcess A),
    known_as_object p <-> (exists N : nat, forall m : nat, m < N).
Proof.
  intros A p. unfold known_as_object. split; intros [N H]; exists N; intros m.
  - apply (proj1 (witnessed_iff A p N m)). apply H.
  - apply (proj2 (witnessed_iff A p N m)). apply H.
Qed.

(* ========================================================================= *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                      *)
(* ========================================================================= *)
(* 1. CITED.  element_side_learnable = KnowledgeGap.knowledge_completes_when_bounded;
      role_limit_unlearnable = KnowledgeGap.deficit_diverges; totality_is_role_limit =
      KnowledgeProcess.as_object_fails; trit_is_role_limit = the case b = 1 of
      DyadicBits.log2_3_irrational.  learnability_is_finitization is the conjunction of
      the four.

   2. THE TWO SIDES.  Disjoint (sides_exclusive) and not exhaustive
      (sides_not_exhaustive): a pair can be on neither side.  Both implications are
      one-way: an unbounded field can be caught (learnable_beyond_element_side), the
      deficit can diverge off the role-limit side (unlearnable_beyond_role_limit_side).
      The word "IS" in the title and "=" in "learnability = finitization" name a
      reading of the two implications; an equivalence is not a statement of the file.

   3. ONE TOUCH AND FOR GOOD.  learnable asks for one stage with field N <= known N.  On
      the role-limit side that stage can be the start only
      (role_limit_caught_only_at_start), and a role-limit pair that starts with equality
      is both learnable and unlearnable_as_totality (learnable_is_one_touch).  The
      notion that separates is caught_for_good: the Element side has it
      (element_side_caught_for_good), the diverging deficit excludes it
      (caught_for_good_excludes_divergence); both halves in one statement:
      boundary_with_the_stable_notion.

   4. THE STAGES AND THE FIELD.  known_as_object counts stage numbers
      (as_object_counts_stages): it is false for every process, a constant one and one
      over a bounded field included.  So "the completed totality never exists" is a
      statement about the stages, and "a bounded field completes" is a statement about
      the field; the formulas do not join the two.

   5. THE NAMES.  Role-limit names three things here: the side role_limit_side (rates),
      the stages (totality_is_role_limit), the trit (trit_is_role_limit: 3 is not a
      power of two).  No formula joins the three.  "Constructivity" is not an object of
      the file.

   PRICE (Print Assumptions): every statement of the file is closed (no axioms). *)
