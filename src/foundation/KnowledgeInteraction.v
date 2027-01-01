(** * KnowledgeInteraction.v — F-39 branch «Взаимодействие»: the trace (след), the presentation
      boundary, and classical/quantum as two tiers of one hierarchy (STRUCTURAL reading, not QM)

    Formalizes the structural core of the derivation "Взаимодействие" (Книги/Теория Знания/
    Взаимодействие.md).  It develops the d_source hook of KnowledgeInformation.v: data are borne by
    their SOURCE because the presented difference leaves a TRACE (след) in a system — a record
    WITHOUT a witness.  The knowledge ladder EXTENDS DOWNWARD:
        предъявление -> СЛЕД (in a system) -> считывание (by a witness) -> информация -> знание.
    A measuring device knows nothing — it holds a trace; the witness reads the device's trace
    (dinosaurs: no one witnessed them, but their meetings left traces that waited for a witness).

    WHAT THE FORMULAS HOLD (the STRUCTURAL frame — NOT quantum mechanics; in full: the closing note):
      - the trace is APPEND-ONLY by the premise of Part I; under it a presented value stays (Rule 2,5);
        Part II is L5_Arrow.cannot_unmake_distinction under new names (the named anchor);
      - the reading: classical tier = TRACES — a presented value is a boolean, true or false (excluded
        middle in full force); quantum tier = POTENTIAL: not-yet-presented = "ещё ни то ни другое"
        (None) — NOT "both at once" (non-contradiction leaves no room for it);
      - a function has one value: never both (the reading: NON-CONTRADICTION at EVERY tier);
      - under the premise the presentation boundary potential->trace goes ONE way (irreversible);
      - Part III: two premises (a condition holds at every tier; the rules of two tiers differ) and
        their conjunction.  The reading: the five laws are UNIVERSAL, interaction rules are TIERED —
        determinacy does NOT fix the rules.  The five laws are in no formula of this file.

    HONEST FRAME (the derivation is emphatic): we do NOT derive QM.  We read the classical/quantum
    CONNECTION as tieredness of rules — a structural skeleton (potential/trace tiers + an
    irreversible presentation boundary), with NO amplitudes, NO Born rule, NO Hilbert space.  The
    machine-checked physics pieces — measurement-as-process (physics/MeasurementProcess.v (removed on 2027-01-01)), the
    Born rule (BornRule.v (removed on 2027-01-01)), Bell–Tsirelson (stdlib/BellTsirelson.v), recording-from-P4
    (foundation/RecordingFromP4.v) — are CITED repository anchors, not appropriated here.  "Each
    tier has its own laws" does NOT relativize logic: the five laws are universal as the determinacy
    conditions of ANY tier.

    ============================== E/R/R разбор ==============================
    Elements: systems of any tier; data (presented differences); СЛЕД/trace (data retained by a
              system — a record without a witness); tiers; interaction rules; potential (not-yet-
              presented differences).
    Roles:    interaction = mutual presentation; trace = the objective memory of the interaction
              (the d_source side); interaction rules = the TIERED role of Rules; the five laws =
              the UNIVERSAL frame of determinacy (not tiered); presentation = the boundary between
              the tiers of potential and traces.
    Rules:    (1) presentation is mutual, on the common meeting tier; (2) the presented leaves a
              trace, not erased (strong append-only P4) — irreversibility; (3) interaction rules
              are tiered; only determinacy conditions are universal; (4) below traces is potential,
              determinacy questions to the un-presented are categorially inapplicable; (5) the tier
              boundary is presentation, irreversible by (2).
    P4 diagnostic: we do NOT derive QM — only the structural connection (tieredness; potential/trace
              boundary).  The physics is cited, not appropriated.  Logic is not relativized.

    STATUS: 22 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import List PeanoNat Lia.
From ToS Require Import foundation.L5_Arrow.   (* cannot_unmake_distinction — the irreversibility arrow (anchor) *)

(* ===================================================================== *)
(*  PART I — the trace, and classical/quantum as presented/potential       *)
(* ===================================================================== *)

Section ClassicalQuantum.

  Variable D : Type.                              (* distinctions (presentable differences) *)
  (** The world's status of each distinction at each step: None = potential (quantum tier, not yet
      presented), Some b = presented with a definite value (a TRACE, the classical tier). *)
  Variable status : nat -> D -> option bool.

  (** Rule 2 + 5: the trace is APPEND-ONLY — once presented (traced), never un-presented or altered.
      (Strong, append-only reading of finite actuality; cf. foundation/RecordingFromP4.v.) *)
  Hypothesis trace_append_only :
    forall n d b, status n d = Some b -> status (S n) d = Some b.

  Definition presented (n : nat) (d : D) : Prop := exists b, status n d = Some b.  (* classical: traced *)
  Definition potential (n : nat) (d : D) : Prop := status n d = None.              (* quantum: not yet presented *)

  Lemma presented_or_potential : forall n d, presented n d \/ potential n d.
  Proof.
    intros n d. unfold presented, potential. destruct (status n d) as [b|].
    - left. exists b. reflexivity.
    - right. reflexivity.
  Qed.

  (** ★ The trace VALUE is stable: once set, it is never edited (the record is not rewritten). *)
  Theorem trace_value_stable : forall n m d b,
    (n <= m)%nat -> status n d = Some b -> status m d = Some b.
  Proof.
    intros n m d b Hle Hb. induction Hle as [|m Hle IH].
    - exact Hb.
    - apply trace_append_only. exact IH.
  Qed.

  (** ★ Presentation is IRREVERSIBLE: once presented, presented at every later step.  The
      quantum->classical boundary goes ONE way — the same arrow as L5/time/records (Rule 2,5). *)
  Theorem presentation_irreversible : forall n m d,
    (n <= m)%nat -> presented n d -> presented m d.
  Proof. intros n m d Hle [b Hb]. exists b. exact (trace_value_stable n m d b Hle Hb). Qed.

  (** ★ trace_value_stable with the quantifiers reordered.  The reading — the dinosaur point (§3): a
      trace, once left, persists to EVERY later step and AWAITS a witness, who may arrive much
      later.  The witness is in no formula of this file. *)
  Corollary trace_awaits_witness : forall n d b,
    status n d = Some b -> forall later, (n <= later)%nat -> status later d = Some b.
  Proof. intros n d b Hb later Hle. exact (trace_value_stable n later d b Hle Hb). Qed.

  (** ★ A presented value is a boolean: true or false.  The reading: CLASSICAL tier = traces, a
      presented distinction is DETERMINATE (предъявленное либо есть, либо нет). *)
  Theorem classical_value_determinate : forall n d, presented n d ->
    status n d = Some true \/ status n d = Some false.
  Proof. intros n d [b Hb]. destruct b; [ left | right ]; exact Hb. Qed.

  (** ★ A function has one value: status n d is never both Some true and Some false (the reading:
      NON-CONTRADICTION at every tier; superposition is not "both at once").  No premise is read. *)
  Theorem non_contradiction : forall n d,
    ~ (status n d = Some true /\ status n d = Some false).
  Proof. intros n d [H1 H2]. rewrite H1 in H2. discriminate. Qed.

  (** ★ None differs from Some true and from Some false.  The reading — QUANTUM tier = potential:
      "ещё ни то ни другое" (potential before distinction), NOT "both at once".
      The determinacy question is inapplicable to the un-presented; no contradiction arises. *)
  Theorem potential_not_both : forall n d, potential n d ->
    status n d <> Some true /\ status n d <> Some false.
  Proof. intros n d Hp. unfold potential in Hp. split; rewrite Hp; discriminate. Qed.

  (** ★★ The presentation BOUNDARY: a distinction goes potential -> presented (None -> Some) and
      never back.  Classical and quantum are TWO TIERS of one hierarchy (traces / potential), with
      the irreversible presentation boundary between them.  (The theorem reads presented (S n).) *)
  Definition presents (n : nat) (d : D) : Prop := potential n d /\ presented (S n) d.

  Theorem boundary_one_way : forall n d,
    presents n d -> forall m, (S n <= m)%nat -> presented m d.
  Proof. intros n d [_ Hpres] m Hle. exact (presentation_irreversible (S n) m d Hle Hpres). Qed.

End ClassicalQuantum.

(* ===================================================================== *)
(*  PART II — the trace-net is the L5 arrow (bridge to L5_Arrow, the anchor)*)
(* ===================================================================== *)

Section TraceArrow.

  (** A list of ids per step (the reading, P4: the trace-net); tied to Part I: the last section. *)
  Variable traced : nat -> DistSet'.
  Hypothesis trace_grows : L5_pres traced.   (* append-only: each step's trace <= the next *)

  (** ★ The trace-net only grows: once a distinction is traced, it stays traced — exactly
      L5_Arrow.cannot_unmake_distinction under new names.  The reading: the world remembers
      structurally; decoherence is this net spreading. *)
  Theorem trace_net_irreversible : forall K d,
    has_dist' (traced K) d = true -> forall K', (K <= K')%nat -> has_dist' (traced K') d = true.
  Proof. intros K d Hd K' Hle. exact (cannot_unmake_distinction traced K d trace_grows Hd K' Hle). Qed.

End TraceArrow.

(* ===================================================================== *)
(*  PART III — universal frame (five laws) vs tiered rules (§4)             *)
(* ===================================================================== *)

Section UniversalVsTiered.

  Variable Tier : Type.
  Variable rules : Tier -> (nat -> nat -> nat).   (* each tier's interaction rule (a combination op) *)
  Variable determinate : Tier -> Prop.             (* a condition on a tier (the reading: five laws) *)

  Hypothesis determinacy_universal : forall t, determinate t.   (* premise: it holds at every tier *)
  Hypothesis emergence : exists t1 t2, rules t1 <> rules t2.    (* premise: two tiers differ *)

  (** ★ The premise determinacy_universal under a new name.  The reading: the five laws are
      UNIVERSAL — tier-invariant (more fundamental than any physics law). *)
  Theorem laws_universal : forall t, determinate t.
  Proof. exact determinacy_universal. Qed.

  (** ★ The premise emergence under a new name.  The reading: interaction rules are TIERED —
      emergence is not mysticism, just a new tier = a new system = new rules. *)
  Theorem rules_tiered : exists t1 t2, rules t1 <> rules t2.
  Proof. exact emergence. Qed.

  (** ★★ The conjunction of the two premises.  The reading — anti-reductionism / emergence
      demystified: two tiers BOTH satisfy the universal laws yet have DIFFERENT rules, so the
      universal frame does NOT fix the tiered rules (a model of the premises: the last section). *)
  Theorem determinacy_underdetermines_rules :
    exists t1 t2, determinate t1 /\ determinate t2 /\ rules t1 <> rules t2.
  Proof.
    destruct emergence as [t1 [t2 Hne]]. exists t1, t2.
    split; [ apply determinacy_universal | split; [ apply determinacy_universal | exact Hne ] ].
  Qed.

End UniversalVsTiered.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** ★★★ Three statements side by side: under the append-only premise a presented distinction stays
    presented; a function has one value; the conjunction of the two premises of Part III.  The
    reading: the structural frame of interaction. *)
Theorem interaction_capstone :
  (* under the append-only premise a presented distinction stays presented *)
  (forall (D : Type) (status : nat -> D -> option bool),
     (forall n d b, status n d = Some b -> status (S n) d = Some b) ->
     forall n m d, (n <= m)%nat ->
       (exists b, status n d = Some b) -> (exists b, status m d = Some b))
  /\ (* a function has one value (the reading: non-contradiction at every tier) *)
  (forall (D : Type) (status : nat -> D -> option bool) n d,
     ~ (status n d = Some true /\ status n d = Some false))
  /\ (* the two premises of Part III give their conjunction *)
  (forall (Tier : Type) (rules : Tier -> (nat -> nat -> nat)) (determinate : Tier -> Prop),
     (forall t, determinate t) -> (exists t1 t2, rules t1 <> rules t2) ->
     exists t1 t2, determinate t1 /\ determinate t2 /\ rules t1 <> rules t2).
Proof.
  split; [ | split ].
  - intros D status Hao n m d Hle [b Hb]. exists b.
    induction Hle as [|m Hle IH]; [ exact Hb | apply Hao; exact IH ].
  - intros D status n d [H1 H2]. rewrite H1 in H2. discriminate.
  - intros Tier rules determinate Huniv [t1 [t2 Hne]]. exists t1, t2.
    split; [ apply Huniv | split; [ apply Huniv | exact Hne ] ].
Qed.

Print Assumptions interaction_capstone.
Print Assumptions trace_net_irreversible.

(* ========================================================================= *)
(*  SUMMARY OF THE READING (what the formulas hold: the closing note below)    *)
(*  22 Qed, 0 Admitted, 0 axioms.                                            *)
(*  The structural core of «Взаимодействие»: the trace (след) is append-only  *)
(*  / irreversible (trace_value_stable, presentation_irreversible,           *)
(*  trace_awaits_witness = the dinosaur point; trace_net_irreversible bridges *)
(*  to L5_Arrow.cannot_unmake_distinction).  Classical = traces = determinate *)
(*  (Some true/false); quantum = potential = None = "not yet either"          *)
(*  (potential_not_both), NOT "both at once" (non_contradiction); the         *)
(*  presentation boundary is one-way (boundary_one_way).  The five laws are   *)
(*  universal while interaction rules are tiered, so determinacy does not fix *)
(*  the rules (determinacy_underdetermines_rules — emergence demystified).    *)
(*  STRUCTURAL reading only — NOT a derivation of QM; physics pieces (Born,   *)
(*  Bell–Tsirelson, measurement-as-process, recording-from-P4) are cited.     *)
(*  Develops the d_source hook of KnowledgeInformation.v (data = a trace).    *)
(* ========================================================================= *)

(* ===================================================================== *)
(*  WHAT THE FRAME HOLDS                                                 *)
(* ===================================================================== *)

(** (December 2026.)  The file of the flat-domain resolution is named without Import. *)
From ToS Require foundation.KnowledgeInteractionResolution.

Section WhatTheFrameHolds.

  Variable D : Type.
  Variable status : nat -> D -> option bool.
  Hypothesis append_only : forall n d b, status n d = Some b -> status (S n) d = Some b.

  (** The other side of irreversibility: what is potential now was potential at every earlier step. *)
  Theorem the_potential_is_closed_downward : forall n m d,
    (n <= m)%nat -> potential D status m d -> potential D status n d.
  Proof.
    intros n m d Hle Hp.
    destruct (presented_or_potential D status n d) as [Hpr | Hpo]; [ | exact Hpo ].
    exfalso. destruct (presentation_irreversible D status append_only n m d Hle Hpr) as [b Hb].
    unfold potential in Hp. rewrite Hp in Hb. discriminate.
  Qed.

  (** The boundary is crossed at most once: a distinction has at most one step of presentation. *)
  Theorem the_boundary_is_crossed_at_most_once : forall n m d,
    presents D status n d -> presents D status m d -> n = m.
  Proof.
    intros n m d [Hn1 Hn2] [Hm1 Hm2].
    destruct (Nat.lt_trichotomy n m) as [H | [H | H]]; [ | exact H | ]; exfalso.
    - destruct (presentation_irreversible D status append_only (S n) m d H Hn2) as [b Hb].
      unfold potential in Hm1. rewrite Hm1 in Hb. discriminate.
    - destruct (presentation_irreversible D status append_only (S m) n d H Hm2) as [b Hb].
      unfold potential in Hn1. rewrite Hn1 in Hb. discriminate.
  Qed.

End WhatTheFrameHolds.

(** The premise of Part I is the monotone resolution of KnowledgeInteractionResolution.v, taken for
    every distinction. *)
Theorem the_append_only_premise_is_the_resolution_of_every_distinction :
  forall (D : Type) (status : nat -> D -> option bool),
  (forall n d b, status n d = Some b -> status (S n) d = Some b)
  <-> (forall d, KnowledgeInteractionResolution.resolution (fun n => status n d)).
Proof.
  intros D status. unfold KnowledgeInteractionResolution.resolution. split.
  - intros H d n. destruct (status n d) as [b|] eqn:E.
    + simpl. apply H. exact E.
    + apply KnowledgeInteractionResolution.none_bottom.
  - intros H n d b E. specialize (H d n). cbv beta in H. rewrite E in H. simpl in H. exact H.
Qed.

(** The arrow is the premise: without it a presented distinction returns to the potential. *)
Theorem without_the_append_only_premise_a_presented_distinction_returns_to_the_potential :
  exists status : nat -> unit -> option bool,
    presented unit status 0 tt /\ potential unit status 1 tt.
Proof.
  exists (fun n _ => match n with O => Some true | S _ => None end).
  split; [ exists true; reflexivity | reflexivity ].
Qed.

(** The premise does not force presentation: a distinction may stay potential at every step. *)
Theorem the_append_only_premise_does_not_force_presentation :
  exists status : nat -> unit -> option bool,
    (forall n d b, status n d = Some b -> status (S n) d = Some b)
    /\ forall n, potential unit status n tt.
Proof.
  exists (fun _ _ => None). split; [ intros n d b H; discriminate H | intro n; reflexivity ].
Qed.

(** Part I and Part II tied: the list of presented ids below a bound B, read from a status. *)
Definition trace_net (status : nat -> nat -> option bool) (B K : nat) : DistSet' :=
  filter (fun d => match status K d with Some _ => true | None => false end) (seq 0 B).

Lemma trace_net_spec : forall status B K d,
  has_dist' (trace_net status B K) d = true <-> (d < B)%nat /\ presented nat status K d.
Proof.
  intros status B K d. rewrite has_dist'_In. unfold trace_net. rewrite filter_In, in_seq.
  unfold presented. split.
  - intros [Hlt Hs]. split; [ lia | ].
    destruct (status K d) as [b|]; [ exists b; reflexivity | discriminate Hs ].
  - intros [Hlt [b Hb]]. split; [ lia | ]. rewrite Hb. reflexivity.
Qed.

(** Under the premise of Part I this list satisfies the premise of Part II. *)
Theorem the_trace_net_of_an_append_only_status_grows : forall status B,
  (forall n d b, status n d = Some b -> status (S n) d = Some b) -> L5_pres (trace_net status B).
Proof.
  intros status B H K d Hd. apply trace_net_spec in Hd. apply trace_net_spec.
  destruct Hd as [Hlt Hp]. split; [ exact Hlt | ].
  apply (presentation_irreversible nat status H K (S K) d); [ lia | exact Hp ].
Qed.

(** A model of the two premises of Part III: addition and multiplication share a law
    (associativity) and differ. *)
Theorem two_tiers_with_a_common_law_and_different_rules :
  exists rules : bool -> nat -> nat -> nat,
    (forall t a b c, rules t a (rules t b c) = rules t (rules t a b) c) /\ rules true <> rules false.
Proof.
  exists (fun t : bool => if t then Nat.add else Nat.mul). split.
  - intros t a b c. destruct t; [ apply Nat.add_assoc | apply Nat.mul_assoc ].
  - intro H. pose proof (f_equal (fun f : nat -> nat -> nat => f 0%nat 1%nat) H) as E.
    simpl in E. discriminate E.
Qed.

(** The same law holds where the rules coincide: a condition that holds at every tier neither
    forces nor forbids a difference of rules. *)
Theorem a_common_law_holds_also_where_the_rules_coincide :
  exists rules : bool -> nat -> nat -> nat,
    (forall t a b c, rules t a (rules t b c) = rules t (rules t a b) c) /\ rules true = rules false.
Proof.
  exists (fun _ : bool => Nat.add). split; [ intros t a b c; apply Nat.add_assoc | reflexivity ].
Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, second reading, step 46, December 2026.)
    1. Part I: status n d is None or Some b.  The premise trace_append_only says that Some b stays
       at the next step; trace_value_stable, presentation_irreversible, trace_awaits_witness and
       boundary_one_way are that premise carried along the steps.  The premise is the monotone
       resolution of KnowledgeInteractionResolution.v, for every distinction
       (the_append_only_premise_is_the_resolution_of_every_distinction).
    2. Under the premise the potential is closed downward (the_potential_is_closed_downward) and
       the boundary is crossed at most once (the_boundary_is_crossed_at_most_once).  Without the
       premise a presented distinction returns to the potential
       (without_the_append_only_premise_a_presented_distinction_returns_to_the_potential): the
       arrow is the premise.  The premise does not force presentation
       (the_append_only_premise_does_not_force_presentation); that it does not fix the value is
       frame_underdetermines_rule of KnowledgeInteractionResolution.v.
    3. classical_value_determinate: a boolean is true or false.  non_contradiction: a function has
       one value; no premise is read.  potential_not_both: None differs from Some true and from
       Some false.
    4. Part II is cannot_unmake_distinction of L5_Arrow.v under new names.  The list of presented
       ids below a bound, read from a status of Part I, satisfies its premise (trace_net_spec,
       the_trace_net_of_an_append_only_status_grows).
    5. Part III: laws_universal and rules_tiered are the two premises of the section;
       determinacy_underdetermines_rules is their conjunction.  A model: addition and
       multiplication share associativity and differ
       (two_tiers_with_a_common_law_and_different_rules); the same law holds where the rules
       coincide (a_common_law_holds_also_where_the_rules_coincide).  A condition that holds at
       every tier neither forces nor forbids a difference of rules: the difference is a premise.
    6. The reading: the trace as a record without a witness; classical and quantum as two tiers
       with the presentation boundary; the five laws universal, the rules tiered.  The witness,
       the five laws, P4 and quantum mechanics are in no formula of this file.
    PRICE: all 22 statements are closed under the global context. *)
