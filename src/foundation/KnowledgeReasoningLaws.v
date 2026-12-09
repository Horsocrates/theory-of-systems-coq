(** * KnowledgeReasoningLaws.v — the second layer: which law governs each reasoning operation
      (turning "domain <-> principle" from a layout into a structural mapping)

    Builds on KnowledgeReasoning.v (the six operations as the срез-network's structural places).
    Each operation has a validity condition; the GOVERNING LAW is the law whose condition that
    validity is.  The assignment falls out of what the operation does:
      - fidelity operations (carry / read unchanged)  -> Identity      (Register out, Reflect in);
      - content-positing operations (produce new)      -> SufficientReason (Interpret/Frame/Synthesize);
      - the single free choice (axis not given)        -> NonContradiction (Frame);
      - the inference (bivalent forms, follows-from)   -> ExcludedMiddle + Order (Synthesize);
      - the between-operation joins the prior outputs  -> nodal: all converge (Relate).
    Flagship: the 2+1+2 structure of the LAWS maps onto the operations — load-bearing laws anchor
    the fidelity-ops and the choice, meta laws drive the movement (ground each posit / sequence the
    whole), the derived law appears only at the composite inference.

    STRUCTURAL CORE proved here (NOT the necessity that validity IS that law — that is the prose):
      - the exact fiber of each law (which operations it governs): fiber_*;
      - Identity brackets the process — entry (rank 0) and close (rank 5): identity_brackets;
      - the derived law (ExcludedMiddle) governs exactly one operation: fiber_ExcludedMiddle;
      - SufficientReason stands at Interpret, Frame, Synthesize (three cells): sr_grounds_positing;
      - Order stands at Synthesize; beside it one fact of the layer-1 ranks: order_throughgoing;
      - Relate is nodal — governed by the four primary laws, the most of any op: relate_nodal/relate_max;
      - the law-classes are 2 load-bearing + 1 derived + 2 meta: law_classes_2_1_2;
      - domain <-> principle: each domain's governing laws = governs of its operation (principle lemmas).

    ============================== E/R/R разбор ==============================
    Elements: the six operations (layer 1); the five laws — two load-bearing (Identity,
              NonContradiction), one derived (ExcludedMiddle), two meta (SufficientReason = why,
              Order = how); each operation's validity condition.
    Roles:    a law governs the operation whose validity IS its condition — Identity = fidelity
              (entry/whole), SufficientReason = ground of each posit + gate of transitions,
              NonContradiction = honesty of the one free choice, Order = dependency of the whole +
              follows-from, ExcludedMiddle = bivalent inference forms; Relate = the nodal join.
    Rules:    (1) fidelity-ops -> Identity; (2) positing-ops -> SufficientReason; (3) the free
              choice -> NonContradiction; (4) the inference -> ExcludedMiddle + Order; (5) the
              between-op holds the laws of what it joins, and Order besides (nodal).
    P4 diagnostic: the assignment is forced by each operation's validity condition, not chosen;
              multi-law principles (Objectivity, Rationalism, the nodal Comparison) are honest
              bundles; "forced" rests on "validity = a law's condition" (philosophical, in prose);
              the formalization VERIFIES the mapping's structure (the 2+1+2 correspondence, the
              bracket, the single derived law), not that reality "is governed thus".

    Honest scope: a governs-relation over finite enumerations + the layer-1 rank/dependency.  The
    value is the verified STRUCTURE of the derived mapping (bracket / recurrence / nodal join /
    2+1+2), exactly per the prose; the necessity itself is the prose argument.

    STATUS: 26 Qed, 0 Admitted, 0 axioms (what the formulas hold: the closing note)
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From ToS Require Import foundation.KnowledgeReasoning.

(* ===================================================================== *)
(*  The five laws (2 load-bearing + 1 derived + 2 meta) and their classes  *)
(* ===================================================================== *)

Inductive Law := Identity | NonContradiction | ExcludedMiddle | SufficientReason | Order.

Inductive LawClass := LoadBearing | Derived | Meta.

Definition law_class (l : Law) : LawClass :=
  match l with
  | Identity | NonContradiction => LoadBearing
  | ExcludedMiddle              => Derived
  | SufficientReason | Order    => Meta
  end.

(** The 2+1+2 architecture of the laws themselves. *)
Lemma law_classes_2_1_2 :
  map law_class [Identity; NonContradiction] = [LoadBearing; LoadBearing] /\
  map law_class [ExcludedMiddle] = [Derived] /\
  map law_class [SufficientReason; Order] = [Meta; Meta].
Proof. repeat split; reflexivity. Qed.

(* ===================================================================== *)
(*  The governing relation: which laws each operation is held to            *)
(* ===================================================================== *)

Definition governs (o : Op) : list Law :=
  match o with
  | Register   => [Identity]                                          (* Присутствие: see A as A *)
  | Interpret  => [SufficientReason]                                  (* Корень: meaning needs a ground *)
  | Frame      => [NonContradiction; SufficientReason]                (* Объективность: honest, grounded choice *)
  | Relate     => [Identity; NonContradiction; SufficientReason; Order] (* nodal: joins the prior outputs *)
  | Synthesize => [SufficientReason; ExcludedMiddle; Order]           (* Рационализм: earned, valid, follows-from *)
  | Reflect    => [Identity]                                          (* Ограничение: see the срез as it is (mirror) *)
  end.

Definition law_governs (l : Law) (o : Op) : Prop := In l (governs o).

(* ===================================================================== *)
(*  PART I — the exact fiber of each law (which operations it governs)      *)
(* ===================================================================== *)

Lemma fiber_Identity :
  forall o, In Identity (governs o) <-> (o = Register \/ o = Relate \/ o = Reflect).
Proof. intro o; destruct o; simpl; intuition congruence. Qed.

Lemma fiber_NonContradiction :
  forall o, In NonContradiction (governs o) <-> (o = Frame \/ o = Relate).
Proof. intro o; destruct o; simpl; intuition congruence. Qed.

Lemma fiber_SufficientReason :
  forall o, In SufficientReason (governs o)
            <-> (o = Interpret \/ o = Frame \/ o = Synthesize \/ o = Relate).
Proof. intro o; destruct o; simpl; intuition congruence. Qed.

(** ★ The DERIVED law governs exactly one operation — the composite inference. *)
Lemma fiber_ExcludedMiddle :
  forall o, In ExcludedMiddle (governs o) <-> o = Synthesize.
Proof. intro o; destruct o; simpl; intuition congruence. Qed.

Lemma fiber_Order :
  forall o, In Order (governs o) <-> (o = Synthesize \/ o = Relate).
Proof. intro o; destruct o; simpl; intuition congruence. Qed.

(* ===================================================================== *)
(*  PART II — the structure: bracket, recurrence, nodal join               *)
(* ===================================================================== *)

(** ★★ Identity BRACKETS the process: it governs the entry (rank 0) and the close (rank 5) —
    the two pure-fidelity operations, the same law turned outward (to the object) and inward
    (to the knowing). *)
Lemma identity_brackets :
  In Identity (governs Register) /\ rank Register = 0 /\
  In Identity (governs Reflect)  /\ rank Reflect = 5.
Proof. repeat split; simpl; intuition congruence. Qed.

(** ★ SufficientReason stands at Interpret, Frame, Synthesize (the reading: each positing operation). *)
Lemma sr_grounds_positing :
  In SufficientReason (governs Interpret) /\
  In SufficientReason (governs Frame) /\
  In SufficientReason (governs Synthesize).
Proof. repeat split; simpl; intuition congruence. Qed.

(** ★ Order stands at the inference; beside it stands one fact of the layer-1 ranks, Register before
    Reflect.  The reading: the сквозной Law of Order. *)
Lemma order_throughgoing :
  In Order (governs Synthesize) /\ depends_before Register Reflect.
Proof.
  split.
  - simpl; intuition congruence.
  - unfold depends_before; simpl; lia.
Qed.

(** ★★ Relate is NODAL: governed by the four primary laws (load-bearing + meta), and by the most
    laws of any operation — it is the join of the prior outputs. *)
Lemma relate_nodal :
  In Identity (governs Relate) /\ In NonContradiction (governs Relate) /\
  In SufficientReason (governs Relate) /\ In Order (governs Relate).
Proof. repeat split; simpl; intuition congruence. Qed.

Lemma relate_max : forall o, length (governs o) <= length (governs Relate).
Proof. intro o; destruct o; simpl; lia. Qed.

(* ===================================================================== *)
(*  PART III — domain <-> principle (the book's principles, derived)        *)
(* ===================================================================== *)

(** The laws governing a domain = governs of its operation. *)
Definition dom_law (d : Domain) : list Law := governs (op_of d).

Lemma principle_Recognition   : dom_law Recognition   = [Identity].
Proof. reflexivity. Qed.
Lemma principle_Clarification : dom_law Clarification  = [SufficientReason].
Proof. reflexivity. Qed.
Lemma principle_FrameChoice   : dom_law FrameChoice    = [NonContradiction; SufficientReason].
Proof. reflexivity. Qed.
Lemma principle_Comparison    : dom_law Comparison     = [Identity; NonContradiction; SufficientReason; Order].
Proof. reflexivity. Qed.
Lemma principle_Inference     : dom_law Inference      = [SufficientReason; ExcludedMiddle; Order].
Proof. reflexivity. Qed.
Lemma principle_Reflection    : dom_law Reflection     = [Identity].
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  CAPSTONE — the 2+1+2 correspondence made concrete                      *)
(* ===================================================================== *)

(** ★★★ The architecture of the laws maps onto the operations: the derived law governs the single
    composite inference; load-bearing Identity brackets the process (entry rank 0 / close rank 5);
    load-bearing NonContradiction governs the choice (and the nodal join); meta SufficientReason
    stands at the three positing cells; meta Order stands at the inference (with one fact of ranks); and
    the nodal operation carries the most laws. *)
Theorem laws_capstone :
  (forall o, In ExcludedMiddle (governs o) <-> o = Synthesize) /\
  (In Identity (governs Register) /\ rank Register = 0 /\ In Identity (governs Reflect) /\ rank Reflect = 5) /\
  (forall o, In NonContradiction (governs o) <-> (o = Frame \/ o = Relate)) /\
  (In SufficientReason (governs Interpret) /\ In SufficientReason (governs Frame) /\ In SufficientReason (governs Synthesize)) /\
  (In Order (governs Synthesize) /\ depends_before Register Reflect) /\
  (forall o, length (governs o) <= length (governs Relate)).
Proof.
  split. { exact fiber_ExcludedMiddle. }
  split. { exact identity_brackets. }
  split. { exact fiber_NonContradiction. }
  split. { exact sr_grounds_positing. }
  split. { exact order_throughgoing. }
  exact relate_max.
Qed.

Print Assumptions laws_capstone.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  26 Qed, 0 Admitted, 0 axioms (see the closing note).                     *)
(*  Each operation of the срез-network is held to the law whose condition its *)
(*  validity is.  Fidelity-ops -> Identity (Register out / Reflect in, the    *)
(*  bracket: identity_brackets, ranks 0 and 5).  Positing-ops -> Sufficient   *)
(*  Reason (sr_grounds_positing).  The free choice -> NonContradiction        *)
(*  (Frame).  The inference -> ExcludedMiddle (fiber_ExcludedMiddle: the       *)
(*  DERIVED law at exactly one op) + Order (order_throughgoing: follows-from   *)
(*  + the whole dependency of layer 1).  Relate is nodal (relate_nodal/max).  *)
(*  The 2+1+2 of the laws (law_classes_2_1_2) maps onto the operations        *)
(*  (laws_capstone).  domain <-> principle is the book's assignment, derived  *)
(*  (principle lemmas).  The necessity (validity = a law's condition) is the prose *)
(*  derivation «Размышление» §«Второй слой».  Second layer over               *)
(*  KnowledgeReasoning.v.                                                      *)
(* ========================================================================= *)

(* ===================================================================== *)
(*  DECEMBER 2026: THE CLASSES OF THE LAWS MEET THE OPERATIONS           *)
(* ===================================================================== *)

(** Every operation is governed, and every law governs. *)
Theorem every_operation_is_governed : forall o, governs o <> [].
Proof. intro o; destruct o; simpl; discriminate. Qed.

Theorem every_law_governs_some_operation : forall l, exists o, In l (governs o).
Proof.
  intro l; destruct l.
  - exists Register; simpl; auto.
  - exists Frame; simpl; auto.
  - exists Synthesize; simpl; auto.
  - exists Interpret; simpl; auto.
  - exists Synthesize; simpl; auto.
Qed.

(** The between-operation.  Relate holds every law of the operations before it ... *)
Theorem relate_holds_every_law_of_the_operations_before_it :
  forall o l, depends_before o Relate -> In l (governs o) -> In l (governs Relate).
Proof.
  intros o l Hd Hin. unfold depends_before in Hd.
  destruct o; simpl in Hd; try lia; destruct l; simpl in Hin |- *; intuition congruence.
Qed.

(** ... and one law more, Order, which none of them holds. *)
Theorem order_at_relate_is_held_by_no_operation_before_it :
  In Order (governs Relate) /\ (forall o, depends_before o Relate -> ~ In Order (governs o)).
Proof.
  split.
  - simpl; auto.
  - intros o Hd Hin. unfold depends_before in Hd.
    destruct o; simpl in Hd; try lia; simpl in Hin; intuition congruence.
Qed.

(** The classes meet the operations.  A law of the class Derived governs exactly the inference. *)
Theorem a_derived_law_governs_exactly_the_inference :
  forall l o, law_class l = Derived -> (In l (governs o) <-> o = Synthesize).
Proof.
  intros l o Hc. destruct l; simpl in Hc; try discriminate. apply fiber_ExcludedMiddle.
Qed.

(** The operations held to load-bearing laws only are exactly the entry and the close. *)
Theorem only_load_bearing_laws_exactly_at_entry_and_close :
  forall o, (forall l, In l (governs o) -> law_class l = LoadBearing) <-> (o = Register \/ o = Reflect).
Proof.
  intro o. split.
  - intro Hall. destruct o; auto.
    + assert (E : law_class SufficientReason = LoadBearing) by (apply Hall; simpl; auto).
      discriminate E.
    + assert (E : law_class SufficientReason = LoadBearing) by (apply Hall; simpl; auto).
      discriminate E.
    + assert (E : law_class SufficientReason = LoadBearing) by (apply Hall; simpl; auto 6).
      discriminate E.
    + assert (E : law_class SufficientReason = LoadBearing) by (apply Hall; simpl; auto).
      discriminate E.
  - intros [E | E] l Hin; subst o; simpl in Hin; destruct Hin as [E | []]; subst l; reflexivity.
Qed.

(** A law of the class Meta is present exactly at the four operations between them. *)
Theorem a_meta_law_is_present_exactly_between_entry_and_close :
  forall o, (exists l, In l (governs o) /\ law_class l = Meta) <-> (o <> Register /\ o <> Reflect).
Proof.
  intro o. split.
  - intros [l [Hin Hc]]. destruct o; split; try discriminate;
      simpl in Hin; destruct Hin as [E | []]; subst l; discriminate Hc.
  - intros [H1 H2]. destruct o; try congruence;
      exists SufficientReason; (split; [ simpl; auto 6 | reflexivity ]).
Qed.

(** By the table Order governs two operations of the six. *)
Theorem order_governs_two_operations_of_six :
  length (filter (fun o => existsb (fun l => match l with Order => true | _ => false end) (governs o))
                 all_ops) = 2.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, second reading, step 52, December 2026.)
    1. Two tables.  governs is a table written by hand: operation -> list of laws.  law_class is
       a second table: law -> class.  The fibers (fiber_Identity ... fiber_Order), the cells
       (identity_brackets, sr_grounds_positing, relate_nodal), relate_max and the six principle
       lemmas read the first table; law_classes_2_1_2 reads the second.  Every operation is
       governed and every law governs (every_operation_is_governed,
       every_law_governs_some_operation).
    2. The classes and the operations.  laws_capstone names the laws one by one; law_class is not
       in its formula.  The two tables meet in three statements: a law of the class Derived
       governs exactly Synthesize (a_derived_law_governs_exactly_the_inference); the operations
       held to load-bearing laws only are exactly Register and Reflect
       (only_load_bearing_laws_exactly_at_entry_and_close); a law of the class Meta is present
       exactly at the four operations between them
       (a_meta_law_is_present_exactly_between_entry_and_close).
    3. Order.  order_throughgoing has two conjuncts: Order is in the cell of Synthesize, and
       Register is before Reflect in rank.  The second is one fact of the ranks and does not name
       governs.  By the table Order governs two operations of the six (fiber_Order,
       order_governs_two_operations_of_six).
    4. Relate.  It holds every law of the operations before it
       (relate_holds_every_law_of_the_operations_before_it) and Order besides, which none of
       them holds (order_at_relate_is_held_by_no_operation_before_it): the inheritance of the
       header is an inclusion, with one law added.
    5. sr_grounds_positing is three cells; a predicate of a positing operation is not in the
       file.
    6. In no formula of this file: that the validity of an operation is the condition of its law
       (the header says it: the necessity is the prose), and the grounds of the three classes of
       the laws.  They are the reading.
    PRICE: all 26 statements are closed under the global context. *)
