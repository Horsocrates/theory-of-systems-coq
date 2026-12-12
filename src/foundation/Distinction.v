(** * Distinction.v — Primary Distinction: the foundation of everything

E/R/R structure of the Distinction record (per Chapter 4 of Volume II):

  Roles (positions in the act of distinction):
    - positive  : the role of the distinguished side
    - negative  : the role of the background side
    - input position (parameter P in distinction_of)
    - output position (the constructed Distinction instance)

  Rules (concrete-layer rules; L1-L5 form the universal layer):
    - exclusive   : non-overlap rule for the two sides (L2)
    - exhaustive  : exhaustion rule for the two sides (L3, via classic)
    - mkDistinction          : rule of constructor application
    - constructive exclusive : rule realizing L2 without axioms
    - use of classic         : rule realizing L3 (requires the axiom)

  Elements (actual carriers, appearing only upon actualization):
    - the proposition placed into 'positive' (e.g. P in distinction_of)
    - the proposition placed into 'negative' (e.g. ~P in distinction_of)
    - the constructed Distinction instance as a whole

  Universal layer: L1-L4 as formulas over the record; L5 is not a formula of this file (see the closing note);
  derivation chain A = ∃ → Distinction → L1-L5 → P1-P4 → E/R/R.

STATUS: 20 Qed, 0 Admitted, 1 axiom (classic = L3; it enters only through distinction_of)
Author: Horsocrates | Date: March 2026
*)

From Stdlib Require Import QArith.
From Stdlib Require Import List.
Import ListNotations.

(** We use classical logic: this IS our formalization of L3 (Excluded Middle).
    The axiom is declared ONCE for the whole project — in the standard library,
    Classical_Prop.classic : forall P : Prop, P \/ ~ P — and is re-exported here
    and by ToS_Axioms.v (2026-11-13: this file used to declare its own copy of
    the same statement, `Axiom classic`; Print Assumptions then named two
    different axioms for one law). *)
From Stdlib Require Export Classical_Prop.

(* ========================================================================= *)
(*  FIRST PRINCIPLE: A = exists                                              *)
(* ========================================================================= *)

(** ★ STRUCTURE OF DISTINCTION

To exist = to exist determinately = to be distinguished from ¬A.

The record encodes two roles (positive, negative) and two rules
of the concrete layer (exclusive, exhaustive):

  - positive, negative : roles — names of the two sides
  - exclusive  (L2)    : rule — the two sides do not overlap
  - exhaustive (L3)    : rule — the two sides cover everything

Elements appear only at actualization: the propositions placed
into 'positive' and 'negative' by a concrete instance.
*)

(* ========================================================================= *)
(*  THE ACT OF DISTINCTION: A | ¬A                                          *)
(* ========================================================================= *)

(** ★ STRUCTURE OF DISTINCTION
    To exist = to exist determinately = to be distinguished from ¬A.
    The structure of distinction has TWO built-in properties:
    - exclusive (L2): A and ¬A don't overlap
    - exhaustive (L3): A or ¬A, nothing else *)

Record Distinction := mkDistinction {
positive   : Prop;  (** role: the distinguished side *)
negative   : Prop;  (** role: the background side *)
exclusive  : ~ (positive /\ negative);  (** rule: non-overlap (L2) *)
exhaustive : positive \/ negative;      (** rule: exhaustion (L3) *)
}.

(** Any Prop gives a Distinction (using classic = L3) *)
Definition distinction_of (P : Prop) : Distinction.
Proof.
  exact (mkDistinction P (~P)
    (fun H => match H with conj p np => np p end)
    (classic P)).
Defined.

Theorem every_prop_distinguishes : forall P : Prop,
  exists D : Distinction, positive D = P.
Proof. intro P. exists (distinction_of P). reflexivity. Qed.

(* ========================================================================= *)
(*  L1: IDENTITY / STABILITY                                                *)
(* ========================================================================= *)

(** A remains A through the act of distinction.
    In Coq: reflexivity of equality. *)

Theorem L1_stability : forall D : Distinction,
  positive D = positive D.
Proof. reflexivity. Qed.

Theorem L1_negative_stable : forall D : Distinction,
  negative D = negative D.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(*  L2: NON-CONTRADICTION / EXCLUSIVITY                                     *)
(* ========================================================================= *)

(** A and ¬A don't overlap. Built into the Distinction record. *)

Theorem L2_exclusivity : forall D : Distinction,
  ~ (positive D /\ negative D).
Proof. intros D. exact (exclusive D). Qed.

(* ========================================================================= *)
(*  L3: EXCLUDED MIDDLE / TOTALITY                                          *)
(* ========================================================================= *)

(** A ∨ ¬A: exhaustive. Built into the Distinction record. *)

Theorem L3_totality : forall D : Distinction,
  positive D \/ negative D.
Proof. intros D. exact (exhaustive D). Qed.

(* ========================================================================= *)
(*  L4: SUFFICIENT REASON / SELF-GROUNDING                                  *)
(* ========================================================================= *)

(** Reading: the distinction itself is sufficient reason for A ≠ ¬A.  The formula: one side
    excludes the other -- the field `exclusive` curried, the same statement as L2_exclusivity. *)

Theorem L4_self_grounding : forall D : Distinction,
  forall (p : positive D), ~ negative D.
Proof. intros D p n. apply (exclusive D). split; [exact p | exact n]. Qed.

(** Contrapositive: knowing negative gives reason to deny positive *)
Theorem L4_contrapositive : forall D : Distinction,
  negative D -> ~ positive D.
Proof. intros D n p. apply (exclusive D). split; [exact p | exact n]. Qed.

(* ========================================================================= *)
(*  L5: ORDER / HIERARCHY                                                   *)
(* ========================================================================= *)

(** L5 (a reading; this file has NO statement about order): the meta-level
    (Distinction as Record : Type) operates ON the object-level
    (positive, negative : Prop) -- the organizer is at higher level than
    the organized.  That Type stands over Prop is a fact of the language
    the record is written in, not a theorem proved here.
    Formulas about order: levels -- LawsFromDistinction.v (L5_hierarchy);
    the sides are not interchangeable -- AsymmetricDistinction.v. *)

(** Sequential order (a reading as well): the act of distinction (Distinction)
    presupposes the material being distinguished (positive, negative). *)

(* ========================================================================= *)
(*  UNIT: the first quantitative concept                                    *)
(* ========================================================================= *)

(** Reading: one distinction = one unit.  The formula: a list of n distinctions exists (closing note, 4) *)
Definition distinction_count (n : nat) : Prop :=
  exists (Ds : list Distinction), length Ds = n.

Lemma zero_distinctions : distinction_count 0.
Proof. exists []. reflexivity. Qed.

Lemma one_distinction_exists : distinction_count 1.
Proof. exists [mkDistinction True False (fun H => proj2 H) (or_introl I)]. reflexivity. Qed. (* witness: True | False, no axiom *)

Lemma two_distinctions_exist : distinction_count 2.
Proof. exists [mkDistinction True False (fun H => proj2 H) (or_introl I); mkDistinction False True (fun H => proj1 H) (or_intror I)]. reflexivity. Qed.

(** Distinction count is hereditary *)
Lemma distinction_count_succ : forall n,
  distinction_count n -> distinction_count (S n).
Proof.
  intros n [Ds Hlen].
  exists (mkDistinction True False (fun H => proj2 H) (or_introl I) :: Ds). simpl. rewrite Hlen. reflexivity.
Qed.

(** The predicate holds for every n: a list of any length exists *)
Lemma distinction_count_any : forall n, distinction_count n.
Proof.
  induction n.
  - exact zero_distinctions.
  - apply distinction_count_succ. exact IHn.
Qed.

(* ========================================================================= *)
(*  CO-CONSTITUTION: A and ¬A define each other                             *)
(* ========================================================================= *)

(** For EVERY distinction each side is the negation of the other: DistinctionCoDefinition.v (sides_codetermined) *)

(* CO-DEFINITION: A and ¬A obtain their definiteness together *)
(** Neither side of a distinction is determinate without the other.
    See Chapter 5 of Volume II for the full discussion of co-definition
    as structural simultaneity (distinct from mutual dependence, 
    equivalence, and mutual derivability). *)
  
(** June 2026: was `(P -> exists Q, Q = ~P) /\ (~P -> exists Q, Q = P)` —
    vacuous (the existentials hold with Q := ~P / Q := P regardless of the
    hypotheses, which were never used). The real content of co-definition:
    BOTH sides issue from ONE act of distinction — positive and negative
    of `distinction_of P` are simultaneously fixed by the single act. *)
Lemma co_constitution : forall P : Prop,
  positive (distinction_of P) = P /\ negative (distinction_of P) = ~ P.
Proof. intro P. split; reflexivity. Qed.

(** The sides of the distinction built from True *)
Lemma true_distinction_positive : positive (distinction_of True) = True.
Proof. reflexivity. Qed.

Lemma true_distinction_negative : negative (distinction_of True) = (~True).
Proof. reflexivity. Qed.

(** A Distinction from False *)
Lemma false_distinction_positive : positive (distinction_of False) = False.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(*  DECIDABILITY                                                            *)
(* ========================================================================= *)

(** From Distinction: the positive side of every distinction is decided -- by the two fields, without the axiom *)
Theorem distinction_decidable : forall D : Distinction, positive D \/ ~ positive D.
Proof. intro D. destruct (exhaustive D) as [p | n]; [left; exact p | right; intro p; exact (exclusive D (conj p n))]. Qed.

(** Distinction of a conjunction (an instance of every_prop_distinguishes) *)
Lemma distinction_and : forall P Q : Prop,
  exists D : Distinction, positive D = (P /\ Q).
Proof. intros. exists (distinction_of (P /\ Q)). reflexivity. Qed.

(** Distinction of a disjunction (an instance of every_prop_distinguishes) *)
Lemma distinction_or : forall P Q : Prop,
  exists D : Distinction, positive D = (P \/ Q).
Proof. intros. exists (distinction_of (P \/ Q)). reflexivity. Qed.

(** ★ FOUR PROPERTIES OF THE RECORD in one statement; L5 is not among the conjuncts (closing note, 1). The name is kept: it is cited. *)
Theorem five_properties_of_distinction : forall D : Distinction,
  (* L1: stability *) (positive D = positive D) /\
  (* L2: exclusivity *) (~ (positive D /\ negative D)) /\
  (* L3: totality *) (positive D \/ negative D) /\
  (* L4: self-grounding *) (positive D -> ~ negative D).
Proof.
  intro D. split; [| split; [| split]].
  - reflexivity.
  - exact (exclusive D).
  - exact (exhaustive D).
  - intros p n. apply (exclusive D). split; [exact p | exact n].
Qed.

(** Number of theorems and lemmas of this file (the same number stands in the STATUS line of the header) *)
Definition distinction_theorem_count := 20%nat.

(* ========================================================================= *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                        *)
(* ========================================================================= *)

(** (December 2026.  The note stands at the end so that the lines above
    keep their numbers: the tome cites them.)

    The record holds two propositions and two rules about them.  Every
    statement of this file about an arbitrary D is one of the two fields
    in some notation, or the reflexivity of equality.

    1. five_properties_of_distinction has FOUR conjuncts: reflexivity of
       equality (L1), the field `exclusive` (L2), the field `exhaustive`
       (L3) and `exclusive` in curried form (L4).  L5 is not a formula of
       this file.  The name is kept: the tome and ERRFromDistinction.v
       cite it.  Five laws in one statement, and each law by its own
       content: LawsFromDistinction.v (five_laws_from_distinction,
       laws_by_own_content).

    2. L4_self_grounding and L4_contrapositive are L2_exclusivity with the
       premises set apart: (p -> ~ n) <-> ~ (p /\ n) for any p and n
       (DistinctionCoDefinition.v, L4_form_iff_L2_form).  What the two
       fields give TOGETHER -- each side is the negation of the other,
       the sides are different, exactly one side holds -- stands, without
       axioms, in DistinctionCoDefinition.v (sides_codetermined,
       sides_distinct) and DistinctionSideRole.v (exactly_one_side_holds).

    3. L1_stability and L1_negative_stable are x = x: true of any term.

    4. distinction_count n says that a list of n distinctions exists.  It
       holds for every n (distinction_count_any); one and the same
       distinction may be repeated in the list.  Counting proper and the
       place of the number one: IndivisibleDistinction.v,
       CountingPresence.v.

    5. co_constitution unfolds the definition of distinction_of: one act
       puts P into one field and ~ P into the other.

    6. distinction_decidable (since December 2026): the positive side of
       every distinction is decided -- by the two fields, without the
       axiom.  The former formula under this name was
       `forall P : Prop, P \/ ~ P`, the axiom itself.  The two-sided
       form -- P is the positive side of some distinction exactly when
       P is decided -- is DistinctionCoDefinition.v
       (distinction_on_P_iff_decided).

    PRICE (by Print Assumptions).  The axiom classic enters through
    distinction_of only: the field `exhaustive` of the canonical
    distinction is `classic P`.  The compiler names the axiom under
    every_prop_distinguishes, co_constitution, distinction_and and
    distinction_or.  Every other statement of the file is closed under
    the global context. *)