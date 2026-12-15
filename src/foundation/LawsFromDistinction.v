(** * LawsFromDistinction.v — The five laws over Distinction: what is given and what is proved
    Elements: the record Distinction (two sides, two rules) and the type Level with its order
    Roles:    L2, L3 -- the two rules of the record; L4 (own content), L5 -- properties of the order of levels
    Rules:    laws_by_own_content (each law by its own content); five_laws_from_distinction (the bundle)
    Status:   Foundation File 2 of 4; what the formulas hold -- the closing note at the end of the file
    STATUS: 25 Qed, 0 Admitted, 0 new axioms
    Author: Horsocrates | Date: March 2026

    Given / derived (audit of Part I of the Mathematics volume, 2026-11-13:
    what each theorem of this file rests on; checked by Print Assumptions):
      L1 — reflexivity of the equality of the calculus ([x = x]);
      L2 for the sides  — GIVEN: the field [exclusive];
      L3 for the sides  — GIVEN: the field [exhaustive];
      L3 for an arbitrary proposition — the axiom [classic];
      L4 for the sides  — DERIVED from [exclusive] in one step; it is the
                          same formula as L2 ([L4_for_sides_is_exclusivity]);
      L4, own content   — groundedness: no infinite regress of grounds on
                          the hierarchy of levels ([L4_grounds_are_founded],
                          from foundation/MetaPairStrength.v); a surplus
                          over order ([laws_by_own_content], audit of the
                          foundation layer, 2026-12-06);
      L5 — theorems about the separate type [Level].
    What is derived from BOTH fields together (co-determination of the
    sides), the independence of the two fields, and "L3 = classic" as a
    two-way equivalence without axioms: foundation/DistinctionCoDefinition.v.
    Resting on Classical_Prop.classic here: Law_of_ExcludedMiddle and
    L4_double_negation. The other 23 are closed; one of them,
    L1_distinction_preserves, names distinction_of in its statement:
    the proof is closed, distinction_of itself is built with classic.
*)

From ToS Require Import foundation.Distinction.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import foundation.MetaPairStrength.

(** ★★★ THE FIVE LAWS AS STRUCTURAL PROPERTIES ★★★

    Reading: each law is an aspect of the one act of distinction,
    not an independent axiom.  In the formulas (see the header):
    L2 and L3 are GIVEN with the record -- they are its two rules;
    L4 (own content) and L5 are theorems about the order of levels;
    L3 for every proposition is the axiom classic; L1 is x = x.
    BEFORE this file L1-L5 were NAMES in comments; AFTER -- formulas. *)

(* ================================================================== *)
(*  L1: IDENTITY — Stability of the distinguished                    *)
(* ================================================================== *)

(** A = A: what is distinguished remains itself *)
Theorem Law_of_Identity : forall (A : Prop), A = A.
Proof. reflexivity. Qed.

(** Deeper: identity through the act of distinction *)
Theorem L1_through_distinction : forall D : Distinction,
  positive D = positive D /\
  negative D = negative D.
Proof. intro D; split; reflexivity. Qed.

(** Identity is preserved by the distinction operation *)
Theorem L1_distinction_preserves : forall P : Prop,
  positive (distinction_of P) = P.
Proof. reflexivity. Qed.

(* ================================================================== *)
(*  L2: NON-CONTRADICTION — Exclusivity                              *)
(* ================================================================== *)

Theorem Law_of_NonContradiction : forall (A : Prop),
  ~ (A /\ ~A).
Proof. intros A [Ha Hna]. exact (Hna Ha). Qed.

(** Through distinction: built into the Record *)
Theorem L2_from_distinction : forall D : Distinction,
  ~ (positive D /\ negative D).
Proof. exact L2_exclusivity. Qed.

(** The same formula as Law_of_NonContradiction, under a second name (distinction_of is not in it) *)
Theorem L2_canonical : forall P : Prop,
  ~ (P /\ ~P).
Proof. intros P [Hp Hnp]. exact (Hnp Hp). Qed.

(* ================================================================== *)
(*  L3: EXCLUDED MIDDLE — Totality (uses classic = our L3 axiom)     *)
(* ================================================================== *)

Theorem Law_of_ExcludedMiddle : forall (A : Prop), A \/ ~A.
Proof. exact classic. Qed.

(** Through distinction: built into the Record *)
Theorem L3_from_distinction : forall D : Distinction,
  positive D \/ negative D.
Proof. exact L3_totality. Qed.

(** L3 is not an EXTRA axiom: it IS our formalization of
    "distinction is exhaustive". classic = L3. *)

(* ================================================================== *)
(*  L4: SUFFICIENT REASON — Self-grounding                           *)
(* ================================================================== *)

(** L4 for the sides of one distinction: the same formula as L2
    ([L4_for_sides_is_exclusivity]). The own content of L4 --
    groundedness -- is [L4_grounds_are_founded] below. *)
Theorem Law_of_SufficientReason : forall D : Distinction,
  (positive D -> ~ negative D).
Proof. exact L4_self_grounding. Qed.

(** Contrapositive: the field exclusive once more *)
Theorem L4_contra : forall D : Distinction,
  negative D -> ~ positive D.
Proof. exact L4_contrapositive. Qed.

(** The L4 shape for the pair (P, ~P): a tautology, no axiom (distinction_of is not in the formula) *)
Theorem L4_canonical : forall P : Prop,
  P -> ~~P.
Proof. intros P Hp Hnp. exact (Hnp Hp). Qed.

(** Double negation: from L3 alone (classic); L4 takes no part in the proof (see the closing note) *)
Theorem L4_double_negation : forall P : Prop,
  ~~P -> P.
Proof.
  intros P Hnn.
  destruct (classic P) as [Hp | Hnp].
  - exact Hp.
  - exfalso. exact (Hnn Hnp).
Qed.

(* ================================================================== *)
(*  L5: ORDER — Hierarchical structure (from Level)                  *)
(* ================================================================== *)

(** Reading: distinction has inherent hierarchy.  The formulas below are
    properties of the type Level (Core_ERR); no formula of this file connects
    Level to the record Distinction.  Key property: irreflexivity. *)

Theorem L5_hierarchy : forall l : Level, ~ (l << l).
Proof. exact level_lt_irrefl. Qed.

Theorem L5_transitivity : forall l1 l2 l3 : Level,
  l1 << l2 -> l2 << l3 -> l1 << l3.
Proof. exact level_lt_trans. Qed.

(** L5 concrete: L1 << L2 *)
Theorem L5_concrete : L1 << L2.
Proof. exact L1_lt_L2. Qed.

(** L5 chain: L1 << L2 << L3 *)
Theorem L5_chain : L1 << L2 /\ L2 << L3.
Proof. split; [exact L1_lt_L2 | exact L2_lt_L3]. Qed.

(** The depth measure: level_depth strictly grows along << (Core_ERR's level_lt_depth;
    June 2026: was `exists n, level_depth l = n`, vacuous).  The name keeps the earlier
    reading.  The absence of infinite descent in its own form: L4_grounds_are_founded
    below; on the levels it is derived from this measure (MetaPairStrength.v, level_lt_wf). *)
Theorem L5_no_infinite_descent : forall l1 l2 : Level,
  l1 << l2 -> (level_depth l1 < level_depth l2)%nat.
Proof. exact level_lt_depth. Qed.

(* ================================================================== *)
(*  L4, OWN CONTENT: every chain of grounds is founded                *)
(* ================================================================== *)

(** For the two sides of ONE distinction the L4 shape "one side grounds
    the denial of the other" is the same formula as L2. *)
Theorem L4_for_sides_is_exclusivity : forall D : Distinction,
  (positive D -> ~ negative D) <-> ~ (positive D /\ negative D).
Proof.
  intro D. split.
  - intros H [hp hn]. exact (H hp hn).
  - intros H hp hn. exact (H (conj hp hn)).
Qed.

(** What L4 adds to L2 concerns how the distinguished STANDS ON its
    grounds: every chain of grounds is founded (no infinite regress).
    On the hierarchy of levels (the grounds here are the levels, ordered by <<) this is a theorem with no premise. *)
Theorem L4_grounds_are_founded :
  forall f : nat -> Level, ~ (forall n : nat, f (S n) << f n).
Proof. exact no_infinite_level_regress. Qed.

(** The laws, each by its own content.  L1 is the equality of the
    calculus, given with the language (see the header): it is not a
    conjunct here. *)
Theorem laws_by_own_content :
  (* L2 and L3: the two fields of the record -- the sides of a distinction *)
  (forall D : Distinction,
      ~ (positive D /\ negative D) /\ (positive D \/ negative D))
  (* L4: groundedness -- no infinite regress of grounds in the hierarchy *)
  /\ (forall f : nat -> Level, ~ (forall n : nat, f (S n) << f n))
  (* L5: order -- the hierarchy is a strict order *)
  /\ strict_order level_lt
  (* L4 is a surplus over L5: a strict order need not be founded *)
  /\ (exists (V : Type) (R : V -> V -> Prop),
        strict_order R /\ has_infinite_descent R).
Proof.
  split; [ | split; [ | split ] ].
  - intro D. split; [ exact (exclusive D) | exact (exhaustive D) ].
  - exact no_infinite_level_regress.
  - split; [ exact level_lt_irrefl | exact level_lt_trans ].
  - exact order_does_not_give_anti_regress.
Qed.

(* ================================================================== *)
(*  THE BUNDLE: five formulas in one statement (reading: aspects)     *)
(* ================================================================== *)

(** ★ The bundle.  About the record D it holds the two rules (the L2 and L3
    conjuncts are the fields); the L1 conjunct is reflexivity, the L4 conjunct is
    the L2 formula, the L5 conjunct does not read D (it is about the type Level).
    Each law by its own content: [laws_by_own_content] above. *)
Theorem five_laws_from_distinction : forall D : Distinction,
  (* L1: stability  *) (positive D = positive D /\ negative D = negative D) /\
  (* L2: exclusivity *) (~ (positive D /\ negative D)) /\
  (* L3: totality   *) (positive D \/ negative D) /\
  (* L4: self-grounding *) (positive D -> ~ negative D) /\
  (* L5: hierarchy  *) (forall l : Level, ~ (l << l)).
Proof.
  intro D. split; [|split; [|split; [|split]]].
  - split; reflexivity.
  - exact (exclusive D).
  - exact (exhaustive D).
  - intros p n. apply (exclusive D). split; [exact p | exact n].
  - intro l. exact (level_lt_irrefl l).
Qed.

(** ★ The two rules of the record are jointly satisfiable: there is a distinction whose positive
    side holds.  The witness is given directly (sides True / False), no axiom (2026-11-13: it was
    [distinction_of True]).  The name keeps the earlier reading; L1, L4 (own content), L5 are not conjuncts. *)
Theorem laws_consistent :
  exists D : Distinction,
    positive D /\
    ~ negative D.
Proof.
  exists (mkDistinction True False (fun H => proj2 H) (or_introl I)).
  split.
  - exact I.
  - intro f. exact f.
Qed.

(** ★ L3-independence, internal form: exclusivity does not give exhaustion.
    There is a pair of sides for which L2 holds while L3 fails (both sides false — the "third way");
    the L1, L4, L5 conjuncts: x = x, the L2 formula, a statement that does not read p, n. No axiom.
    (2026-11-13: the former statement,
       (forall D, positive D \/ negative D) -> forall P, P \/ ~ P,
    discarded its premise and took the conclusion from `classic`.)
    The other half — the content of L3 coincides with `classic` — is the
    two-way, axiom-free equivalence every_prop_distinguishes_iff_EM in
    foundation/DistinctionCoDefinition.v. The meta-claim that constructive
    logic lacks L3 stays genuinely meta: this theorem is about a pair of
    sides, not about the calculus. *)
Theorem L3_independence :
  exists p n : Prop,
    (* L1 *) (p = p /\ n = n) /\
    (* L2 *) ~ (p /\ n) /\
    (* L4 *) (p -> ~ n) /\
    (* L5 *) (forall l : Level, ~ (l << l)) /\
    (* L3 fails *) ~ (p \/ n).
Proof.
  exists False, False.
  split; [| split; [| split; [| split]]].
  - split; reflexivity.
  - intros [f _]. exact f.
  - intros f _. exact f.
  - exact level_lt_irrefl.
  - intros [f | f]; exact f.
Qed.

(** ★ L1+L2 for the sides: x = x and the field exclusive *)
Theorem L1_L2_combined : forall D : Distinction,
  positive D = positive D /\ ~ (positive D /\ negative D).
Proof.
  intro D. split.
  - reflexivity.
  - exact (exclusive D).
Qed.

(** ★ L3+L4 for the sides: the field exhaustive and the L4 shape (= the L2 formula); groundedness: L4_grounds_are_founded *)
Theorem L3_L4_combined : forall D : Distinction,
  (positive D \/ negative D) /\ (positive D -> ~ negative D).
Proof.
  intro D. split.
  - exact (exhaustive D).
  - exact (L4_self_grounding D).
Qed.

Definition laws_theorem_count := 25%nat.

(* ================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                 *)
(* ================================================================== *)

(** (December 2026.  The note stands at the end so that the lines above
    keep their numbers: the tome cites them.)

    The file speaks about two structures: the record Distinction (two
    sides, two rules) and the type Level with its order <<.  No formula
    of this file connects the two.

    1. About the record: L2_from_distinction and L3_from_distinction are
       its two fields.  Law_of_SufficientReason, L4_contra, L3_L4_combined
       and L1_L2_combined repeat them in other notation.  What the two
       fields give TOGETHER -- each side is the negation of the other,
       exactly one side holds -- stands in DistinctionCoDefinition.v and
       DistinctionSideRole.v.

    2. About any proposition: Law_of_NonContradiction (= L2_canonical) and
       L4_canonical are tautologies, no axiom; Law_of_ExcludedMiddle is
       the axiom classic; L4_double_negation is proved from classic
       alone.  Double negation for all P at once IS the excluded middle
       (AsymmetricDistinction.v, way_back_is_excluded_middle).

    3. L1: Law_of_Identity and L1_through_distinction are x = x;
       L1_distinction_preserves unfolds the definition of distinction_of.

    4. About the levels: L5_hierarchy and L5_transitivity (a strict
       order), L5_concrete and L5_chain (three named levels),
       L5_no_infinite_descent (the depth measure), L4_grounds_are_founded
       (no infinite descent; derived from the depth measure in
       MetaPairStrength.v).  That foundedness is a surplus over a strict
       order: the fourth conjunct of laws_by_own_content.

    5. five_laws_from_distinction is the bundle: about D it holds the two
       fields.  laws_consistent: the two fields are satisfiable together.
       L3_independence: exclusivity does not give exhaustion.  Each law
       by its own content: laws_by_own_content.

    PRICE (by Print Assumptions).  The compiler names the axiom classic
    under Law_of_ExcludedMiddle and L4_double_negation; the other 23
    statements are closed under the global context. *)
