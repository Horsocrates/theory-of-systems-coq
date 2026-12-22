(** * ERRCombinationCalculus.v — the COMBINATION CALCULUS of the three tiers: when systems combine to
      form a new system, each tier combines by a DIFFERENT operation; read together, the operations
      grow MORE CONSTRAINED — Elements (free product), Roles (product baseline that a relation on pairs
      can exceed, plus sequential composition), Rules (gated meet in the refinement order).

    This continues the rank asymmetry (ERRRankAsymmetry.v: "Rules gate") as a list of operations: the
    asymmetry is not just that Rules gate composability — the THREE TIERS each combine by an
    operation of a DIFFERENT character.  Read from the bottom up, the character is more constrained:
      Elements:  product (x)        — UNCONDITIONAL (every pair of elements exists);
      Roles:     prod_rel (product) — a BASELINE that a relation on pairs can STRICTLY EXCEED;
                 rcomp (sequential) — Roles also have an algebra (associative, unital);
      Rules:     cmeet (meet)       — GATED by product_closed: connex is not product-closed.

    Anatomy of each constituent (the orders/algebras), then the combination law per tier.

    ============================== E/R/R разбор ==============================
    Rules (the generative rule first):
      (1) on combining systems, each tier combines by a DIFFERENT operation; the growth of constraint
          up the tiers is a reading of the list below;
      (2) Elements combine by the product, UNCONDITIONALLY (every pair exists);
      (3) Roles combine by the prod_rel baseline, which a relation on pairs can STRICTLY EXCEED
          (the example is the full relation); Roles also compose SEQUENTIALLY (rcomp: associative, unital);
      (4) Rules combine by the meet cmeet, GATED by product_closed (connex is not product-closed).
    Roles (L4): cstronger/cmeet (the Rules order + meet); rsub/rcomp (the Roles order + algebra); the
      product type (Elements).
    Elements (L1+P4): Constitutions; relations; carriers; the concrete witnesses bool / eq / the full
      relation / equivalence / connex.
    P4 diagnostic (could it be otherwise?):
      the answer DIFFERS per tier: Elements no (the product is forced — every pair exists),
      Roles yes-above-the-baseline (a larger relation on pairs exists), Rules constrained (connex
      is not product-closed).  The three tiers have no common measure here: the gradient is a reading.
    Honesty wall:
      this is the abstract tier (orders, meets, the gate), continuing ERRRankAsymmetry from "Rules gate"
      to "each tier combines by its own operation".  The file proves a meet and a top of the refinement
      order; no join is built, and the product-closed Rules are shown closed under meet only.  cmeet is
      the meet, NOT a claim that every composite's Rule IS the meet.  product_closed is one condition on
      both factors; whether a list of rules can be obeyed together is a separate question.  0 axioms.

    STATUS: 13 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From ToS Require Import TheoryOfSystems_Core_ERR.    (* Constitution, TrivialConstitution, EquivalenceConstitution *)
From ToS Require Import foundation.ERRComposition.    (* prod_rel, product_closed, ConnexConstitution + the gate lemmas *)

(* ===================================================================== *)
(*  ELEMENTS — the free tier: combine by the product, unconditionally     *)
(* ===================================================================== *)

(** ★ Elements combine FREELY: for any two carriers, every pair of elements exists as a combined
    element (the product type is total — no constraint).  Contrast Rules (gated, below). *)
Lemma elements_combine_free : forall (A B : Type) (a : A) (b : B),
  exists p : A * B, fst p = a /\ snd p = b.
Proof. intros A B a b. exists (a, b). split; reflexivity. Qed.

(* ===================================================================== *)
(*  ROLES — the middle tier: an order, a meet-baseline + emergence,        *)
(*          and a sequential composition algebra                          *)
(* ===================================================================== *)

(** The Roles order: relation inclusion. *)
Definition rsub {D : Type} (R1 R2 : D -> D -> Prop) : Prop :=
  forall x y, R1 x y -> R2 x y.

(** ★ The Roles order is a preorder (reflexive + transitive) — the anatomy of the Roles tier. *)
Lemma rsub_refl : forall {D} (R : D -> D -> Prop), rsub R R.
Proof. intros D R x y H. exact H. Qed.

Lemma rsub_trans : forall {D} (R S T : D -> D -> Prop), rsub R S -> rsub S T -> rsub R T.
Proof. intros D R S T H1 H2 x y H. apply H2. apply H1. exact H. Qed.

(** Sequential role composition (the algebra of Roles: a role followed by a role). *)
Definition rcomp {D : Type} (R S : D -> D -> Prop) : D -> D -> Prop :=
  fun x z => exists y, R x y /\ S y z.

(** The identity role. *)
Definition rid {D : Type} : D -> D -> Prop := @eq D.

(** ★★ Sequential role composition is ASSOCIATIVE. *)
Lemma rcomp_assoc : forall (D : Type) (R S T : D -> D -> Prop) (x z : D),
  rcomp (rcomp R S) T x z <-> rcomp R (rcomp S T) x z.
Proof.
  intros D R S T x z. unfold rcomp. split.
  - intros [y [[w [HRxw HSwy]] HTyz]]. exists w. split; [ exact HRxw | ]. exists y. split; [ exact HSwy | exact HTyz ].
  - intros [w [HRxw [y [HSwy HTyz]]]]. exists y. split; [ | exact HTyz ]. exists w. split; [ exact HRxw | exact HSwy ].
Qed.

(** ★ The identity role is a LEFT unit for sequential composition. *)
Lemma rcomp_id_l : forall (D : Type) (R : D -> D -> Prop) (x y : D), rcomp rid R x y <-> R x y.
Proof.
  intros D R x y. unfold rcomp, rid. split.
  - intros [z [Hxz HRzy]]. subst z. exact HRzy.
  - intro H. exists x. split; [ reflexivity | exact H ].
Qed.

(** ★ The identity role is a RIGHT unit for sequential composition. *)
Lemma rcomp_id_r : forall (D : Type) (R : D -> D -> Prop) (x y : D), rcomp R rid x y <-> R x y.
Proof.
  intros D R x y. unfold rcomp, rid. split.
  - intros [z [HRxz Hzy]]. subst z. exact HRxz.
  - intro H. exists y. split; [ exact H | reflexivity ].
Qed.

(** ★★ EMERGENCE: the composite's Roles can STRICTLY EXCEED the product baseline — the whole relates
    pairs that the parts' product does not.  (prod_rel eq eq is the baseline; the full relation is a
    legitimate composite Roles that strictly contains it — e.g. it relates (true,false) and
    (false,true), which the baseline does not.)  Roles-combination is NOT determined by the parts. *)
Lemma roles_super_additive :
  exists (m1 m2 : bool -> bool -> Prop) (R : (bool * bool) -> (bool * bool) -> Prop),
    rsub (prod_rel m1 m2) R /\ ~ rsub R (prod_rel m1 m2).
Proof.
  exists (@eq bool), (@eq bool), (fun _ _ => True). split.
  - intros x y H. exact I.
  - intro Hsub. specialize (Hsub (true, false) (false, true) I).
    destruct Hsub as [He _]. discriminate He.
Qed.

(* ===================================================================== *)
(*  RULES — the top tier: a refinement ORDER with a MEET, and a GATE        *)
(* ===================================================================== *)

(** The Rules order: a Constitution refines another if everything it accepts, the other accepts. *)
Definition cstronger (C1 C2 : Constitution) : Prop :=
  forall (D : Type) (R : D -> D -> Prop), C1 D R -> C2 D R.

(** The meet of two Constitutions: accept iff BOTH accept. *)
Definition cmeet (C1 C2 : Constitution) : Constitution :=
  fun D R => C1 D R /\ C2 D R.

(** ★ The meet is a lower bound: it refines each factor. *)
Lemma cmeet_refines_l : forall C1 C2, cstronger (cmeet C1 C2) C1.
Proof. intros C1 C2 D R [H _]. exact H. Qed.

Lemma cmeet_refines_r : forall C1 C2, cstronger (cmeet C1 C2) C2.
Proof. intros C1 C2 D R [_ H]. exact H. Qed.

(** ★★ The meet is the GREATEST lower bound: any common refinement refines the meet. *)
Lemma cmeet_glb : forall (C C1 C2 : Constitution),
  cstronger C C1 -> cstronger C C2 -> cstronger C (cmeet C1 C2).
Proof. intros C C1 C2 H1 H2 D R HC. split; [ apply H1 | apply H2 ]; exact HC. Qed.

(** ★ TrivialConstitution is the TOP of the refinement order (everything refines it). *)
Lemma trivial_top : forall C, cstronger C TrivialConstitution.
Proof. intros C D R _. exact I. Qed.

(** ★★ The COMBINABLE Rules (the product-closed ones) are themselves closed under meet.  Closure under
    a join is not claimed.  So the gate is structured: combinability is preserved by meet. *)
Lemma cmeet_product_closed : forall C1 C2,
  product_closed C1 -> product_closed C2 -> product_closed (cmeet C1 C2).
Proof.
  intros C1 C2 P1 P2 D1 R1 D2 R2 H1 H2.
  destruct H1 as [H1a H1b]. destruct H2 as [H2a H2b].
  split; [ apply P1 | apply P2 ]; assumption.
Qed.

(* ===================================================================== *)
(*  CAPSTONE — the combination calculus (increasing constraint up the tiers) *)
(* ===================================================================== *)

(** ★★★ THE COMBINATION CALCULUS: when systems combine to form a new system, each tier combines by a
    different operation:
      (Elements, FREE)   every pair of elements exists — the product is unconditional;
      (Roles, BASELINE)  a relation on pairs can STRICTLY EXCEED the componentwise product;
      (Roles, ALGEBRA)   Roles also compose sequentially, with the identity a left unit;
      (Rules, MEET)      under refinement, cmeet is the greatest lower bound ...
      (Rules, CLOSURE)   ... the combinable (product-closed) Rules are closed under meet ...
      (Rules, GATED)     ... and the gate is real: equivalence is product-closed, connex is not.
    Elements free, Roles baseline-with-excess, Rules gated meet — the growth of constraint is a reading. *)
Theorem err_combination_calculus :
  (forall (A B : Type) (a : A) (b : B), exists p : A * B, fst p = a /\ snd p = b)
  /\ (exists (m1 m2 : bool -> bool -> Prop) (R : (bool * bool) -> (bool * bool) -> Prop),
        rsub (prod_rel m1 m2) R /\ ~ rsub R (prod_rel m1 m2))
  /\ (forall (D : Type) (R : D -> D -> Prop) (x y : D), rcomp rid R x y <-> R x y)
  /\ (forall (C C1 C2 : Constitution), cstronger C C1 -> cstronger C C2 -> cstronger C (cmeet C1 C2))
  /\ (forall C1 C2, product_closed C1 -> product_closed C2 -> product_closed (cmeet C1 C2))
  /\ (product_closed EquivalenceConstitution /\ ~ product_closed ConnexConstitution).
Proof.
  split; [ exact elements_combine_free | ].
  split; [ exact roles_super_additive | ].
  split; [ exact rcomp_id_l | ].
  split; [ exact cmeet_glb | ].
  split; [ exact cmeet_product_closed | ].
  split; [ exact equiv_product_closed | exact connex_not_product_closed ].
Qed.

Print Assumptions err_combination_calculus.

(* ========================================================================= *)
(*  SUMMARY                                                                    *)
(*  13 Qed, 0 Admitted, 0 axioms.                                            *)
(*  The COMBINATION CALCULUS: each tier combines by a different operation of   *)
(*  increasing constraint.  ELEMENTS — elements_combine_free (product, every   *)
(*  pair exists, unconditional).  ROLES — rsub (order: rsub_refl/trans),       *)
(*  rcomp (sequential algebra: rcomp_assoc/id_l/id_r), roles_super_additive    *)
(*  (EMERGENCE: composite Roles strictly exceed the prod_rel baseline).  RULES *)
(*  — cstronger/cmeet (refinement order: cmeet_refines_l/r, cmeet_glb,         *)
(*  trivial_top), cmeet_product_closed (combinable Rules: closed by meet), and *)
(*  the GATE (equiv_product_closed YES, connex_not_product_closed NO).         *)
(*  Capstone err_combination_calculus.  Extends ERRRankAsymmetry "Rules gate"  *)
(*  as a list: Elements free, Roles baseline+excess, Rules gated (a reading).  *)
(*  HONEST: abstract tier; concrete witnesses; no join is built, closure of    *)
(*  the combinable Rules is under meet only; cmeet is not the claim that every  *)
(*  composite Rule IS the meet.                                               *)
(* ========================================================================= *)
