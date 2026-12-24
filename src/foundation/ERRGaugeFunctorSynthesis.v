(** * ERRGaugeFunctorSynthesis.v — Synthesis: from a distinction to an ERR object, its endomorphisms, automorphisms and a generator count
    Elements: nd_to_err (from category/ERRCategoryRecord.v), distinction_is_category, gauge_is_automorphism, generators_match_sm
    Roles:    Distinction → ERRObject → ERRBMorphism → ERRAutomorphism → generator count
    Rules:    bounded endomorphisms of one object: identity and associativity;
              automorphisms of one object: identity, associativity, left inverse
    STATUS:   9 Qed, 0 Admitted, 0 axioms (all declarations closed under the global context)
    Author:   Horsocrates | Date: April 2026

    WHAT IS PROVED HERE:
    nd_to_err assigns an ERR object to a nested distinction and a depth (an
    assignment on objects). On each ERR object the bounded endomorphisms have
    identity and associative composition, and the automorphisms satisfy the
    group laws. The number N²-1 is the definition aut_generator_count
    (foundation/ERRAutomorphism.v); generators_match_sm is arithmetic over
    that definition: 8 + 3 + 1 = 12.

    WHAT IS PROVED ELSEWHERE (category/ERRCategoryRecord.v):
    E/R/R as an instance of the record Category with arrows between different
    objects; the automorphisms of every object nd_to_err produces are trivial,
    so the number N²-1 is not read from these automorphism groups.

    HORIZON: the derivation of N²-1 from a group, and the identification
    with SU(N) (continuous structure).
*)

From Stdlib Require Import PeanoNat Lia.
From ToS Require Import category.ERRCategoryRecord.
From ToS Require Import foundation.ERRCategory.
From ToS Require Import foundation.ERRAutomorphism.
From ToS Require Import foundation.NestedDistinction.

(* ================================================================ *)
(*  DISTINCTION → ERR OBJECT                                         *)
(* ================================================================ *)

(** Every nested distinction gives an ERR object: the definition nd_to_err
    stands in category/ERRCategoryRecord.v (imported above).  It was moved
    there on 24.12.2026, unchanged, so that the mathematics file does not
    import this one. *)

Lemma nd_to_err_primary :
  eo_nroles (nd_to_err sm_distinction 0) = 2%nat.
Proof. reflexivity. Qed.

Lemma nd_to_err_ternary :
  eo_nroles (nd_to_err sm_distinction 1) = 3%nat.
Proof. reflexivity. Qed.

Lemma nd_to_err_reflexive :
  eo_nroles (nd_to_err sm_distinction 2) = 1%nat.
Proof. reflexivity. Qed.

(* ================================================================ *)
(*  GENERATOR COUNT = GAUGE GENERATORS                               *)
(* ================================================================ *)

(** aut_generator_count matches gauge_generators from NestedDistinction.v *)
Lemma aut_eq_gauge : forall n,
  aut_generator_count n = gauge_generators n.
Proof.
  intro n. unfold aut_generator_count, gauge_generators. reflexivity.
Qed.

(** SM generators via automorphism path *)
Lemma sm_generators_via_aut :
  aut_generator_count (eo_nroles (nd_to_err sm_distinction 1))
  + aut_generator_count (eo_nroles (nd_to_err sm_distinction 0))
  + u1_aut_generators = 12%nat.
Proof. reflexivity. Qed.

(* ================================================================ *)
(*  THE CHAIN: Distinction → Category → Aut → Generators → SM       *)
(* ================================================================ *)

(** Step 1: Distinction has categorical structure (identity + composition) *)
Theorem distinction_is_category :
  (forall A i, ebm_map A (err_bid A) i = i) /\
  (forall A f g h i,
    ebm_map A (err_bcompose A h (err_bcompose A g f)) i =
    ebm_map A (err_bcompose A (err_bcompose A h g) f) i).
Proof.
  split.
  - exact err_bid_is_id.
  - exact err_bcompose_assoc.
Qed.

(** Step 2: Automorphisms form a group *)
Theorem gauge_is_automorphism :
  (* Identity *)
  (forall A i, ebm_map A (ea_forward A (err_aut_id A)) i = i) /\
  (* Associativity *)
  (forall A f g h i,
    ebm_map A (ea_forward A (err_aut_compose A h (err_aut_compose A g f))) i =
    ebm_map A (ea_forward A (err_aut_compose A (err_aut_compose A h g) f)) i) /\
  (* Inverse *)
  (forall A f i, (i < eo_size A)%nat ->
    ebm_map A (ea_forward A (err_aut_compose A (err_aut_inv A f) f)) i = i).
Proof.
  split; [exact err_aut_id_is_id |
  split; [exact aut_compose_assoc |
  exact aut_inv_left]].
Qed.

(** Step 3: Generator count matches SM *)
Theorem generators_match_sm :
  aut_generator_count 3 = 8%nat /\
  aut_generator_count 2 = 3%nat /\
  u1_aut_generators = 1%nat /\
  (8 + 3 + 1 = 12)%nat.
Proof.
  split; [reflexivity |
  split; [reflexivity |
  split; [reflexivity |
  reflexivity]]].
Qed.

(* ================================================================ *)
(*  GRAND SYNTHESIS                                                   *)
(* ================================================================ *)

Theorem err_gauge_synthesis :
  (* (1) Distinction → ERR objects with roles [2, 3, 1] *)
  eo_nroles (nd_to_err sm_distinction 0) = 2%nat /\
  eo_nroles (nd_to_err sm_distinction 1) = 3%nat /\
  eo_nroles (nd_to_err sm_distinction 2) = 1%nat /\
  (* (2) ERR objects form a category *)
  (forall A i, ebm_map A (err_bid A) i = i) /\
  (* (3) Automorphisms form groups *)
  (forall A i, ebm_map A (ea_forward A (err_aut_id A)) i = i) /\
  (* (4) N²-1 generators match gauge_generators *)
  (forall n, aut_generator_count n = gauge_generators n) /\
  (* (5) SM total = 12 *)
  (aut_generator_count 3 + aut_generator_count 2 + u1_aut_generators = 12)%nat.
Proof.
  split; [reflexivity |
  split; [reflexivity |
  split; [reflexivity |
  split; [exact err_bid_is_id |
  split; [exact err_aut_id_is_id |
  split; [exact aut_eq_gauge |
  reflexivity]]]]]].
Qed.

(**
  WHAT THIS PROVES:
  Distinction → ERRObject (finite role structure); on each object, bounded
  endomorphisms with identity and associative composition; automorphisms with
  the group laws; arithmetic over the definition aut_generator_count:
  8 + 3 + 1 = 12.

  WHAT STAYS A HORIZON:
  — The number N²-1 as a property of a group: for the objects nd_to_err
    produces the automorphism groups are trivial
    (category/ERRCategoryRecord.v, automorphisms_of_objects_from_distinction_trivial);
    here N²-1 enters as a definition.
  — The identification of Aut(ERR_N) with SU(N): it needs continuous structure.
  — The uniqueness of the [3,2,1] nesting.
*)
