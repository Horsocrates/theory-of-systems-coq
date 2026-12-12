(** * LevelEmbeddingEquivalence.v — Neighbouring levels: what isomorphism sees and what identity sees

    Theory of Systems — Part XIV (Category of Systems), layer src/category/

    Elements: systems of two neighbouring levels; the level witness carried by
              the criterion of a system; morphisms of systems.
    Roles:    embed      -> lifts a system one level up and KEEPS its witness;
              rewitness  -> lowers a system one level down and REPLACES its
                            witness by the level just below;
              isomorphism      -> compares carrier and criterion predicate;
              Leibniz identity -> compares the witness as well.
    Rules:    a morphism of systems is a map of carriers that preserves the
              criterion predicate — the witness is not mentioned in it;
              embed keeps the witness, so the witness of an embedded system is
              strictly below the lower level (P1: no level is below itself).
    Status:   embed is full and faithful at every level; above the bottom level
              it is essentially surjective, and the levels LS L and LS (LS L)
              are equivalent categories (CatEquiv with explicit inverses); at
              the bottom level there is no system at all, hence no equivalence
              there; the P1 obstruction lives at the level of IDENTITY of the
              witness: the unforgettable system is isomorphic to an embedded
              one and equal to none; up to identity the image of embed is
              exactly the forgettable part of the upper level.

    P4 diagnostic (could it be otherwise?): the witness of a system could be any
    level below its own — it is a free label of the system; the carrier and the
    predicate are what a morphism is forced to respect.  Hence the witness is
    visible to identity and invisible to isomorphism: the same separation as
    P3_strictly_stronger_than_iso (ERR_Categorical.v), now between levels.

    Builds on: LevelFunctors.v (embed, forget, P1 obstruction),
               category/EquivalenceOfCategories.v (CatEquiv, is_full,
               is_faithful, is_ess_surjective).

    STATUS: 20 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Eqdep_dec.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import SystemMorphism.
From ToS Require Import UniversePolymorphism.
From ToS Require Import stdlib.Category.
From ToS Require Import stdlib.Functor.
From ToS Require Import SystemCategory.
From ToS Require Import LevelFunctors.
From ToS Require Import category.EquivalenceOfCategories.

(* ================================================================= *)
(*  PART I: embed is full and faithful at every level (2 Qed)        *)
(* ================================================================= *)

(** Every morphism between embedded systems comes from a morphism below:
    the carriers are the same types, the criterion predicates are the same. *)
Theorem embed_full : forall (L : Level),
  is_full (SystemCat L) (SystemCat (LS L)) (EmbedFunctor L).
Proof.
  intros L a b h.
  exists (mkSystemMorphism L a b (sm_map (LS L) _ _ h) (sm_preserves (LS L) _ _ h)).
  intros e. reflexivity.
Qed.

(** Faithfulness of embed in the functor form (from embed_faithful). *)
Theorem embed_faithful_functor : forall (L : Level),
  is_faithful (SystemCat L) (SystemCat (LS L)) (EmbedFunctor L).
Proof.
  intros L a b f g H. exact (embed_faithful L a b f g H).
Qed.

(* ================================================================= *)
(*  PART II: rewitness — the total way down (2 Qed, 1 Defined)       *)
(* ================================================================= *)

(** Lower a system from LS (LS L) to LS L: same carrier, same predicate, same
    bounds; the witness is REPLACED by L, which is below LS L.  Unlike
    forget_obj (which keeps the witness and therefore needs is_forgettable),
    this is defined on every system of the upper level. *)
Definition rewitness_obj (L : Level) (T : System (LS (LS L))) : System (LS L) :=
  mkSystem (LS L)
    (mkCriterion (LS L)
      (crit_domain (LS (LS L)) (sys_criterion (LS (LS L)) T))
      (crit_predicate (LS (LS L)) (sys_criterion (LS (LS L)) T))
      L
      (level_lt_LS L))
    (sys_pos_bound (LS (LS L)) T)
    (sys_uniqueness (LS (LS L)) T).

Lemma rewitness_obj_elem_eq : forall (L : Level) (T : System (LS (LS L))),
  ElemOf (LS L) (rewitness_obj L T) = ElemOf (LS (LS L)) T.
Proof.
  intros L T. reflexivity.
Qed.

Lemma rewitness_obj_witness : forall (L : Level) (T : System (LS (LS L))),
  crit_level_witness (LS L) (sys_criterion (LS L) (rewitness_obj L T)) = L.
Proof.
  intros L T. reflexivity.
Qed.

(** A morphism is lowered by the same map of carriers. *)
Definition rewitness_mor (L : Level) (T1 T2 : System (LS (LS L)))
  (f : SystemMorphism (LS (LS L)) T1 T2)
  : SystemMorphism (LS L) (rewitness_obj L T1) (rewitness_obj L T2) :=
  mkSystemMorphism (LS L) (rewitness_obj L T1) (rewitness_obj L T2)
    (sm_map (LS (LS L)) T1 T2 f)
    (sm_preserves (LS (LS L)) T1 T2 f).

(** The total functor down: Sys(LS (LS L)) -> Sys(LS L). *)
Definition RewitnessFunctor (L : Level)
  : Functor (SystemCat (LS (LS L))) (SystemCat (LS L)).
Proof.
  apply (mkFunctor (SystemCat (LS (LS L))) (SystemCat (LS L))
    (rewitness_obj L)
    (fun T1 T2 (f : SystemMorphism (LS (LS L)) T1 T2) => rewitness_mor L T1 T2 f)).
  - (* fmor_compat *) intros T1 T2 f g H e. exact (H e).
  - (* fmor_id *) intros T e. reflexivity.
  - (* fmor_comp *) intros T1 T2 T3 f g e. reflexivity.
Defined.

(* ================================================================= *)
(*  PART III: the two round trips are isomorphisms (4 Qed)           *)
(* ================================================================= *)

(** Up after down: embed (rewitness T) and T have the same carrier and the
    same predicate; they differ in the witness only. *)
Definition up_down_mor (L : Level) (T : System (LS (LS L)))
  : SystemMorphism (LS (LS L)) (embed_obj (LS L) (rewitness_obj L T)) T :=
  mkSystemMorphism (LS (LS L)) (embed_obj (LS L) (rewitness_obj L T)) T
    (fun e => e) (fun e H => H).

Definition up_down_inv (L : Level) (T : System (LS (LS L)))
  : SystemMorphism (LS (LS L)) T (embed_obj (LS L) (rewitness_obj L T)) :=
  mkSystemMorphism (LS (LS L)) T (embed_obj (LS L) (rewitness_obj L T))
    (fun e => e) (fun e H => H).

Theorem embed_rewitness_iso : forall (L : Level) (T : System (LS (LS L))),
  is_isomorphism (LS (LS L)) (up_down_mor L T).
Proof.
  intros L T. exists (up_down_inv L T). split; intros e; reflexivity.
Qed.

(** Down after up: S and rewitness (embed S). *)
Definition down_up_mor (L : Level) (S : System (LS L))
  : SystemMorphism (LS L) S (rewitness_obj L (embed_obj (LS L) S)) :=
  mkSystemMorphism (LS L) S (rewitness_obj L (embed_obj (LS L) S))
    (fun e => e) (fun e H => H).

Definition down_up_inv (L : Level) (S : System (LS L))
  : SystemMorphism (LS L) (rewitness_obj L (embed_obj (LS L) S)) S :=
  mkSystemMorphism (LS L) (rewitness_obj L (embed_obj (LS L) S)) S
    (fun e => e) (fun e H => H).

Theorem rewitness_embed_iso : forall (L : Level) (S : System (LS L)),
  is_isomorphism (LS L) (down_up_mor L S).
Proof.
  intros L S. exists (down_up_inv L S). split; intros e; reflexivity.
Qed.

(** Above the bottom level embed reaches every system up to isomorphism. *)
Theorem embed_ess_surjective_above_bottom : forall (L : Level),
  is_ess_surjective (SystemCat (LS L)) (SystemCat (LS (LS L))) (EmbedFunctor (LS L)).
Proof.
  intros L T.
  exists (rewitness_obj L T). exists (up_down_mor L T).
  exists (up_down_inv L T). split; intros e; reflexivity.
Qed.

(** The way down reaches every system of the lower level as well. *)
Theorem rewitness_ess_surjective : forall (L : Level),
  is_ess_surjective (SystemCat (LS (LS L))) (SystemCat (LS L)) (RewitnessFunctor L).
Proof.
  intros L S.
  exists (embed_obj (LS L) S). exists (down_up_inv L S).
  exists (down_up_mor L S). split; intros e; reflexivity.
Qed.

(* ================================================================= *)
(*  PART IV: above the bottom the two levels are equivalent          *)
(*           categories (1 Defined)                                  *)
(* ================================================================= *)

(** embed and rewitness form an equivalence of categories with explicit
    inverses of unit and counit.  Every component is the identity map of
    carriers, so naturality and the four round trips hold pointwise. *)
Definition level_equiv_above_bottom (L : Level)
  : CatEquiv (SystemCat (LS L)) (SystemCat (LS (LS L))).
Proof.
  refine (mkCatEquiv (SystemCat (LS L)) (SystemCat (LS (LS L)))
    (EmbedFunctor (LS L)) (RewitnessFunctor L)
    (mkNatTrans (SystemCat (LS L)) (SystemCat (LS L))
       (id_functor (SystemCat (LS L)))
       (compose_functor (SystemCat (LS L)) (SystemCat (LS (LS L))) (SystemCat (LS L))
          (RewitnessFunctor L) (EmbedFunctor (LS L)))
       (fun S => down_up_mor L S) _)
    (mkNatTrans (SystemCat (LS L)) (SystemCat (LS L))
       (compose_functor (SystemCat (LS L)) (SystemCat (LS (LS L))) (SystemCat (LS L))
          (RewitnessFunctor L) (EmbedFunctor (LS L)))
       (id_functor (SystemCat (LS L)))
       (fun S => down_up_inv L S) _)
    (mkNatTrans (SystemCat (LS (LS L))) (SystemCat (LS (LS L)))
       (compose_functor (SystemCat (LS (LS L))) (SystemCat (LS L)) (SystemCat (LS (LS L)))
          (EmbedFunctor (LS L)) (RewitnessFunctor L))
       (id_functor (SystemCat (LS (LS L))))
       (fun T => up_down_mor L T) _)
    (mkNatTrans (SystemCat (LS (LS L))) (SystemCat (LS (LS L)))
       (id_functor (SystemCat (LS (LS L))))
       (compose_functor (SystemCat (LS (LS L))) (SystemCat (LS L)) (SystemCat (LS (LS L)))
          (EmbedFunctor (LS L)) (RewitnessFunctor L))
       (fun T => up_down_inv L T) _)
    _ _ _ _).
  (* the four round trips *)
  all: intros; intro e; reflexivity.
  (* naturality of the four transformations (shelved by refine) *)
  Unshelve.
  all: intros; intro e; reflexivity.
Defined.

(* ================================================================= *)
(*  PART V: the bottom level (3 Qed)                                 *)
(* ================================================================= *)

(** There is no system at the bottom level: its witness would have to be
    below L1. *)
Theorem no_system_at_bottom : System L1 -> False.
Proof.
  intros S. exact (L1_criterion_absurd (sys_criterion L1 S)).
Qed.

(** At the bottom embed reaches nothing, while the level above is inhabited. *)
Theorem embed_not_ess_surjective_at_bottom :
  ~ is_ess_surjective (SystemCat L1) (SystemCat (LS L1)) (EmbedFunctor L1).
Proof.
  intros H. destruct (H (witness_L_system L1)) as [S _].
  exact (no_system_at_bottom S).
Qed.

(** No equivalence of any kind between the bottom level and the next one:
    its backward functor would produce a system at the bottom. *)
Theorem no_equivalence_at_bottom :
  CatEquiv (SystemCat L1) (SystemCat (LS L1)) -> False.
Proof.
  intros E.
  exact (no_system_at_bottom (fobj (ce_G E) (witness_L_system L1))).
Qed.

(* ================================================================= *)
(*  PART VI: the P1 obstruction is at the level of identity (9 Qed)  *)
(* ================================================================= *)

(** embed keeps the witness. *)
Lemma embed_obj_witness : forall (L : Level) (S : System L),
  crit_level_witness (LS L) (sys_criterion (LS L) (embed_obj L S)) =
  crit_level_witness L (sys_criterion L S).
Proof.
  intros L S. reflexivity.
Qed.

(** An unforgettable system is equal to no embedded system. *)
Theorem embed_never_equals_unforgettable :
  forall (L : Level) (S : System L) (T : System (LS L)),
    ~ is_forgettable L T -> embed_obj L S <> T.
Proof.
  intros L S T Hnf Heq. apply Hnf. rewrite <- Heq.
  exact (embed_is_forgettable L S).
Qed.

Theorem embed_misses_witness_system : forall (L : Level) (S : System L),
  embed_obj L S <> witness_L_system L.
Proof.
  intros L S. apply embed_never_equals_unforgettable.
  apply witness_L_not_forgettable.
Qed.

(** A proof of [a << b] is unique: the order is a decidable fixpoint, equality
    of levels is decidable (hence has unique proofs), and the two branches of
    the disjunction exclude each other by irreflexivity. *)
Lemma level_lt_proof_unique : forall (a b : Level) (p q : a << b), p = q.
Proof.
  intros a b. induction b as [| b IH]; intros p q.
  - destruct p.
  - simpl in p, q. destruct p as [e1 | h1], q as [e2 | h2].
    + f_equal. apply UIP_dec. exact level_eq_dec.
    + exfalso. subst. exact (level_lt_irrefl _ h2).
    + exfalso. subst. exact (level_lt_irrefl _ h1).
    + f_equal. apply IH.
Qed.

(** Down-and-up returns a forgettable system itself (Leibniz equality, not
    only an isomorphism). *)
Theorem embed_forget_obj_eq :
  forall (L : Level) (T : System (LS L)) (Hf : is_forgettable L T),
    embed_obj L (forget_obj L T Hf) = T.
Proof.
  intros L T Hf. destruct T as [c pb u]. destruct c as [d p w v].
  unfold embed_obj, forget_obj. simpl. f_equal. f_equal.
  apply level_lt_proof_unique.
Qed.

(** Up to identity, the image of embed is exactly the forgettable part. *)
Theorem embed_image_is_forgettable_part :
  forall (L : Level) (T : System (LS L)),
    is_forgettable L T <-> exists S : System L, embed_obj L S = T.
Proof.
  intros L T. split.
  - intro Hf. exists (forget_obj L T Hf). apply embed_forget_obj_eq.
  - intros [S HS]. subst T. apply embed_is_forgettable.
Qed.

(** Forgettability is not invariant under isomorphism: two isomorphic systems
    of the upper level, one forgettable and one not. *)
Theorem forgettable_not_iso_invariant : forall (L : Level),
  exists (T1 T2 : System (LS (LS L))) (f : SystemMorphism (LS (LS L)) T1 T2),
    is_isomorphism (LS (LS L)) f /\
    is_forgettable (LS L) T1 /\
    ~ is_forgettable (LS L) T2.
Proof.
  intros L.
  exists (embed_obj (LS L) (rewitness_obj L (witness_L_system (LS L)))).
  exists (witness_L_system (LS L)).
  exists (up_down_mor L (witness_L_system (LS L))).
  split; [ apply embed_rewitness_iso | split ].
  - apply embed_is_forgettable.
  - apply witness_L_not_forgettable.
Qed.

(** The obstruction in one statement: above the bottom, the system whose
    witness is the lower level itself cannot be forgotten, is equal to no
    embedded system, and is isomorphic to an embedded system. *)
Theorem P1_obstruction_is_identity_level : forall (L : Level),
  (~ is_forgettable (LS L) (witness_L_system (LS L))) /\
  (forall S : System (LS L), embed_obj (LS L) S <> witness_L_system (LS L)) /\
  (exists (S : System (LS L))
          (f : SystemMorphism (LS (LS L)) (embed_obj (LS L) S) (witness_L_system (LS L))),
     is_isomorphism (LS (LS L)) f).
Proof.
  intros L.
  split; [ apply witness_L_not_forgettable | split ].
  - intros S. apply embed_misses_witness_system.
  - exists (rewitness_obj L (witness_L_system (LS L))).
    exists (up_down_mor L (witness_L_system (LS L))).
    apply embed_rewitness_iso.
Qed.

(** Synthesis: embed is full and faithful everywhere; above the bottom it is
    essentially surjective; at the bottom it is not. *)
Theorem level_embedding_synthesis :
  (forall L, is_full (SystemCat L) (SystemCat (LS L)) (EmbedFunctor L)) /\
  (forall L, is_faithful (SystemCat L) (SystemCat (LS L)) (EmbedFunctor L)) /\
  (forall L, is_ess_surjective (SystemCat (LS L)) (SystemCat (LS (LS L)))
               (EmbedFunctor (LS L))) /\
  (~ is_ess_surjective (SystemCat L1) (SystemCat (LS L1)) (EmbedFunctor L1)).
Proof.
  split; [ exact embed_full | split; [ exact embed_faithful_functor | split ] ].
  - exact embed_ess_surjective_above_bottom.
  - exact embed_not_ess_surjective_at_bottom.
Qed.
