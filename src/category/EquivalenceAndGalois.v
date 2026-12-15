(** * EquivalenceAndGalois.v — Horizontal composition, transitivity of
      category equivalence (multi-step level tower), preorder categories,
      and genuine Adjunction instances for Galois correspondences

    Theory of Systems — Part XIV (Category of Systems), layer src/category/

    Elements: natural transformations (whiskering and horizontal composition);
              equivalences of categories CatEquiv; the open level tower
              iter_LS k (LS L); preorders and monotone maps; the V4 Galois
              correspondence of Q[sqrt 2, sqrt 3]/Q; rational gauge-defect and
              effective-length preorders.
    Roles:    horiz_comp_nat_trans -> 2-categorical pasting of natural
                                      transformations;
              equiv_trans          -> pasting of equivalences C ~= D ~= K;
              PreorderCat          -> thin category of an order;
              galois_to_adjunction -> every Galois connection as an Adjunction.
    Rules:    (1) horizontal and vertical compositions satisfy the interchange
                  law;
              (2) every CatEquiv functor is full, faithful, and essentially
                  surjective, and CatEquiv is reflexive, symmetric, and
                  transitive — hence all non-bottom levels Sys(LS L) and
                  Sys(LS^(k+1) L) are equivalent categories, while Sys(L1)
                  is equivalent to none of them;
              (3) a pair of maps between preorders forms a Galois connection
                  iff it forms a (natural) Adjunction between their PreorderCat
                  categories;
              (4) Stab -| FixP on Q[sqrt 2, sqrt 3]/Q is an Adjunction record;
                  its counit is an isomorphism on every subgroup of V4, its
                  unit on every Q-subalgebra K with decided membership of
                  r2, r3, r6 (three premises of q23_unit_iso_on_subfields);
              (5) in ProcessGGGalois.v, F_obj is NOT monotone from geom_coarser
                  to gauge_more_trivial when the graph changes, and
                  geom_coarser G (G(F G)) fails for a loop of length 1; on the
                  defect/effective-length preorders d |-> 1/(1+d) and
                  w |-> (1-w)/w form an exact Galois Adjunction.
    Status:   closes three explicit horizons of Chapters 14.4 and 14.5
              (transitivity of CatEquiv; Galois correspondence of Q[sqrt 2,
              sqrt 3]/Q as an Adjunction record; diagnosis of the
              Geometry-Gauge pair and a Galois pair on its scalars, the
              defect and the effective length).

    P4 diagnostic (could it be otherwise?): equivalence of levels holds up to
    isomorphism across any finite number k of steps above L1 because rewitness
    adjusts only the finite level label; no completed limit over all levels is
    taken.  In a thin category (PreorderCat) morphism equality is trivial, so
    triangle identities cost zero axioms while unit/counit inequalities carry
    the full mathematical content.

    Builds on: stdlib/Category.v, stdlib/Functor.v, stdlib/Adjunction.v,
               category/FunctorCategory.v, category/NaturalIsomorphism.v,
               category/EquivalenceOfCategories.v,
               category/IdentityEquivalence.v,
               category/LevelEmbeddingEquivalence.v,
               category/AdjunctionCompleteness.v,
               algebra/GaloisCorrespondenceQ23.v,
               process/ProcessGeomCategory.v,
               process/ProcessGeomGaugeFunctor.v,
               process/ProcessGGGalois.v.

    STATUS: 31 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import QArith Lqa Lia List Bool.
Import ListNotations.

From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import SystemCategory.
From ToS Require Import LevelFunctors.
From ToS Require Import stdlib.Category.
From ToS Require Import stdlib.Functor.
From ToS Require Import stdlib.Adjunction.
From ToS Require Import category.FunctorCategory.
From ToS Require Import category.NaturalIsomorphism.
From ToS Require Import category.RightAdjointPreservesLimits.
From ToS Require Import category.EquivalenceOfCategories.
From ToS Require Import category.IdentityEquivalence.
From ToS Require Import category.LevelEmbeddingEquivalence.
From ToS Require Import category.AdjunctionCompleteness.
From ToS Require Import algebra.GaloisQ23.
From ToS Require Import algebra.FieldQ23.
From ToS Require Import algebra.GaloisCorrespondenceQ23.
From ToS Require Import process.ProcessGeomCategory.
From ToS Require Import process.ProcessGaugeCategory.
From ToS Require Import process.ProcessGeomGaugeFunctor.
From ToS Require Import process.ProcessGGGalois.

Local Open Scope Q_scope.

(* ================================================================= *)
(*  PART I: Whiskering, horizontal composition, interchange law      *)
(* ================================================================= *)

(** Left whiskering: H : D -> E applied to alpha : F1 => F2 : C -> D. *)
Definition whisker_left (C D E : Category)
  (F1 F2 : Functor C D) (H : Functor D E)
  (alpha : NatTrans C D F1 F2) :
  NatTrans C E (compose_functor C D E H F1) (compose_functor C D E H F2).
Proof.
  refine (mkNatTrans C E
    (compose_functor C D E H F1) (compose_functor C D E H F2)
    (fun a => fmor H (nt_comp alpha a)) _).
  intros a b f. simpl.
  apply (cat_mor_eq_trans E (fobj H (fobj F1 a)) (fobj H (fobj F2 b)) _
    (fmor H (cat_comp D (fobj F1 a) (fobj F1 b) (fobj F2 b)
               (nt_comp alpha b) (fmor F1 f)))
    _).
  { apply cat_mor_eq_sym. apply (fmor_comp H (fmor F1 f) (nt_comp alpha b)). }
  apply (cat_mor_eq_trans E (fobj H (fobj F1 a)) (fobj H (fobj F2 b)) _
    (fmor H (cat_comp D (fobj F1 a) (fobj F2 a) (fobj F2 b)
               (fmor F2 f) (nt_comp alpha a)))
    _).
  { apply (fmor_compat H). exact (nt_natural alpha f). }
  apply (fmor_comp H (nt_comp alpha a) (fmor F2 f)).
Defined.

(** Right whiskering: beta : G1 => G2 : C -> D precomposed with F : B -> C. *)
Definition whisker_right (B C D : Category)
  (F : Functor B C) (G1 G2 : Functor C D)
  (beta : NatTrans C D G1 G2) :
  NatTrans B D (compose_functor B C D G1 F) (compose_functor B C D G2 F) :=
  mkNatTrans B D
    (compose_functor B C D G1 F) (compose_functor B C D G2 F)
    (fun b => nt_comp beta (fobj F b))
    (fun b1 b2 f => nt_natural beta (fmor F f)).

(** Horizontal composition beta * alpha : G1 . F1 => G2 . F2. *)
Definition horiz_comp_nat_trans (C D E : Category)
  (F1 F2 : Functor C D) (G1 G2 : Functor D E)
  (alpha : NatTrans C D F1 F2) (beta : NatTrans D E G1 G2) :
  NatTrans C E (compose_functor C D E G1 F1) (compose_functor C D E G2 F2) :=
  vert_comp_nat_trans C E
    (compose_functor C D E G1 F1)
    (compose_functor C D E G1 F2)
    (compose_functor C D E G2 F2)
    (whisker_left C D E F1 F2 G1 alpha)
    (whisker_right C D E F2 G1 G2 beta).

(** The two definitions of horizontal composition agree:
    beta_{F2 a} . G1(alpha_a) == G2(alpha_a) . beta_{F1 a}. *)
Lemma horiz_comp_alt : forall (C D E : Category)
  (F1 F2 : Functor C D) (G1 G2 : Functor D E)
  (alpha : NatTrans C D F1 F2) (beta : NatTrans D E G1 G2)
  (a : cat_obj C),
  cat_mor_eq E (fobj G1 (fobj F1 a)) (fobj G2 (fobj F2 a))
    (nt_comp (horiz_comp_nat_trans C D E F1 F2 G1 G2 alpha beta) a)
    (cat_comp E (fobj G1 (fobj F1 a)) (fobj G2 (fobj F1 a)) (fobj G2 (fobj F2 a))
      (fmor G2 (nt_comp alpha a)) (nt_comp beta (fobj F1 a))).
Proof.
  intros C D E F1 F2 G1 G2 alpha beta a. simpl.
  exact (nt_natural beta (nt_comp alpha a)).
Qed.

(** Horizontal composition of identity transformations is the identity. *)
Lemma horiz_comp_id : forall (C D E : Category)
  (F : Functor C D) (G : Functor D E),
  nt_eq C E (compose_functor C D E G F) (compose_functor C D E G F)
    (horiz_comp_nat_trans C D E F F G G (id_nat_trans C D F) (id_nat_trans D E G))
    (id_nat_trans C E (compose_functor C D E G F)).
Proof.
  intros C D E F G a. simpl.
  apply (cat_mor_eq_trans E (fobj G (fobj F a)) (fobj G (fobj F a)) _
    (fmor G (cat_id D (fobj F a)))
    (cat_id E (fobj G (fobj F a)))).
  - apply cat_id_l.
  - apply (fmor_id G).
Qed.

(** 2-categorical interchange law between vertical and horizontal composition:
    (beta2 . beta1) * (alpha2 . alpha1) == (beta2 * alpha2) . (beta1 * alpha1). *)
Theorem nat_trans_interchange : forall (C D E : Category)
  (F1 F2 F3 : Functor C D) (G1 G2 G3 : Functor D E)
  (alpha1 : NatTrans C D F1 F2) (alpha2 : NatTrans C D F2 F3)
  (beta1 : NatTrans D E G1 G2) (beta2 : NatTrans D E G2 G3),
  nt_eq C E (compose_functor C D E G1 F1) (compose_functor C D E G3 F3)
    (horiz_comp_nat_trans C D E F1 F3 G1 G3
      (vert_comp_nat_trans C D F1 F2 F3 alpha1 alpha2)
      (vert_comp_nat_trans D E G1 G2 G3 beta1 beta2))
    (vert_comp_nat_trans C E
      (compose_functor C D E G1 F1)
      (compose_functor C D E G2 F2)
      (compose_functor C D E G3 F3)
      (horiz_comp_nat_trans C D E F1 F2 G1 G2 alpha1 beta1)
      (horiz_comp_nat_trans C D E F2 F3 G2 G3 alpha2 beta2)).
Proof.
  intros C D E F1 F2 F3 G1 G2 G3 alpha1 alpha2 beta1 beta2 a. simpl.
  set (x1 := fobj G1 (fobj F1 a)).
  set (x2 := fobj G1 (fobj F2 a)).
  set (x3 := fobj G1 (fobj F3 a)).
  set (y2 := fobj G2 (fobj F2 a)).
  set (y3 := fobj G2 (fobj F3 a)).
  set (z3 := fobj G3 (fobj F3 a)).
  (* LHS: (beta2_{F3 a} . beta1_{F3 a}) . G1(alpha2_a . alpha1_a) *)
  apply (cat_mor_eq_trans E x1 z3 _
    (cat_comp E x1 x3 z3
      (cat_comp E x3 y3 z3 (nt_comp beta2 (fobj F3 a)) (nt_comp beta1 (fobj F3 a)))
      (cat_comp E x1 x2 x3 (fmor G1 (nt_comp alpha2 a)) (fmor G1 (nt_comp alpha1 a))))
    _).
  { apply cat_comp_compat;
      [ apply cat_mor_eq_refl
      | apply (fmor_comp G1 (nt_comp alpha1 a) (nt_comp alpha2 a)) ]. }
  (* Reassociate to beta2_{F3 a} . ((beta1_{F3 a} . G1(alpha2_a)) . G1(alpha1_a)) *)
  apply (cat_mor_eq_trans E x1 z3 _
    (cat_comp E x1 y3 z3 (nt_comp beta2 (fobj F3 a))
      (cat_comp E x1 x3 y3 (nt_comp beta1 (fobj F3 a))
        (cat_comp E x1 x2 x3 (fmor G1 (nt_comp alpha2 a)) (fmor G1 (nt_comp alpha1 a)))))
    _).
  { apply cat_mor_eq_sym.
    apply (cat_assoc E x1 x3 y3 z3
      (cat_comp E x1 x2 x3 (fmor G1 (nt_comp alpha2 a)) (fmor G1 (nt_comp alpha1 a)))
      (nt_comp beta1 (fobj F3 a))
      (nt_comp beta2 (fobj F3 a))). }
  apply (cat_mor_eq_trans E x1 z3 _
    (cat_comp E x1 y3 z3 (nt_comp beta2 (fobj F3 a))
      (cat_comp E x1 x2 y3
        (cat_comp E x2 x3 y3 (nt_comp beta1 (fobj F3 a)) (fmor G1 (nt_comp alpha2 a)))
        (fmor G1 (nt_comp alpha1 a))))
    _).
  { apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
    apply (cat_assoc E x1 x2 x3 y3
      (fmor G1 (nt_comp alpha1 a)) (fmor G1 (nt_comp alpha2 a))
      (nt_comp beta1 (fobj F3 a))). }
  (* Naturality of beta1 on alpha2_a: beta1_{F3 a} . G1(alpha2_a) == G2(alpha2_a) . beta1_{F2 a} *)
  apply (cat_mor_eq_trans E x1 z3 _
    (cat_comp E x1 y3 z3 (nt_comp beta2 (fobj F3 a))
      (cat_comp E x1 x2 y3
        (cat_comp E x2 y2 y3 (fmor G2 (nt_comp alpha2 a)) (nt_comp beta1 (fobj F2 a)))
        (fmor G1 (nt_comp alpha1 a))))
    _).
  { apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
    apply cat_comp_compat;
      [ exact (nt_natural beta1 (nt_comp alpha2 a)) | apply cat_mor_eq_refl ]. }
  (* Reassociate to (beta2_{F3 a} . G2(alpha2_a)) . (beta1_{F2 a} . G1(alpha1_a)) *)
  apply (cat_mor_eq_trans E x1 z3 _
    (cat_comp E x1 y3 z3 (nt_comp beta2 (fobj F3 a))
      (cat_comp E x1 y2 y3 (fmor G2 (nt_comp alpha2 a))
        (cat_comp E x1 x2 y2 (nt_comp beta1 (fobj F2 a)) (fmor G1 (nt_comp alpha1 a)))))
    _).
  { apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
    apply cat_mor_eq_sym.
    apply (cat_assoc E x1 x2 y2 y3
      (fmor G1 (nt_comp alpha1 a)) (nt_comp beta1 (fobj F2 a))
      (fmor G2 (nt_comp alpha2 a))). }
  apply (cat_assoc E x1 y2 y3 z3
    (cat_comp E x1 x2 y2 (nt_comp beta1 (fobj F2 a)) (fmor G1 (nt_comp alpha1 a)))
    (fmor G2 (nt_comp alpha2 a))
    (nt_comp beta2 (fobj F3 a))).
Qed.

(* ================================================================= *)
(*  PART II: Full/faithful CatEquiv, transitivity, level tower       *)
(* ================================================================= *)

(** Helper: for any CatEquiv E,  eta_inv_b . G(F f) . eta_a == f. *)
Lemma equiv_unit_retract_mor : forall (C D : Category) (Eqv : CatEquiv C D)
  (a b : cat_obj C) (f : cat_mor C a b),
  cat_mor_eq C a b
    (cat_comp C a (fobj (ce_G Eqv) (fobj (ce_F Eqv) b)) b
      (nt_comp (ce_unit_inv Eqv) b)
      (cat_comp C a (fobj (ce_G Eqv) (fobj (ce_F Eqv) a))
        (fobj (ce_G Eqv) (fobj (ce_F Eqv) b))
        (fmor (ce_G Eqv) (fmor (ce_F Eqv) f))
        (nt_comp (ce_unit Eqv) a)))
    f.
Proof.
  intros C D Eqv a b f.
  set (GFa := fobj (ce_G Eqv) (fobj (ce_F Eqv) a)).
  set (GFb := fobj (ce_G Eqv) (fobj (ce_F Eqv) b)).
  (* G(F f) . eta_a == eta_b . f  by sym of nt_natural (ce_unit Eqv) *)
  apply (cat_mor_eq_trans C a b _
    (cat_comp C a GFb b (nt_comp (ce_unit_inv Eqv) b)
      (cat_comp C a b GFb (nt_comp (ce_unit Eqv) b) f))
    f).
  { apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
    apply cat_mor_eq_sym. exact (nt_natural (ce_unit Eqv) f). }
  apply (cat_mor_eq_trans C a b _
    (cat_comp C a b b
      (cat_comp C b GFb b (nt_comp (ce_unit_inv Eqv) b) (nt_comp (ce_unit Eqv) b))
      f)
    f).
  { apply (cat_assoc C a b GFb b f
      (nt_comp (ce_unit Eqv) b) (nt_comp (ce_unit_inv Eqv) b)). }
  apply (cat_mor_eq_trans C a b _
    (cat_comp C a b b (cat_id C b) f)
    f).
  { apply cat_comp_compat; [ exact (ce_unit_retr Eqv b) | apply cat_mor_eq_refl ]. }
  apply cat_id_l.
Qed.

(** Every CatEquiv forward functor is faithful. *)
Theorem equiv_F_faithful : forall (C D : Category) (Eqv : CatEquiv C D),
  is_faithful C D (ce_F Eqv).
Proof.
  intros C D Eqv a b f g Hfg.
  apply (cat_mor_eq_trans C a b
    f
    (cat_comp C a (fobj (ce_G Eqv) (fobj (ce_F Eqv) b)) b
      (nt_comp (ce_unit_inv Eqv) b)
      (cat_comp C a (fobj (ce_G Eqv) (fobj (ce_F Eqv) a))
        (fobj (ce_G Eqv) (fobj (ce_F Eqv) b))
        (fmor (ce_G Eqv) (fmor (ce_F Eqv) f))
        (nt_comp (ce_unit Eqv) a)))
    g).
  { apply cat_mor_eq_sym. exact (equiv_unit_retract_mor C D Eqv a b f). }
  apply (cat_mor_eq_trans C a b _
    (cat_comp C a (fobj (ce_G Eqv) (fobj (ce_F Eqv) b)) b
      (nt_comp (ce_unit_inv Eqv) b)
      (cat_comp C a (fobj (ce_G Eqv) (fobj (ce_F Eqv) a))
        (fobj (ce_G Eqv) (fobj (ce_F Eqv) b))
        (fmor (ce_G Eqv) (fmor (ce_F Eqv) g))
        (nt_comp (ce_unit Eqv) a)))
    g).
  - apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
    apply cat_comp_compat; [ | apply cat_mor_eq_refl ].
    apply (fmor_compat (ce_G Eqv)). exact Hfg.
  - exact (equiv_unit_retract_mor C D Eqv a b g).
Qed.

(** By symmetry, ce_G is faithful as well. *)
Lemma equiv_G_faithful : forall (C D : Category) (Eqv : CatEquiv C D),
  is_faithful D C (ce_G Eqv).
Proof.
  intros C D Eqv.
  exact (equiv_F_faithful D C (equiv_sym C D Eqv)).
Qed.

(** Every CatEquiv forward functor is full. *)
Theorem equiv_F_full : forall (C D : Category) (Eqv : CatEquiv C D),
  is_full C D (ce_F Eqv).
Proof.
  intros C D Eqv a b h.
  set (F := ce_F Eqv). set (G := ce_G Eqv).
  set (GFa := fobj G (fobj F a)). set (GFb := fobj G (fobj F b)).
  set (f := cat_comp C a GFb b (nt_comp (ce_unit_inv Eqv) b)
              (cat_comp C a GFa GFb (fmor G h) (nt_comp (ce_unit Eqv) a))).
  exists f.
  apply (equiv_G_faithful C D Eqv (fobj F a) (fobj F b)).
  (* Show G(F f) == G h by postcomposing with iso eta_a / eta_inv_a *)
  apply (cat_mor_eq_trans C GFa GFb
    (fmor G (fmor F f))
    (cat_comp C GFa a GFb
      (cat_comp C a GFa GFb (fmor G (fmor F f)) (nt_comp (ce_unit Eqv) a))
      (nt_comp (ce_unit_inv Eqv) a))
    (fmor G h)).
  { apply (cat_mor_eq_trans C GFa GFb
      (fmor G (fmor F f))
      (cat_comp C GFa GFa GFb (fmor G (fmor F f)) (cat_id C GFa))
      _).
    - apply cat_mor_eq_sym. apply cat_id_r.
    - apply (cat_mor_eq_trans C GFa GFb _
        (cat_comp C GFa GFa GFb (fmor G (fmor F f))
          (cat_comp C GFa a GFa (nt_comp (ce_unit Eqv) a) (nt_comp (ce_unit_inv Eqv) a)))
        _).
      + apply cat_comp_compat;
          [ apply cat_mor_eq_refl | apply cat_mor_eq_sym; exact (ce_unit_sect Eqv a) ].
      + apply (cat_assoc C GFa a GFa GFb
          (nt_comp (ce_unit_inv Eqv) a) (nt_comp (ce_unit Eqv) a)
          (fmor G (fmor F f))). }
  (* G(F f) . eta_a == eta_b . f *)
  apply (cat_mor_eq_trans C GFa GFb _
    (cat_comp C GFa a GFb
      (cat_comp C a b GFb (nt_comp (ce_unit Eqv) b) f)
      (nt_comp (ce_unit_inv Eqv) a))
    (fmor G h)).
  { apply cat_comp_compat; [ | apply cat_mor_eq_refl ].
    apply cat_mor_eq_sym. exact (nt_natural (ce_unit Eqv) f). }
  (* eta_b . f = eta_b . (eta_inv_b . (G h . eta_a)) == (eta_b . eta_inv_b) . (G h . eta_a) == G h . eta_a *)
  apply (cat_mor_eq_trans C GFa GFb _
    (cat_comp C GFa a GFb
      (cat_comp C a GFa GFb (fmor G h) (nt_comp (ce_unit Eqv) a))
      (nt_comp (ce_unit_inv Eqv) a))
    (fmor G h)).
  { apply cat_comp_compat; [ | apply cat_mor_eq_refl ].
    unfold f.
    apply (cat_mor_eq_trans C a GFb _
      (cat_comp C a GFb GFb
        (cat_comp C GFb b GFb (nt_comp (ce_unit Eqv) b) (nt_comp (ce_unit_inv Eqv) b))
        (cat_comp C a GFa GFb (fmor G h) (nt_comp (ce_unit Eqv) a)))
      _).
    - apply (cat_assoc C a GFb b GFb
        (cat_comp C a GFa GFb (fmor G h) (nt_comp (ce_unit Eqv) a))
        (nt_comp (ce_unit_inv Eqv) b) (nt_comp (ce_unit Eqv) b)).
    - apply (cat_mor_eq_trans C a GFb _
        (cat_comp C a GFb GFb (cat_id C GFb)
          (cat_comp C a GFa GFb (fmor G h) (nt_comp (ce_unit Eqv) a)))
        _).
      + apply cat_comp_compat;
          [ exact (ce_unit_sect Eqv b) | apply cat_mor_eq_refl ].
      + apply cat_id_l. }
  (* (G h . eta_a) . eta_inv_a == G h . (eta_a . eta_inv_a) == G h . id == G h *)
  apply (cat_mor_eq_trans C GFa GFb _
    (cat_comp C GFa GFa GFb (fmor G h)
      (cat_comp C GFa a GFa (nt_comp (ce_unit Eqv) a) (nt_comp (ce_unit_inv Eqv) a)))
    (fmor G h)).
  { apply cat_mor_eq_sym.
    apply (cat_assoc C GFa a GFa GFb
      (nt_comp (ce_unit_inv Eqv) a) (nt_comp (ce_unit Eqv) a) (fmor G h)). }
  apply (cat_mor_eq_trans C GFa GFb _
    (cat_comp C GFa GFa GFb (fmor G h) (cat_id C GFa))
    (fmor G h)).
  - apply cat_comp_compat; [ apply cat_mor_eq_refl | exact (ce_unit_sect Eqv a) ].
  - apply cat_id_r.
Qed.

Theorem equiv_F_full_faithful_ess_surj : forall (C D : Category) (Eqv : CatEquiv C D),
  is_full C D (ce_F Eqv) /\
  is_faithful C D (ce_F Eqv) /\
  is_ess_surjective C D (ce_F Eqv).
Proof.
  intros C D Eqv.
  split; [ exact (equiv_F_full C D Eqv) | split ].
  - exact (equiv_F_faithful C D Eqv).
  - exact (equiv_F_ess_surjective C D Eqv).
Qed.

(** ★ Closing the horizon of Chapter 14.4 fn [^8]:
    Transitivity (pasting) of category equivalences CatEquiv C D -> CatEquiv D K -> CatEquiv C K. *)
Section EquivTrans.
  Context (C D K : Category) (E1 : CatEquiv C D) (E2 : CatEquiv D K).

  Let F1 := ce_F E1.
  Let G1 := ce_G E1.
  Let F2 := ce_F E2.
  Let G2 := ce_G E2.
  Let F12 := compose_functor C D K F2 F1.
  Let G21 := compose_functor K D C G1 G2.

  Definition equiv_trans_unit :
    NatTrans C C (id_functor C) (compose_functor C K C G21 F12).
  Proof.
    refine (mkNatTrans C C (id_functor C) (compose_functor C K C G21 F12)
      (fun c =>
        cat_comp C c (fobj G1 (fobj F1 c))
          (fobj G1 (fobj G2 (fobj F2 (fobj F1 c))))
          (fmor G1 (nt_comp (ce_unit E2) (fobj F1 c)))
          (nt_comp (ce_unit E1) c))
      _).
    intros a b f. simpl.
    set (GF1a := fobj G1 (fobj F1 a)).
    set (GF1b := fobj G1 (fobj F1 b)).
    set (Ta := fobj G1 (fobj G2 (fobj F2 (fobj F1 a)))).
    set (Tb := fobj G1 (fobj G2 (fobj F2 (fobj F1 b)))).
    (* (G1(eta2_{F1 b}) . eta1_b) . f == G1(eta2_{F1 b}) . (eta1_b . f) *)
    apply (cat_mor_eq_trans C a Tb _
      (cat_comp C a GF1b Tb (fmor G1 (nt_comp (ce_unit E2) (fobj F1 b)))
        (cat_comp C a b GF1b (nt_comp (ce_unit E1) b) f))
      _).
    { apply cat_mor_eq_sym.
      apply (cat_assoc C a b GF1b Tb f
        (nt_comp (ce_unit E1) b)
        (fmor G1 (nt_comp (ce_unit E2) (fobj F1 b)))). }
    (* == G1(eta2_{F1 b}) . (G1(F1 f) . eta1_a) *)
    apply (cat_mor_eq_trans C a Tb _
      (cat_comp C a GF1b Tb (fmor G1 (nt_comp (ce_unit E2) (fobj F1 b)))
        (cat_comp C a GF1a GF1b (fmor G1 (fmor F1 f)) (nt_comp (ce_unit E1) a)))
      _).
    { apply cat_comp_compat;
        [ apply cat_mor_eq_refl | exact (nt_natural (ce_unit E1) f) ]. }
    (* == (G1(eta2_{F1 b}) . G1(F1 f)) . eta1_a *)
    apply (cat_mor_eq_trans C a Tb _
      (cat_comp C a GF1a Tb
        (cat_comp C GF1a GF1b Tb
          (fmor G1 (nt_comp (ce_unit E2) (fobj F1 b)))
          (fmor G1 (fmor F1 f)))
        (nt_comp (ce_unit E1) a))
      _).
    { apply (cat_assoc C a GF1a GF1b Tb
        (nt_comp (ce_unit E1) a)
        (fmor G1 (fmor F1 f))
        (fmor G1 (nt_comp (ce_unit E2) (fobj F1 b)))). }
    (* G1(eta2_{F1 b}) . G1(F1 f) == G1(eta2_{F1 b} . F1 f) == G1(G2(F2(F1 f)) . eta2_{F1 a})
                                  == G1(G2(F2(F1 f))) . G1(eta2_{F1 a}) *)
    apply (cat_mor_eq_trans C a Tb _
      (cat_comp C a GF1a Tb
        (cat_comp C GF1a Ta Tb
          (fmor G1 (fmor G2 (fmor F2 (fmor F1 f))))
          (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a))))
        (nt_comp (ce_unit E1) a))
      _).
    { apply cat_comp_compat; [ | apply cat_mor_eq_refl ].
      apply (cat_mor_eq_trans C GF1a Tb _
        (fmor G1 (cat_comp D (fobj F1 a) (fobj F1 b)
                   (fobj G2 (fobj F2 (fobj F1 b)))
                   (nt_comp (ce_unit E2) (fobj F1 b)) (fmor F1 f)))
        _).
      - apply cat_mor_eq_sym.
        apply (fmor_comp G1 (fmor F1 f) (nt_comp (ce_unit E2) (fobj F1 b))).
      - apply (cat_mor_eq_trans C GF1a Tb _
          (fmor G1 (cat_comp D (fobj F1 a)
                     (fobj G2 (fobj F2 (fobj F1 a)))
                     (fobj G2 (fobj F2 (fobj F1 b)))
                     (fmor G2 (fmor F2 (fmor F1 f)))
                     (nt_comp (ce_unit E2) (fobj F1 a))))
          _).
        + apply (fmor_compat G1). exact (nt_natural (ce_unit E2) (fmor F1 f)).
        + apply (fmor_comp G1 (nt_comp (ce_unit E2) (fobj F1 a))
            (fmor G2 (fmor F2 (fmor F1 f)))). }
    apply cat_mor_eq_sym.
    apply (cat_assoc C a GF1a Ta Tb
      (nt_comp (ce_unit E1) a)
      (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a)))
      (fmor G1 (fmor G2 (fmor F2 (fmor F1 f))))).
  Defined.

  Definition equiv_trans_unit_inv :
    NatTrans C C (compose_functor C K C G21 F12) (id_functor C).
  Proof.
    refine (mkNatTrans C C (compose_functor C K C G21 F12) (id_functor C)
      (fun c =>
        cat_comp C (fobj G1 (fobj G2 (fobj F2 (fobj F1 c))))
          (fobj G1 (fobj F1 c)) c
          (nt_comp (ce_unit_inv E1) c)
          (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 c))))
      _).
    intros a b f. simpl.
    set (GF1a := fobj G1 (fobj F1 a)).
    set (GF1b := fobj G1 (fobj F1 b)).
    set (Ta := fobj G1 (fobj G2 (fobj F2 (fobj F1 a)))).
    set (Tb := fobj G1 (fobj G2 (fobj F2 (fobj F1 b)))).
    apply (cat_mor_eq_trans C Ta b _
      (cat_comp C Ta GF1b b (nt_comp (ce_unit_inv E1) b)
        (cat_comp C Ta Tb GF1b
          (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 b)))
          (fmor G1 (fmor G2 (fmor F2 (fmor F1 f))))))
      _).
    { apply cat_mor_eq_sym.
      apply (cat_assoc C Ta Tb GF1b b
        (fmor G1 (fmor G2 (fmor F2 (fmor F1 f))))
        (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 b)))
        (nt_comp (ce_unit_inv E1) b)). }
    apply (cat_mor_eq_trans C Ta b _
      (cat_comp C Ta GF1b b (nt_comp (ce_unit_inv E1) b)
        (cat_comp C Ta GF1a GF1b
          (fmor G1 (fmor F1 f))
          (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a)))))
      _).
    { apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
      apply (cat_mor_eq_trans C Ta GF1b _
        (fmor G1 (cat_comp D (fobj G2 (fobj F2 (fobj F1 a)))
                   (fobj G2 (fobj F2 (fobj F1 b))) (fobj F1 b)
                   (nt_comp (ce_unit_inv E2) (fobj F1 b))
                   (fmor G2 (fmor F2 (fmor F1 f)))))
        _).
      - apply cat_mor_eq_sym.
        apply (fmor_comp G1 (fmor G2 (fmor F2 (fmor F1 f)))
          (nt_comp (ce_unit_inv E2) (fobj F1 b))).
      - apply (cat_mor_eq_trans C Ta GF1b _
          (fmor G1 (cat_comp D (fobj G2 (fobj F2 (fobj F1 a)))
                     (fobj F1 a) (fobj F1 b)
                     (fmor F1 f) (nt_comp (ce_unit_inv E2) (fobj F1 a))))
          _).
        + apply (fmor_compat G1).
          exact (nt_natural (ce_unit_inv E2) (fmor F1 f)).
        + apply (fmor_comp G1 (nt_comp (ce_unit_inv E2) (fobj F1 a))
            (fmor F1 f)). }
    apply (cat_mor_eq_trans C Ta b _
      (cat_comp C Ta GF1a b
        (cat_comp C GF1a GF1b b (nt_comp (ce_unit_inv E1) b) (fmor G1 (fmor F1 f)))
        (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a))))
      _).
    { apply (cat_assoc C Ta GF1a GF1b b
        (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a)))
        (fmor G1 (fmor F1 f))
        (nt_comp (ce_unit_inv E1) b)). }
    apply (cat_mor_eq_trans C Ta b _
      (cat_comp C Ta GF1a b
        (cat_comp C GF1a a b f (nt_comp (ce_unit_inv E1) a))
        (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a))))
      _).
    { apply cat_comp_compat;
        [ exact (nt_natural (ce_unit_inv E1) f) | apply cat_mor_eq_refl ]. }
    apply cat_mor_eq_sym.
    apply (cat_assoc C Ta GF1a a b
      (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a)))
      (nt_comp (ce_unit_inv E1) a) f).
  Defined.

  Lemma equiv_trans_unit_sect : forall a : cat_obj C,
    cat_mor_eq C (fobj (compose_functor C K C G21 F12) a)
      (fobj (compose_functor C K C G21 F12) a)
      (cat_comp C _ a _
        (nt_comp equiv_trans_unit a) (nt_comp equiv_trans_unit_inv a))
      (cat_id C (fobj (compose_functor C K C G21 F12) a)).
  Proof.
    intro a. simpl.
    set (GF1a := fobj G1 (fobj F1 a)).
    set (Ta := fobj G1 (fobj G2 (fobj F2 (fobj F1 a)))).
    (* (G1(eta2) . eta1) . (eta1_inv . G1(eta2_inv))
       == G1(eta2) . ((eta1 . eta1_inv) . G1(eta2_inv))
       == G1(eta2) . (id . G1(eta2_inv))
       == G1(eta2) . G1(eta2_inv) == G1(eta2 . eta2_inv) == G1(id) == id *)
    apply (cat_mor_eq_trans C Ta Ta _
      (cat_comp C Ta GF1a Ta (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a)))
        (cat_comp C Ta a GF1a (nt_comp (ce_unit E1) a)
          (cat_comp C Ta GF1a a (nt_comp (ce_unit_inv E1) a)
            (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a))))))
      _).
    { apply cat_mor_eq_sym.
      apply (cat_assoc C Ta a GF1a Ta
        (cat_comp C Ta GF1a a (nt_comp (ce_unit_inv E1) a)
          (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a))))
        (nt_comp (ce_unit E1) a)
        (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a)))). }
    apply (cat_mor_eq_trans C Ta Ta _
      (cat_comp C Ta GF1a Ta (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a)))
        (cat_comp C Ta GF1a GF1a
          (cat_comp C GF1a a GF1a (nt_comp (ce_unit E1) a) (nt_comp (ce_unit_inv E1) a))
          (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a)))))
      _).
    { apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
      apply (cat_assoc C Ta GF1a a GF1a
        (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a)))
        (nt_comp (ce_unit_inv E1) a) (nt_comp (ce_unit E1) a)). }
    apply (cat_mor_eq_trans C Ta Ta _
      (cat_comp C Ta GF1a Ta (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a)))
        (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a))))
      _).
    { apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
      apply (cat_mor_eq_trans C Ta GF1a _
        (cat_comp C Ta GF1a GF1a (cat_id C GF1a)
          (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a))))
        _).
      - apply cat_comp_compat;
          [ exact (ce_unit_sect E1 a) | apply cat_mor_eq_refl ].
      - apply cat_id_l. }
    apply (cat_mor_eq_trans C Ta Ta _
      (fmor G1 (cat_comp D (fobj G2 (fobj F2 (fobj F1 a))) (fobj F1 a)
                 (fobj G2 (fobj F2 (fobj F1 a)))
                 (nt_comp (ce_unit E2) (fobj F1 a))
                 (nt_comp (ce_unit_inv E2) (fobj F1 a))))
      _).
    { apply cat_mor_eq_sym.
      apply (fmor_comp G1 (nt_comp (ce_unit_inv E2) (fobj F1 a))
        (nt_comp (ce_unit E2) (fobj F1 a))). }
    apply (cat_mor_eq_trans C Ta Ta _
      (fmor G1 (cat_id D (fobj G2 (fobj F2 (fobj F1 a)))))
      _).
    - apply (fmor_compat G1). exact (ce_unit_sect E2 (fobj F1 a)).
    - apply (fmor_id G1).
  Qed.

  Lemma equiv_trans_unit_retr : forall a : cat_obj C,
    cat_mor_eq C a a
      (cat_comp C a _ a
        (nt_comp equiv_trans_unit_inv a) (nt_comp equiv_trans_unit a))
      (cat_id C a).
  Proof.
    intro a. simpl.
    set (GF1a := fobj G1 (fobj F1 a)).
    set (Ta := fobj G1 (fobj G2 (fobj F2 (fobj F1 a)))).
    apply (cat_mor_eq_trans C a a _
      (cat_comp C a GF1a a (nt_comp (ce_unit_inv E1) a)
        (cat_comp C a Ta GF1a (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a)))
          (cat_comp C a GF1a Ta (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a)))
            (nt_comp (ce_unit E1) a))))
      _).
    { apply cat_mor_eq_sym.
      apply (cat_assoc C a Ta GF1a a
        (cat_comp C a GF1a Ta (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a)))
          (nt_comp (ce_unit E1) a))
        (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a)))
        (nt_comp (ce_unit_inv E1) a)). }
    apply (cat_mor_eq_trans C a a _
      (cat_comp C a GF1a a (nt_comp (ce_unit_inv E1) a)
        (cat_comp C a GF1a GF1a
          (cat_comp C GF1a Ta GF1a
            (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a)))
            (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a))))
          (nt_comp (ce_unit E1) a)))
      _).
    { apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
      apply (cat_assoc C a GF1a Ta GF1a
        (nt_comp (ce_unit E1) a)
        (fmor G1 (nt_comp (ce_unit E2) (fobj F1 a)))
        (fmor G1 (nt_comp (ce_unit_inv E2) (fobj F1 a)))). }
    apply (cat_mor_eq_trans C a a _
      (cat_comp C a GF1a a (nt_comp (ce_unit_inv E1) a) (nt_comp (ce_unit E1) a))
      _).
    { apply cat_comp_compat; [ apply cat_mor_eq_refl | ].
      apply (cat_mor_eq_trans C a GF1a _
        (cat_comp C a GF1a GF1a (cat_id C GF1a) (nt_comp (ce_unit E1) a))
        _).
      - apply cat_comp_compat; [ | apply cat_mor_eq_refl ].
        apply (cat_mor_eq_trans C GF1a GF1a _
          (fmor G1 (cat_comp D (fobj F1 a) (fobj G2 (fobj F2 (fobj F1 a))) (fobj F1 a)
                     (nt_comp (ce_unit_inv E2) (fobj F1 a))
                     (nt_comp (ce_unit E2) (fobj F1 a))))
          _).
        + apply cat_mor_eq_sym.
          apply (fmor_comp G1 (nt_comp (ce_unit E2) (fobj F1 a))
            (nt_comp (ce_unit_inv E2) (fobj F1 a))).
        + apply (cat_mor_eq_trans C GF1a GF1a _
            (fmor G1 (cat_id D (fobj F1 a))) _).
          * apply (fmor_compat G1). exact (ce_unit_retr E2 (fobj F1 a)).
          * apply (fmor_id G1).
      - apply cat_id_l. }
    exact (ce_unit_retr E1 a).
  Qed.

End EquivTrans.

(** By symmetry of CatEquiv, the counit side of E1 ; E2 is literally the
    unit side of (equiv_sym E2) ; (equiv_sym E1)! *)
Definition equiv_trans (C D K : Category)
  (E1 : CatEquiv C D) (E2 : CatEquiv D K) : CatEquiv C K :=
  mkCatEquiv C K
    (compose_functor C D K (ce_F E2) (ce_F E1))
    (compose_functor K D C (ce_G E1) (ce_G E2))
    (equiv_trans_unit C D K E1 E2)
    (equiv_trans_unit_inv C D K E1 E2)
    (equiv_trans_unit_inv K D C (equiv_sym D K E2) (equiv_sym C D E1))
    (equiv_trans_unit K D C (equiv_sym D K E2) (equiv_sym C D E1))
    (equiv_trans_unit_sect C D K E1 E2)
    (equiv_trans_unit_retr C D K E1 E2)
    (equiv_trans_unit_retr K D C (equiv_sym D K E2) (equiv_sym C D E1))
    (equiv_trans_unit_sect K D C (equiv_sym D K E2) (equiv_sym C D E1)).

(** Iterated level constructor LS^k L. *)
Fixpoint iter_LS (k : nat) (L : Level) : Level :=
  match k with
  | 0%nat => L
  | S k' => LS (iter_LS k' L)
  end.

(** ★ Application to the entire ToS level hierarchy:
    Every non-bottom level Sys(LS L) is categorically equivalent to
    Sys(LS^k (LS L)) for every finite step count k >= 0. *)
Definition level_tower_equiv (L : Level) (k : nat) :
  CatEquiv (SystemCat (LS L)) (SystemCat (iter_LS k (LS L))).
Proof.
  induction k as [| k' IH].
  - simpl. exact (id_equiv (SystemCat (LS L))).
  - simpl.
    (* iter_LS k' (LS L) is always of the form LS M for some M! *)
    assert (Hform : exists M : Level, iter_LS k' (LS L) = LS M).
    { clear IH. destruct k' as [| k''].
      - exists L. reflexivity.
      - exists (iter_LS k'' (LS L)). reflexivity. }
    (* Constructively without destructing an ex in Prop: compute the predecessor level! *)
    clear Hform.
    set (prev_level :=
      match k' return Level with
      | 0%nat => L
      | S k'' => iter_LS k'' (LS L)
      end).
    assert (Heq : iter_LS k' (LS L) = LS prev_level).
    { destruct k'; reflexivity. }
    rewrite Heq in IH |- *.
    exact (equiv_trans
      (SystemCat (LS L))
      (SystemCat (LS prev_level))
      (SystemCat (LS (LS prev_level)))
      IH
      (level_equiv_above_bottom prev_level)).
Defined.

Theorem any_two_nonbottom_levels_equivalent :
  forall (L : Level) (m n : nat),
    inhabited (CatEquiv (SystemCat (iter_LS m (LS L)))
                        (SystemCat (iter_LS n (LS L)))).
Proof.
  intros L m n.
  apply inhabits.
  exact (equiv_trans
    (SystemCat (iter_LS m (LS L)))
    (SystemCat (LS L))
    (SystemCat (iter_LS n (LS L)))
    (equiv_sym _ _ (level_tower_equiv L m))
    (level_tower_equiv L n)).
Qed.

Theorem bottom_isolated_from_entire_tower :
  forall (L : Level) (k : nat),
    CatEquiv (SystemCat L1) (SystemCat (iter_LS k (LS L))) -> False.
Proof.
  intros L k Eqv.
  pose (Eqv_step1 :=
    equiv_trans (SystemCat L1) (SystemCat (iter_LS k (LS L))) (SystemCat (LS L))
      Eqv (equiv_sym _ _ (level_tower_equiv L k))).
  exact (no_system_at_bottom (fobj (ce_G Eqv_step1) (witness_L_system L))).
Qed.

(* ================================================================= *)
(*  PART III: Preorder categories & GaloisConnection <-> Adjunction  *)
(* ================================================================= *)

Record Preorder := mkPreorder {
  po_carrier : Type;
  po_le : po_carrier -> po_carrier -> Prop;
  po_refl : forall x, po_le x x;
  po_trans : forall x y z, po_le x y -> po_le y z -> po_le x z;
}.

Arguments po_le {_} _ _.
Arguments po_refl {_} _.
Arguments po_trans {_} {_ _ _} _ _.

(** Opposite preorder: reverses the arrow direction. *)
Definition op_preorder (P : Preorder) : Preorder :=
  mkPreorder (po_carrier P)
    (fun x y => po_le y x)
    (fun x => po_refl x)
    (fun x y z Hxy Hyz => po_trans Hyz Hxy).

(** Every preorder is a thin Category (parallel proofs are identified). *)
Definition PreorderCat (P : Preorder) : Category :=
  mkCategory
    (po_carrier P)
    (fun x y => po_le x y)
    (fun x y (_ _ : po_le x y) => po_le x y)
    (fun x => po_refl x)
    (fun x y z Hyz Hxy => po_trans Hxy Hyz)
    (fun _ _ f => f)
    (fun _ _ _ _ H => H)
    (fun _ _ _ _ _ H1 _ => H1)
    (fun _ _ _ _ _ _ _ Hf Hg => po_trans Hg Hf)
    (fun _ _ _ _ f g h => po_trans f (po_trans g h))
    (fun _ _ f => f)
    (fun _ _ f => f).

(** Any monotone map between preorders is a Functor. *)
Definition PreorderFunctor (P Q : Preorder)
  (f : po_carrier P -> po_carrier Q)
  (Hmono : forall x y, po_le x y -> po_le (f x) (f y)) :
  Functor (PreorderCat P) (PreorderCat Q) :=
  mkFunctor (PreorderCat P) (PreorderCat Q)
    f Hmono
    (fun x y _ _ H => Hmono x y H)
    (fun x => po_refl (f x))
    (fun a b c u v => po_trans (Hmono a b u) (Hmono b c v)).

(** Isomorphism in PreorderCat P is mutual order equivalence x <= y /\ y <= x. *)
Lemma preorder_iso_iff : forall (P : Preorder) (x y : po_carrier P)
  (Hxy : po_le x y),
  is_iso (PreorderCat P) x y Hxy <-> po_le y x.
Proof.
  intros P x y Hxy. split.
  - intros [Hyx _]. exact Hyx.
  - intro Hyx. exists Hyx. split; [ exact (po_refl x) | exact (po_refl y) ].
Qed.

(** A monotone Galois connection f -| g between preorders P and Q:
    f x <=_Q y  <->  x <=_P g y. *)
Record GaloisConnection (P Q : Preorder) := mkGaloisConnection {
  gc_left : po_carrier P -> po_carrier Q;
  gc_right : po_carrier Q -> po_carrier P;
  gc_iff : forall (x : po_carrier P) (y : po_carrier Q),
    po_le (gc_left x) y <-> po_le x (gc_right y);
}.

Arguments gc_left {P Q} _ _.
Arguments gc_right {P Q} _ _.
Arguments gc_iff {P Q} _ _ _.

Lemma galois_unit : forall {P Q : Preorder} (GC : GaloisConnection P Q)
  (x : po_carrier P),
  po_le x (gc_right GC (gc_left GC x)).
Proof.
  intros P Q GC x.
  exact (proj1 (gc_iff GC x (gc_left GC x)) (po_refl (gc_left GC x))).
Qed.

Lemma galois_counit : forall {P Q : Preorder} (GC : GaloisConnection P Q)
  (y : po_carrier Q),
  po_le (gc_left GC (gc_right GC y)) y.
Proof.
  intros P Q GC y.
  exact (proj2 (gc_iff GC (gc_right GC y) y) (po_refl (gc_right GC y))).
Qed.

Lemma galois_left_monotone : forall {P Q : Preorder} (GC : GaloisConnection P Q)
  (x1 x2 : po_carrier P),
  po_le x1 x2 -> po_le (gc_left GC x1) (gc_left GC x2).
Proof.
  intros P Q GC x1 x2 H12.
  apply (proj2 (gc_iff GC x1 (gc_left GC x2))).
  exact (po_trans H12 (galois_unit GC x2)).
Qed.

Lemma galois_right_monotone : forall {P Q : Preorder} (GC : GaloisConnection P Q)
  (y1 y2 : po_carrier Q),
  po_le y1 y2 -> po_le (gc_right GC y1) (gc_right GC y2).
Proof.
  intros P Q GC y1 y2 H12.
  apply (proj1 (gc_iff GC (gc_right GC y1) y2)).
  exact (po_trans (galois_counit GC y1) H12).
Qed.

(** Every Galois connection packages into a full natural Adjunction record. *)
Definition galois_to_adjunction {P Q : Preorder}
  (GC : GaloisConnection P Q) :
  Adjunction (PreorderCat P) (PreorderCat Q) :=
  mkAdj (PreorderCat P) (PreorderCat Q)
    (PreorderFunctor P Q (gc_left GC) (galois_left_monotone GC))
    (PreorderFunctor Q P (gc_right GC) (galois_right_monotone GC))
    (galois_unit GC)
    (galois_counit GC).

Theorem galois_to_adjunction_valid : forall {P Q : Preorder}
  (GC : GaloisConnection P Q),
  is_natural_adjunction (galois_to_adjunction GC).
Proof.
  intros P Q GC.
  split; [ split | split ].
  - intro x. simpl. exact (po_refl (gc_left GC x)).
  - intro y. simpl. exact (po_refl (gc_right GC y)).
  - intros x x' g. simpl. exact (po_trans g (galois_unit GC x')).
  - intros y y' k. simpl. exact (po_trans (galois_counit GC y) k).
Qed.

(** Converse: every Adjunction between PreorderCat categories is a GaloisConnection. *)
Definition adjunction_to_galois {P Q : Preorder}
  (A : Adjunction (PreorderCat P) (PreorderCat Q)) :
  GaloisConnection P Q.
Proof.
  refine (mkGaloisConnection P Q
    (fobj (adj_left A))
    (fobj (adj_right A))
    _).
  intros x y. split.
  - intro Hfy.
    exact (po_trans (adj_unit A x) (fmor (adj_right A) Hfy)).
  - intro Hxgy.
    exact (po_trans (fmor (adj_left A) Hxgy) (adj_counit A y)).
Defined.

Theorem preorder_adjunction_iff_galois : forall (P Q : Preorder)
  (f : po_carrier P -> po_carrier Q)
  (g : po_carrier Q -> po_carrier P),
  (forall x y, po_le (f x) y <-> po_le x (g y)) <->
  exists A : Adjunction (PreorderCat P) (PreorderCat Q),
    is_natural_adjunction A /\
    (forall x, fobj (adj_left A) x = f x) /\
    (forall y, fobj (adj_right A) y = g y).
Proof.
  intros P Q f g. split.
  - intro Hiff.
    set (GC := mkGaloisConnection P Q f g Hiff).
    exists (galois_to_adjunction GC).
    split; [ exact (galois_to_adjunction_valid GC) | split; intro; reflexivity ].
  - intros [A [_ [Hf Hg]]] x y.
    pose proof (gc_iff (adjunction_to_galois A) x y) as Hgc. simpl in Hgc.
    rewrite (Hf x), (Hg y) in Hgc. exact Hgc.
Qed.

(* ================================================================= *)
(*  PART IV: Concrete Galois Adjunction 1 — Q[sqrt 2, sqrt 3] / Q    *)
(* ================================================================= *)

(** Preorder of subsets/predicates of E = Q[sqrt 2, sqrt 3] ordered by inclusion. *)
Definition FieldPredPreorder : Preorder :=
  mkPreorder (E -> Prop)
    (fun K1 K2 => forall u : E, K1 u -> K2 u)
    (fun K u Hu => Hu)
    (fun K1 K2 K3 H12 H23 u Hu => H23 u (H12 u Hu)).

(** Opposite preorder of symmetry predicates on V4 (reverse inclusion:
    larger symmetry group = smaller fixed locus). *)
Definition GroupPredOpPreorder : Preorder :=
  op_preorder
    (mkPreorder (V4 -> Prop)
      (fun S1 S2 => forall g : V4, S1 g -> S2 g)
      (fun S g Hg => Hg)
      (fun S1 S2 S3 H12 H23 g Hg => H23 g (H12 g Hg))).

(** Stab and FixP from GaloisCorrespondenceQ23.v form an exact Galois connection! *)
Definition q23_galois_connection :
  GaloisConnection FieldPredPreorder GroupPredOpPreorder.
Proof.
  refine (mkGaloisConnection FieldPredPreorder GroupPredOpPreorder
    Stab FixP _).
  intros K S. simpl. unfold Stab, FixP. split.
  - intros H u Hu g Hg. exact (H g Hg u Hu).
  - intros H g Hg u Hu. exact (H u Hu g Hg).
Defined.

(** ★ Closing the horizon of Chapter 14.5 lines 114-115:
    The Galois correspondence Stab -| FixP of Q[sqrt 2, sqrt 3]/Q packaged
    as a genuine Record Adjunction satisfying is_natural_adjunction! *)
Definition q23_galois_adjunction :
  Adjunction (PreorderCat FieldPredPreorder) (PreorderCat GroupPredOpPreorder) :=
  galois_to_adjunction q23_galois_connection.

Theorem q23_galois_is_natural_adjunction :
  is_natural_adjunction q23_galois_adjunction.
Proof.
  exact (galois_to_adjunction_valid q23_galois_connection).
Qed.

(** On the 5 subgroups of V4, the counit Stab(FixP S) <=_op S is a
    categorical isomorphism in PreorderCat GroupPredOpPreorder (via Stab_Fix). *)
Theorem q23_counit_iso_on_subgroups : forall (S : V4 -> bool),
  is_subgroup S ->
  is_iso (PreorderCat GroupPredOpPreorder)
    (fobj (adj_left q23_galois_adjunction)
      (fobj (adj_right q23_galois_adjunction) (fun g => S g = true)))
    (fun g => S g = true)
    (adj_counit q23_galois_adjunction (fun g => S g = true)).
Proof.
  intros S HS.
  apply preorder_iso_iff.
  (* Goal in GroupPredOpPreorder: Stab (FixP (fun g => S g = true)) g -> S g = true *)
  intros g Hst.
  apply (proj1 (Stab_Fix S HS g)).
  intros u Hu. apply Hst. exact Hu.
Qed.

(** On every intermediate Q-subalgebra K with decided membership of
    sqrt 2, sqrt 3, sqrt 6, the unit K <= FixP(Stab K) is a categorical
    isomorphism in PreorderCat FieldPredPreorder (via intermediate_closed). *)
Theorem q23_unit_iso_on_subfields : forall (K : E -> Prop),
  Q_subalgebra K ->
  (K r2 \/ ~ K r2) -> (K r3 \/ ~ K r3) -> (K r6 \/ ~ K r6) ->
  is_iso (PreorderCat FieldPredPreorder)
    K
    (fobj (adj_right q23_galois_adjunction)
      (fobj (adj_left q23_galois_adjunction) K))
    (adj_unit q23_galois_adjunction K).
Proof.
  intros K HK D2 D3 D6.
  apply preorder_iso_iff.
  intros u Hfix.
  exact (proj2 (proj2 (intermediate_closed K HK D2 D3 D6) u) Hfix).
Qed.

(* ================================================================= *)
(*  PART V: Diagnosis & repair of Geometry-Gauge Galois (Ch 14.5.3)  *)
(* ================================================================= *)

(** Machine-checked diagnosis 1 (XIV-P2a):
    F_obj is NOT monotone from geom_coarser to gauge_more_trivial when the
    vertex/edge structure changes! *)
Theorem F_obj_not_monotone_on_geom_coarser :
  exists G1 G2 : QGeometry,
    geom_coarser G1 G2 /\ ~ gauge_more_trivial (F_obj G1) (F_obj G2).
Proof.
  exists (empty_geom 0), (empty_geom 1).
  split.
  - apply empty_geom_coarsest.
  - intros [Hnv _]. simpl in Hnv. discriminate Hnv.
Qed.

(**Even with the SAME vertex count (1 vertex), adding an edge breaks
   monotonicity of F_obj into gauge_more_trivial because gauge_more_trivial
   requires identical edge lists. *)
Definition one_self_loop_geom (len : Q) (Hpos : 0 < len) : QGeometry.
Proof.
  refine (mkQGeom 1 [mkQEdge 0 0 len Hpos] _).
  intros e [He | []]. subst e. simpl. split; lia.
Defined.

Lemma one_pos_Q : 0 < 1.
Proof. lra. Qed.

Theorem F_obj_not_monotone_same_vertices :
  exists G1 G2 : QGeometry,
    geom_nvertices G1 = geom_nvertices G2 /\
    geom_coarser G1 G2 /\
    ~ gauge_more_trivial (F_obj G1) (F_obj G2).
Proof.
  exists (empty_geom 1), (one_self_loop_geom 1 one_pos_Q).
  split; [ reflexivity | split ].
  - split; [ simpl; lia | intros e [] ].
  - intros [_ [Hedges _]]. simpl in Hedges. discriminate Hedges.
Qed.

(** Machine-checked diagnosis 2 (XIV-P2b):
    geom_coarser G (G_obj (F_obj G)) fails for a loop of length 1:
    F_obj sets every link to 1, so every edge of G_obj (F_obj G) has
    length 1/2.  The general form (any edge of length <> 1/2) is not
    stated here. *)
Theorem geom_coarser_GF_fails_for_length_one :
  ~ geom_coarser (one_self_loop_geom 1 one_pos_Q)
                 (G_obj (F_obj (one_self_loop_geom 1 one_pos_Q))).
Proof.
  intros [_ Hin].
  set (e1 := mkQEdge 0 0 1 one_pos_Q).
  assert (Hmem : In e1 (geom_edges (one_self_loop_geom 1 one_pos_Q)))
    by (simpl; left; reflexivity).
  specialize (Hin e1 Hmem).
  simpl in Hin.
  destruct Hin as [Heq | []].
  apply (f_equal edge_length) in Heq.
  simpl in Heq.
  (* In G_obj (F_obj ...), effective_length 1 = 1 / (1 + Qabs 1) = 1#2 <> 1 *)
  vm_compute in Heq. discriminate Heq.
Qed.

(** Repair: On the physical quantities themselves — rational link defect
    d >= 0 (ordered by d1 <= d2: smaller defect = more trivial gauge) and
    rational effective length threshold w in (0, 1] (ordered by reverse
    inequality w1 >= w2: longer effective length = flatter/coarser scale) —
    the exact formula of ProcessGeomGaugeFunctor / original_elf
      L(d) = 1 / (1 + d)     and     R(w) = (1 - w) / w
    forms a genuine, non-degenerate GaloisConnection and Record Adjunction! *)
Definition QDefect : Type := { d : Q | 0 <= d }.
Definition QEffScale : Type := { w : Q | 0 < w /\ w <= 1 }.

Definition DefectPreorder : Preorder :=
  mkPreorder QDefect
    (fun d1 d2 => proj1_sig d1 <= proj1_sig d2)
    (fun d => Qle_refl (proj1_sig d))
    (fun d1 d2 d3 H12 H23 => Qle_trans _ _ _ H12 H23).

Definition EffScaleOpPreorder : Preorder :=
  mkPreorder QEffScale
    (fun w1 w2 => proj1_sig w2 <= proj1_sig w1)
    (fun w => Qle_refl (proj1_sig w))
    (fun w1 w2 w3 H12 H23 => Qle_trans _ _ _ H23 H12).

Lemma eff_length_of_defect_bounds : forall d : Q,
  0 <= d -> 0 < 1 / (1 + d) /\ 1 / (1 + d) <= 1.
Proof.
  intros d Hd.
  assert (Hden : 0 < 1 + d) by lra.
  split.
  - unfold Qdiv. rewrite Qmult_1_l. apply Qinv_lt_0_compat. exact Hden.
  - apply Qle_shift_div_r; [ exact Hden | lra ].
Qed.

Lemma defect_of_scale_nonneg : forall w : Q,
  0 < w /\ w <= 1 -> 0 <= (1 - w) / w.
Proof.
  intros w [Hw0 Hw1].
  apply Qle_shift_div_l; [ exact Hw0 | lra ].
Qed.

Definition defect_to_scale (d : QDefect) : QEffScale :=
  exist _ (1 / (1 + proj1_sig d))
    (eff_length_of_defect_bounds (proj1_sig d) (proj2_sig d)).

Definition scale_to_defect (w : QEffScale) : QDefect :=
  exist _ ((1 - proj1_sig w) / proj1_sig w)
    (defect_of_scale_nonneg (proj1_sig w) (proj2_sig w)).

Lemma defect_scale_galois_iff : forall (d : QDefect) (w : QEffScale),
  proj1_sig w <= 1 / (1 + proj1_sig d) <->
  proj1_sig d <= (1 - proj1_sig w) / proj1_sig w.
Proof.
  intros [d Hd] [w [Hw0 Hw1]]. simpl.
  assert (Hden : 0 < 1 + d) by lra.
  split; intro H.
  - (* w <= 1 / (1 + d)  ==>  w * (1 + d) <= 1  ==>  w * d <= 1 - w  ==>  d <= (1 - w) / w *)
    apply Qle_shift_div_l; [ exact Hw0 | ].
    assert (Hmul : w * (1 + d) <= 1).
    { apply (Qmult_le_compat_r _ _ (1 + d)) in H; [ | lra ].
      assert (Hrhs : (1 / (1 + d)) * (1 + d) == 1) by (field; lra).
      lra. }
    lra.
  - (* d <= (1 - w) / w  ==>  d * w <= 1 - w  ==>  w * (1 + d) <= 1  ==>  w <= 1 / (1 + d) *)
    apply Qle_shift_div_l; [ exact Hden | ].
    assert (Hmul : d * w <= 1 - w).
    { apply (Qmult_le_compat_r _ _ w) in H; [ | lra ].
      assert (Hrhs : ((1 - w) / w) * w == 1 - w) by (field; lra).
      lra. }
    lra.
Qed.

Definition defect_length_galois_connection :
  GaloisConnection DefectPreorder EffScaleOpPreorder :=
  mkGaloisConnection DefectPreorder EffScaleOpPreorder
    defect_to_scale scale_to_defect defect_scale_galois_iff.

Definition defect_length_galois_adjunction :
  Adjunction (PreorderCat DefectPreorder) (PreorderCat EffScaleOpPreorder) :=
  galois_to_adjunction defect_length_galois_connection.

Theorem defect_length_galois_is_natural_adjunction :
  is_natural_adjunction defect_length_galois_adjunction.
Proof.
  exact (galois_to_adjunction_valid defect_length_galois_connection).
Qed.

(* ================================================================= *)
(*  PART VI: Summary synthesis                                       *)
(* ================================================================= *)

Theorem equivalence_and_galois_synthesis :
  (* (1) CatEquiv is transitive *)
  (forall (C D K : Category),
     CatEquiv C D -> CatEquiv D K -> inhabited (CatEquiv C K)) /\
  (* (2) All non-bottom levels in the ToS hierarchy are equivalent,
         while L1 is isolated from every one of them *)
  (forall (L : Level) (m n : nat),
     inhabited (CatEquiv (SystemCat (iter_LS m (LS L)))
                         (SystemCat (iter_LS n (LS L))))) /\
  (forall (L : Level) (k : nat),
     ~ inhabited (CatEquiv (SystemCat L1) (SystemCat (iter_LS k (LS L))))) /\
  (* (3) Both Q[sqrt 2, sqrt 3]/Q and defect-length form natural Adjunctions *)
  is_natural_adjunction q23_galois_adjunction /\
  is_natural_adjunction defect_length_galois_adjunction.
Proof.
  split; [ | split; [ | split; [ | split ] ] ].
  - intros C D K E1 E2. exact (inhabits (equiv_trans C D K E1 E2)).
  - exact any_two_nonbottom_levels_equivalent.
  - intros L k [Eqv]. exact (bottom_isolated_from_entire_tower L k Eqv).
  - exact q23_galois_is_natural_adjunction.
  - exact defect_length_galois_is_natural_adjunction.
Qed.
