(** * AdjunctionCompleteness.v — Full constructive adjunction theory:
      Hom-bijections, uniqueness of adjoints up to NaturalIso, composition,
      general RAPL/LAPL (products, equalizers, initial, coproducts),
      and the monad induced by an adjunction

    Theory of Systems — Part XIV (Category of Systems), layer src/category/

    Elements: categories C, D, E; functors F, G; natural transformations
              unit (eta) and counit (eps); Hom-set transposes phi and psi;
              categorical cones (products, equalizers) and cocones
              (initial objects, coproducts); categorical monads (T, eta, mu).
    Roles:    left adjoint F  -> free / colimit-preserving passage;
              right adjoint G -> forgetful / limit-preserving passage;
              mate theta      -> canonical natural isomorphism witnessing
                                 uniqueness of an adjoint;
              T = G . F       -> endofunctor of the induced monad.
    Rules:    (1) triangle identities + naturality of unit and counit are
                  equivalent to a natural bijection Hom_D(F c, d) ~ Hom_C(c, G d);
              (2) any two right adjoints to the same F (and any two left adjoints
                  to the same G) are canonically naturally isomorphic in [D, C]
                  (respectively [C, D]);
              (3) adjunctions compose: (F1 -| G1) and (F2 -| G2) yield
                  (F2 . F1 -| G1 . G2);
              (4) right adjoints preserve terminal objects, binary products, and
                  equalizers (RAPL); left adjoints preserve initial objects and
                  binary coproducts (LAPL);
              (5) every natural adjunction induces a categorical monad
                  (G . F, eta, G eps F) satisfying left/right unit and
                  associativity laws, and on TypeCat yields a stdlib Monad.
    Status:   closes four explicit horizons of Chapters 14.4 and 14.5
              (uniqueness of adjoints up to NaturalIso; general RAPL beyond the
              terminal object; monad induced by an adjunction; the corpus
              instance LevelAdj L of LevelForgetFunctor.v, whose induced monad
              fixes every object: level_system_monad_on_objects).

    P4 diagnostic (could it be otherwise?): all universal properties and mate
    isomorphisms are constructed by explicit finite compositions of unit, counit,
    and functor actions with respect to setoid equality of arrows (cat_mor_eq).
    No choice axiom, no excluded middle, and no functional extensionality are
    used anywhere.

    Builds on: stdlib/Category.v, stdlib/Functor.v, stdlib/Adjunction.v,
               stdlib/Monad.v, category/FunctorCategory.v,
               category/NaturalIsomorphism.v,
               category/RightAdjointPreservesLimits.v,
               category/SetoidCategory.v, category/SetoidProducts.v,
               category/SetoidCoproducts.v, category/SetoidEqualizers.v,
               LevelForgetFunctor.v.

    STATUS: 38 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import SystemCategory.
From ToS Require Import LevelFunctors.
From ToS Require Import LevelForgetFunctor.
From ToS Require Import stdlib.Category.
From ToS Require Import stdlib.Functor.
From ToS Require Import stdlib.Adjunction.
From ToS Require Import stdlib.Monad.
From ToS Require Import category.FunctorCategory.
From ToS Require Import category.NaturalIsomorphism.
From ToS Require Import category.RightAdjointPreservesLimits.
From ToS Require Import category.SetoidCategory.
From ToS Require Import category.SetoidProducts.
From ToS Require Import category.SetoidCoproducts.
From ToS Require Import category.SetoidEqualizers.

(* ================================================================= *)
(*  PART I: Natural adjunctions and Hom-bijection equivalence        *)
(* ================================================================= *)

(** Naturality of the counit eps : F . G => id_D:
    for k : d -> d',  k . eps_d == eps_{d'} . F(G k). *)
Definition counit_natural {C D : Category} (A : Adjunction C D) : Prop :=
  forall d d' (k : cat_mor D d d'),
    cat_mor_eq D (fobj (adj_left A) (fobj (adj_right A) d)) d'
      (cat_comp D (fobj (adj_left A) (fobj (adj_right A) d)) d d'
        k (adj_counit A d))
      (cat_comp D (fobj (adj_left A) (fobj (adj_right A) d))
        (fobj (adj_left A) (fobj (adj_right A) d')) d'
        (adj_counit A d')
        (fmor (adj_left A) (fmor (adj_right A) k))).

(** Full categorical adjunction: triangle identities + natural unit & counit. *)
Definition is_natural_adjunction {C D : Category} (A : Adjunction C D) : Prop :=
  is_adjunction A /\ unit_natural A /\ counit_natural A.

Lemma id_adjunction_counit_natural : forall (C : Category),
  counit_natural (id_adjunction C).
Proof.
  intros C d d' k. simpl.
  apply (cat_mor_eq_trans C d d'
    (cat_comp C d d d' k (cat_id C d)) k
    (cat_comp C d d' d' (cat_id C d') k)).
  - apply cat_id_r.
  - apply cat_mor_eq_sym. apply cat_id_l.
Qed.

Theorem id_is_natural_adjunction : forall (C : Category),
  is_natural_adjunction (id_adjunction C).
Proof.
  intro C. split; [ exact (id_is_adjunction C) | split ].
  - exact (id_adjunction_unit_natural C).
  - exact (id_adjunction_counit_natural C).
Qed.

(** Packaging unit and counit as genuine NatTrans records. *)
Definition adj_unit_nt {C D : Category} (A : Adjunction C D)
  (Hu : unit_natural A) :
  NatTrans C C (id_functor C)
    (compose_functor C D C (adj_right A) (adj_left A)) :=
  mkNatTrans C C (id_functor C)
    (compose_functor C D C (adj_right A) (adj_left A))
    (adj_unit A) Hu.

Definition adj_counit_nt {C D : Category} (A : Adjunction C D)
  (Hc : counit_natural A) :
  NatTrans D D
    (compose_functor D C D (adj_left A) (adj_right A))
    (id_functor D) :=
  mkNatTrans D D
    (compose_functor D C D (adj_left A) (adj_right A))
    (id_functor D)
    (adj_counit A)
    (fun d d' k => cat_mor_eq_sym D _ _ _ _ (Hc d d' k)).

(** Right transpose phi : Hom_D(F c, d) -> Hom_C(c, G d)
    and left transpose psi : Hom_C(c, G d) -> Hom_D(F c, d). *)
Definition adj_phi {C D : Category} (A : Adjunction C D)
  (c : cat_obj C) (d : cat_obj D)
  (f : cat_mor D (fobj (adj_left A) c) d) :
  cat_mor C c (fobj (adj_right A) d) :=
  cat_comp C c (fobj (adj_right A) (fobj (adj_left A) c)) (fobj (adj_right A) d)
    (fmor (adj_right A) f) (adj_unit A c).

Definition adj_psi {C D : Category} (A : Adjunction C D)
  (c : cat_obj C) (d : cat_obj D)
  (g : cat_mor C c (fobj (adj_right A) d)) :
  cat_mor D (fobj (adj_left A) c) d :=
  cat_comp D (fobj (adj_left A) c)
    (fobj (adj_left A) (fobj (adj_right A) d)) d
    (adj_counit A d) (fmor (adj_left A) g).

Lemma adj_phi_compat : forall {C D : Category} (A : Adjunction C D)
  (c : cat_obj C) (d : cat_obj D)
  (f f' : cat_mor D (fobj (adj_left A) c) d),
  cat_mor_eq D (fobj (adj_left A) c) d f f' ->
  cat_mor_eq C c (fobj (adj_right A) d) (adj_phi A c d f) (adj_phi A c d f').
Proof.
  intros C D A c d f f' Hff'. unfold adj_phi.
  apply cat_comp_compat.
  - apply (fmor_compat (adj_right A)). exact Hff'.
  - apply cat_mor_eq_refl.
Qed.

Lemma adj_psi_compat : forall {C D : Category} (A : Adjunction C D)
  (c : cat_obj C) (d : cat_obj D)
  (g g' : cat_mor C c (fobj (adj_right A) d)),
  cat_mor_eq C c (fobj (adj_right A) d) g g' ->
  cat_mor_eq D (fobj (adj_left A) c) d (adj_psi A c d g) (adj_psi A c d g').
Proof.
  intros C D A c d g g' Hgg'. unfold adj_psi.
  apply cat_comp_compat.
  - apply cat_mor_eq_refl.
  - apply (fmor_compat (adj_left A)). exact Hgg'.
Qed.

(** Round-trip 1: phi (psi g) == g. *)
Lemma adj_phi_psi : forall {C D : Category} (A : Adjunction C D),
  unit_natural A -> triangle_right A ->
  forall c d (g : cat_mor C c (fobj (adj_right A) d)),
    cat_mor_eq C c (fobj (adj_right A) d)
      (adj_phi A c d (adj_psi A c d g)) g.
Proof.
  intros C D A Hu Htr c d g.
  exact (right_adjoint_transpose_roundtrip C D A Hu Htr c d g).
Qed.

(** Dual round-trip 2: psi (phi f) == f. *)
Lemma adj_psi_phi : forall {C D : Category} (A : Adjunction C D),
  counit_natural A -> triangle_left A ->
  forall c d (f : cat_mor D (fobj (adj_left A) c) d),
    cat_mor_eq D (fobj (adj_left A) c) d
      (adj_psi A c d (adj_phi A c d f)) f.
Proof.
  intros C D A Hc Htl c d f.
  unfold adj_psi, adj_phi.
  set (F := adj_left A). set (G := adj_right A).
  set (Fc := fobj F c). set (Gd := fobj G d).
  set (GFc := fobj G Fc). set (FGFc := fobj F GFc). set (FGd := fobj F Gd).
  apply (cat_mor_eq_trans D Fc d
    (cat_comp D Fc FGd d (adj_counit A d)
       (fmor F (cat_comp C c GFc Gd (fmor G f) (adj_unit A c))))
    (cat_comp D Fc FGd d (adj_counit A d)
       (cat_comp D Fc FGFc FGd (fmor F (fmor G f)) (fmor F (adj_unit A c))))
    f).
  { apply cat_comp_compat;
      [ apply cat_mor_eq_refl | apply (fmor_comp F (adj_unit A c) (fmor G f)) ]. }
  apply (cat_mor_eq_trans D Fc d _
    (cat_comp D Fc FGFc d
       (cat_comp D FGFc FGd d (adj_counit A d) (fmor F (fmor G f)))
       (fmor F (adj_unit A c)))
    f).
  { apply (cat_assoc D Fc FGFc FGd d
      (fmor F (adj_unit A c)) (fmor F (fmor G f)) (adj_counit A d)). }
  apply (cat_mor_eq_trans D Fc d _
    (cat_comp D Fc FGFc d
       (cat_comp D FGFc Fc d f (adj_counit A Fc))
       (fmor F (adj_unit A c)))
    f).
  { apply cat_comp_compat;
      [ apply cat_mor_eq_sym; apply (Hc Fc d f) | apply cat_mor_eq_refl ]. }
  apply (cat_mor_eq_trans D Fc d _
    (cat_comp D Fc Fc d f
       (cat_comp D Fc FGFc Fc (adj_counit A Fc) (fmor F (adj_unit A c))))
    f).
  { apply cat_mor_eq_sym.
    apply (cat_assoc D Fc FGFc Fc d (fmor F (adj_unit A c)) (adj_counit A Fc) f). }
  apply (cat_mor_eq_trans D Fc d _
    (cat_comp D Fc Fc d f (cat_id D Fc))
    f).
  { apply cat_comp_compat; [ apply cat_mor_eq_refl | apply (Htl c) ]. }
  apply cat_id_r.
Qed.

(** Naturality of phi in the left variable c:
    phi(f . F u) == phi(f) . u. *)
Lemma adj_phi_natural_left : forall {C D : Category} (A : Adjunction C D),
  unit_natural A ->
  forall c' c d (u : cat_mor C c' c) (f : cat_mor D (fobj (adj_left A) c) d),
    cat_mor_eq C c' (fobj (adj_right A) d)
      (adj_phi A c' d
        (cat_comp D (fobj (adj_left A) c') (fobj (adj_left A) c) d
          f (fmor (adj_left A) u)))
      (cat_comp C c' c (fobj (adj_right A) d) (adj_phi A c d f) u).
Proof.
  intros C D A Hu c' c d u f.
  unfold adj_phi.
  set (F := adj_left A). set (G := adj_right A).
  set (Fc' := fobj F c'). set (Fc := fobj F c). set (Gd := fobj G d).
  set (GFc' := fobj G Fc'). set (GFc := fobj G Fc).
  apply (cat_mor_eq_trans C c' Gd _
    (cat_comp C c' GFc' Gd
       (cat_comp C GFc' GFc Gd (fmor G f) (fmor G (fmor F u)))
       (adj_unit A c'))
    _).
  { apply cat_comp_compat; [ apply (fmor_comp G (fmor F u) f) | apply cat_mor_eq_refl ]. }
  apply (cat_mor_eq_trans C c' Gd _
    (cat_comp C c' GFc Gd (fmor G f)
       (cat_comp C c' GFc' GFc (fmor G (fmor F u)) (adj_unit A c')))
    _).
  { apply cat_mor_eq_sym.
    apply (cat_assoc C c' GFc' GFc Gd (adj_unit A c') (fmor G (fmor F u)) (fmor G f)). }
  apply (cat_mor_eq_trans C c' Gd _
    (cat_comp C c' GFc Gd (fmor G f)
       (cat_comp C c' c GFc (adj_unit A c) u))
    _).
  { apply cat_comp_compat;
      [ apply cat_mor_eq_refl | apply cat_mor_eq_sym; apply (Hu c' c u) ]. }
  apply (cat_assoc C c' c GFc Gd u (adj_unit A c) (fmor G f)).
Qed.

(** Naturality of phi in the right variable d:
    phi(v . f) == G v . phi(f). *)
Lemma adj_phi_natural_right : forall {C D : Category} (A : Adjunction C D),
  forall c d d' (v : cat_mor D d d') (f : cat_mor D (fobj (adj_left A) c) d),
    cat_mor_eq C c (fobj (adj_right A) d')
      (adj_phi A c d'
        (cat_comp D (fobj (adj_left A) c) d d' v f))
      (cat_comp C c (fobj (adj_right A) d) (fobj (adj_right A) d')
        (fmor (adj_right A) v) (adj_phi A c d f)).
Proof.
  intros C D A c d d' v f.
  unfold adj_phi.
  set (F := adj_left A). set (G := adj_right A).
  set (Fc := fobj F c). set (GFc := fobj G Fc).
  set (Gd := fobj G d). set (Gd' := fobj G d').
  apply (cat_mor_eq_trans C c Gd' _
    (cat_comp C c GFc Gd'
       (cat_comp C GFc Gd Gd' (fmor G v) (fmor G f))
       (adj_unit A c))
    _).
  { apply cat_comp_compat; [ apply (fmor_comp G f v) | apply cat_mor_eq_refl ]. }
  apply cat_mor_eq_sym.
  apply (cat_assoc C c GFc Gd Gd' (adj_unit A c) (fmor G f) (fmor G v)).
Qed.

(** Naturality of psi in the right variable d:
    psi(G v . g) == v . psi(g). *)
Lemma adj_psi_natural_right : forall {C D : Category} (A : Adjunction C D),
  counit_natural A ->
  forall c d d' (v : cat_mor D d d') (g : cat_mor C c (fobj (adj_right A) d)),
    cat_mor_eq D (fobj (adj_left A) c) d'
      (adj_psi A c d'
        (cat_comp C c (fobj (adj_right A) d) (fobj (adj_right A) d')
          (fmor (adj_right A) v) g))
      (cat_comp D (fobj (adj_left A) c) d d' v (adj_psi A c d g)).
Proof.
  intros C D A Hc c d d' v g.
  unfold adj_psi.
  set (F := adj_left A). set (G := adj_right A).
  set (Fc := fobj F c). set (Gd := fobj G d). set (Gd' := fobj G d').
  set (FGd := fobj F Gd). set (FGd' := fobj F Gd').
  apply (cat_mor_eq_trans D Fc d' _
    (cat_comp D Fc FGd' d' (adj_counit A d')
       (cat_comp D Fc FGd FGd' (fmor F (fmor G v)) (fmor F g)))
    _).
  { apply cat_comp_compat; [ apply cat_mor_eq_refl | apply (fmor_comp F g (fmor G v)) ]. }
  apply (cat_mor_eq_trans D Fc d' _
    (cat_comp D Fc FGd d'
       (cat_comp D FGd FGd' d' (adj_counit A d') (fmor F (fmor G v)))
       (fmor F g))
    _).
  { apply (cat_assoc D Fc FGd FGd' d' (fmor F g) (fmor F (fmor G v)) (adj_counit A d')). }
  apply (cat_mor_eq_trans D Fc d' _
    (cat_comp D Fc FGd d'
       (cat_comp D FGd d d' v (adj_counit A d))
       (fmor F g))
    _).
  { apply cat_comp_compat;
      [ apply cat_mor_eq_sym; apply (Hc d d' v) | apply cat_mor_eq_refl ]. }
  apply cat_mor_eq_sym.
  apply (cat_assoc D Fc FGd d d' (fmor F g) (adj_counit A d) v).
Qed.

(** Naturality of psi in the left variable c:
    psi(g . u) == psi(g) . F u. *)
Lemma adj_psi_natural_left : forall {C D : Category} (A : Adjunction C D),
  forall c' c d (u : cat_mor C c' c) (g : cat_mor C c (fobj (adj_right A) d)),
    cat_mor_eq D (fobj (adj_left A) c') d
      (adj_psi A c' d
        (cat_comp C c' c (fobj (adj_right A) d) g u))
      (cat_comp D (fobj (adj_left A) c') (fobj (adj_left A) c) d
        (adj_psi A c d g) (fmor (adj_left A) u)).
Proof.
  intros C D A c' c d u g.
  unfold adj_psi.
  set (F := adj_left A). set (G := adj_right A).
  set (Fc' := fobj F c'). set (Fc := fobj F c).
  set (Gd := fobj G d). set (FGd := fobj F Gd).
  apply (cat_mor_eq_trans D Fc' d _
    (cat_comp D Fc' FGd d (adj_counit A d)
       (cat_comp D Fc' Fc FGd (fmor F g) (fmor F u)))
    _).
  { apply cat_comp_compat; [ apply cat_mor_eq_refl | apply (fmor_comp F u g) ]. }
  apply (cat_assoc D Fc' Fc FGd d (fmor F u) (fmor F g) (adj_counit A d)).
Qed.

(** Converse equivalence: a natural Hom-bijection constructs a full
    natural adjunction. *)
Record HomAdjBijection (C D : Category) (F : Functor C D) (G : Functor D C) :=
  mkHomAdjBijection {
    hab_phi : forall c d, cat_mor D (fobj F c) d -> cat_mor C c (fobj G d);
    hab_psi : forall c d, cat_mor C c (fobj G d) -> cat_mor D (fobj F c) d;
    hab_phi_compat : forall c d (f f' : cat_mor D (fobj F c) d),
      cat_mor_eq D (fobj F c) d f f' ->
      cat_mor_eq C c (fobj G d) (hab_phi c d f) (hab_phi c d f');
    hab_psi_compat : forall c d (g g' : cat_mor C c (fobj G d)),
      cat_mor_eq C c (fobj G d) g g' ->
      cat_mor_eq D (fobj F c) d (hab_psi c d g) (hab_psi c d g');
    hab_phi_psi : forall c d (g : cat_mor C c (fobj G d)),
      cat_mor_eq C c (fobj G d) (hab_phi c d (hab_psi c d g)) g;
    hab_psi_phi : forall c d (f : cat_mor D (fobj F c) d),
      cat_mor_eq D (fobj F c) d (hab_psi c d (hab_phi c d f)) f;
    hab_nat_left : forall c' c d (u : cat_mor C c' c)
      (f : cat_mor D (fobj F c) d),
      cat_mor_eq C c' (fobj G d)
        (hab_phi c' d (cat_comp D (fobj F c') (fobj F c) d f (fmor F u)))
        (cat_comp C c' c (fobj G d) (hab_phi c d f) u);
    hab_nat_right : forall c d d' (v : cat_mor D d d')
      (f : cat_mor D (fobj F c) d),
      cat_mor_eq C c (fobj G d')
        (hab_phi c d' (cat_comp D (fobj F c) d d' v f))
        (cat_comp C c (fobj G d) (fobj G d') (fmor G v) (hab_phi c d f));
  }.

Arguments hab_phi {C D F G} _ _ _ _.
Arguments hab_psi {C D F G} _ _ _ _.

Definition hom_bijection_of_adj {C D : Category} (A : Adjunction C D)
  (H : is_natural_adjunction A) :
  HomAdjBijection C D (adj_left A) (adj_right A) :=
  mkHomAdjBijection C D (adj_left A) (adj_right A)
    (adj_phi A) (adj_psi A)
    (adj_phi_compat A) (adj_psi_compat A)
    (adj_phi_psi A (proj1 (proj2 H)) (proj2 (proj1 H)))
    (adj_psi_phi A (proj2 (proj2 H)) (proj1 (proj1 H)))
    (adj_phi_natural_left A (proj1 (proj2 H)))
    (adj_phi_natural_right A).

Definition adj_from_hom_bijection {C D : Category}
  {F : Functor C D} {G : Functor D C}
  (H : HomAdjBijection C D F G) : Adjunction C D :=
  mkAdj C D F G
    (fun c => hab_phi H c (fobj F c) (cat_id D (fobj F c)))
    (fun d => hab_psi H (fobj G d) d (cat_id C (fobj G d))).

Lemma hab_phi_as_unit : forall {C D : Category}
  {F : Functor C D} {G : Functor D C}
  (H : HomAdjBijection C D F G) c d (f : cat_mor D (fobj F c) d),
  cat_mor_eq C c (fobj G d)
    (hab_phi H c d f)
    (cat_comp C c (fobj G (fobj F c)) (fobj G d)
      (fmor G f) (adj_unit (adj_from_hom_bijection H) c)).
Proof.
  intros C D F G H c d f. simpl.
  apply (cat_mor_eq_trans C c (fobj G d)
    (hab_phi H c d f)
    (hab_phi H c d (cat_comp D (fobj F c) (fobj F c) d f (cat_id D (fobj F c))))
    _).
  - apply (hab_phi_compat C D F G H). apply cat_mor_eq_sym. apply cat_id_r.
  - apply (hab_nat_right C D F G H).
Qed.

Lemma hab_psi_as_counit : forall {C D : Category}
  {F : Functor C D} {G : Functor D C}
  (H : HomAdjBijection C D F G) c d (g : cat_mor C c (fobj G d)),
  cat_mor_eq D (fobj F c) d
    (hab_psi H c d g)
    (cat_comp D (fobj F c) (fobj F (fobj G d)) d
      (adj_counit (adj_from_hom_bijection H) d) (fmor F g)).
Proof.
  intros C D F G H c d g. simpl.
  set (eps_d := hab_psi H (fobj G d) d (cat_id C (fobj G d))).
  apply (cat_mor_eq_trans D (fobj F c) d
    (hab_psi H c d g)
    (hab_psi H c d (hab_phi H c d
      (cat_comp D (fobj F c) (fobj F (fobj G d)) d eps_d (fmor F g))))
    _).
  - apply (hab_psi_compat C D F G H).
    apply cat_mor_eq_sym.
    apply (cat_mor_eq_trans C c (fobj G d) _
      (cat_comp C c (fobj G d) (fobj G d)
         (hab_phi H (fobj G d) d eps_d) g)
      g).
    + apply (hab_nat_left C D F G H).
    + apply (cat_mor_eq_trans C c (fobj G d) _
        (cat_comp C c (fobj G d) (fobj G d) (cat_id C (fobj G d)) g)
        g).
      * apply cat_comp_compat;
          [ apply (hab_phi_psi C D F G H) | apply cat_mor_eq_refl ].
      * apply cat_id_l.
  - apply (hab_psi_phi C D F G H).
Qed.

Theorem adj_from_hom_bijection_valid : forall {C D : Category}
  {F : Functor C D} {G : Functor D C}
  (H : HomAdjBijection C D F G),
  is_natural_adjunction (adj_from_hom_bijection H).
Proof.
  intros C D F G H.
  split; [ split | split ].
  - (* triangle_left *)
    intro c. simpl.
    apply (cat_mor_eq_trans D (fobj F c) (fobj F c) _
      (hab_psi H c (fobj F c)
        (hab_phi H c (fobj F c) (cat_id D (fobj F c))))
      (cat_id D (fobj F c))).
    + apply cat_mor_eq_sym. apply (hab_psi_as_counit H).
    + apply (hab_psi_phi C D F G H).
  - (* triangle_right *)
    intro d. simpl.
    apply (cat_mor_eq_trans C (fobj G d) (fobj G d) _
      (hab_phi H (fobj G d) d
        (hab_psi H (fobj G d) d (cat_id C (fobj G d))))
      (cat_id C (fobj G d))).
    + apply cat_mor_eq_sym. apply (hab_phi_as_unit H).
    + apply (hab_phi_psi C D F G H).
  - (* unit_natural *)
    intros c c' g. simpl.
    apply (cat_mor_eq_trans C c (fobj G (fobj F c')) _
      (hab_phi H c (fobj F c')
        (cat_comp D (fobj F c) (fobj F c') (fobj F c')
          (cat_id D (fobj F c')) (fmor F g)))
      _).
    + apply cat_mor_eq_sym. apply (hab_nat_left C D F G H).
    + apply (cat_mor_eq_trans C c (fobj G (fobj F c')) _
        (hab_phi H c (fobj F c') (fmor F g))
        _).
      * apply (hab_phi_compat C D F G H). apply cat_id_l.
      * apply (hab_phi_as_unit H).
  - (* counit_natural *)
    intros d d' k. simpl.
    set (eps_d := hab_psi H (fobj G d) d (cat_id C (fobj G d))).
    set (eps_d' := hab_psi H (fobj G d') d' (cat_id C (fobj G d'))).
    apply (cat_mor_eq_trans D (fobj F (fobj G d)) d'
      (cat_comp D (fobj F (fobj G d)) d d' k eps_d)
      (hab_psi H (fobj G d) d' (hab_phi H (fobj G d) d'
        (cat_comp D (fobj F (fobj G d)) d d' k eps_d)))
      _).
    { apply cat_mor_eq_sym. apply (hab_psi_phi C D F G H). }
    apply (cat_mor_eq_trans D (fobj F (fobj G d)) d' _
      (hab_psi H (fobj G d) d'
        (hab_phi H (fobj G d) d'
          (cat_comp D (fobj F (fobj G d)) (fobj F (fobj G d')) d'
            eps_d' (fmor F (fmor G k)))))
      _).
    + apply (hab_psi_compat C D F G H).
      apply (cat_mor_eq_trans C (fobj G d) (fobj G d') _
        (cat_comp C (fobj G d) (fobj G d) (fobj G d')
          (fmor G k) (hab_phi H (fobj G d) d eps_d))
        _).
      { apply (hab_nat_right C D F G H). }
      apply (cat_mor_eq_trans C (fobj G d) (fobj G d') _
        (fmor G k)
        _).
      { apply (cat_mor_eq_trans C (fobj G d) (fobj G d') _
          (cat_comp C (fobj G d) (fobj G d) (fobj G d')
            (fmor G k) (cat_id C (fobj G d)))
          (fmor G k)).
        - apply cat_comp_compat;
            [ apply cat_mor_eq_refl | apply (hab_phi_psi C D F G H) ].
        - apply cat_id_r. }
      apply cat_mor_eq_sym.
      apply (cat_mor_eq_trans C (fobj G d) (fobj G d') _
        (cat_comp C (fobj G d) (fobj G d') (fobj G d')
          (hab_phi H (fobj G d') d' eps_d') (fmor G k))
        (fmor G k)).
      { apply (hab_nat_left C D F G H). }
      apply (cat_mor_eq_trans C (fobj G d) (fobj G d') _
        (cat_comp C (fobj G d) (fobj G d') (fobj G d')
          (cat_id C (fobj G d')) (fmor G k))
        (fmor G k)).
      * apply cat_comp_compat;
          [ apply (hab_phi_psi C D F G H) | apply cat_mor_eq_refl ].
      * apply cat_id_l.
    + apply (hab_psi_phi C D F G H).
Qed.

(* ================================================================= *)
(*  PART II: Uniqueness of right & left adjoints up to NaturalIso    *)
(* ================================================================= *)

Section RightAdjointUniqueness.
  Context (C D : Category) (F : Functor C D) (G1 G2 : Functor D C).
  Context (eta1 : forall c, cat_mor C c (fobj G1 (fobj F c)))
          (eps1 : forall d, cat_mor D (fobj F (fobj G1 d)) d)
          (eta2 : forall c, cat_mor C c (fobj G2 (fobj F c)))
          (eps2 : forall d, cat_mor D (fobj F (fobj G2 d)) d).

  Let A1 : Adjunction C D := mkAdj C D F G1 eta1 eps1.
  Let A2 : Adjunction C D := mkAdj C D F G2 eta2 eps2.

  Definition right_adj_mate_comp (d : cat_obj D) : cat_mor C (fobj G1 d) (fobj G2 d) :=
    adj_phi A2 (fobj G1 d) d (eps1 d).

  Lemma right_adj_mate_natural :
    is_natural_adjunction A1 -> is_natural_adjunction A2 ->
    forall d d' (k : cat_mor D d d'),
      cat_mor_eq C (fobj G1 d) (fobj G2 d')
        (cat_comp C (fobj G1 d) (fobj G1 d') (fobj G2 d')
          (right_adj_mate_comp d') (fmor G1 k))
        (cat_comp C (fobj G1 d) (fobj G2 d) (fobj G2 d')
          (fmor G2 k) (right_adj_mate_comp d)).
  Proof.
    intros [_ [_ Hc1]] [_ [Hu2 _]] d d' k.
    unfold right_adj_mate_comp.
    apply (cat_mor_eq_trans C (fobj G1 d) (fobj G2 d') _
      (adj_phi A2 (fobj G1 d) d'
        (cat_comp D (fobj F (fobj G1 d)) (fobj F (fobj G1 d')) d'
          (eps1 d') (fmor F (fmor G1 k))))
      _).
    { apply cat_mor_eq_sym.
      apply (adj_phi_natural_left A2 Hu2 (fobj G1 d) (fobj G1 d') d' (fmor G1 k) (eps1 d')). }
    apply (cat_mor_eq_trans C (fobj G1 d) (fobj G2 d') _
      (adj_phi A2 (fobj G1 d) d'
        (cat_comp D (fobj F (fobj G1 d)) d d' k (eps1 d)))
      _).
    { apply (adj_phi_compat A2). apply cat_mor_eq_sym. apply (Hc1 d d' k). }
    apply (adj_phi_natural_right A2 (fobj G1 d) d d' k (eps1 d)).
  Qed.

  Lemma right_adj_mate_left_inv :
    is_natural_adjunction A1 -> is_natural_adjunction A2 ->
    forall d : cat_obj D,
      cat_mor_eq C (fobj G1 d) (fobj G1 d)
        (cat_comp C (fobj G1 d) (fobj G2 d) (fobj G1 d)
          (adj_phi A1 (fobj G2 d) d (eps2 d)) (right_adj_mate_comp d))
        (cat_id C (fobj G1 d)).
  Proof.
    intros [[_ Htr1] [Hu1 _]] [[Htl2 _] [_ Hc2]] d.
    unfold right_adj_mate_comp.
    apply (cat_mor_eq_trans C (fobj G1 d) (fobj G1 d) _
      (adj_phi A1 (fobj G1 d) d
        (cat_comp D (fobj F (fobj G1 d)) (fobj F (fobj G2 d)) d
          (eps2 d) (fmor F (adj_phi A2 (fobj G1 d) d (eps1 d)))))
      _).
    { apply cat_mor_eq_sym.
      apply (adj_phi_natural_left A1 Hu1 (fobj G1 d) (fobj G2 d) d
        (adj_phi A2 (fobj G1 d) d (eps1 d)) (eps2 d)). }
    apply (cat_mor_eq_trans C (fobj G1 d) (fobj G1 d) _
      (adj_phi A1 (fobj G1 d) d (eps1 d))
      _).
    { apply (adj_phi_compat A1).
      exact (adj_psi_phi A2 Hc2 Htl2 (fobj G1 d) d (eps1 d)). }
    exact (Htr1 d).
  Qed.

  Lemma right_adj_mate_compat_unit :
    is_natural_adjunction A1 -> is_natural_adjunction A2 ->
    forall c : cat_obj C,
      cat_mor_eq C c (fobj G2 (fobj F c))
        (cat_comp C c (fobj G1 (fobj F c)) (fobj G2 (fobj F c))
          (right_adj_mate_comp (fobj F c)) (eta1 c))
        (eta2 c).
  Proof.
    intros [[Htl1 _] _] [_ [Hu2 _]] c.
    unfold right_adj_mate_comp.
    apply (cat_mor_eq_trans C c (fobj G2 (fobj F c)) _
      (adj_phi A2 c (fobj F c)
        (cat_comp D (fobj F c) (fobj F (fobj G1 (fobj F c))) (fobj F c)
          (eps1 (fobj F c)) (fmor F (eta1 c))))
      _).
    { apply cat_mor_eq_sym.
      apply (adj_phi_natural_left A2 Hu2 c (fobj G1 (fobj F c)) (fobj F c)
        (eta1 c) (eps1 (fobj F c))). }
    apply (cat_mor_eq_trans C c (fobj G2 (fobj F c)) _
      (adj_phi A2 c (fobj F c) (cat_id D (fobj F c)))
      _).
    { apply (adj_phi_compat A2). exact (Htl1 c). }
    unfold adj_phi. simpl.
    apply (cat_mor_eq_trans C c (fobj G2 (fobj F c)) _
      (cat_comp C c (fobj G2 (fobj F c)) (fobj G2 (fobj F c))
        (cat_id C (fobj G2 (fobj F c))) (eta2 c))
      _).
    - apply cat_comp_compat; [ apply (fmor_id G2) | apply cat_mor_eq_refl ].
    - apply cat_id_l.
  Qed.

End RightAdjointUniqueness.

(** ★ Closing the horizon of Chapter 14.5 fn [^1]:
    Any two right adjoints to the same left adjoint F are canonically
    naturally isomorphic in [D, C], and the isomorphism is the unique
    natural transformation commuting with the units. *)
Theorem right_adjoint_unique_up_to_nat_iso :
  forall (C D : Category) (F : Functor C D) (G1 G2 : Functor D C)
    (eta1 : forall c, cat_mor C c (fobj G1 (fobj F c)))
    (eps1 : forall d, cat_mor D (fobj F (fobj G1 d)) d)
    (eta2 : forall c, cat_mor C c (fobj G2 (fobj F c)))
    (eps2 : forall d, cat_mor D (fobj F (fobj G2 d)) d)
    (H1 : is_natural_adjunction (mkAdj C D F G1 eta1 eps1))
    (H2 : is_natural_adjunction (mkAdj C D F G2 eta2 eps2)),
  exists theta : NatTrans D C G1 G2,
    NaturalIso D C G1 G2 theta /\
    (forall c : cat_obj C,
      cat_mor_eq C c (fobj G2 (fobj F c))
        (cat_comp C c (fobj G1 (fobj F c)) (fobj G2 (fobj F c))
          (nt_comp theta (fobj F c)) (eta1 c))
        (eta2 c)) /\
    (forall theta' : NatTrans D C G1 G2,
      (forall c : cat_obj C,
        cat_mor_eq C c (fobj G2 (fobj F c))
          (cat_comp C c (fobj G1 (fobj F c)) (fobj G2 (fobj F c))
            (nt_comp theta' (fobj F c)) (eta1 c))
          (eta2 c)) ->
      nt_eq D C G1 G2 theta' theta).
Proof.
  intros C D F G1 G2 eta1 eps1 eta2 eps2 H1 H2.
  set (theta := mkNatTrans D C G1 G2
    (right_adj_mate_comp C D F G1 G2 eps1 eta2 eps2)
    (right_adj_mate_natural C D F G1 G2 eta1 eps1 eta2 eps2 H1 H2)).
  set (theta_inv := mkNatTrans D C G2 G1
    (right_adj_mate_comp C D F G2 G1 eps2 eta1 eps1)
    (right_adj_mate_natural C D F G2 G1 eta2 eps2 eta1 eps1 H2 H1)).
  exists theta. split; [ | split ].
  - exists theta_inv. split.
    + intro d. simpl.
      exact (right_adj_mate_left_inv C D F G1 G2 eta1 eps1 eta2 eps2 H1 H2 d).
    + intro d. simpl.
      exact (right_adj_mate_left_inv C D F G2 G1 eta2 eps2 eta1 eps1 H2 H1 d).
  - intro c. simpl.
    exact (right_adj_mate_compat_unit C D F G1 G2 eta1 eps1 eta2 eps2 H1 H2 c).
  - intros theta' Hunit d. simpl.
    pose proof (proj2 (proj1 H1)) as Htr1.
    apply (cat_mor_eq_trans C (fobj G1 d) (fobj G2 d)
      (nt_comp theta' d)
      (cat_comp C (fobj G1 d) (fobj G1 d) (fobj G2 d)
        (nt_comp theta' d) (cat_id C (fobj G1 d)))
      _).
    { apply cat_mor_eq_sym. apply cat_id_r. }
    apply (cat_mor_eq_trans C (fobj G1 d) (fobj G2 d) _
      (cat_comp C (fobj G1 d) (fobj G1 d) (fobj G2 d)
        (nt_comp theta' d)
        (cat_comp C (fobj G1 d) (fobj G1 (fobj F (fobj G1 d))) (fobj G1 d)
          (fmor G1 (eps1 d)) (eta1 (fobj G1 d))))
      _).
    { apply cat_comp_compat;
        [ apply cat_mor_eq_refl | apply cat_mor_eq_sym; apply (Htr1 d) ]. }
    apply (cat_mor_eq_trans C (fobj G1 d) (fobj G2 d) _
      (cat_comp C (fobj G1 d) (fobj G1 (fobj F (fobj G1 d))) (fobj G2 d)
        (cat_comp C (fobj G1 (fobj F (fobj G1 d))) (fobj G1 d) (fobj G2 d)
          (nt_comp theta' d) (fmor G1 (eps1 d)))
        (eta1 (fobj G1 d)))
      _).
    { apply (cat_assoc C (fobj G1 d) (fobj G1 (fobj F (fobj G1 d)))
        (fobj G1 d) (fobj G2 d)
        (eta1 (fobj G1 d)) (fmor G1 (eps1 d)) (nt_comp theta' d)). }
    apply (cat_mor_eq_trans C (fobj G1 d) (fobj G2 d) _
      (cat_comp C (fobj G1 d) (fobj G1 (fobj F (fobj G1 d))) (fobj G2 d)
        (cat_comp C (fobj G1 (fobj F (fobj G1 d)))
          (fobj G2 (fobj F (fobj G1 d))) (fobj G2 d)
          (fmor G2 (eps1 d)) (nt_comp theta' (fobj F (fobj G1 d))))
        (eta1 (fobj G1 d)))
      _).
    { apply cat_comp_compat;
        [ apply (nt_natural theta' (eps1 d)) | apply cat_mor_eq_refl ]. }
    apply (cat_mor_eq_trans C (fobj G1 d) (fobj G2 d) _
      (cat_comp C (fobj G1 d) (fobj G2 (fobj F (fobj G1 d))) (fobj G2 d)
        (fmor G2 (eps1 d))
        (cat_comp C (fobj G1 d) (fobj G1 (fobj F (fobj G1 d)))
          (fobj G2 (fobj F (fobj G1 d)))
          (nt_comp theta' (fobj F (fobj G1 d))) (eta1 (fobj G1 d))))
      _).
    { apply cat_mor_eq_sym.
      apply (cat_assoc C (fobj G1 d) (fobj G1 (fobj F (fobj G1 d)))
        (fobj G2 (fobj F (fobj G1 d))) (fobj G2 d)
        (eta1 (fobj G1 d)) (nt_comp theta' (fobj F (fobj G1 d)))
        (fmor G2 (eps1 d))). }
    apply cat_comp_compat.
    + apply cat_mor_eq_refl.
    + exact (Hunit (fobj G1 d)).
Qed.

(** Dual theorem: uniqueness of left adjoints up to canonical NaturalIso. *)
Section LeftAdjointUniqueness.
  Context (C D : Category) (F1 F2 : Functor C D) (G : Functor D C).
  Context (eta1 : forall c, cat_mor C c (fobj G (fobj F1 c)))
          (eps1 : forall d, cat_mor D (fobj F1 (fobj G d)) d)
          (eta2 : forall c, cat_mor C c (fobj G (fobj F2 c)))
          (eps2 : forall d, cat_mor D (fobj F2 (fobj G d)) d).

  Let A1 : Adjunction C D := mkAdj C D F1 G eta1 eps1.
  Let A2 : Adjunction C D := mkAdj C D F2 G eta2 eps2.

  Definition left_adj_mate_comp (c : cat_obj C) : cat_mor D (fobj F1 c) (fobj F2 c) :=
    adj_psi A1 c (fobj F2 c) (eta2 c).

  Lemma left_adj_mate_natural :
    is_natural_adjunction A1 -> is_natural_adjunction A2 ->
    forall c c' (u : cat_mor C c c'),
      cat_mor_eq D (fobj F1 c) (fobj F2 c')
        (cat_comp D (fobj F1 c) (fobj F1 c') (fobj F2 c')
          (left_adj_mate_comp c') (fmor F1 u))
        (cat_comp D (fobj F1 c) (fobj F2 c) (fobj F2 c')
          (fmor F2 u) (left_adj_mate_comp c)).
  Proof.
    intros [_ [_ Hc1]] [_ [Hu2 _]] c c' u.
    unfold left_adj_mate_comp.
    apply (cat_mor_eq_trans D (fobj F1 c) (fobj F2 c') _
      (adj_psi A1 c (fobj F2 c')
        (cat_comp C c c' (fobj G (fobj F2 c')) (eta2 c') u))
      _).
    { apply cat_mor_eq_sym.
      apply (adj_psi_natural_left A1 c c' (fobj F2 c') u (eta2 c')). }
    apply (cat_mor_eq_trans D (fobj F1 c) (fobj F2 c') _
      (adj_psi A1 c (fobj F2 c')
        (cat_comp C c (fobj G (fobj F2 c)) (fobj G (fobj F2 c'))
          (fmor G (fmor F2 u)) (eta2 c)))
      _).
    { apply (adj_psi_compat A1). exact (Hu2 c c' u). }
    apply (adj_psi_natural_right A1 Hc1 c (fobj F2 c) (fobj F2 c')
      (fmor F2 u) (eta2 c)).
  Qed.

  Lemma left_adj_mate_left_inv :
    is_natural_adjunction A1 -> is_natural_adjunction A2 ->
    forall c : cat_obj C,
      cat_mor_eq D (fobj F1 c) (fobj F1 c)
        (cat_comp D (fobj F1 c) (fobj F2 c) (fobj F1 c)
          (adj_psi A2 c (fobj F1 c) (eta1 c)) (left_adj_mate_comp c))
        (cat_id D (fobj F1 c)).
  Proof.
    intros [[Htl1 _] [_ Hc1]] [[_ Htr2] [Hu2 _]] c.
    unfold left_adj_mate_comp.
    apply (cat_mor_eq_trans D (fobj F1 c) (fobj F1 c) _
      (adj_psi A1 c (fobj F1 c)
        (cat_comp C c (fobj G (fobj F2 c)) (fobj G (fobj F1 c))
          (fmor G (adj_psi A2 c (fobj F1 c) (eta1 c))) (eta2 c)))
      _).
    { apply cat_mor_eq_sym.
      apply (adj_psi_natural_right A1 Hc1 c (fobj F2 c) (fobj F1 c)
        (adj_psi A2 c (fobj F1 c) (eta1 c)) (eta2 c)). }
    apply (cat_mor_eq_trans D (fobj F1 c) (fobj F1 c) _
      (adj_psi A1 c (fobj F1 c) (eta1 c))
      _).
    { apply (adj_psi_compat A1).
      exact (adj_phi_psi A2 Hu2 Htr2 c (fobj F1 c) (eta1 c)). }
    exact (Htl1 c).
  Qed.

End LeftAdjointUniqueness.

Theorem left_adjoint_unique_up_to_nat_iso :
  forall (C D : Category) (F1 F2 : Functor C D) (G : Functor D C)
    (eta1 : forall c, cat_mor C c (fobj G (fobj F1 c)))
    (eps1 : forall d, cat_mor D (fobj F1 (fobj G d)) d)
    (eta2 : forall c, cat_mor C c (fobj G (fobj F2 c)))
    (eps2 : forall d, cat_mor D (fobj F2 (fobj G d)) d)
    (H1 : is_natural_adjunction (mkAdj C D F1 G eta1 eps1))
    (H2 : is_natural_adjunction (mkAdj C D F2 G eta2 eps2)),
  exists sigma : NatTrans C D F1 F2,
    NaturalIso C D F1 F2 sigma.
Proof.
  intros C D F1 F2 G eta1 eps1 eta2 eps2 H1 H2.
  set (sigma := mkNatTrans C D F1 F2
    (left_adj_mate_comp C D F1 F2 G eta1 eps1 eta2)
    (left_adj_mate_natural C D F1 F2 G eta1 eps1 eta2 eps2 H1 H2)).
  set (sigma_inv := mkNatTrans C D F2 F1
    (left_adj_mate_comp C D F2 F1 G eta2 eps2 eta1)
    (left_adj_mate_natural C D F2 F1 G eta2 eps2 eta1 eps1 H2 H1)).
  exists sigma. exists sigma_inv. split.
  - intro c. simpl.
    exact (left_adj_mate_left_inv C D F1 F2 G eta1 eps1 eta2 eps2 H1 H2 c).
  - intro c. simpl.
    exact (left_adj_mate_left_inv C D F2 F1 G eta2 eps2 eta1 eps1 H2 H1 c).
Qed.

(* ================================================================= *)
(*  PART III: Composition of adjunctions & LevelAdj L instance       *)
(* ================================================================= *)

(** Composition of natural Hom-bijections:
    Hom_E(F2(F1 c), e) ~ Hom_D(F1 c, G2 e) ~ Hom_C(c, G1(G2 e)). *)
Definition compose_hom_bijection {C D E : Category}
  {F1 : Functor C D} {G1 : Functor D C}
  {F2 : Functor D E} {G2 : Functor E D}
  (H1 : HomAdjBijection C D F1 G1)
  (H2 : HomAdjBijection D E F2 G2) :
  HomAdjBijection C E (compose_functor C D E F2 F1)
                      (compose_functor E D C G1 G2).
Proof.
  refine (mkHomAdjBijection C E
    (compose_functor C D E F2 F1)
    (compose_functor E D C G1 G2)
    (fun c e f => hab_phi H1 c (fobj G2 e) (hab_phi H2 (fobj F1 c) e f))
    (fun c e g => hab_psi H2 (fobj F1 c) e (hab_psi H1 c (fobj G2 e) g))
    _ _ _ _ _ _).
  - intros c e f f' Hff'.
    apply (hab_phi_compat C D F1 G1 H1).
    apply (hab_phi_compat D E F2 G2 H2). exact Hff'.
  - intros c e g g' Hgg'.
    apply (hab_psi_compat D E F2 G2 H2).
    apply (hab_psi_compat C D F1 G1 H1). exact Hgg'.
  - intros c e g.
    apply (cat_mor_eq_trans C c (fobj G1 (fobj G2 e)) _
      (hab_phi H1 c (fobj G2 e) (hab_psi H1 c (fobj G2 e) g))
      g).
    + apply (hab_phi_compat C D F1 G1 H1).
      apply (hab_phi_psi D E F2 G2 H2).
    + apply (hab_phi_psi C D F1 G1 H1).
  - intros c e f.
    apply (cat_mor_eq_trans E (fobj F2 (fobj F1 c)) e _
      (hab_psi H2 (fobj F1 c) e (hab_phi H2 (fobj F1 c) e f))
      f).
    + apply (hab_psi_compat D E F2 G2 H2).
      apply (hab_psi_phi C D F1 G1 H1).
    + apply (hab_psi_phi D E F2 G2 H2).
  - intros c' c e u f. simpl.
    apply (cat_mor_eq_trans C c' (fobj G1 (fobj G2 e)) _
      (hab_phi H1 c' (fobj G2 e)
        (cat_comp D (fobj F1 c') (fobj F1 c) (fobj G2 e)
          (hab_phi H2 (fobj F1 c) e f) (fmor F1 u)))
      _).
    + apply (hab_phi_compat C D F1 G1 H1).
      apply (hab_nat_left D E F2 G2 H2).
    + apply (hab_nat_left C D F1 G1 H1).
  - intros c e e' v f. simpl.
    apply (cat_mor_eq_trans C c (fobj G1 (fobj G2 e')) _
      (hab_phi H1 c (fobj G2 e')
        (cat_comp D (fobj F1 c) (fobj G2 e) (fobj G2 e')
          (fmor G2 v) (hab_phi H2 (fobj F1 c) e f)))
      _).
    + apply (hab_phi_compat C D F1 G1 H1).
      apply (hab_nat_right D E F2 G2 H2).
    + apply (hab_nat_right C D F1 G1 H1).
Defined.

Definition compose_adjunction {C D E : Category}
  (A1 : Adjunction C D) (A2 : Adjunction D E)
  (HA1 : is_natural_adjunction A1) (HA2 : is_natural_adjunction A2) :
  Adjunction C E :=
  adj_from_hom_bijection
    (compose_hom_bijection
      (hom_bijection_of_adj A1 HA1)
      (hom_bijection_of_adj A2 HA2)).

Theorem compose_adjunction_valid : forall {C D E : Category}
  (A1 : Adjunction C D) (A2 : Adjunction D E)
  (HA1 : is_natural_adjunction A1) (HA2 : is_natural_adjunction A2),
  is_natural_adjunction (compose_adjunction A1 A2 HA1 HA2).
Proof.
  intros C D E A1 A2 HA1 HA2.
  apply adj_from_hom_bijection_valid.
Qed.

(** Non-trivial corpus instance from LevelForgetFunctor.v:
    LevelAdj L : EmbedToForgettable L -| ForgetFunctor L is a full
    natural adjunction (replacing the trivial-only AdjunctionInstances.v). *)
Theorem level_adj_is_natural_adjunction : forall (L : Level),
  is_natural_adjunction (LevelAdj L).
Proof.
  intro L. split; [ exact (level_adj_is_adjunction L) | split ].
  - intros S1 S2 f e. reflexivity.
  - intros T1 T2 k e. reflexivity.
Qed.

Corollary forget_functor_preserves_terminal : forall (L : Level)
  (T : cat_obj (ForgettableCat L)),
  is_terminal (ForgettableCat L) T ->
  is_terminal (SystemCat L) (fobj (ForgetFunctor L) T).
Proof.
  intros L T HT.
  destruct (level_adj_is_natural_adjunction L) as [[_ Htr] [Hu _]].
  exact (right_adjoint_preserves_terminal
    (SystemCat L) (ForgettableCat L) (LevelAdj L) Hu Htr T HT).
Qed.

(* ================================================================= *)
(*  PART IV: General limits/colimits & full RAPL / LAPL              *)
(* ================================================================= *)

(** Binary product in an arbitrary category C. *)
Definition is_binary_product (C : Category)
  (a b p : cat_obj C)
  (pi1 : cat_mor C p a) (pi2 : cat_mor C p b) : Prop :=
  forall (x : cat_obj C) (f : cat_mor C x a) (g : cat_mor C x b),
    exists m : cat_mor C x p,
      cat_mor_eq C x a (cat_comp C x p a pi1 m) f /\
      cat_mor_eq C x b (cat_comp C x p b pi2 m) g /\
      forall m' : cat_mor C x p,
        cat_mor_eq C x a (cat_comp C x p a pi1 m') f ->
        cat_mor_eq C x b (cat_comp C x p b pi2 m') g ->
        cat_mor_eq C x p m' m.

(** Equalizer of a parallel pair f, g : a -> b in C. *)
Definition is_equalizer (C : Category)
  (a b : cat_obj C) (f g : cat_mor C a b)
  (e : cat_obj C) (inc : cat_mor C e a) : Prop :=
  cat_mor_eq C e b (cat_comp C e a b f inc) (cat_comp C e a b g inc) /\
  forall (x : cat_obj C) (h : cat_mor C x a),
    cat_mor_eq C x b (cat_comp C x a b f h) (cat_comp C x a b g h) ->
    exists m : cat_mor C x e,
      cat_mor_eq C x a (cat_comp C x e a inc m) h /\
      forall m' : cat_mor C x e,
        cat_mor_eq C x a (cat_comp C x e a inc m') h ->
        cat_mor_eq C x e m' m.

(** Dual: binary coproduct in C. *)
Definition is_binary_coproduct (C : Category)
  (a b s : cat_obj C)
  (in1 : cat_mor C a s) (in2 : cat_mor C b s) : Prop :=
  forall (y : cat_obj C) (f : cat_mor C a y) (g : cat_mor C b y),
    exists m : cat_mor C s y,
      cat_mor_eq C a y (cat_comp C a s y m in1) f /\
      cat_mor_eq C b y (cat_comp C b s y m in2) g /\
      forall m' : cat_mor C s y,
        cat_mor_eq C a y (cat_comp C a s y m' in1) f ->
        cat_mor_eq C b y (cat_comp C b s y m' in2) g ->
        cat_mor_eq C s y m' m.

(** Concrete witnesses in SetoidCat. *)
Lemma setoid_has_binary_products : forall (A B : Setoid),
  is_binary_product SetoidCat A B (prod_setoid A B)
    (setoid_fst A B) (setoid_snd A B).
Proof.
  intros A B X f g.
  exists (setoid_pair X A B f g).
  split; [ apply setoid_prod_beta1 | split; [ apply setoid_prod_beta2 | ] ].
  intros m' H1 H2. exact (setoid_prod_unique X A B f g m' H1 H2).
Qed.

Lemma setoid_has_equalizers : forall (A B : Setoid) (f g : SetoidMor A B),
  is_equalizer SetoidCat A B f g (eq_setoid A B f g) (eq_incl A B f g).
Proof.
  intros A B f g. split.
  - exact (eq_equalizes A B f g).
  - intros X h Hh.
    exists (eq_mediator X A B f g h Hh).
    split; [ exact (eq_univ X A B f g h Hh) | ].
    intros m' Hm'. exact (eq_unique X A B f g h Hh m' Hm').
Qed.

Lemma setoid_has_binary_coproducts : forall (A B : Setoid),
  is_binary_coproduct SetoidCat A B (sum_setoid A B)
    (inl_mor A B) (inr_mor A B).
Proof.
  intros A B Y f g.
  exists (sum_copair Y A B f g).
  split; [ apply coprod_beta1 | split; [ apply coprod_beta2 | ] ].
  intros m' H1 H2. exact (coprod_unique Y A B f g m' H1 H2).
Qed.

(** ★ RAPL for binary products (closing the general-limit horizon of Ch 14.5). *)
Theorem right_adjoint_preserves_products :
  forall (C D : Category) (A : Adjunction C D),
    is_natural_adjunction A ->
    forall (d1 d2 p : cat_obj D)
      (pi1 : cat_mor D p d1) (pi2 : cat_mor D p d2),
      is_binary_product D d1 d2 p pi1 pi2 ->
      is_binary_product C
        (fobj (adj_right A) d1) (fobj (adj_right A) d2) (fobj (adj_right A) p)
        (fmor (adj_right A) pi1) (fmor (adj_right A) pi2).
Proof.
  intros C D A [[Htl Htr] [Hu Hc]] d1 d2 p pi1 pi2 Hprod c g1 g2.
  set (F := adj_left A). set (G := adj_right A).
  destruct (Hprod (fobj F c) (adj_psi A c d1 g1) (adj_psi A c d2 g2))
    as [m [Hm1 [Hm2 Huniq]]].
  exists (adj_phi A c p m).
  split; [ | split ].
  - (* G pi1 . phi(m) == phi(pi1 . m) == phi(psi(g1)) == g1 *)
    apply (cat_mor_eq_trans C c (fobj G d1) _
      (adj_phi A c d1 (cat_comp D (fobj F c) p d1 pi1 m))
      g1).
    + apply cat_mor_eq_sym. apply (adj_phi_natural_right A c p d1 pi1 m).
    + apply (cat_mor_eq_trans C c (fobj G d1) _
        (adj_phi A c d1 (adj_psi A c d1 g1))
        g1).
      * apply (adj_phi_compat A). exact Hm1.
      * exact (adj_phi_psi A Hu Htr c d1 g1).
  - (* G pi2 . phi(m) == g2 *)
    apply (cat_mor_eq_trans C c (fobj G d2) _
      (adj_phi A c d2 (cat_comp D (fobj F c) p d2 pi2 m))
      g2).
    + apply cat_mor_eq_sym. apply (adj_phi_natural_right A c p d2 pi2 m).
    + apply (cat_mor_eq_trans C c (fobj G d2) _
        (adj_phi A c d2 (adj_psi A c d2 g2))
        g2).
      * apply (adj_phi_compat A). exact Hm2.
      * exact (adj_phi_psi A Hu Htr c d2 g2).
  - (* Uniqueness via transpose psi *)
    intros k' Hk'1 Hk'2.
    assert (Hm' : cat_mor_eq D (fobj F c) p (adj_psi A c p k') m).
    { apply Huniq.
      - apply (cat_mor_eq_trans D (fobj F c) d1 _
          (adj_psi A c d1 (cat_comp C c (fobj G p) (fobj G d1) (fmor G pi1) k'))
          _).
        + apply cat_mor_eq_sym.
          apply (adj_psi_natural_right A Hc c p d1 pi1 k').
        + apply (adj_psi_compat A). exact Hk'1.
      - apply (cat_mor_eq_trans D (fobj F c) d2 _
          (adj_psi A c d2 (cat_comp C c (fobj G p) (fobj G d2) (fmor G pi2) k'))
          _).
        + apply cat_mor_eq_sym.
          apply (adj_psi_natural_right A Hc c p d2 pi2 k').
        + apply (adj_psi_compat A). exact Hk'2. }
    apply (cat_mor_eq_trans C c (fobj G p)
      k'
      (adj_phi A c p (adj_psi A c p k'))
      (adj_phi A c p m)).
    + apply cat_mor_eq_sym. exact (adj_phi_psi A Hu Htr c p k').
    + apply (adj_phi_compat A). exact Hm'.
Qed.

(** ★ RAPL for equalizers (together with terminal & products, this covers
    all finite limits!). *)
Theorem right_adjoint_preserves_equalizers :
  forall (C D : Category) (A : Adjunction C D),
    is_natural_adjunction A ->
    forall (d1 d2 : cat_obj D) (f g : cat_mor D d1 d2)
      (e : cat_obj D) (inc : cat_mor D e d1),
      is_equalizer D d1 d2 f g e inc ->
      is_equalizer C
        (fobj (adj_right A) d1) (fobj (adj_right A) d2)
        (fmor (adj_right A) f) (fmor (adj_right A) g)
        (fobj (adj_right A) e) (fmor (adj_right A) inc).
Proof.
  intros C D A [[Htl Htr] [Hu Hc]] d1 d2 f g e inc [Heq Huniv].
  set (F := adj_left A). set (G := adj_right A).
  split.
  - (* G f . G inc == G(f . inc) == G(g . inc) == G g . G inc *)
    apply (cat_mor_eq_trans C (fobj G e) (fobj G d2) _
      (fmor G (cat_comp D e d1 d2 f inc))
      _).
    + apply cat_mor_eq_sym. apply (fmor_comp G inc f).
    + apply (cat_mor_eq_trans C (fobj G e) (fobj G d2) _
        (fmor G (cat_comp D e d1 d2 g inc))
        _).
      * apply (fmor_compat G). exact Heq.
      * apply (fmor_comp G inc g).
  - intros c h Hh.
    assert (Hu_eq :
      cat_mor_eq D (fobj F c) d2
        (cat_comp D (fobj F c) d1 d2 f (adj_psi A c d1 h))
        (cat_comp D (fobj F c) d1 d2 g (adj_psi A c d1 h))).
    { apply (cat_mor_eq_trans D (fobj F c) d2 _
        (adj_psi A c d2 (cat_comp C c (fobj G d1) (fobj G d2) (fmor G f) h))
        _).
      - apply cat_mor_eq_sym. apply (adj_psi_natural_right A Hc c d1 d2 f h).
      - apply (cat_mor_eq_trans D (fobj F c) d2 _
          (adj_psi A c d2 (cat_comp C c (fobj G d1) (fobj G d2) (fmor G g) h))
          _).
        + apply (adj_psi_compat A). exact Hh.
        + apply (adj_psi_natural_right A Hc c d1 d2 g h). }
    destruct (Huniv (fobj F c) (adj_psi A c d1 h) Hu_eq) as [m [Hm Huniq]].
    exists (adj_phi A c e m).
    split.
    + apply (cat_mor_eq_trans C c (fobj G d1) _
        (adj_phi A c d1 (cat_comp D (fobj F c) e d1 inc m))
        h).
      * apply cat_mor_eq_sym. apply (adj_phi_natural_right A c e d1 inc m).
      * apply (cat_mor_eq_trans C c (fobj G d1) _
          (adj_phi A c d1 (adj_psi A c d1 h))
          h).
        -- apply (adj_phi_compat A). exact Hm.
        -- exact (adj_phi_psi A Hu Htr c d1 h).
    + intros k' Hk'.
      assert (Hm' : cat_mor_eq D (fobj F c) e (adj_psi A c e k') m).
      { apply Huniq.
        apply (cat_mor_eq_trans D (fobj F c) d1 _
          (adj_psi A c d1 (cat_comp C c (fobj G e) (fobj G d1) (fmor G inc) k'))
          _).
        - apply cat_mor_eq_sym. apply (adj_psi_natural_right A Hc c e d1 inc k').
        - apply (adj_psi_compat A). exact Hk'. }
      apply (cat_mor_eq_trans C c (fobj G e)
        k'
        (adj_phi A c e (adj_psi A c e k'))
        (adj_phi A c e m)).
      * apply cat_mor_eq_sym. exact (adj_phi_psi A Hu Htr c e k').
      * apply (adj_phi_compat A). exact Hm'.
Qed.

(** ★ Dual LAPL 1: Left adjoints preserve initial objects. *)
Theorem left_adjoint_preserves_initial :
  forall (C D : Category) (A : Adjunction C D),
    counit_natural A -> triangle_left A ->
    forall i : cat_obj C,
      is_initial C i -> is_initial D (fobj (adj_left A) i).
Proof.
  intros C D A Hc Htl i Hi d.
  destruct (Hi (fobj (adj_right A) d)) as [u Hu].
  exists (adj_psi A i d u).
  intro f.
  apply (cat_mor_eq_trans D (fobj (adj_left A) i) d
    (adj_psi A i d u)
    (adj_psi A i d (adj_phi A i d f))
    f).
  - apply (adj_psi_compat A). apply (Hu (adj_phi A i d f)).
  - exact (adj_psi_phi A Hc Htl i d f).
Qed.

(** ★ Dual LAPL 2: Left adjoints preserve binary coproducts. *)
Theorem left_adjoint_preserves_coproducts :
  forall (C D : Category) (A : Adjunction C D),
    is_natural_adjunction A ->
    forall (c1 c2 s : cat_obj C)
      (in1 : cat_mor C c1 s) (in2 : cat_mor C c2 s),
      is_binary_coproduct C c1 c2 s in1 in2 ->
      is_binary_coproduct D
        (fobj (adj_left A) c1) (fobj (adj_left A) c2) (fobj (adj_left A) s)
        (fmor (adj_left A) in1) (fmor (adj_left A) in2).
Proof.
  intros C D A [[Htl Htr] [Hu Hc]] c1 c2 s in1 in2 Hcop d f1 f2.
  set (F := adj_left A). set (G := adj_right A).
  destruct (Hcop (fobj G d) (adj_phi A c1 d f1) (adj_phi A c2 d f2))
    as [m [Hm1 [Hm2 Huniq]]].
  exists (adj_psi A s d m).
  split; [ | split ].
  - apply (cat_mor_eq_trans D (fobj F c1) d _
      (adj_psi A c1 d (cat_comp C c1 s (fobj G d) m in1))
      f1).
    + apply cat_mor_eq_sym. apply (adj_psi_natural_left A c1 s d in1 m).
    + apply (cat_mor_eq_trans D (fobj F c1) d _
        (adj_psi A c1 d (adj_phi A c1 d f1))
        f1).
      * apply (adj_psi_compat A). exact Hm1.
      * exact (adj_psi_phi A Hc Htl c1 d f1).
  - apply (cat_mor_eq_trans D (fobj F c2) d _
      (adj_psi A c2 d (cat_comp C c2 s (fobj G d) m in2))
      f2).
    + apply cat_mor_eq_sym. apply (adj_psi_natural_left A c2 s d in2 m).
    + apply (cat_mor_eq_trans D (fobj F c2) d _
        (adj_psi A c2 d (adj_phi A c2 d f2))
        f2).
      * apply (adj_psi_compat A). exact Hm2.
      * exact (adj_psi_phi A Hc Htl c2 d f2).
  - intros k' Hk'1 Hk'2.
    assert (Hm' : cat_mor_eq C s (fobj G d) (adj_phi A s d k') m).
    { apply Huniq.
      - apply (cat_mor_eq_trans C c1 (fobj G d) _
          (adj_phi A c1 d (cat_comp D (fobj F c1) (fobj F s) d k' (fmor F in1)))
          _).
        + apply cat_mor_eq_sym. apply (adj_phi_natural_left A Hu c1 s d in1 k').
        + apply (adj_phi_compat A). exact Hk'1.
      - apply (cat_mor_eq_trans C c2 (fobj G d) _
          (adj_phi A c2 d (cat_comp D (fobj F c2) (fobj F s) d k' (fmor F in2)))
          _).
        + apply cat_mor_eq_sym. apply (adj_phi_natural_left A Hu c2 s d in2 k').
        + apply (adj_phi_compat A). exact Hk'2. }
    apply (cat_mor_eq_trans D (fobj F s) d
      k'
      (adj_psi A s d (adj_phi A s d k'))
      (adj_psi A s d m)).
    + apply cat_mor_eq_sym. exact (adj_psi_phi A Hc Htl s d k').
    + apply (adj_psi_compat A). exact Hm'.
Qed.

Corollary embed_to_forgettable_preserves_initial : forall (L : Level)
  (I : System L),
  is_initial (SystemCat L) I ->
  is_initial (ForgettableCat L) (fobj (EmbedToForgettable L) I).
Proof.
  intros L I HI.
  destruct (level_adj_is_natural_adjunction L) as [[Htl _] [_ Hc]].
  exact (left_adjoint_preserves_initial
    (SystemCat L) (ForgettableCat L) (LevelAdj L) Hc Htl I HI).
Qed.

(* ================================================================= *)
(*  PART V: Every natural adjunction induces a categorical monad     *)
(* ================================================================= *)

(** A categorical monad (T, eta, mu) on an arbitrary Category C. *)
Record CatMonad (C : Category) := mkCatMonad {
  cm_T : Functor C C;
  cm_eta : NatTrans C C (id_functor C) cm_T;
  cm_mu : NatTrans C C (compose_functor C C C cm_T cm_T) cm_T;
  (* mu_c . eta_{T c} == id_{T c} *)
  cm_left_unit : forall c : cat_obj C,
    cat_mor_eq C (fobj cm_T c) (fobj cm_T c)
      (cat_comp C (fobj cm_T c) (fobj cm_T (fobj cm_T c)) (fobj cm_T c)
        (nt_comp cm_mu c) (nt_comp cm_eta (fobj cm_T c)))
      (cat_id C (fobj cm_T c));
  (* mu_c . T(eta_c) == id_{T c} *)
  cm_right_unit : forall c : cat_obj C,
    cat_mor_eq C (fobj cm_T c) (fobj cm_T c)
      (cat_comp C (fobj cm_T c) (fobj cm_T (fobj cm_T c)) (fobj cm_T c)
        (nt_comp cm_mu c) (fmor cm_T (nt_comp cm_eta c)))
      (cat_id C (fobj cm_T c));
  (* mu_c . T(mu_c) == mu_c . mu_{T c} *)
  cm_assoc : forall c : cat_obj C,
    cat_mor_eq C (fobj cm_T (fobj cm_T (fobj cm_T c))) (fobj cm_T c)
      (cat_comp C (fobj cm_T (fobj cm_T (fobj cm_T c)))
        (fobj cm_T (fobj cm_T c)) (fobj cm_T c)
        (nt_comp cm_mu c) (fmor cm_T (nt_comp cm_mu c)))
      (cat_comp C (fobj cm_T (fobj cm_T (fobj cm_T c)))
        (fobj cm_T (fobj cm_T c)) (fobj cm_T c)
        (nt_comp cm_mu c) (nt_comp cm_mu (fobj cm_T c)));
}.

Arguments cm_T {C} _.
Arguments cm_eta {C} _.
Arguments cm_mu {C} _.

(** Multiplication mu_c := G(eps_{F c}) is natural in c. *)
Lemma adj_monad_mu_natural : forall {C D : Category} (A : Adjunction C D),
  counit_natural A ->
  let F := adj_left A in
  let G := adj_right A in
  let T := compose_functor C D C G F in
  forall c c' (h : cat_mor C c c'),
    cat_mor_eq C (fobj (compose_functor C C C T T) c) (fobj T c')
      (cat_comp C (fobj (compose_functor C C C T T) c)
        (fobj (compose_functor C C C T T) c') (fobj T c')
        (fmor G (adj_counit A (fobj F c')))
        (fmor (compose_functor C C C T T) h))
      (cat_comp C (fobj (compose_functor C C C T T) c)
        (fobj T c) (fobj T c')
        (fmor T h)
        (fmor G (adj_counit A (fobj F c)))).
Proof.
  intros C D A Hc F G T c c' h. simpl.
  apply (cat_mor_eq_trans C
    (fobj G (fobj F (fobj G (fobj F c)))) (fobj G (fobj F c')) _
    (fmor G
      (cat_comp D (fobj F (fobj G (fobj F c)))
        (fobj F (fobj G (fobj F c'))) (fobj F c')
        (adj_counit A (fobj F c'))
        (fmor F (fmor G (fmor F h)))))
    _).
  { apply cat_mor_eq_sym.
    apply (fmor_comp G (fmor F (fmor G (fmor F h))) (adj_counit A (fobj F c'))). }
  apply (cat_mor_eq_trans C
    (fobj G (fobj F (fobj G (fobj F c)))) (fobj G (fobj F c')) _
    (fmor G
      (cat_comp D (fobj F (fobj G (fobj F c))) (fobj F c) (fobj F c')
        (fmor F h) (adj_counit A (fobj F c))))
    _).
  { apply (fmor_compat G). apply cat_mor_eq_sym.
    exact (Hc (fobj F c) (fobj F c') (fmor F h)). }
  apply (fmor_comp G (adj_counit A (fobj F c)) (fmor F h)).
Qed.

Lemma adj_monad_left_unit : forall {C D : Category} (A : Adjunction C D),
  triangle_right A ->
  let F := adj_left A in
  let G := adj_right A in
  forall c : cat_obj C,
    cat_mor_eq C (fobj G (fobj F c)) (fobj G (fobj F c))
      (cat_comp C (fobj G (fobj F c))
        (fobj G (fobj F (fobj G (fobj F c)))) (fobj G (fobj F c))
        (fmor G (adj_counit A (fobj F c)))
        (adj_unit A (fobj G (fobj F c))))
      (cat_id C (fobj G (fobj F c))).
Proof.
  intros C D A Htr F G c. exact (Htr (fobj F c)).
Qed.

Lemma adj_monad_right_unit : forall {C D : Category} (A : Adjunction C D),
  triangle_left A ->
  let F := adj_left A in
  let G := adj_right A in
  forall c : cat_obj C,
    cat_mor_eq C (fobj G (fobj F c)) (fobj G (fobj F c))
      (cat_comp C (fobj G (fobj F c))
        (fobj G (fobj F (fobj G (fobj F c)))) (fobj G (fobj F c))
        (fmor G (adj_counit A (fobj F c)))
        (fmor G (fmor F (adj_unit A c))))
      (cat_id C (fobj G (fobj F c))).
Proof.
  intros C D A Htl F G c.
  apply (cat_mor_eq_trans C (fobj G (fobj F c)) (fobj G (fobj F c)) _
    (fmor G
      (cat_comp D (fobj F c) (fobj F (fobj G (fobj F c))) (fobj F c)
        (adj_counit A (fobj F c)) (fmor F (adj_unit A c))))
    _).
  { apply cat_mor_eq_sym.
    apply (fmor_comp G (fmor F (adj_unit A c)) (adj_counit A (fobj F c))). }
  apply (cat_mor_eq_trans C (fobj G (fobj F c)) (fobj G (fobj F c)) _
    (fmor G (cat_id D (fobj F c)))
    _).
  { apply (fmor_compat G). exact (Htl c). }
  apply (fmor_id G).
Qed.

Lemma adj_monad_assoc : forall {C D : Category} (A : Adjunction C D),
  counit_natural A ->
  let F := adj_left A in
  let G := adj_right A in
  let T := compose_functor C D C G F in
  forall c : cat_obj C,
    cat_mor_eq C (fobj T (fobj T (fobj T c))) (fobj T c)
      (cat_comp C (fobj T (fobj T (fobj T c))) (fobj T (fobj T c)) (fobj T c)
        (fmor G (adj_counit A (fobj F c)))
        (fmor T (fmor G (adj_counit A (fobj F c)))))
      (cat_comp C (fobj T (fobj T (fobj T c))) (fobj T (fobj T c)) (fobj T c)
        (fmor G (adj_counit A (fobj F c)))
        (fmor G (adj_counit A (fobj F (fobj T c))))).
Proof.
  intros C D A Hc F G T c. simpl.
  apply (cat_mor_eq_trans C
    (fobj G (fobj F (fobj G (fobj F (fobj G (fobj F c))))))
    (fobj G (fobj F c)) _
    (fmor G
      (cat_comp D
        (fobj F (fobj G (fobj F (fobj G (fobj F c)))))
        (fobj F (fobj G (fobj F c))) (fobj F c)
        (adj_counit A (fobj F c))
        (fmor F (fmor G (adj_counit A (fobj F c))))))
    _).
  { apply cat_mor_eq_sym.
    apply (fmor_comp G
      (fmor F (fmor G (adj_counit A (fobj F c))))
      (adj_counit A (fobj F c))). }
  apply (cat_mor_eq_trans C
    (fobj G (fobj F (fobj G (fobj F (fobj G (fobj F c))))))
    (fobj G (fobj F c)) _
    (fmor G
      (cat_comp D
        (fobj F (fobj G (fobj F (fobj G (fobj F c)))))
        (fobj F (fobj G (fobj F c))) (fobj F c)
        (adj_counit A (fobj F c))
        (adj_counit A (fobj F (fobj G (fobj F c))))))
    _).
  { apply (fmor_compat G). apply cat_mor_eq_sym.
    exact (Hc (fobj F (fobj G (fobj F c))) (fobj F c)
              (adj_counit A (fobj F c))). }
  apply (fmor_comp G
    (adj_counit A (fobj F (fobj G (fobj F c))))
    (adj_counit A (fobj F c))).
Qed.

(** ★ Closing the horizon of Chapter 14.5 lines 86-88:
    Every natural adjunction A : C -> D induces a categorical monad on C. *)
Definition monad_of_adjunction {C D : Category}
  (A : Adjunction C D) (HA : is_natural_adjunction A) : CatMonad C :=
  mkCatMonad C
    (compose_functor C D C (adj_right A) (adj_left A))
    (adj_unit_nt A (proj1 (proj2 HA)))
    (mkNatTrans C C
      (compose_functor C C C
        (compose_functor C D C (adj_right A) (adj_left A))
        (compose_functor C D C (adj_right A) (adj_left A)))
      (compose_functor C D C (adj_right A) (adj_left A))
      (fun c => fmor (adj_right A) (adj_counit A (fobj (adj_left A) c)))
      (adj_monad_mu_natural A (proj2 (proj2 HA))))
    (adj_monad_left_unit A (proj2 (proj1 HA)))
    (adj_monad_right_unit A (proj1 (proj1 HA)))
    (adj_monad_assoc A (proj2 (proj2 HA))).

(** Concrete induced monad on SystemCat L from LevelAdj L. *)
Definition level_system_monad (L : Level) : CatMonad (SystemCat L) :=
  monad_of_adjunction (LevelAdj L) (level_adj_is_natural_adjunction L).

Theorem level_system_monad_on_objects : forall (L : Level) (S : System L),
  fobj (cm_T (level_system_monad L)) S = S.
Proof.
  intros L S. simpl. exact (Forget_Embed_obj L S).
Qed.

(** Bridge to stdlib/Monad.v: every categorical monad on TypeCat yields
    a Kleisli return/bind Monad record satisfying all three stdlib laws. *)
Definition stdlib_monad_of_typecat_monad (M : CatMonad TypeCat) : Monad.Monad.
Proof.
  refine (Monad.mkMonad
    (fobj (cm_T M))
    (fun A (a : A) => nt_comp (cm_eta M) A a)
    (fun A B (m : fobj (cm_T M) A) (k : A -> fobj (cm_T M) B) =>
       nt_comp (cm_mu M) B (fmor (cm_T M) k m))
    (fun A => @eq (fobj (cm_T M) A))
    (fun A x => eq_refl)
    (fun A x y H => eq_sym H)
    (fun A x y z H1 H2 => eq_trans H1 H2)
    _ _ _).
  - (* m_left_id: mu_B (T k (eta_A a)) = k a *)
    intros A B a f.
    pose proof (nt_natural (cm_eta M) f a) as Hnat. simpl in Hnat.
    rewrite <- Hnat.
    exact (cm_left_unit TypeCat M B (f a)).
  - (* m_right_id: mu_A (T eta_A m) = m *)
    intros A m.
    exact (cm_right_unit TypeCat M A m).
  - (* m_assoc: mu_C (T g (mu_B (T f m))) = mu_C (T (fun x => mu_C (T g (f x))) m) *)
    intros A B C m f g.
    pose proof (nt_natural (cm_mu M) g (fmor (cm_T M) f m)) as Hnat.
    simpl in Hnat.
    rewrite <- Hnat.
    pose proof (cm_assoc TypeCat M C
      (fmor (cm_T M) (fmor (cm_T M) g) (fmor (cm_T M) f m))) as Hassoc.
    simpl in Hassoc.
    rewrite <- Hassoc.
    f_equal.
    pose proof (fmor_comp (cm_T M) f
      (cat_comp TypeCat (fobj (cm_T M) B) (fobj (cm_T M) (fobj (cm_T M) C)) (fobj (cm_T M) C)
        (nt_comp (cm_mu M) C) (fmor (cm_T M) g)) m) as Hc1.
    simpl in Hc1.
    pose proof (fmor_comp (cm_T M) (fmor (cm_T M) g) (nt_comp (cm_mu M) C)
      (fmor (cm_T M) f m)) as Hc2.
    simpl in Hc2.
    rewrite <- Hc2. symmetry. exact Hc1.
Defined.

Theorem adjunction_on_typecat_yields_stdlib_monad :
  forall (D : Category) (A : Adjunction TypeCat D),
    is_natural_adjunction A ->
    exists M : Monad.Monad,
      (forall X : Type, Monad.m_type M X = fobj (adj_right A) (fobj (adj_left A) X)).
Proof.
  intros D A HA.
  exists (stdlib_monad_of_typecat_monad (monad_of_adjunction A HA)).
  intro X. reflexivity.
Qed.

(* ================================================================= *)
(*  PART VI: Summary synthesis theorem                               *)
(* ================================================================= *)

Theorem adjunction_completeness_synthesis :
  (* (1) LevelAdj L is a natural adjunction *)
  (forall L : Level, is_natural_adjunction (LevelAdj L)) /\
  (* (2) Right adjoints are unique up to canonical NaturalIso *)
  (forall (C D : Category) (F : Functor C D) (G1 G2 : Functor D C)
     (eta1 : forall c, cat_mor C c (fobj G1 (fobj F c)))
     (eps1 : forall d, cat_mor D (fobj F (fobj G1 d)) d)
     (eta2 : forall c, cat_mor C c (fobj G2 (fobj F c)))
     (eps2 : forall d, cat_mor D (fobj F (fobj G2 d)) d),
     is_natural_adjunction (mkAdj C D F G1 eta1 eps1) ->
     is_natural_adjunction (mkAdj C D F G2 eta2 eps2) ->
     exists theta : NatTrans D C G1 G2, NaturalIso D C G1 G2 theta) /\
  (* (3) Right adjoints preserve binary products and equalizers (full finite RAPL) *)
  (forall (C D : Category) (A : Adjunction C D),
     is_natural_adjunction A ->
     (forall d1 d2 p pi1 pi2,
        is_binary_product D d1 d2 p pi1 pi2 ->
        is_binary_product C (fobj (adj_right A) d1) (fobj (adj_right A) d2)
          (fobj (adj_right A) p) (fmor (adj_right A) pi1) (fmor (adj_right A) pi2)) /\
     (forall d1 d2 f g e inc,
        is_equalizer D d1 d2 f g e inc ->
        is_equalizer C (fobj (adj_right A) d1) (fobj (adj_right A) d2)
          (fmor (adj_right A) f) (fmor (adj_right A) g)
          (fobj (adj_right A) e) (fmor (adj_right A) inc))) /\
  (* (4) Every natural adjunction induces a CatMonad *)
  (forall (C D : Category) (A : Adjunction C D),
     is_natural_adjunction A -> inhabited (CatMonad C)).
Proof.
  split; [ exact level_adj_is_natural_adjunction | split; [ | split ] ].
  - intros C D F G1 G2 eta1 eps1 eta2 eps2 H1 H2.
    destruct (right_adjoint_unique_up_to_nat_iso C D F G1 G2 eta1 eps1 eta2 eps2 H1 H2)
      as [theta [Hiso _]].
    exists theta. exact Hiso.
  - intros C D A HA. split.
    + exact (right_adjoint_preserves_products C D A HA).
    + exact (right_adjoint_preserves_equalizers C D A HA).
  - intros C D A HA. exact (inhabits (monad_of_adjunction A HA)).
Qed.
