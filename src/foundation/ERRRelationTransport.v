(** * ERRRelationTransport.v — Transport of a relation along a bijection as ToS System

    A small check of what an isomorphism of systems asks for.  A one-to-one
    correspondence of elements is not enough: a map may keep every relation of
    the source while the target relates more pairs.  An isomorphism is an
    inverse on the values together with the reflection of relations.

    Elements: systems of one level and morphisms [ERRMorphism] between them; for
              the example, the two booleans with equality ([SDisc]) and the same
              booleans with every pair related ([target]).
    Roles:    [carrier_inverse] — to return every value to its origin;
              [reflects] — to bring every relation of the target back to the
              source; [iso] — to require both ways at once; [mediator] — to
              carry the check over to the mediator of [ERRFirstIso].
    Rules:    a morphism keeps relations in one direction; an isomorphism has an
              inverse morphism, so relations are kept in both directions.
    Status:   a small check of one statement, not a classification of
              isomorphisms.  Proved: a morphism is an isomorphism if and only if
              it has an inverse on values and reflects relations
              ([iso_iff_inverse_and_reflection]); a one-to-one map that keeps
              relations and is not an isomorphism ([f_bijective_not_iso]).
    STATUS: 5 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026

    ============================== E/R/R razbor ==============================
    Goal: to state what has to be checked before two systems are called one
      structure under different names.
    Rules (they stand before the roles and the elements):
      - keeping relations is a condition from the source to the target;
      - reflection is the same condition from the target to the source, read
        along the map;
      - for the mediator of [ERRFirstIso] reflection says that related values
        of the map are equal ([mediator_iso_iff]).
    Roles (the functions the rules call for): returning values and returning
      relations.  The one does not give the other: the example has the inverse
      on values and lacks reflection.
    Elements (selected for the roles): one carrier [bool] with two relations.
    P4 diagnostic (could it be otherwise? — answered by the example):
      the identity map from equality to the total relation is one-to-one, keeps
      relations, and relates true and false only in the target.
    Boundaries:
      1. Systems of one level are compared.
      2. The inverse on the values is given as data, by the function in
         [carrier_inverse].  No principle of choice is used to obtain such a
         function from a one-to-one correspondence.
      3. The mediator is taken with the whole target as its codomain; the image
         as a system of its own is not built here.
*)


From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS.foundation Require Import ERRComposition ERRQuotient ERRIso ERRFirstIso.

(** Module [RelationTransport]: the criterion for any morphism, the same for the
    mediator, and an example in which one half of the criterion is missing. *)
Module RelationTransport.

(** An inverse on the values, two-sided; relations are not mentioned. *)
Definition carrier_inverse {L} {S T : FunctionalSystem L} (f : ERRMorphism S T) : Prop :=
  exists g : get_Elements T -> get_Elements S,
    (forall x, g (err_map f x) = x) /\
    (forall y, err_map f (g y) = y).

(** Values related in the target come from elements related in the source. *)
Definition reflects {L} {S T : FunctionalSystem L} (f : ERRMorphism S T) : Prop :=
  forall x y, get_Roles T (err_map f x) (err_map f y) -> get_Roles S x y.

(** The criterion: a morphism has a two-sided inverse morphism if and only if it
    has an inverse on the values and reflects relations. *)
Theorem iso_iff_inverse_and_reflection {L} {S T : FunctionalSystem L}
    (f : ERRMorphism S T) :
  iso f <-> carrier_inverse f /\ reflects f.
Proof.
  split.
  - intros [g [Hgf Hfg]]. split.
    + exists (err_map g). split; assumption.
    + intros x y R.
      pose proof (err_pres g (err_map f x) (err_map f y) R) as back.
      assert (Hx : err_map g (err_map f x) = x) by exact (Hgf x).
      assert (Hy : err_map g (err_map f y) = y) by exact (Hgf y).
      now rewrite Hx, Hy in back.
  - intros [[g [Hgf Hfg]] Hreflect].
    assert (Hg : forall x y, get_Roles T x y -> get_Roles S (g x) (g y)).
    { intros x y R. apply Hreflect. now rewrite Hfg, Hfg. }
    exists (@mkERRMorphism L T S g Hg). split; [exact Hgf | exact Hfg].
Qed.

(** The criterion for the mediator.  Its codomain is the whole target, its source
    relation is equality of the values of [f]; reflection then says that related
    values are equal. *)
Theorem mediator_iso_iff {L} {S T : FunctionalSystem L}
    (f : ERRMorphism S T) (Hrc : roles_collapsing f)
    (HT : @fs_constitution L T = EquivalenceConstitution) :
  iso (first_iso_mediator f Hrc HT) <->
  carrier_inverse f /\
  (forall x y, get_Roles T (err_map f x) (err_map f y) ->
               err_map f x = err_map f y).
Proof.
  exact (iso_iff_inverse_and_reflection (first_iso_mediator f Hrc HT)).
Qed.

(** The example: equality on the source, every pair of booleans related in the
    target, the identity as the map. *)
Definition target := fs_quotient SDisc Efull Efull_congruence.
Definition f : ERRMorphism SDisc target := fs_quot SDisc Efull Efull_congruence.

Lemma f_collapses : roles_collapsing f.
Proof. intros x y H. exact H. Qed.

Definition mediator := first_iso_mediator f f_collapses eq_refl.

(** A one-to-one map onto the target that keeps relations and is not an
    isomorphism: true and false are related only in the target. *)
Theorem f_bijective_not_iso :
  injective_map (err_map f) /\ surjective (err_map f) /\ ~ iso f.
Proof.
  split; [intros x y H; exact H|]. split.
  - intro y. exists y. reflexivity.
  - intro H. destruct (proj1 (iso_iff_inverse_and_reflection f) H) as [_ HR].
    exact ((proj1 quotient_collapses) (HR true false I)).
Qed.

(** The same for the mediator built from this map. *)
Theorem mediator_bijective_not_iso :
  injective_map (err_map mediator) /\ surjective (err_map mediator) /\ ~ iso mediator.
Proof.
  split; [intros x y H; exact H|]. split.
  - intro y. exists y. reflexivity.
  - intro H. destruct (proj1 (mediator_iso_iff f f_collapses eq_refl) H) as [_ HR].
    exact ((proj1 quotient_collapses) (HR true false I)).
Qed.

End RelationTransport.
