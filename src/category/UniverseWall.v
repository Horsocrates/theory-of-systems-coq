(** * UniverseWall.v — The universe wall of the record Category: a compiler witness

    Theory of Systems — Part XIV (Category of Systems), layer src/category/

    Elements: the levels (universes) of the record Category — the level of
              objects (Category.u0) and the level of arrows (Category.u1) —
              and the level of carriers of the record Setoid (Setoid.u0).
    Roles:    three constructions, each of which binds these levels:
              SetoidCat   -> setoids are objects of a category;
              FunctorCat  -> functors are objects, natural transformations
                             are arrows of a category;
              hom_setoid  -> the arrows between two objects form a setoid.
    Rules:    SetoidCat   : Setoid.u0 <  Category.u0
              FunctorCat  : Category.u1 = Category.u0
              hom_setoid  : Category.u1 <= Setoid.u0
              The three rules together have no solution.  The record Category
              has ONE pair of levels for all categories, so one session holds
              either functor categories or hom-setoids.
    Status:   this file lives in the session of FunctorCat.  There the functor
              category into setoids is an object of the record, and the
              definition of hom_setoid (verbatim from YonedaLemma.v) is
              REFUSED by the compiler (command Fail); the same body with a
              record of a fresh level is accepted (control).  The collection
              of all categories is refused as an object level as well.
              Part II repeats the constructions with levels written out
              (data level: objects, arrows, identity, composition): the Yoneda
              embedding C^op -> [C, Set] is accepted with two levels and
              refused with one.

    Recorded experiment (05.12.2026, Rocq 9.0.1; scratch file outside src/):
    a file that loads category/FunctorCategory.v and then category/YonedaLemma.v.
    The second load is rejected:
      "Universe inconsistency. Cannot enforce Category.u1 <= Setoid.u0
       because Setoid.u0 < Category.u1."
    The compiler names the sources of the constraints (Print Universes
    Subgraph): Setoid.u0 < Category.u0 "from SetoidCat";
    Category.u1 = Category.u0 "from FunctorCat";
    Category.u1 <= Setoid.u0 "from hom_setoid".

    P4 diagnostic (could it be otherwise?): with one pair of levels for all
    categories — no: the refusal below is the compiler's.  With levels carried
    by each category the constructions coexist, and the target of the Yoneda
    embedding stands one level above the hom-sets of the source (Part II).
    The wall is the price of one level for all categories at once: the
    totality of categories taken as one finished collection.  The laws of a
    category live in Prop and do not enter the levels, so Part II keeps the
    data only; the full law-carrying development with levels is
    category/YonedaEmbeddingLevels.v.

    Builds on: stdlib/Category.v, stdlib/Functor.v,
               category/SetoidCategory.v, category/FunctorCategory.v.

    STATUS: 7 Qed, 0 Admitted, 0 axioms; 6 refusals fixed by Fail
    Author: Horsocrates | Date: December 2026
*)

From ToS Require Import stdlib.Category.
From ToS Require Import stdlib.Functor.
From ToS Require Import category.SetoidCategory.
From ToS Require Import category.FunctorCategory.

(* ================================================================= *)
(*  PART I: the wall in the records of the corpus (3 Qed, 3 Fail)    *)
(* ================================================================= *)

(** In this session the functor category into setoids is an object of the
    record Category. *)
Definition copresheaf_cat (C : Category) : Category := FunctorCat C SetoidCat.

Lemma copresheaf_cat_objects : forall C : Category,
  cat_obj (copresheaf_cat C) = Functor C SetoidCat.
Proof. reflexivity. Qed.

Lemma copresheaf_cat_arrows : forall (C : Category) (F G : Functor C SetoidCat),
  cat_mor (copresheaf_cat C) F G = NatTrans C SetoidCat F G.
Proof. reflexivity. Qed.

(** The rule of FunctorCat, read off as two typings: objects stand at the
    level of arrows and arrows at the level of objects. *)
Definition objects_at_arrow_level (C : Category) : Type@{Category.u1} :=
  cat_obj C.

Definition arrows_at_object_level (C : Category) (a b : cat_obj C)
  : Type@{Category.u0} := cat_mor C a b.

(** The rule of SetoidCat: the type of all setoids stands at the level of
    objects. *)
Definition setoids_at_object_level : Type@{Category.u0} := Setoid.

(** THE WALL.  The body below is the body of hom_setoid of YonedaLemma.v,
    verbatim.  The compiler refuses it: the arrows stand at the level of
    objects, and that level is strictly above the carriers of setoids. *)
Fail Definition hom_setoid_refused (C : Category) (x a : cat_obj C) : Setoid :=
  mkSetoid (cat_mor C x a) (cat_mor_eq C x a)
    (cat_mor_eq_refl C x a) (cat_mor_eq_sym C x a) (cat_mor_eq_trans C x a).

(** CONTROL.  The same record with a level of its own, and the same body:
    accepted.  The only obstacle above is the level of Setoid. *)
Record WideSetoid := mkWideSetoid {
  ws_carrier : Type;
  ws_eq : ws_carrier -> ws_carrier -> Prop;
  ws_refl : forall x, ws_eq x x;
  ws_sym : forall x y, ws_eq x y -> ws_eq y x;
  ws_trans : forall x y z, ws_eq x y -> ws_eq y z -> ws_eq x z;
}.

Definition hom_wide_setoid (C : Category) (x a : cat_obj C) : WideSetoid :=
  mkWideSetoid (cat_mor C x a) (cat_mor_eq C x a)
    (cat_mor_eq_refl C x a) (cat_mor_eq_sym C x a) (cat_mor_eq_trans C x a).

Lemma hom_wide_setoid_eq : forall (C : Category) (x a : cat_obj C)
  (f g : cat_mor C x a),
  ws_eq (hom_wide_setoid C x a) f g <-> cat_mor_eq C x a f g.
Proof. intros C x a f g. split; intro H; exact H. Qed.

(** The wall moves with the record: wide setoids receive the hom-sets, and
    for that very reason they are refused as objects of a category. *)
Fail Definition wide_setoids_at_object_level : Type@{Category.u0} := WideSetoid.

(** The neighbouring wall: the collection of all categories is refused as an
    object level; one level up it is a type. *)
Fail Definition categories_at_object_level : Type@{Category.u0} := Category.

Definition categories_one_level_up : Type := Category.

(* ================================================================= *)
(*  PART II: the anatomy of the wall with levels written out         *)
(*           (data level; 4 Qed, 3 Fail)                             *)
(* ================================================================= *)

Set Universe Polymorphism.

(** A category that carries its two levels: u for objects, v for arrows. *)
Record LCat@{u v} := mkLCat {
  lc_obj : Type@{u};
  lc_mor : lc_obj -> lc_obj -> Type@{v};
  lc_eq : forall a b, lc_mor a b -> lc_mor a b -> Prop;
  lc_id : forall a, lc_mor a a;
  lc_comp : forall a b c, lc_mor b c -> lc_mor a b -> lc_mor a c;
}.

(** A setoid with carrier at level s. *)
Record LSet@{s} := mkLSet {
  ls_carrier : Type@{s};
  ls_eq : ls_carrier -> ls_carrier -> Prop;
}.

Record LSetMor@{s} (A B : LSet@{s}) := mkLSetMor {
  lsm_map : ls_carrier A -> ls_carrier B;
}.

(** The category of setoids of level s: its objects stand at a level t
    strictly above s. *)
Definition LSetCat@{s t} : LCat@{t s} :=
  mkLCat@{t s} LSet@{s} LSetMor@{s}
    (fun A B f g => forall x, ls_eq B (lsm_map A B f x) (lsm_map A B g x))
    (fun A => mkLSetMor A A (fun x => x))
    (fun A B C g f => mkLSetMor A C (fun x => lsm_map B C g (lsm_map A B f x))).

Record LFun@{u v u' v'} (C : LCat@{u v}) (D : LCat@{u' v'}) := mkLFun {
  lf_obj : lc_obj C -> lc_obj D;
  lf_map : forall a b, lc_mor C a b -> lc_mor D (lf_obj a) (lf_obj b);
}.

Record LNat@{u v u' v'} (C : LCat@{u v}) (D : LCat@{u' v'})
  (F G : LFun C D) := mkLNat {
  ln_comp : forall a, lc_mor D (lf_obj C D F a) (lf_obj C D G a);
}.

(** The functor category: objects at level w, arrows at level x. *)
Definition LFunCat@{u v u' v' w x} (C : LCat@{u v}) (D : LCat@{u' v'})
  : LCat@{w x} :=
  mkLCat@{w x} (LFun@{u v u' v'} C D) (LNat@{u v u' v'} C D)
    (fun F G al be => forall a,
       lc_eq D _ _ (ln_comp C D F G al a) (ln_comp C D F G be a))
    (fun F => mkLNat C D F F (fun a => lc_id D _))
    (fun F G H be al => mkLNat C D F H
       (fun a => lc_comp D _ _ _ (ln_comp C D G H be a) (ln_comp C D F G al a))).

Definition LOp@{u v} (C : LCat@{u v}) : LCat@{u v} :=
  mkLCat@{u v} (lc_obj C) (fun a b => lc_mor C b a)
    (fun a b f g => lc_eq C b a f g) (lc_id C)
    (fun a b c g f => lc_comp C c b a f g).

(** The hom-set as a setoid: its carrier stands at the level of arrows. *)
Definition lhom@{u v} (C : LCat@{u v}) (x a : lc_obj C) : LSet@{v} :=
  mkLSet (lc_mor C x a) (lc_eq C x a).

(** The representable functor Hom(x,-). *)
Definition lrep@{u v t} (C : LCat@{u v}) (x : lc_obj C)
  : LFun C LSetCat@{v t} :=
  mkLFun C LSetCat@{v t} (fun a => lhom C x a)
    (fun a b f => mkLSetMor (lhom C x a) (lhom C x b)
       (fun g => lc_comp C x a b f g)).

(** The Yoneda embedding as ONE functor  C^op -> [C, Set]  (data level).
    Its levels satisfy  v < t <= w : the objects of the target stand strictly
    above the hom-sets of the source. *)
Definition lyoneda@{u v t w x} (C : LCat@{u v})
  : LFun (LOp C) (LFunCat@{u v t v w x} C LSetCat@{v t}) :=
  mkLFun (LOp C) (LFunCat@{u v t v w x} C LSetCat@{v t})
    (fun x => lrep C x)
    (fun x y (h : lc_mor C y x) =>
       mkLNat C LSetCat@{v t} (lrep C x) (lrep C y)
         (fun a => mkLSetMor (lhom C x a) (lhom C y a)
            (fun g => lc_comp C y x a g h))).

Lemma lyoneda_on_objects@{u v t w x} : forall (C : LCat@{u v}) (x : lc_obj C),
  lf_obj _ _ (lyoneda@{u v t w x} C) x = lrep C x.
Proof. reflexivity. Qed.

Lemma lyoneda_on_arrows@{u v t w x} : forall (C : LCat@{u v}) (x y a : lc_obj C)
  (h : lc_mor C y x) (g : lc_mor C x a),
  lsm_map _ _
    (ln_comp _ _ _ _ (lf_map _ _ (lyoneda@{u v t w x} C) x y h) a) g
  = lc_comp C y x a g h.
Proof. reflexivity. Qed.

(** TWO LEVELS: accepted.  A category with objects and arrows at level u;
    setoids of level u are objects at level t above u, and so is the target. *)
Definition lyoneda_two_levels@{u t} (C : LCat@{u u})
  : LFun@{u u t t} (LOp C) (LFunCat@{u u t u t t} C LSetCat@{u t}) :=
  lyoneda@{u u t t t} C.

Lemma lyoneda_two_levels_on_objects@{u t} : forall (C : LCat@{u u}) (x : lc_obj C),
  lf_obj _ _ (lyoneda_two_levels@{u t} C) x = lrep C x.
Proof. reflexivity. Qed.

(** ONE LEVEL: refused. *)
Fail Definition lyoneda_one_level@{u} (C : LCat@{u u}) :=
  lyoneda@{u u u u u} C.

(** Each demand alone fits in one level... *)
Definition functor_cat_one_level@{u} (C D : LCat@{u u}) : LCat@{u u} :=
  LFunCat@{u u u u u u} C D.

Definition hom_one_level@{u} (C : LCat@{u u}) (x a : lc_obj C) : LSet@{u} :=
  lhom C x a.

Lemma hom_one_level_carrier@{u} : forall (C : LCat@{u u}) (x a : lc_obj C),
  ls_carrier (hom_one_level C x a) = lc_mor C x a.
Proof. reflexivity. Qed.

(** ...and the place of the refusal is exact: setoids that receive the
    hom-sets of a one-level category are not objects of a one-level category;
    with a second level they are. *)
Fail Definition setoid_cat_one_level@{u} : LCat@{u u} := LSetCat@{u u}.

Definition setoid_cat_two_levels@{u t} : LCat@{t u} := LSetCat@{u t}.

(** The neighbouring wall with levels written out: all categories of levels
    (u, v) form a type one level above both; at level u they are refused. *)
Fail Definition categories_at_own_level@{u v} : Type@{u} := LCat@{u v}.
