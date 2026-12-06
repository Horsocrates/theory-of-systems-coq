(** * YonedaEmbeddingLevels.v — The Yoneda embedding as one law-carrying functor, with levels written out

    Theory of Systems — Part XIV (Category of Systems), layer src/category/

    Elements: a category that carries its two levels (u — objects, v — arrows)
              together with its laws; setoids of a level s; functors; natural
              transformations; the functor category.
    Roles:    uhom C x a    -> the arrows from x to a as a setoid of level v;
              urep C x      -> Hom(x,-), an object of the functor category;
              uy_mor C x y h -> precomposition with h : y -> x, an arrow of the
                               functor category;
              uyoneda C     -> ONE functor  C^op -> [C, Set_v]  that carries
                               identity and composition.
    Rules:    levels:  v < t <= w  — the setoids that receive the hom-sets are
                       objects strictly above the arrows of the source, and the
                       functor category stands at that height or above;
              laws:    naturality of precomposition = associativity;
                       y(id) = id  by the unit law;
                       y(f . g) = y(g) . y(f)  by associativity;
                       full and faithful by evaluation at the identity
                       (the Yoneda lemma, proved here with levels as well).
    Status:   the embedding is built as a functor with all its laws, proved
              full and faithful, and transported to every category of the
              corpus (record Category of stdlib/Category.v), among them the
              category of systems Sys(L) of each level.  With two levels
              it is accepted; with one level it is refused (command Fail), and
              the place of the refusal is exact: the target of Hom(x,-) at the
              level of the arrows themselves.

    P4 diagnostic (could it be otherwise?).  With one level for all categories
    the compiler refuses the embedding (category/UniverseWall.v names the three
    rules that collide).  With levels carried by each category it is accepted,
    and the target stands one step above the source.  "All functors into all
    sets" is a ladder of levels — a process — and each rung is a finished,
    law-carrying category.

    Relation to the corpus.  This file loads stdlib/Category.v and
    SystemCategory.v: it loads neither category/FunctorCategory.v nor
    category/YonedaLemma.v, the two sides of the wall.  The records of this file are its own copies with levels
    (UCat, USetoid, UFunctor, UNat, UFunCat).  of_Category carries every
    category of the corpus into UCat; on arrows the embedding gives
    cat_comp C y x a g h — the same formula as yoneda_embed_mor_component of
    category/YonedaEmbedding.v.

    Recorded experiment (06.12.2026, Rocq 9.0.1; scratch files outside src/):
    this file is loaded together with category/FunctorCategory.v, and,
    separately, together with category/YonedaEmbedding.v; both sessions accept
    it.  In the second session the two embeddings coincide on arrows by
    reflexivity:  um_map (un_comp (uf_mor (corpus_yoneda C) x y h) a) g
    = sm_map (nt_comp (yoneda_embed_mor C x y h) a) g.
    The levels the compiler reports for uyoneda@{u v t w x}:
    v < t,  t <= w,  u <= w,  v <= w,  u <= x,  v <= x.

    HORIZON: the bicategory of all level-carrying categories; the embedding as
    a functor natural in C.

    STATUS: 23 Qed, 0 Admitted, 0 axioms; 2 refusals fixed by Fail
    Author: Horsocrates | Date: December 2026
*)

From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import stdlib.Category.
From ToS Require Import SystemCategory.

Set Universe Polymorphism.

(* ================================================================= *)
(*  PART I: categories, setoids, functors, natural transformations   *)
(*          with levels and laws                                     *)
(* ================================================================= *)

(** A category that carries its two levels: u for objects, v for arrows.
    The fields are those of the record Category of stdlib/Category.v. *)
Record UCat@{u v} := mkUCat {
  uc_obj : Type@{u};
  uc_mor : uc_obj -> uc_obj -> Type@{v};
  uc_eq : forall a b, uc_mor a b -> uc_mor a b -> Prop;
  uc_id : forall a, uc_mor a a;
  uc_comp : forall a b c, uc_mor b c -> uc_mor a b -> uc_mor a c;
  uc_eq_refl : forall a b (f : uc_mor a b), uc_eq a b f f;
  uc_eq_sym : forall a b (f g : uc_mor a b), uc_eq a b f g -> uc_eq a b g f;
  uc_eq_trans : forall a b (f g h : uc_mor a b),
    uc_eq a b f g -> uc_eq a b g h -> uc_eq a b f h;
  uc_comp_compat : forall a b c (f f' : uc_mor b c) (g g' : uc_mor a b),
    uc_eq b c f f' -> uc_eq a b g g' ->
    uc_eq a c (uc_comp a b c f g) (uc_comp a b c f' g');
  uc_assoc : forall a b c d (f : uc_mor a b) (g : uc_mor b c) (h : uc_mor c d),
    uc_eq a d (uc_comp a c d h (uc_comp a b c g f))
              (uc_comp a b d (uc_comp b c d h g) f);
  uc_id_l : forall a b (f : uc_mor a b), uc_eq a b (uc_comp a b b (uc_id b) f) f;
  uc_id_r : forall a b (f : uc_mor a b), uc_eq a b (uc_comp a a b f (uc_id a)) f;
}.

(** The opposite category: same levels. *)
Definition UOp@{u v} (C : UCat@{u v}) : UCat@{u v} :=
  mkUCat@{u v} (uc_obj C) (fun a b => uc_mor C b a) (fun a b => uc_eq C b a)
    (uc_id C)
    (fun a b c (g : uc_mor C c b) (f : uc_mor C b a) => uc_comp C c b a f g)
    (fun a b => uc_eq_refl C b a)
    (fun a b => uc_eq_sym C b a)
    (fun a b => uc_eq_trans C b a)
    (fun a b c f f' g g' Hf Hg => uc_comp_compat C c b a g g' f f' Hg Hf)
    (fun a b c d (f : uc_mor C b a) (g : uc_mor C c b) (h : uc_mor C d c) =>
       uc_eq_sym C d a _ _ (uc_assoc C d c b a h g f))
    (fun a b (f : uc_mor C b a) => uc_id_r C b a f)
    (fun a b (f : uc_mor C b a) => uc_id_l C b a f).

(** A setoid with carrier at level s. *)
Record USetoid@{s} := mkUSetoid {
  us_carrier : Type@{s};
  us_eq : us_carrier -> us_carrier -> Prop;
  us_refl : forall x, us_eq x x;
  us_sym : forall x y, us_eq x y -> us_eq y x;
  us_trans : forall x y z, us_eq x y -> us_eq y z -> us_eq x z;
}.

Record USetoidMor@{s} (A B : USetoid@{s}) := mkUSetoidMor {
  um_map : us_carrier A -> us_carrier B;
  um_resp : forall x y, us_eq A x y -> us_eq B (um_map x) (um_map y);
}.

Arguments um_map {A B} _ _.
Arguments um_resp {A B} _ _ _ _.

Definition uset_id@{s} (A : USetoid@{s}) : USetoidMor A A :=
  mkUSetoidMor A A (fun x => x) (fun x y H => H).

Definition uset_comp@{s} (A B C : USetoid@{s})
  (g : USetoidMor B C) (f : USetoidMor A B) : USetoidMor A C :=
  mkUSetoidMor A C (fun x => um_map g (um_map f x))
    (fun x y H => um_resp g _ _ (um_resp f _ _ H)).

Definition uset_mor_eq@{s} (A B : USetoid@{s}) (f g : USetoidMor A B) : Prop :=
  forall x, us_eq B (um_map f x) (um_map g x).

(** The category of setoids of level s.  Its objects stand at a level t
    strictly above s; its arrows stand at s. *)
Definition USetCat@{s t} : UCat@{t s}.
Proof.
  refine (mkUCat@{t s} USetoid@{s} USetoidMor@{s} uset_mor_eq@{s}
            uset_id@{s} uset_comp@{s} _ _ _ _ _ _ _).
  - intros A B f x. apply us_refl.
  - intros A B f g H x. apply us_sym. apply H.
  - intros A B f g h Hfg Hgh x. exact (us_trans B _ _ _ (Hfg x) (Hgh x)).
  - intros A B C f f' g g' Hf Hg x. simpl.
    apply (us_trans C _ (um_map f (um_map g' x)) _).
    + apply (um_resp f). apply Hg.
    + apply Hf.
  - intros A B C D f g h x. simpl. apply us_refl.
  - intros A B f x. simpl. apply us_refl.
  - intros A B f x. simpl. apply us_refl.
Defined.

(** A functor between level-carrying categories, with its three laws. *)
Record UFunctor@{u v u' v'} (C : UCat@{u v}) (D : UCat@{u' v'}) := mkUFunctor {
  uf_obj : uc_obj C -> uc_obj D;
  uf_mor : forall a b, uc_mor C a b -> uc_mor D (uf_obj a) (uf_obj b);
  uf_compat : forall a b (f g : uc_mor C a b),
    uc_eq C a b f g ->
    uc_eq D (uf_obj a) (uf_obj b) (uf_mor a b f) (uf_mor a b g);
  uf_id : forall a,
    uc_eq D (uf_obj a) (uf_obj a) (uf_mor a a (uc_id C a)) (uc_id D (uf_obj a));
  uf_comp : forall a b c (f : uc_mor C a b) (g : uc_mor C b c),
    uc_eq D (uf_obj a) (uf_obj c)
      (uf_mor a c (uc_comp C a b c g f))
      (uc_comp D (uf_obj a) (uf_obj b) (uf_obj c) (uf_mor b c g) (uf_mor a b f));
}.

Arguments uf_obj {C D} _ _.
Arguments uf_mor {C D} _ _ _ _.
Arguments uf_compat {C D} _ _ _ _ _ _.
Arguments uf_id {C D} _ _.
Arguments uf_comp {C D} _ _ _ _ _ _.

(** A natural transformation, with naturality. *)
Record UNat@{u v u' v'} (C : UCat@{u v}) (D : UCat@{u' v'})
  (F G : UFunctor C D) := mkUNat {
  un_comp : forall a, uc_mor D (uf_obj F a) (uf_obj G a);
  un_natural : forall a b (f : uc_mor C a b),
    uc_eq D (uf_obj F a) (uf_obj G b)
      (uc_comp D _ _ _ (un_comp b) (uf_mor F a b f))
      (uc_comp D _ _ _ (uf_mor G a b f) (un_comp a));
}.

Arguments un_comp {C D F G} _ _.
Arguments un_natural {C D F G} _ _ _ _.

Definition un_eq@{u v u' v'} (C : UCat@{u v}) (D : UCat@{u' v'})
  (F G : UFunctor C D) (al be : UNat C D F G) : Prop :=
  forall a, uc_eq D (uf_obj F a) (uf_obj G a) (un_comp al a) (un_comp be a).

(* ================================================================= *)
(*  PART II: the functor category with levels (2 Qed)                *)
(* ================================================================= *)

Lemma un_id_natural : forall (C D : UCat) (F : UFunctor C D)
  (a b : uc_obj C) (f : uc_mor C a b),
  uc_eq D (uf_obj F a) (uf_obj F b)
    (uc_comp D _ _ _ (uc_id D (uf_obj F b)) (uf_mor F a b f))
    (uc_comp D _ _ _ (uf_mor F a b f) (uc_id D (uf_obj F a))).
Proof.
  intros C D F a b f.
  apply (uc_eq_trans D _ _ _ (uf_mor F a b f)).
  - apply uc_id_l.
  - apply uc_eq_sym. apply uc_id_r.
Qed.

Definition un_id (C D : UCat) (F : UFunctor C D) : UNat C D F F :=
  mkUNat C D F F (fun a => uc_id D (uf_obj F a)) (un_id_natural C D F).

Lemma un_vcomp_natural : forall (C D : UCat) (F G H : UFunctor C D)
  (al : UNat C D F G) (be : UNat C D G H) (a b : uc_obj C) (f : uc_mor C a b),
  uc_eq D (uf_obj F a) (uf_obj H b)
    (uc_comp D _ _ _
       (uc_comp D _ _ _ (un_comp be b) (un_comp al b)) (uf_mor F a b f))
    (uc_comp D _ _ _
       (uf_mor H a b f) (uc_comp D _ _ _ (un_comp be a) (un_comp al a))).
Proof.
  intros C D F G H al be a b f.
  (* (be_b . al_b) . Ff = be_b . (al_b . Ff) *)
  apply (uc_eq_trans D _ _ _
    (uc_comp D _ _ _ (un_comp be b)
       (uc_comp D _ _ _ (un_comp al b) (uf_mor F a b f)))).
  { apply uc_eq_sym. apply uc_assoc. }
  (* = be_b . (Gf . al_a) *)
  apply (uc_eq_trans D _ _ _
    (uc_comp D _ _ _ (un_comp be b)
       (uc_comp D _ _ _ (uf_mor G a b f) (un_comp al a)))).
  { apply uc_comp_compat; [ apply uc_eq_refl | apply (un_natural al) ]. }
  (* = (be_b . Gf) . al_a *)
  apply (uc_eq_trans D _ _ _
    (uc_comp D _ _ _
       (uc_comp D _ _ _ (un_comp be b) (uf_mor G a b f)) (un_comp al a))).
  { apply uc_assoc. }
  (* = (Hf . be_a) . al_a *)
  apply (uc_eq_trans D _ _ _
    (uc_comp D _ _ _
       (uc_comp D _ _ _ (uf_mor H a b f) (un_comp be a)) (un_comp al a))).
  { apply uc_comp_compat; [ apply (un_natural be) | apply uc_eq_refl ]. }
  (* = Hf . (be_a . al_a) *)
  apply uc_eq_sym. apply uc_assoc.
Qed.

Definition un_vcomp (C D : UCat) (F G H : UFunctor C D)
  (al : UNat C D F G) (be : UNat C D G H) : UNat C D F H :=
  mkUNat C D F H
    (fun a => uc_comp D _ _ _ (un_comp be a) (un_comp al a))
    (un_vcomp_natural C D F G H al be).

(** The functor category [C, D]: functors are objects at a level w,
    natural transformations are arrows at a level x.  Every law holds
    componentwise by the law of D. *)
Definition UFunCat@{u v u' v' w x} (C : UCat@{u v}) (D : UCat@{u' v'})
  : UCat@{w x}.
Proof.
  refine (mkUCat@{w x} (UFunctor@{u v u' v'} C D) (UNat@{u v u' v'} C D)
            (un_eq C D) (un_id C D)
            (fun F G H be al => un_vcomp C D F G H al be) _ _ _ _ _ _ _).
  - intros F G al a. apply uc_eq_refl.
  - intros F G al be Hab a. apply uc_eq_sym. apply Hab.
  - intros F G al be ga H1 H2 a.
    exact (uc_eq_trans D _ _ _ _ _ (H1 a) (H2 a)).
  - intros F G H be be' al al' Hb Ha a. simpl.
    apply uc_comp_compat; [ apply Hb | apply Ha ].
  - intros F G H K f g h a. simpl. apply uc_assoc.
  - intros F G f a. simpl. apply uc_id_l.
  - intros F G f a. simpl. apply uc_id_r.
Defined.

(* ================================================================= *)
(*  PART III: the hom-setoid and the representable functor (3 Qed)   *)
(* ================================================================= *)

(** The arrows from x to a as a setoid: its carrier stands at the level of
    arrows. *)
Definition uhom@{u v} (C : UCat@{u v}) (x a : uc_obj C) : USetoid@{v} :=
  mkUSetoid (uc_mor C x a) (uc_eq C x a)
    (uc_eq_refl C x a) (uc_eq_sym C x a) (uc_eq_trans C x a).

(** Postcomposition with f : a -> b. *)
Definition upost@{u v} (C : UCat@{u v}) (x a b : uc_obj C) (f : uc_mor C a b)
  : USetoidMor (uhom C x a) (uhom C x b) :=
  mkUSetoidMor (uhom C x a) (uhom C x b)
    (fun g => uc_comp C x a b f g)
    (fun g g' (H : uc_eq C x a g g') =>
       uc_comp_compat C x a b f f g g' (uc_eq_refl C a b f) H).

Lemma urep_compat : forall (C : UCat) (x a b : uc_obj C) (f f' : uc_mor C a b),
  uc_eq C a b f f' ->
  uset_mor_eq (uhom C x a) (uhom C x b) (upost C x a b f) (upost C x a b f').
Proof.
  intros C x a b f f' H g. simpl.
  apply uc_comp_compat; [ exact H | apply uc_eq_refl ].
Qed.

Lemma urep_id : forall (C : UCat) (x a : uc_obj C),
  uset_mor_eq (uhom C x a) (uhom C x a)
    (upost C x a a (uc_id C a)) (uset_id (uhom C x a)).
Proof. intros C x a g. simpl. apply uc_id_l. Qed.

Lemma urep_comp : forall (C : UCat) (x a b c : uc_obj C)
  (f : uc_mor C a b) (g : uc_mor C b c),
  uset_mor_eq (uhom C x a) (uhom C x c)
    (upost C x a c (uc_comp C a b c g f))
    (uset_comp _ _ _ (upost C x b c g) (upost C x a b f)).
Proof.
  intros C x a b c f g k. simpl. apply uc_eq_sym. apply uc_assoc.
Qed.

(** The representable functor Hom(x,-) : C -> Set_v.  The level t of the
    objects of its target stands strictly above v. *)
Definition urep@{u v t} (C : UCat@{u v}) (x : uc_obj C)
  : UFunctor C USetCat@{v t} :=
  mkUFunctor C USetCat@{v t}
    (fun a => uhom C x a) (fun a b f => upost C x a b f)
    (urep_compat C x) (urep_id C x) (urep_comp C x).

(* ================================================================= *)
(*  PART IV: the Yoneda embedding as one functor (4 Qed)             *)
(* ================================================================= *)

(** Precomposition with h : y -> x. *)
Definition upre@{u v} (C : UCat@{u v}) (x y a : uc_obj C) (h : uc_mor C y x)
  : USetoidMor (uhom C x a) (uhom C y a) :=
  mkUSetoidMor (uhom C x a) (uhom C y a)
    (fun g => uc_comp C y x a g h)
    (fun g g' (H : uc_eq C x a g g') =>
       uc_comp_compat C y x a g g' h h H (uc_eq_refl C y x h)).

(** Naturality of precomposition is associativity. *)
Lemma uy_natural : forall (C : UCat) (x y : uc_obj C) (h : uc_mor C y x)
  (a b : uc_obj C) (f : uc_mor C a b),
  uset_mor_eq (uhom C x a) (uhom C y b)
    (uset_comp _ _ _ (upre C x y b h) (upost C x a b f))
    (uset_comp _ _ _ (upost C y a b f) (upre C x y a h)).
Proof.
  intros C x y h a b f g. simpl. apply uc_eq_sym. apply uc_assoc.
Qed.

(** The arrow of the functor category that h : y -> x induces:
    Hom(x,-) => Hom(y,-). *)
Definition uy_mor@{u v t} (C : UCat@{u v}) (x y : uc_obj C) (h : uc_mor C y x)
  : UNat C USetCat@{v t} (urep C x) (urep C y) :=
  mkUNat C USetCat@{v t} (urep C x) (urep C y)
    (fun a => upre C x y a h) (uy_natural C x y h).

Lemma uy_compat : forall (C : UCat) (x y : uc_obj C) (h h' : uc_mor C y x),
  uc_eq C y x h h' ->
  un_eq C USetCat (urep C x) (urep C y) (uy_mor C x y h) (uy_mor C x y h').
Proof.
  intros C x y h h' H a g. simpl.
  apply uc_comp_compat; [ apply uc_eq_refl | exact H ].
Qed.

(** The identity goes to the identity: the unit law. *)
Lemma uy_id : forall (C : UCat) (x : uc_obj C),
  un_eq C USetCat (urep C x) (urep C x)
    (uy_mor C x x (uc_id C x)) (un_id C USetCat (urep C x)).
Proof. intros C x a g. simpl. apply uc_id_r. Qed.

(** A composite goes to the composite, in the reversed order:
    associativity. *)
Lemma uy_comp : forall (C : UCat) (x y z : uc_obj C)
  (f : uc_mor C y x) (g : uc_mor C z y),
  un_eq C USetCat (urep C x) (urep C z)
    (uy_mor C x z (uc_comp C z y x f g))
    (un_vcomp C USetCat (urep C x) (urep C y) (urep C z)
       (uy_mor C x y f) (uy_mor C y z g)).
Proof. intros C x y z f g a k. simpl. apply uc_assoc. Qed.

(** THE YONEDA EMBEDDING as ONE functor  C^op -> [C, Set_v], with its laws.
    Levels:  v < t  (setoids of level v are objects at level t)  and
    u, v, t <= w,  u, v <= x  (the functor category). *)
Definition uyoneda@{u v t w x} (C : UCat@{u v})
  : UFunctor@{u v w x} (UOp C) (UFunCat@{u v t v w x} C USetCat@{v t}) :=
  mkUFunctor (UOp C) (UFunCat@{u v t v w x} C USetCat@{v t})
    (fun x => urep C x)
    (fun x y (h : uc_mor C y x) => uy_mor C x y h)
    (fun x y h h' H => uy_compat C x y h h' H)
    (fun x => uy_id C x)
    (fun x y z (f : uc_mor C y x) (g : uc_mor C z y) => uy_comp C x y z f g).

(* ================================================================= *)
(*  PART V: the Yoneda lemma with levels; full and faithful (8 Qed)  *)
(* ================================================================= *)

(** Y : Nat(Hom(x,-), F) -> F x,  alpha |-> alpha_x(id_x). *)
Definition uyl_to@{u v t} (C : UCat@{u v}) (x : uc_obj C)
  (F : UFunctor C USetCat@{v t}) (al : UNat C USetCat@{v t} (urep C x) F)
  : us_carrier (uf_obj F x) :=
  um_map (un_comp al x) (uc_id C x).

Lemma uyl_from_natural : forall (C : UCat) (x : uc_obj C)
  (F : UFunctor C USetCat) (p : us_carrier (uf_obj F x))
  (a b : uc_obj C) (h : uc_mor C a b) (k : uc_mor C x a),
  us_eq (uf_obj F b)
    (um_map (uf_mor F x b (uc_comp C x a b h k)) p)
    (um_map (uf_mor F a b h) (um_map (uf_mor F x a k) p)).
Proof. intros C x F p a b h k. exact (uf_comp F x a b k h p). Qed.

(** Y^{-1} : F x -> Nat(Hom(x,-), F),  p |-> (g |-> F(g)(p)). *)
Definition uyl_from@{u v t} (C : UCat@{u v}) (x : uc_obj C)
  (F : UFunctor C USetCat@{v t}) (p : us_carrier (uf_obj F x))
  : UNat C USetCat@{v t} (urep C x) F :=
  mkUNat C USetCat@{v t} (urep C x) F
    (fun a => mkUSetoidMor (uhom C x a) (uf_obj F a)
       (fun g => um_map (uf_mor F x a g) p)
       (fun g g' (H : uc_eq C x a g g') => uf_compat F x a g g' H p))
    (fun a b h k => uyl_from_natural C x F p a b h k).

Lemma uyl_to_from : forall (C : UCat) (x : uc_obj C)
  (F : UFunctor C USetCat) (p : us_carrier (uf_obj F x)),
  us_eq (uf_obj F x) (uyl_to C x F (uyl_from C x F p)) p.
Proof. intros C x F p. unfold uyl_to. simpl. apply (uf_id F x). Qed.

Lemma uyl_from_to : forall (C : UCat) (x : uc_obj C)
  (F : UFunctor C USetCat) (al : UNat C USetCat (urep C x) F),
  un_eq C USetCat (urep C x) F (uyl_from C x F (uyl_to C x F al)) al.
Proof.
  intros C x F al a k. simpl. unfold uyl_to.
  apply (us_trans (uf_obj F a) _
           (um_map (un_comp al a) (uc_comp C x x a k (uc_id C x))) _).
  - apply us_sym. exact (un_natural al x a k (uc_id C x)).
  - apply (um_resp (un_comp al a)). apply (uc_id_r C x a k).
Qed.

(** A natural transformation out of Hom(x,-) is determined by its value at
    the identity. *)
Lemma uyl_unique : forall (C : UCat) (x : uc_obj C)
  (F : UFunctor C USetCat) (al be : UNat C USetCat (urep C x) F),
  us_eq (uf_obj F x) (uyl_to C x F al) (uyl_to C x F be) ->
  un_eq C USetCat (urep C x) F al be.
Proof.
  intros C x F al be H a k.
  apply (us_trans (uf_obj F a) _
           (um_map (uf_mor F x a k) (uyl_to C x F al)) _).
  - apply us_sym. apply (uyl_from_to C x F al a k).
  - apply (us_trans (uf_obj F a) _
             (um_map (uf_mor F x a k) (uyl_to C x F be)) _).
    + apply (um_resp (uf_mor F x a k)). exact H.
    + apply (uyl_from_to C x F be a k).
Qed.

(** On arrows the embedding is the inverse Yoneda map at Hom(y,-). *)
Lemma uy_mor_is_uyl_from : forall (C : UCat) (x y : uc_obj C) (h : uc_mor C y x),
  un_eq C USetCat (urep C x) (urep C y)
    (uy_mor C x y h) (uyl_from C x (urep C y) h).
Proof. intros C x y h a g. simpl. apply uc_eq_refl. Qed.

(** FAITHFUL: arrows with equal images are equal. *)
Theorem uyoneda_faithful@{u v t w x} : forall (C : UCat@{u v}) (x y : uc_obj C)
  (h h' : uc_mor (UOp C) x y),
  uc_eq (UFunCat@{u v t v w x} C USetCat@{v t}) _ _
    (uf_mor (uyoneda@{u v t w x} C) x y h)
    (uf_mor (uyoneda@{u v t w x} C) x y h') ->
  uc_eq (UOp C) x y h h'.
Proof.
  intros C x y h h' H. simpl in *.
  apply (uc_eq_trans C y x h (uc_comp C y x x (uc_id C x) h) h').
  - apply uc_eq_sym. apply uc_id_l.
  - apply (uc_eq_trans C y x _ (uc_comp C y x x (uc_id C x) h') h').
    + exact (H x (uc_id C x)).
    + apply uc_id_l.
Qed.

(** FULL: every arrow of the functor category between representables is the
    image of an arrow — its value at the identity. *)
Theorem uyoneda_full@{u v t w x} : forall (C : UCat@{u v}) (x y : uc_obj C)
  (al : uc_mor (UFunCat@{u v t v w x} C USetCat@{v t}) (urep C x) (urep C y)),
  exists h : uc_mor (UOp C) x y,
    uc_eq (UFunCat@{u v t v w x} C USetCat@{v t}) _ _
      (uf_mor (uyoneda@{u v t w x} C) x y h) al.
Proof.
  intros C x y al. simpl in *.
  exists (uyl_to C x (urep C y) al).
  intros a g.
  exact (uyl_from_to C x (urep C y) al a g).
Qed.

(** The embedding reflects equality of arrows and reaches every arrow:
    the arrows y -> x and the arrows Hom(x,-) => Hom(y,-) correspond
    one to one (up to the equalities of the two categories). *)
Theorem uyoneda_fully_faithful@{u v t w x} : forall (C : UCat@{u v})
  (x y : uc_obj C),
  (forall h h' : uc_mor C y x,
     uc_eq C y x h h' <->
     un_eq C USetCat@{v t} (urep C x) (urep C y)
       (uy_mor C x y h) (uy_mor C x y h')) /\
  (forall al : UNat C USetCat@{v t} (urep C x) (urep C y),
     exists h : uc_mor C y x,
       un_eq C USetCat@{v t} (urep C x) (urep C y) (uy_mor C x y h) al).
Proof.
  intros C x y. split.
  - intros h h'. split.
    + apply uy_compat.
    + exact (uyoneda_faithful@{u v t w x} C x y h h').
  - exact (uyoneda_full@{u v t w x} C x y).
Qed.

(* ================================================================= *)
(*  PART VI: the levels of the embedding (2 Qed, 2 Fail)             *)
(* ================================================================= *)

Lemma uyoneda_on_objects@{u v t w x} : forall (C : UCat@{u v}) (x : uc_obj C),
  uf_obj (uyoneda@{u v t w x} C) x = urep C x.
Proof. reflexivity. Qed.

(** TWO LEVELS: accepted.  A category with objects and arrows at level u;
    setoids of level u are objects at a level t above u, and the functor
    category stands at t. *)
Definition uyoneda_two_levels@{u t} (C : UCat@{u u})
  : UFunctor@{u u t t} (UOp C) (UFunCat@{u u t u t t} C USetCat@{u t}) :=
  uyoneda@{u u t t t} C.

Lemma uyoneda_two_levels_on_arrows@{u t} : forall (C : UCat@{u u})
  (x y a : uc_obj C) (h : uc_mor C y x) (g : uc_mor C x a),
  um_map (un_comp (uf_mor (uyoneda_two_levels@{u t} C) x y h) a) g
  = uc_comp C y x a g h.
Proof. reflexivity. Qed.

(** ONE LEVEL: refused. *)
Fail Definition uyoneda_one_level@{u} (C : UCat@{u u}) :=
  uyoneda@{u u u u u} C.

(** The place of the refusal: the target of Hom(x,-) taken at the level of
    the arrows themselves. *)
Fail Definition urep_at_arrow_level@{u v} (C : UCat@{u v}) (x : uc_obj C) :=
  urep@{u v v} C x.

(* ================================================================= *)
(*  PART VII: every category of the corpus (2 Qed)                   *)
(* ================================================================= *)

(** A category of the corpus (record Category) with its levels written out. *)
Definition of_Category (C : Category) : UCat@{Category.u0 Category.u1} :=
  mkUCat@{Category.u0 Category.u1}
    (cat_obj C) (cat_mor C) (cat_mor_eq C) (cat_id C) (cat_comp C)
    (cat_mor_eq_refl C) (cat_mor_eq_sym C) (cat_mor_eq_trans C)
    (cat_comp_compat C) (cat_assoc C) (cat_id_l C) (cat_id_r C).

(** The Yoneda embedding of a category of the corpus: one law-carrying
    functor into the functor category that stands above the corpus levels. *)
Definition corpus_yoneda@{t w x} (C : Category)
  : UFunctor@{Category.u0 Category.u1 w x} (UOp (of_Category C))
      (UFunCat@{Category.u0 Category.u1 t Category.u1 w x}
         (of_Category C) USetCat@{Category.u1 t}) :=
  uyoneda@{Category.u0 Category.u1 t w x} (of_Category C).

(** On arrows it is precomposition in C — the formula of
    yoneda_embed_mor_component (category/YonedaEmbedding.v). *)
Lemma corpus_yoneda_on_arrows@{t w x} : forall (C : Category)
  (x y a : cat_obj C) (h : cat_mor C y x) (g : cat_mor C x a),
  um_map (un_comp (uf_mor (corpus_yoneda@{t w x} C) x y h) a) g
  = cat_comp C y x a g h.
Proof. reflexivity. Qed.

(** For every category of the corpus the embedding is full and faithful. *)
Theorem corpus_yoneda_fully_faithful@{t w x} : forall (C : Category)
  (x y : cat_obj C),
  (forall h h' : cat_mor C y x,
     cat_mor_eq C y x h h' <->
     (forall (a : cat_obj C) (g : cat_mor C x a),
        cat_mor_eq C y a (cat_comp C y x a g h) (cat_comp C y x a g h'))) /\
  (forall al : UNat (of_Category C) USetCat@{Category.u1 t}
                 (urep (of_Category C) x) (urep (of_Category C) y),
     exists h : cat_mor C y x,
       forall (a : cat_obj C) (g : cat_mor C x a),
         cat_mor_eq C y a (cat_comp C y x a g h) (um_map (un_comp al a) g)).
Proof.
  intros C x y.
  exact (uyoneda_fully_faithful@{Category.u0 Category.u1 t w x}
           (of_Category C) x y).
Qed.

(* ================================================================= *)
(*  PART VIII: the category of systems of each level (2 Qed)         *)
(* ================================================================= *)

(** The Yoneda embedding of Sys(L), the category of systems of level L:
    an instance of the embedding of a category of the corpus. *)
Definition systems_yoneda@{t w x} (L : Level)
  : UFunctor@{Category.u0 Category.u1 w x} (UOp (of_Category (SystemCat L)))
      (UFunCat@{Category.u0 Category.u1 t Category.u1 w x}
         (of_Category (SystemCat L)) USetCat@{Category.u1 t}) :=
  corpus_yoneda@{t w x} (SystemCat L).

(** A system goes to the functor of the arrows out of it. *)
Lemma systems_yoneda_on_objects@{t w x} : forall (L : Level) (S : System L),
  uf_obj (systems_yoneda@{t w x} L) S = urep (of_Category (SystemCat L)) S.
Proof. reflexivity. Qed.

(** Arrows T -> S between systems correspond one to one to the natural
    transformations Hom(S,-) => Hom(T,-): a system is determined by the
    arrows out of it. *)
Theorem systems_yoneda_fully_faithful@{t w x} : forall (L : Level)
  (S T : System L),
  (forall h h' : cat_mor (SystemCat L) T S,
     cat_mor_eq (SystemCat L) T S h h' <->
     (forall (A : System L) (g : cat_mor (SystemCat L) S A),
        cat_mor_eq (SystemCat L) T A
          (cat_comp (SystemCat L) T S A g h)
          (cat_comp (SystemCat L) T S A g h'))) /\
  (forall al : UNat (of_Category (SystemCat L)) USetCat@{Category.u1 t}
                 (urep (of_Category (SystemCat L)) S)
                 (urep (of_Category (SystemCat L)) T),
     exists h : cat_mor (SystemCat L) T S,
       forall (A : System L) (g : cat_mor (SystemCat L) S A),
         cat_mor_eq (SystemCat L) T A
           (cat_comp (SystemCat L) T S A g h) (um_map (un_comp al A) g)).
Proof.
  intros L S T.
  exact (corpus_yoneda_fully_faithful@{t w x} (SystemCat L) S T).
Qed.

(* ================================================================= *)
(*  Summary: 23 Qed, 0 Admitted, 0 axioms; 2 refusals fixed by Fail  *)
(*    II   un_id_natural, un_vcomp_natural                           *)
(*    III  urep_compat, urep_id, urep_comp                           *)
(*    IV   uy_natural, uy_compat, uy_id, uy_comp                     *)
(*    V    uyl_from_natural, uyl_to_from, uyl_from_to, uyl_unique,   *)
(*         uy_mor_is_uyl_from, uyoneda_faithful, uyoneda_full,       *)
(*         uyoneda_fully_faithful                                    *)
(*    VI   uyoneda_on_objects, uyoneda_two_levels_on_arrows          *)
(*    VII  corpus_yoneda_on_arrows, corpus_yoneda_fully_faithful     *)
(*    VIII systems_yoneda_on_objects, systems_yoneda_fully_faithful  *)
(*    (UCat, UOp, USetCat, UFunctor, UNat, UFunCat, uhom, urep,      *)
(*     uy_mor, uyoneda, uyl_to, uyl_from, of_Category, corpus_yoneda,*)
(*     systems_yoneda are definitions)                               *)
(* ================================================================= *)
