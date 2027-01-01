(** * ERRCategoryRecord.v — E/R/R as a Category record: arrows between different objects

    Theory of Systems — Part XIV (Category of Systems), layer src/category/

    Elements: E/R/R objects (ERRObject: a finite carrier, a role assignment,
              a table of rules); maps of indices nat -> nat.
    Roles:    arrow A -> B  -> a map that lands in the carrier of B and
                               preserves roles and rules;
              identity, composition;
              equality of arrows -> agreement on the carrier of the source;
              automorphism  -> an invertible arrow A -> A.
    Rules:    THE BOUND: an arrow lands inside the carrier of its target; this
              rule is what makes composition possible (without it two
              role-preserving maps compose to a map that breaks the roles);
              the laws of a category hold up to equality on the carrier.
    Status:   ERRCat is an instance of the record Category (stdlib/Category.v)
              with arrows between any two objects; the bounded endomorphisms
              of ERRCategory.v are the endomorphism monoid of an object of
              ERRCat, the automorphisms of ERRAutomorphism.v are its
              isomorphisms A -> A; the three seeds are ordered by arrows:
              reflexive -> primary -> ternary, and no arrows go back;
              an object with pairwise distinct roles is rigid (every arrow into
              it is unique, its only endo-arrow is the identity) -- such are
              the three seeds and every object built from a nested distinction
              (nd_to_err); two elements of one role give a swap symmetry.

    P4 diagnostic (could it be otherwise?): values of a map outside the finite
    carrier are free, so equality of arrows reads the carrier only; landing in
    the carrier is forced, since otherwise composition fails.  Whether an
    object has symmetries is decided by its role assignment: elements told
    apart by their roles cannot be exchanged, elements of one role can.  The
    number N * N - 1 (aut_generator_count) is a definition and is not read off
    from the automorphisms of the seeds, which are trivial.

    Builds on: foundation/ERRCategory.v (ERRObject, ERRMorphism, ERRBMorphism),
               foundation/ERRAutomorphism.v (ERRAutomorphism),
               foundation/NestedDistinction.v (NestedDistinction, nd_roles_at),
               stdlib/Category.v (Category, is_iso).

    STATUS: 44 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import List PeanoNat Lia Bool.
From ToS Require Import stdlib.Category.
From ToS Require Import foundation.ERRCategory.
From ToS Require Import foundation.ERRAutomorphism.
From ToS Require Import foundation.NestedDistinction.
(* 24.12.2026: nd_to_err is defined in this file, before the lemmas on objects from a distinction. *)

Local Open Scope nat_scope.

(* ================================================================= *)
(*  PART I: arrows between objects and the category ERRCat (9 Qed)   *)
(* ================================================================= *)

(** An arrow lands in the carrier of the target and preserves roles and
    rules. *)
Record ERRArrow (A B : ERRObject) := mkERRArrow {
  ar_map : nat -> nat;
  ar_bounded : forall i, i < eo_size A -> ar_map i < eo_size B;
  ar_roles : forall i, i < eo_size A -> eo_role B (ar_map i) = eo_role A i;
  ar_rules : forall i j, i < eo_size A -> j < eo_size A ->
    eo_rule A i j = true -> eo_rule B (ar_map i) (ar_map j) = true;
}.

Arguments ar_map {A B} _ _.
Arguments ar_bounded {A B} _ _ _.
Arguments ar_roles {A B} _ _ _.
Arguments ar_rules {A B} _ _ _ _ _ _.

(** Two arrows are equal when they agree on the carrier of the source. *)
Definition arrow_eq {A B : ERRObject} (f g : ERRArrow A B) : Prop :=
  forall i, i < eo_size A -> ar_map f i = ar_map g i.

Definition arrow_id (A : ERRObject) : ERRArrow A A.
Proof.
  refine (mkERRArrow A A (fun i => i) _ _ _).
  - intros i Hi. exact Hi.
  - intros i Hi. reflexivity.
  - intros i j Hi Hj H. exact H.
Defined.

(** Composition between DIFFERENT objects: the bound of f places its values in
    the carrier of B, where g is known to preserve roles and rules. *)
Definition arrow_comp {A B C : ERRObject}
  (g : ERRArrow B C) (f : ERRArrow A B) : ERRArrow A C.
Proof.
  refine (mkERRArrow A C (fun i => ar_map g (ar_map f i)) _ _ _).
  - intros i Hi. apply (ar_bounded g). apply (ar_bounded f). exact Hi.
  - intros i Hi. rewrite (ar_roles g).
    + apply (ar_roles f). exact Hi.
    + apply (ar_bounded f). exact Hi.
  - intros i j Hi Hj H. apply (ar_rules g).
    + apply (ar_bounded f). exact Hi.
    + apply (ar_bounded f). exact Hj.
    + apply (ar_rules f); assumption.
Defined.

Lemma arrow_id_map : forall (A : ERRObject) (i : nat),
  ar_map (arrow_id A) i = i.
Proof. reflexivity. Qed.

Lemma arrow_comp_map : forall (A B C : ERRObject)
  (g : ERRArrow B C) (f : ERRArrow A B) (i : nat),
  ar_map (arrow_comp g f) i = ar_map g (ar_map f i).
Proof. reflexivity. Qed.

Lemma arrow_eq_refl : forall (A B : ERRObject) (f : ERRArrow A B), arrow_eq f f.
Proof. intros A B f i Hi. reflexivity. Qed.

Lemma arrow_eq_sym : forall (A B : ERRObject) (f g : ERRArrow A B),
  arrow_eq f g -> arrow_eq g f.
Proof. intros A B f g H i Hi. symmetry. apply H. exact Hi. Qed.

Lemma arrow_eq_trans : forall (A B : ERRObject) (f g h : ERRArrow A B),
  arrow_eq f g -> arrow_eq g h -> arrow_eq f h.
Proof.
  intros A B f g h H1 H2 i Hi. rewrite (H1 i Hi). apply H2. exact Hi.
Qed.

(** Composition respects equality of arrows; the bound is used once more. *)
Lemma arrow_comp_compat : forall (A B C : ERRObject)
  (g g' : ERRArrow B C) (f f' : ERRArrow A B),
  arrow_eq g g' -> arrow_eq f f' ->
  arrow_eq (arrow_comp g f) (arrow_comp g' f').
Proof.
  intros A B C g g' f f' Hg Hf i Hi. rewrite !arrow_comp_map.
  rewrite (Hf i Hi). apply Hg. apply (ar_bounded f'). exact Hi.
Qed.

Lemma arrow_comp_assoc : forall (A B C D : ERRObject)
  (f : ERRArrow A B) (g : ERRArrow B C) (h : ERRArrow C D),
  arrow_eq (arrow_comp h (arrow_comp g f)) (arrow_comp (arrow_comp h g) f).
Proof. intros A B C D f g h i Hi. reflexivity. Qed.

Lemma arrow_id_left : forall (A B : ERRObject) (f : ERRArrow A B),
  arrow_eq (arrow_comp (arrow_id B) f) f.
Proof. intros A B f i Hi. reflexivity. Qed.

Lemma arrow_id_right : forall (A B : ERRObject) (f : ERRArrow A B),
  arrow_eq (arrow_comp f (arrow_id A)) f.
Proof. intros A B f i Hi. reflexivity. Qed.

(** E/R/R as a category: an instance of the record Category. *)
Definition ERRCat : Category.
Proof.
  refine (mkCategory ERRObject ERRArrow (fun A B f g => arrow_eq f g)
            arrow_id (fun A B C g f => arrow_comp g f) _ _ _ _ _ _ _).
  - intros a b f. apply arrow_eq_refl.
  - intros a b f g. apply arrow_eq_sym.
  - intros a b f g h. apply arrow_eq_trans.
  - intros a b c f f' g g'. apply arrow_comp_compat.
  - intros a b c d f g h. apply arrow_comp_assoc.
  - intros a b f. apply arrow_id_left.
  - intros a b f. apply arrow_id_right.
Defined.

(* ================================================================= *)
(*  PART II: the bound is forced (2 Qed)                             *)
(* ================================================================= *)

(** An arrow gives a morphism of ERRCategory.v by forgetting the bound. *)
Definition morphism_of_arrow {A B : ERRObject} (f : ERRArrow A B)
  : ERRMorphism A B :=
  mkERRMor A B (ar_map f) (ar_roles f) (ar_rules f).

(** Without the bound composition fails.  One element of role 0; the target
    assigns role 0 to index 0 and role 1 to every other index. *)
Definition cx_one : ERRObject := mkERRObj 1 1 (fun _ => 0) (fun _ _ => true).

Definition cx_two_roles : ERRObject :=
  mkERRObj 1 2 (fun i => match i with 0 => 0 | S _ => 1 end) (fun _ _ => true).

(** A role-preserving map that leaves the carrier: 0 |-> 5. *)
Definition cx_out : ERRMorphism cx_one cx_one.
Proof.
  refine (mkERRMor cx_one cx_one (fun _ => 5) _ _).
  - intros i Hi. reflexivity.
  - intros i j Hi Hj H. reflexivity.
Defined.

(** The identity map: role-preserving on the carrier {0}. *)
Definition cx_incl : ERRMorphism cx_one cx_two_roles.
Proof.
  refine (mkERRMor cx_one cx_two_roles (fun i => i) _ _).
  - intros i Hi. simpl in Hi. destruct i as [| i]; [ reflexivity | lia ].
  - intros i j Hi Hj H. reflexivity.
Defined.

(** The composite of the two maps does not preserve roles. *)
Theorem unbounded_composite_breaks_roles :
  ~ (forall i, i < eo_size cx_one ->
       eo_role cx_two_roles
         (em_map cx_one cx_two_roles cx_incl (em_map cx_one cx_one cx_out i))
       = eo_role cx_one i).
Proof.
  intro H. specialize (H 0 Nat.lt_0_1). simpl in H. discriminate H.
Qed.

(** Morphisms without the bound do not compose: there are two of them whose
    composite map is the map of no morphism. *)
Theorem unbounded_morphisms_do_not_compose :
  exists (A B C : ERRObject) (f : ERRMorphism A B) (g : ERRMorphism B C),
    ~ exists h : ERRMorphism A C,
        forall i, i < eo_size A ->
          em_map A C h i = em_map B C g (em_map A B f i).
Proof.
  exists cx_one, cx_one, cx_two_roles, cx_out, cx_incl. intros [h Hh].
  apply unbounded_composite_breaks_roles. intros i Hi.
  rewrite <- (Hh i Hi). apply (em_preserves_roles cx_one cx_two_roles h).
  exact Hi.
Qed.

(* ================================================================= *)
(*  PART III: endomorphisms and automorphisms of the earlier files   *)
(*            live in ERRCat (8 Qed)                                 *)
(* ================================================================= *)

Definition arrow_of_bmor {A : ERRObject} (f : ERRBMorphism A) : ERRArrow A A :=
  mkERRArrow A A (ebm_map A f) (ebm_bounded A f)
    (ebm_preserves_roles A f) (ebm_preserves_rules A f).

Definition bmor_of_arrow {A : ERRObject} (f : ERRArrow A A) : ERRBMorphism A :=
  mkERRBMor A (ar_map f) (ar_bounded f) (ar_roles f) (ar_rules f).

Lemma arrow_of_bmor_map : forall (A : ERRObject) (f : ERRBMorphism A) (i : nat),
  ar_map (arrow_of_bmor f) i = ebm_map A f i.
Proof. reflexivity. Qed.

Lemma bmor_of_arrow_map : forall (A : ERRObject) (f : ERRArrow A A) (i : nat),
  ebm_map A (bmor_of_arrow f) i = ar_map f i.
Proof. reflexivity. Qed.

Lemma endo_round_trip_bmor : forall (A : ERRObject) (f : ERRBMorphism A) (i : nat),
  ebm_map A (bmor_of_arrow (arrow_of_bmor f)) i = ebm_map A f i.
Proof. reflexivity. Qed.

Lemma endo_round_trip_arrow : forall (A : ERRObject) (f : ERRArrow A A),
  arrow_eq (arrow_of_bmor (bmor_of_arrow f)) f.
Proof. intros A f i Hi. reflexivity. Qed.

(** The monoid of bounded endomorphisms of ERRCategory.v is the endomorphism
    monoid of the object in ERRCat. *)
Theorem endo_id_agrees : forall A : ERRObject,
  arrow_eq (arrow_of_bmor (err_bid A)) (arrow_id A).
Proof. intros A i Hi. reflexivity. Qed.

Theorem endo_compose_agrees : forall (A : ERRObject) (g f : ERRBMorphism A),
  arrow_eq (arrow_of_bmor (err_bcompose A g f))
           (arrow_comp (arrow_of_bmor g) (arrow_of_bmor f)).
Proof. intros A g f i Hi. reflexivity. Qed.

(** An automorphism of ERRAutomorphism.v is an isomorphism A -> A of ERRCat. *)
Theorem automorphism_is_iso : forall (A : ERRObject) (a : ERRAutomorphism A),
  is_iso ERRCat A A (arrow_of_bmor (ea_forward A a)).
Proof.
  intros A a. exists (arrow_of_bmor (ea_inverse A a)). split.
  - intros i Hi. exact (ea_fwd_inv A a i Hi).
  - intros i Hi. exact (ea_inv_fwd A a i Hi).
Qed.

(** Conversely, an isomorphism A -> A of ERRCat is an automorphism. *)
Definition automorphism_of_iso {A : ERRObject} (f g : ERRArrow A A)
  (Hgf : arrow_eq (arrow_comp g f) (arrow_id A))
  (Hfg : arrow_eq (arrow_comp f g) (arrow_id A)) : ERRAutomorphism A :=
  mkERRAut A (bmor_of_arrow f) (bmor_of_arrow g) Hgf Hfg.

Theorem iso_gives_automorphism : forall (A : ERRObject) (f : ERRArrow A A),
  is_iso ERRCat A A f ->
  exists a : ERRAutomorphism A,
    forall i, ebm_map A (ea_forward A a) i = ar_map f i.
Proof.
  intros A f [g [H1 H2]]. exists (automorphism_of_iso f g H1 H2).
  intro i. reflexivity.
Qed.

(* ================================================================= *)
(*  PART IV: arrows between the seeds (4 Qed)                        *)
(* ================================================================= *)

Definition reflexive_into_primary : ERRArrow err_reflexive err_primary.
Proof.
  refine (mkERRArrow err_reflexive err_primary (fun _ => 0) _ _ _).
  - intros i Hi. simpl. lia.
  - intros i Hi. reflexivity.
  - intros i j Hi Hj H. reflexivity.
Defined.

Definition primary_into_ternary : ERRArrow err_primary err_ternary.
Proof.
  refine (mkERRArrow err_primary err_ternary (fun i => i) _ _ _).
  - intros i Hi. simpl in *. lia.
  - intros i Hi. reflexivity.
  - intros i j Hi Hj H. reflexivity.
Defined.

(** The composite arrow reflexive -> ternary sends the element to index 0. *)
Lemma reflexive_into_ternary_map : forall i : nat,
  ar_map (arrow_comp primary_into_ternary reflexive_into_primary) i = 0.
Proof. reflexivity. Qed.

(** No arrows go back: role 1 of the primary seed has no place in the
    reflexive one, role 2 of the ternary seed has no place in the primary. *)
Theorem no_arrow_primary_to_reflexive : ERRArrow err_primary err_reflexive -> False.
Proof.
  intro f. assert (H1 : 1 < eo_size err_primary) by (simpl; lia).
  pose proof (ar_roles f 1 H1) as H. simpl in H. discriminate H.
Qed.

Theorem no_arrow_ternary_to_primary : ERRArrow err_ternary err_primary -> False.
Proof.
  intro f. assert (H2 : 2 < eo_size err_ternary) by (simpl; lia).
  pose proof (ar_bounded f 2 H2) as Hb. pose proof (ar_roles f 2 H2) as Hr.
  simpl in Hb, Hr. lia.
Qed.

(** The three seeds are ordered by arrows, one way. *)
Theorem seeds_ordered_by_arrows :
  inhabited (ERRArrow err_reflexive err_primary) /\
  inhabited (ERRArrow err_primary err_ternary) /\
  ~ inhabited (ERRArrow err_primary err_reflexive) /\
  ~ inhabited (ERRArrow err_ternary err_primary).
Proof.
  split; [ exact (inhabits reflexive_into_primary) | split; [ | split ] ].
  - exact (inhabits primary_into_ternary).
  - intros [f]. exact (no_arrow_primary_to_reflexive f).
  - intros [f]. exact (no_arrow_ternary_to_primary f).
Qed.

(* ================================================================= *)
(*  PART V: rigidity and symmetry are decided by the roles (20 Qed)  *)
(* ================================================================= *)

(** Every element of the carrier has a role of its own. *)
Definition roles_distinct (A : ERRObject) : Prop :=
  forall i j, i < eo_size A -> j < eo_size A ->
    eo_role A i = eo_role A j -> i = j.

(** Into an object with distinct roles there is at most one arrow. *)
Theorem arrows_into_distinct_roles_unique : forall (A B : ERRObject),
  roles_distinct B -> forall f g : ERRArrow A B, arrow_eq f g.
Proof.
  intros A B Hd f g i Hi. apply Hd.
  - apply (ar_bounded f). exact Hi.
  - apply (ar_bounded g). exact Hi.
  - rewrite (ar_roles f i Hi). symmetry. apply (ar_roles g). exact Hi.
Qed.

(** An object with distinct roles is rigid: its only endo-arrow is the
    identity. *)
Theorem distinct_roles_rigid : forall A : ERRObject,
  roles_distinct A -> forall f : ERRArrow A A, arrow_eq f (arrow_id A).
Proof.
  intros A Hd f. apply arrows_into_distinct_roles_unique. exact Hd.
Qed.

Lemma primary_roles_distinct : roles_distinct err_primary.
Proof. intros i j Hi Hj H. exact H. Qed.

Lemma ternary_roles_distinct : roles_distinct err_ternary.
Proof. intros i j Hi Hj H. exact H. Qed.

Lemma reflexive_roles_distinct : roles_distinct err_reflexive.
Proof. intros i j Hi Hj _. simpl in Hi, Hj. lia. Qed.

(** Every automorphism of each of the three seeds is the identity on the
    carrier. *)
Theorem seed_automorphisms_trivial :
  (forall (a : ERRAutomorphism err_primary) (i : nat), i < 2 ->
      ebm_map err_primary (ea_forward err_primary a) i = i) /\
  (forall (a : ERRAutomorphism err_ternary) (i : nat), i < 3 ->
      ebm_map err_ternary (ea_forward err_ternary a) i = i) /\
  (forall (a : ERRAutomorphism err_reflexive) (i : nat), i < 1 ->
      ebm_map err_reflexive (ea_forward err_reflexive a) i = i).
Proof.
  split; [ | split ].
  - intros a i Hi.
    exact (distinct_roles_rigid err_primary primary_roles_distinct
             (arrow_of_bmor (ea_forward err_primary a)) i Hi).
  - intros a i Hi.
    exact (distinct_roles_rigid err_ternary ternary_roles_distinct
             (arrow_of_bmor (ea_forward err_ternary a)) i Hi).
  - intros a i Hi.
    exact (distinct_roles_rigid err_reflexive reflexive_roles_distinct
             (arrow_of_bmor (ea_forward err_reflexive a)) i Hi).
Qed.

(** The number N * N - 1 is a definition; it is not read off from the
    automorphisms of the ternary seed, which are trivial. *)
Theorem generator_count_not_read_from_seed_automorphisms :
  aut_generator_count 3 = 8 /\
  (forall (a : ERRAutomorphism err_ternary) (i : nat), i < 3 ->
      ebm_map err_ternary (ea_forward err_ternary a) i = i).
Proof.
  split.
  - reflexivity.
  - exact (proj1 (proj2 seed_automorphisms_trivial)).
Qed.

(** An object whose role assignment is the identity has distinct roles. *)
Lemma identity_roles_distinct : forall (n nr : nat) (rule : nat -> nat -> bool),
  roles_distinct (mkERRObj n nr (fun i => i) rule).
Proof. intros n nr rule i j Hi Hj H. exact H. Qed.

(** Every nested distinction gives an ERR object.  The definition stood in
    foundation/ERRGaugeFunctorSynthesis.v (removed on 2027-01-01) until 24.12.2026 and is unchanged;
    that file imports it from here. *)
Definition nd_to_err (nd : NestedDistinction) (depth : nat) : ERRObject :=
  mkERRObj (nd_roles_at nd depth) (nd_roles_at nd depth)
    (fun i => i) (fun _ _ => true).

(** Every object built from a nested distinction (nd_to_err above)
    assigns each element a role of its own. *)
Lemma objects_from_distinction_roles_distinct :
  forall (nd : NestedDistinction) (depth : nat),
    roles_distinct (nd_to_err nd depth).
Proof. intros nd depth. unfold nd_to_err. apply identity_roles_distinct. Qed.

(** Hence every such object is rigid, and each of its automorphisms is the
    identity on the carrier: the chain Distinction -> E/R/R object -> Aut
    arrives at the trivial group. *)
Theorem objects_from_distinction_rigid :
  forall (nd : NestedDistinction) (depth : nat)
         (f : ERRArrow (nd_to_err nd depth) (nd_to_err nd depth)),
    arrow_eq f (arrow_id (nd_to_err nd depth)).
Proof.
  intros nd depth f. apply distinct_roles_rigid.
  apply objects_from_distinction_roles_distinct.
Qed.

Theorem automorphisms_of_objects_from_distinction_trivial :
  forall (nd : NestedDistinction) (depth : nat)
         (a : ERRAutomorphism (nd_to_err nd depth)) (i : nat),
    i < eo_size (nd_to_err nd depth) ->
    ebm_map (nd_to_err nd depth) (ea_forward (nd_to_err nd depth) a) i = i.
Proof.
  intros nd depth a i Hi.
  exact (objects_from_distinction_rigid nd depth
           (arrow_of_bmor (ea_forward (nd_to_err nd depth) a)) i Hi).
Qed.

(** The swap of two indices. *)
Definition swap (a b i : nat) : nat :=
  if Nat.eqb i a then b else if Nat.eqb i b then a else i.

Lemma swap_left : forall a b : nat, swap a b a = b.
Proof. intros a b. unfold swap. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma swap_right : forall a b : nat, swap a b b = a.
Proof.
  intros a b. unfold swap. destruct (Nat.eqb_spec b a) as [E | N].
  - exact E.
  - rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma swap_other : forall a b i : nat, i <> a -> i <> b -> swap a b i = i.
Proof.
  intros a b i Ha Hb. unfold swap.
  rewrite (proj2 (Nat.eqb_neq i a) Ha). rewrite (proj2 (Nat.eqb_neq i b) Hb).
  reflexivity.
Qed.

Lemma swap_involutive : forall a b i : nat, swap a b (swap a b i) = i.
Proof.
  intros a b i. destruct (Nat.eq_dec i a) as [Ea | Na].
  - subst i. rewrite swap_left. apply swap_right.
  - destruct (Nat.eq_dec i b) as [Eb | Nb].
    + subst i. rewrite swap_right. apply swap_left.
    + rewrite (swap_other a b i Na Nb). apply swap_other; assumption.
Qed.

Lemma swap_bounded : forall a b n i : nat,
  a < n -> b < n -> i < n -> swap a b i < n.
Proof.
  intros a b n i Ha Hb Hi. destruct (Nat.eq_dec i a) as [Ea | Na].
  - subst i. rewrite swap_left. exact Hb.
  - destruct (Nat.eq_dec i b) as [Eb | Nb].
    + subst i. rewrite swap_right. exact Ha.
    + rewrite (swap_other a b i Na Nb). exact Hi.
Qed.

Lemma swap_role : forall (A : ERRObject) (a b i : nat),
  eo_role A a = eo_role A b -> eo_role A (swap a b i) = eo_role A i.
Proof.
  intros A a b i H. destruct (Nat.eq_dec i a) as [Ea | Na].
  - subst i. rewrite swap_left. symmetry. exact H.
  - destruct (Nat.eq_dec i b) as [Eb | Nb].
    + subst i. rewrite swap_right. exact H.
    + rewrite (swap_other a b i Na Nb). reflexivity.
Qed.

(** The swap of two elements of one role is an arrow (rules allow every
    pair). *)
Definition swap_arrow (A : ERRObject) (a b : nat)
  (Ha : a < eo_size A) (Hb : b < eo_size A)
  (Hrole : eo_role A a = eo_role A b)
  (Hrule : forall i j, eo_rule A i j = true) : ERRArrow A A.
Proof.
  refine (mkERRArrow A A (swap a b) _ _ _).
  - intros i Hi. apply swap_bounded; assumption.
  - intros i Hi. apply swap_role. exact Hrole.
  - intros i j Hi Hj H. apply Hrule.
Defined.

(** Two elements of one role give a symmetry: an arrow that exchanges them,
    is its own inverse and is not the identity. *)
Theorem shared_role_gives_symmetry : forall (A : ERRObject) (a b : nat),
  a < eo_size A -> b < eo_size A -> a <> b ->
  eo_role A a = eo_role A b ->
  (forall i j, eo_rule A i j = true) ->
  exists f : ERRArrow A A,
    ar_map f a = b /\ ar_map f b = a /\
    arrow_eq (arrow_comp f f) (arrow_id A) /\
    ~ arrow_eq f (arrow_id A).
Proof.
  intros A a b Ha Hb Hab Hrole Hrule.
  exists (swap_arrow A a b Ha Hb Hrole Hrule).
  split; [ exact (swap_left a b) | split; [ exact (swap_right a b) | split ] ].
  - intros i Hi. exact (swap_involutive a b i).
  - intro H. apply Hab. symmetry.
    rewrite <- (swap_left a b). exact (H a Ha).
Qed.

(** The uniform object: n elements of one role. *)
Definition err_uniform (n : nat) : ERRObject :=
  mkERRObj n 1 (fun _ => 0) (fun _ _ => true).

Theorem uniform_pair_has_symmetry :
  exists f : ERRArrow (err_uniform 2) (err_uniform 2),
    ar_map f 0 = 1 /\ ar_map f 1 = 0 /\
    ~ arrow_eq f (arrow_id (err_uniform 2)).
Proof.
  assert (H0 : 0 < eo_size (err_uniform 2)) by (simpl; lia).
  assert (H1 : 1 < eo_size (err_uniform 2)) by (simpl; lia).
  assert (H01 : 0 <> 1) by lia.
  destruct (shared_role_gives_symmetry (err_uniform 2) 0 1 H0 H1 H01
              eq_refl (fun _ _ => eq_refl)) as [f [Ha [Hb [_ Hn]]]].
  exists f. split; [ exact Ha | split; [ exact Hb | exact Hn ] ].
Qed.

(** A symmetry of an object exchanges only elements of one role. *)
Theorem symmetry_stays_within_a_role : forall (A : ERRObject) (f : ERRArrow A A) (i : nat),
  i < eo_size A -> eo_role A (ar_map f i) = eo_role A i.
Proof. intros A f i Hi. apply (ar_roles f). exact Hi. Qed.

(* ================================================================= *)
(*  PART VI: synthesis (1 Qed)                                       *)
(* ================================================================= *)

Theorem err_category_record_synthesis :
  (* objects and arrows of the category *)
  cat_obj ERRCat = ERRObject /\
  (* arrows between different seeds exist one way and not back *)
  inhabited (cat_mor ERRCat err_reflexive err_primary) /\
  inhabited (cat_mor ERRCat err_primary err_ternary) /\
  ~ inhabited (cat_mor ERRCat err_ternary err_primary) /\
  (* automorphisms of the earlier file are isomorphisms of the category *)
  (forall (A : ERRObject) (a : ERRAutomorphism A),
      is_iso ERRCat A A (arrow_of_bmor (ea_forward A a))) /\
  (* distinct roles: rigid *)
  (forall A : ERRObject, roles_distinct A ->
      forall f : ERRArrow A A, arrow_eq f (arrow_id A)).
Proof.
  split; [ reflexivity | split; [ | split; [ | split; [ | split ] ] ] ].
  - exact (inhabits reflexive_into_primary).
  - exact (inhabits primary_into_ternary).
  - intros [f]. exact (no_arrow_ternary_to_primary f).
  - exact automorphism_is_iso.
  - exact distinct_roles_rigid.
Qed.
