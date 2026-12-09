(** * DiffeoIsRelabeling.v — maps of labels that preserve a relation, and the length of a list.  The
       reading ("gravity = Rule-object", thread 2): diffeomorphism invariance = invariance of the Rules
       under relabeling of the Roles; relabelings = Aut(spacetime).  P3 and L5 are in no formula here.

    THESIS (the reading; what the formulas hold: the closing note at the end).
    The Rules (causal order + number = geometry, Sorkin) are defined on RELATIONS, blind to the NAMES
    of the Roles (points).  A relabeling preserving the relations is an order-ISOMORPHISM = an
    AUTOMORPHISM of the spacetime E/R/R object — so diffeomorphism invariance is "the gauge symmetry
    of gravity": Aut(spacetime), the same Aut that gives gauge groups (ERRAutomorphism).  PHYSICAL =
    relabel-invariant (number, order); GAUGE/coordinate = label-dependent (not physical).  Bedrock:
    a system's identity is its ESSENCE not its NAME (P3, intensional identity) and Roles are positions
    whose names are arbitrary (L5, positionality).

    ============ E/R/R разбор ============
      Elements : точки/метки (носители позиций).
      Roles    : позиции (L5) с произвольными именами/координатами; переименование = функция на метках.
      Rules    : каузальный порядок + число (геометрия, Sorkin) — на ОТНОШЕНИЯХ, слепы к именам.
      ДИАГНОСТИКА (P3+L5): физическое = инвариант переименования (число, порядок); координатное = зависит
      от метки (gauge). Переименование, сохраняющее порядок = автоморфизм = Aut(пространство-время) = диффео
      = «калибровка гравитации» = тот же Aut, что калибровочные группы (ERRAutomorphism). Дно: тождество есть
      СУЩНОСТЬ не ИМЯ (P3) + порядок структурен, имена произвольны (L5). Уровень: `новое обрамление известного`.

    STATUS: 12 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only)
    Author: Horsocrates (experiment) | Date: June 2026
*)

From Stdlib Require Import List Arith Lia.
Import ListNotations.

(* ===================================================================== *)
(*  Spacetime = points (labels) + a causal relation ; relabeling = a map   *)
(* ===================================================================== *)

Definition Relation := nat -> nat -> bool.

(** The map sigma preserves and reflects the relation R; that sigma is a bijection is not required
    (the reading: an automorphism of the spacetime E/R/R structure = a diffeomorphism). *)
Definition order_iso (sigma : nat -> nat) (R : Relation) : Prop :=
  forall i j, R i j = R (sigma i) (sigma j).

(* ===================================================================== *)
(*  The two relabel-INVARIANTS (Sorkin: order + number = geometry)         *)
(* ===================================================================== *)

(** ★ The length of a list stays under ANY map of labels (the reading: the Sorkin "number"). *)
Lemma number_relabel_invariant : forall (sigma : nat -> nat) (pts : list nat),
  length (map sigma pts) = length pts.
Proof.
  intros sigma pts. induction pts as [|x xs IH]; simpl;
    [ reflexivity | rewrite IH; reflexivity ].
Qed.

(** ★ The definition of order_iso, unfolded (the reading: the Sorkin "order" is preserved). *)
Lemma order_relabel_invariant : forall sigma R,
  order_iso sigma R -> forall i j, R i j = R (sigma i) (sigma j).
Proof. intros sigma R H i j. apply H. Qed.

(* ===================================================================== *)
(*  A concrete relabeling = an automorphism (bijection) of an antichain     *)
(* ===================================================================== *)

(** The empty relation on all labels (the reading: a 3-point antichain, all spacelike). *)
Definition antichain : Relation := fun _ _ => false.
Definition pts3 : list nat := [0; 1; 2].

(** The relabeling that swaps labels 0 and 2 (a coordinate change). *)
Definition swap02 (n : nat) : nat :=
  match n with 0 => 2 | 2 => 0 | k => k end.

(** ★ swap02 preserves the empty relation; every map does (the last section). *)
Lemma swap02_iso : order_iso swap02 antichain.
Proof. unfold order_iso, antichain. intros i j. reflexivity. Qed.

(** ★ swap02 is its own inverse, hence a bijection (the reading: diffeo is invertible). *)
Lemma swap02_involutive : forall n, swap02 (swap02 n) = n.
Proof. intro n. destruct n as [|[|[|k]]]; reflexivity. Qed.

(* ===================================================================== *)
(*  Length and first label (the reading: PHYSICAL vs GAUGE)                *)
(* ===================================================================== *)

(** ★ The length of the list of three labels stays under swap02 (the reading: PHYSICAL). *)
Lemma number_invariant_concrete : length (map swap02 pts3) = length pts3.
Proof. reflexivity. Qed.

(** ★ The first label of the list changes under swap02 (the reading: GAUGE, a coordinate artifact). *)
Lemma head_label_not_invariant : hd 0 (map swap02 pts3) <> hd 0 pts3.
Proof. simpl. discriminate. Qed.

(* ===================================================================== *)
(*  CAPSTONE                                                               *)
(* ===================================================================== *)

(** Six facts side by side.  The reading: diffeomorphism invariance = relabeling invariance of Rules:
      (number)    the length of a list stays under ANY map of labels (Sorkin "number");
      (order)     the definition of order_iso, unfolded (Sorkin "order");
      (Aut)       swap02 preserves the empty relation, is its own inverse (the reading: Aut(spacetime)
                  = diffeo = "the gauge symmetry of gravity", the same Aut as gauge);
      (physical)  the length of the list of three labels stays under swap02;
      (gauge)     the first label of the list changes under swap02.
    The reading: physical content = the relabel-invariant part; labels carry no physics.  Bedrock in the
    reading: identity = essence not name (P3); arbitrary names of positions (L5); not in formulas. *)
Theorem diffeo_is_relabel_invariance :
  (forall (sigma : nat -> nat) (pts : list nat), length (map sigma pts) = length pts)
  /\ (forall sigma R, order_iso sigma R -> forall i j, R i j = R (sigma i) (sigma j))
  /\ order_iso swap02 antichain
  /\ (forall n, swap02 (swap02 n) = n)
  /\ length (map swap02 pts3) = length pts3
  /\ hd 0 (map swap02 pts3) <> hd 0 pts3.
Proof.
  split. exact number_relabel_invariant.
  split. exact order_relabel_invariant.
  split. exact swap02_iso.
  split. exact swap02_involutive.
  split. exact number_invariant_concrete.
  exact head_label_not_invariant.
Qed.

(* ===================================================================== *)
(*  WHAT THE MAPS OF LABELS HOLD                                         *)
(* ===================================================================== *)

(** (December 2026.)  Every map preserves the empty relation: swap02_iso reads nothing of swap02. *)
Theorem every_map_preserves_the_empty_relation :
  forall sigma : nat -> nat, order_iso sigma antichain.
Proof. intros sigma i j. reflexivity. Qed.

(** With content: on a relation that is not empty the condition restricts.  The swap of 0 and 2
    does not preserve the order of the numbers. *)
Theorem the_swap_does_not_preserve_the_chain : ~ order_iso swap02 Nat.ltb.
Proof. intro H. specialize (H 0 2). cbn in H. discriminate H. Qed.

(** The word Aut as a formula: the maps that preserve a relation contain the identity, are closed
    under composition, and with a map contain its inverse. *)
Theorem order_iso_holds_for_identity_composition_and_inverse :
  forall R : Relation,
  order_iso (fun n => n) R
  /\ (forall s t, order_iso s R -> order_iso t R -> order_iso (fun n => t (s n)) R)
  /\ (forall s t, order_iso s R -> (forall n, s (t n) = n) -> order_iso t R).
Proof.
  intro R. split; [ | split ].
  - intros i j. reflexivity.
  - intros s t Hs Ht i j. rewrite (Hs i j). apply Ht.
  - intros s t Hs Hst i j. rewrite (Hs (t i) (t j)), !Hst. reflexivity.
Qed.

(** The number of this file is the length of a list, not the number of points: a map that merges
    all labels into one keeps it. *)
Theorem the_length_stays_under_a_map_that_merges_all_labels :
  forall pts : list nat,
  length (map (fun _ : nat => 0) pts) = length pts
  /\ (forall n, In n (map (fun _ : nat => 0) pts) -> n = 0).
Proof.
  intro pts. split.
  - apply number_relabel_invariant.
  - intros n H. apply in_map_iff in H. destruct H as [x [E _]]. symmetry. exact E.
Qed.

(** With content: a map that has an inverse keeps distinct points distinct. *)
Theorem a_map_with_an_inverse_keeps_the_points_distinct :
  forall s t : nat -> nat, (forall n, t (s n) = n) ->
  forall pts : list nat, NoDup pts -> NoDup (map s pts).
Proof.
  intros s t Hts pts H. induction H as [|x xs Hx _ IH]; cbn [map].
  - constructor.
  - constructor; [ | exact IH ].
    intro Hin. apply in_map_iff in Hin. destruct Hin as [y [E Hy]].
    apply Hx. assert (Exy : x = y).
    { transitivity (t (s x)); [ symmetry; apply Hts | rewrite <- E; apply Hts ]. }
    rewrite Exy. exact Hy.
Qed.

(* ===================================================================== *)
(*  CLOSING NOTE: WHAT THE FORMULAS OF THIS FILE HOLD                    *)
(* ===================================================================== *)

(** (Audit of foundation, second reading, step 43, December 2026.)
    1. Relation := nat -> nat -> bool.  order_iso sigma R: sigma preserves
       and reflects R.  That sigma is a bijection is not in the definition.
    2. number_relabel_invariant: the length of a list stays under any map.
       order_relabel_invariant is the definition of order_iso, unfolded.
    3. antichain is the empty relation: swap02_iso reads nothing of swap02
       (every_map_preserves_the_empty_relation).  On the order of the
       numbers the swap does not preserve the relation
       (the_swap_does_not_preserve_the_chain): there the condition
       restricts.
    4. The maps that preserve a relation contain the identity, are closed
       under composition and under inverses
       (order_iso_holds_for_identity_composition_and_inverse): the word
       Aut as a formula.  The group as an object, gauge groups and
       ERRAutomorphism.v are not in this file.
    5. The number of this file is the length of a list: a map that merges
       all labels into one keeps it
       (the_length_stays_under_a_map_that_merges_all_labels).  A map with
       an inverse keeps distinct points distinct
       (a_map_with_an_inverse_keeps_the_points_distinct).
    6. swap02 is its own inverse; under it the length of the list 0, 1, 2
       stays and the first label changes.
    7. The reading: diffeomorphism invariance = invariance of the Rules
       under relabeling of the Roles; relabelings = Aut(spacetime) = the
       Aut that gives gauge groups; bedrock P3 + L5.  Diffeomorphisms,
       Rules, Roles, P3 and L5 are in no formula of this file.
    PRICE: all 12 statements are closed under the global context. *)
