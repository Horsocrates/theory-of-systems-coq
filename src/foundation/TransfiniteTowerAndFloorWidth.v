(** * TransfiniteTowerAndFloorWidth.v — Transfinite Retractions up to epsilon_0,
      Non-Transitivity of Non-Covering, and Sharp Floor-Width Calibration (Part XVIII)

    Elements: transfinite floors Floor a (for every ordinal-process a : Ord);
              pure limit steps lim_sub / lim_below; finite levels Level 0..3;
              extensional Floor-3 predicates (respects_equality)
    Roles:    FloorRetract a b = explicit section-retraction pair (up, down)
              embedding a lower floor into a limit floor;
              WLPO_rule = witness-free boolean oracle on threads (Level 1);
              table : Level 0 -> Level 2 = canonical enumeration of finite-prefix readings
    Rules:    1. Every Floor a is inhabited by a canonical default point floor_default a,
                 and every stage f n of a limit is a retract of the limit floor:
                 FloorRetract (f n) (OLim f) (down (up x) = x); retractions compose.
              2. General Retract Diagonalization (retract_of_succ_not_covered):
                 whenever Floor (OSucc a) is a retract of Floor b, NO map
                 F : Floor a -> Floor b covers Floor b; non-covering is then carried up
                 along chains of limit stages (lim_below). In particular:
                 - for EVERY ordinal a : Ord and EVERY n : nat, Floor (ord_add a (nat_to_ord n))
                   fails to cover Floor (ord_add a omega);
                 - the first limit floor Floor omega does not cover Floor (omega_tower 1);
                   neither any finite floor Level n nor Floor omega covers Floor epsilon_0;
                 - over every stage Floor (omega_tower k) and over Floor epsilon_0,
                   the ascent strictly continues to OSucc and to ord_add epsilon_0 omega.
              3. Constructive Non-Transitivity of Non-Covering:
                 Level 0 does not cover Level 1, and Level 1 does not cover Level 2
                 (0 axioms), YET under DecisionsReadBeginnings, table : Level 0 -> Level 2
                 extensionally covers Level 2, while under FindsOrRefutes no map does:
                 extensional non-covering across two OSucc steps is settled by the premise
                 taken, not by diagonalization alone.
              4. Sharp WLPO vs LPO Calibration of Floor 2 and Floor 3:
                 - WLPO_rule (without any nat witness extraction!) already builds an
                   explicit thread-recognizer on Level 2, refuting DecisionsReadBeginnings
                   and constructing an extensional injection Level 1 -> Level 2;
                 - conversely, under DecisionsReadBeginnings, ANY extensional injection
                   Level 1 -> Level 2 forces WLPO (and with MP forces LPO);
                 - threads embed into extensional Floor-3 predicates (respects_equality)
                   by evaluation (eval_at_thread); under DecisionsReadBeginnings equality
                   of such predicates costs LPO with a witness and WLPO without a witness
                   (floors 0-3 under that premise: equality on floors 0 and 2 is decided,
                   on floors 1 and 3 it costs LPO).

    Scope:    non-covering is in the Leibniz sense (F x <> p).  It is proved for pairs
              (a, b) with lim_below (OSucc a) b - the successor of a is reached from b
              by stages of limits - and for the instances listed; it is not proved for
              every pair a < b.  omega_tower 1 is the notation ord_exp omega omega.
              Parts 3-4 are stated under the premise DecisionsReadBeginnings (every
              decision on threads reads a finite beginning) or under the rules
              FindsOrRefutes / WLPO_rule; the premise and the rules exclude each other
              and neither is proved here.  The price of equality is found for floors 0-3.

    STATUS: 49 Qed, 0 Defined, 0 Admitted, 0 axioms (Closed under the global context)
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Arith Lia Bool List Eqdep_dec Relation_Operators.
From ToS Require Import foundation.Ordinal foundation.OrdinalOrders.
From ToS Require Import foundation.RoleLimitLadder foundation.ProcessHierarchyCore.
From ToS Require Import foundation.HierarchyDepthLadder foundation.TowerOfFloors.
Import ListNotations.

(* ===================================================================== *)
(** ** 1. Canonical habitation and section-retractions along limit steps  *)
(* ===================================================================== *)

(** Every transfinite floor has a canonical baseline element (0, all-false, or stage 0). *)
Fixpoint floor_default (a : Ord) : Floor a :=
  match a with
  | OZero => 0
  | OSucc _ => fun _ => false
  | OLim f => existT (fun n => Floor (f n)) 0 (floor_default (f 0))
  end.

Lemma floor_default_zero : floor_default OZero = 0.
Proof. reflexivity. Qed.

Lemma floor_default_succ : forall (a : Ord) (x : Floor a),
  floor_default (OSucc a) x = false.
Proof. reflexivity. Qed.

(** A section-retraction pair embedding Floor a into Floor b. *)
Record FloorRetract (a b : Ord) : Type := mkFloorRetract {
  fr_up   : Floor a -> Floor b;
  fr_down : Floor b -> Floor a;
  fr_id   : forall x : Floor a, fr_down (fr_up x) = x
}.

Lemma floor_retract_refl : forall a : Ord, FloorRetract a a.
Proof.
  intro a.
  exact (mkFloorRetract a a (fun x => x) (fun x => x) (fun _ => eq_refl)).
Qed.

Lemma floor_retract_comp : forall a b c : Ord,
  FloorRetract a b -> FloorRetract b c -> FloorRetract a c.
Proof.
  intros a b c Rab Rbc.
  refine (mkFloorRetract a c
    (fun x => fr_up b c Rbc (fr_up a b Rab x))
    (fun z => fr_down a b Rab (fr_down b c Rbc z))
    _).
  intro x.
  rewrite (fr_id b c Rbc (fr_up a b Rab x)).
  exact (fr_id a b Rab x).
Qed.

Lemma floor_retract_of_eq : forall a b : Ord, a = b -> FloorRetract a b.
Proof.
  intros a b H. subst b. apply floor_retract_refl.
Qed.

Lemma floor_up_inj : forall (a b : Ord) (R : FloorRetract a b) (x y : Floor a),
  fr_up a b R x = fr_up a b R y -> x = y.
Proof.
  intros a b R x y H.
  rewrite <- (fr_id a b R x), <- (fr_id a b R y), H.
  reflexivity.
Qed.

(** Stage injection into a limit floor is injective and admits a computable retraction. *)
Definition lim_stage_up (f : nat -> Ord) (n : nat) (x : Floor (f n)) : Floor (OLim f) :=
  existT (fun k => Floor (f k)) n x.

Definition lim_stage_down (f : nat -> Ord) (n : nat) (p : Floor (OLim f)) : Floor (f n) :=
  match Nat.eq_dec (projT1 p) n with
  | left e => eq_rect (projT1 p) (fun k => Floor (f k)) (projT2 p) n e
  | right _ => floor_default (f n)
  end.

Lemma lim_stage_down_up : forall (f : nat -> Ord) (n : nat) (x : Floor (f n)),
  lim_stage_down f n (lim_stage_up f n x) = x.
Proof.
  intros f n x. unfold lim_stage_down, lim_stage_up. cbn [projT1 projT2].
  destruct (Nat.eq_dec n n) as [e | Hne].
  - rewrite (UIP_dec Nat.eq_dec e eq_refl). reflexivity.
  - exfalso. apply Hne. reflexivity.
Qed.

Lemma floor_stage_into_lim_inj : forall (f : nat -> Ord) (n : nat) (x y : Floor (f n)),
  lim_stage_up f n x = lim_stage_up f n y -> x = y.
Proof.
  intros f n x y H.
  rewrite <- (lim_stage_down_up f n x), <- (lim_stage_down_up f n y), H.
  reflexivity.
Qed.

Lemma floor_retract_lim_stage : forall (f : nat -> Ord) (n : nat),
  FloorRetract (f n) (OLim f).
Proof.
  intros f n.
  exact (mkFloorRetract (f n) (OLim f)
           (lim_stage_up f n) (lim_stage_down f n) (lim_stage_down_up f n)).
Qed.

(** Pure limit steps: f n is a stage of OLim f. *)
Inductive lim_sub : Ord -> Ord -> Prop :=
  | lsub_stage : forall (f : nat -> Ord) (n : nat), lim_sub (f n) (OLim f).

Definition lim_below : Ord -> Ord -> Prop := clos_refl_trans Ord lim_sub.

Lemma lim_sub_ord_below : forall a b : Ord, lim_sub a b -> ord_below a b.
Proof.
  intros a b [f n]. apply stage_below_lim.
Qed.

Lemma lim_below_implies_ole : forall a b : Ord, lim_below a b -> ole a b.
Proof.
  intros a b H.
  induction H as [x y Hs | x | x y z _ IH1 _ IH2].
  - destruct Hs as [f n]. apply ole_stage_lim.
  - apply ole_refl.
  - exact (ole_trans x y IH1 z IH2).
Qed.

(** Notice: because FloorRetract lives in Type while lim_below lives in Prop,
    we build explicit FloorRetract witnesses directly on Type chains and prove
    the resulting non-covering statement in Prop along ANY lim_below chain! *)
Theorem retract_of_succ_not_covered :
  forall (a b : Ord),
    FloorRetract (OSucc a) b ->
    forall F : Floor a -> Floor b,
      exists p : Floor b, forall x : Floor a, F x <> p.
Proof.
  intros a b R F.
  pose (g := fun x : Floor a => negb (fr_down (OSucc a) b R (F x) x)).
  exists (fr_up (OSucc a) b R g).
  intros x Hx.
  apply (f_equal (fr_down (OSucc a) b R)) in Hx.
  rewrite (fr_id (OSucc a) b R g) in Hx.
  apply (f_equal (fun h : Floor (OSucc a) => h x)) in Hx.
  unfold g in Hx.
  destruct (fr_down (OSucc a) b R (F x) x); discriminate.
Qed.

(** Prop-level upward transport: if NO map from X covers Floor u,
    and lim_below u v holds, then NO map from X covers Floor v! *)
Lemma non_covering_lifts_lim_sub :
  forall (X : Type) (u v : Ord),
    lim_sub u v ->
    (forall G : X -> Floor u, exists q : Floor u, forall x : X, G x <> q) ->
    forall F : X -> Floor v, exists p : Floor v, forall x : X, F x <> p.
Proof.
  intros X u v [f n] Hu F.
  destruct (Hu (fun x : X => lim_stage_down f n (F x))) as [q Hq].
  exists (lim_stage_up f n q).
  intros x Hx.
  apply (Hq x).
  rewrite Hx, lim_stage_down_up.
  reflexivity.
Qed.

Theorem non_covering_lifts_lim_below :
  forall (X : Type) (u v : Ord),
    lim_below u v ->
    (forall G : X -> Floor u, exists q : Floor u, forall x : X, G x <> q) ->
    forall F : X -> Floor v, exists p : Floor v, forall x : X, F x <> p.
Proof.
  intros X u v H.
  induction H as [y z Hs | y | x y z _ IH1 _ IH2]; intros Hx.
  - exact (non_covering_lifts_lim_sub X y z Hs Hx).
  - exact Hx.
  - exact (IH2 (IH1 Hx)).
Qed.

Theorem no_floor_covers_along_lim_below :
  forall (a b : Ord),
    lim_below (OSucc a) b ->
    forall F : Floor a -> Floor b,
      exists p : Floor b, forall x : Floor a, F x <> p.
Proof.
  intros a b Hlim.
  apply (non_covering_lifts_lim_below (Floor a) (OSucc a) b Hlim).
  intro G.
  destruct (diagonal_on_every_floor a G) as [g Hg].
  exists g. intros x Hx. apply (Hg x). rewrite Hx. reflexivity.
Qed.

(* ===================================================================== *)
(** ** 2. Transfinite ascent through alpha + omega, omega^omega, epsilon_0 *)
(* ===================================================================== *)

(** For EVERY ordinal-process a and EVERY finite step n, ord_add a (nat_to_ord (S n))
    is definitionally OSucc (ord_add a (nat_to_ord n)) and a stage of ord_add a omega! *)
Lemma ord_add_nat_stage_lim_below : forall (a : Ord) (n : nat),
  lim_below (OSucc (ord_add a (nat_to_ord n))) (ord_add a omega).
Proof.
  intros a n.
  change (OSucc (ord_add a (nat_to_ord n))) with (ord_add a (nat_to_ord (S n))).
  unfold omega. cbn [ord_add].
  apply rt_step.
  exact (lsub_stage (fun k => ord_add a (nat_to_ord k)) (S n)).
Qed.

Theorem no_finite_offset_covers_add_omega :
  forall (a : Ord) (n : nat) (F : Floor (ord_add a (nat_to_ord n)) -> Floor (ord_add a omega)),
    exists p : Floor (ord_add a omega), forall x, F x <> p.
Proof.
  intros a n F.
  exact (no_floor_covers_along_lim_below _ _ (ord_add_nat_stage_lim_below a n) F).
Qed.

Corollary floor_does_not_cover_its_plus_omega :
  forall (a : Ord) (F : Floor a -> Floor (ord_add a omega)),
    exists p : Floor (ord_add a omega), forall x : Floor a, F x <> p.
Proof.
  intros a F.
  exact (no_finite_offset_covers_add_omega a 0 F).
Qed.

(** Exact bijection between Floor omega and Floor (ord_exp omega (OSucc OZero))
    via OrdinalOrders.mul_one_numeral! *)
Definition floor_omega_to_exp1 (p : Floor omega) : Floor (ord_exp omega (OSucc OZero)) :=
  existT (fun n => Floor (ord_mul (OSucc OZero) (nat_to_ord n)))
    (projT1 p)
    (eq_rect (nat_to_ord (projT1 p)) Floor (projT2 p)
       (ord_mul (OSucc OZero) (nat_to_ord (projT1 p)))
       (eq_sym (mul_one_numeral (projT1 p)))).

Definition floor_exp1_to_omega (q : Floor (ord_exp omega (OSucc OZero))) : Floor omega :=
  existT (fun n => Floor (nat_to_ord n))
    (projT1 q)
    (eq_rect (ord_mul (OSucc OZero) (nat_to_ord (projT1 q))) Floor (projT2 q)
       (nat_to_ord (projT1 q))
       (mul_one_numeral (projT1 q))).

Lemma eq_rect_roundtrip : forall (a b : Ord) (E : a = b) (x : Floor a),
  eq_rect b Floor (eq_rect a Floor x b E) a (eq_sym E) = x.
Proof. intros a b E x. destruct E. reflexivity. Qed.

Lemma floor_omega_exp1_roundtrip : forall p : Floor omega,
  floor_exp1_to_omega (floor_omega_to_exp1 p) = p.
Proof.
  intros [n x]. unfold floor_exp1_to_omega, floor_omega_to_exp1. cbn [projT1 projT2].
  f_equal.
  pose proof (eq_rect_roundtrip (nat_to_ord n) (ord_mul (OSucc OZero) (nat_to_ord n))
                (eq_sym (mul_one_numeral n)) x) as H.
  rewrite eq_sym_involutive in H. exact H.
Qed.

Lemma floor_exp1_omega_roundtrip : forall q : Floor (ord_exp omega (OSucc OZero)),
  floor_omega_to_exp1 (floor_exp1_to_omega q) = q.
Proof.
  intros [n y]. unfold floor_omega_to_exp1, floor_exp1_to_omega. cbn [projT1 projT2].
  f_equal.
  exact (eq_rect_roundtrip (ord_mul (OSucc OZero) (nat_to_ord n)) (nat_to_ord n)
           (mul_one_numeral n) y).
Qed.

(** Similarly, ord_add OZero (ord_exp omega 1) has stages ord_add OZero (ord_mul 1 (nat_to_ord n))
    which equal nat_to_ord n by mul_one_numeral + add_zero_numeral! *)
Lemma add_zero_mul_one_numeral : forall n : nat,
  ord_add OZero (ord_mul (OSucc OZero) (nat_to_ord n)) = nat_to_ord n.
Proof.
  intro n. rewrite mul_one_numeral, add_zero_numeral. reflexivity.
Qed.

Definition floor_omega_to_add0_exp1 (p : Floor omega) :
    Floor (ord_add OZero (ord_exp omega (OSucc OZero))) :=
  existT (fun n => Floor (ord_add OZero (ord_mul (OSucc OZero) (nat_to_ord n))))
    (projT1 p)
    (eq_rect (nat_to_ord (projT1 p)) Floor (projT2 p)
       (ord_add OZero (ord_mul (OSucc OZero) (nat_to_ord (projT1 p))))
       (eq_sym (add_zero_mul_one_numeral (projT1 p)))).

Definition floor_add0_exp1_to_omega
    (q : Floor (ord_add OZero (ord_exp omega (OSucc OZero)))) : Floor omega :=
  existT (fun n => Floor (nat_to_ord n))
    (projT1 q)
    (eq_rect (ord_add OZero (ord_mul (OSucc OZero) (nat_to_ord (projT1 q)))) Floor (projT2 q)
       (nat_to_ord (projT1 q))
       (add_zero_mul_one_numeral (projT1 q))).

Lemma floor_omega_add0_exp1_id :
  forall p : Floor omega,
    floor_add0_exp1_to_omega (floor_omega_to_add0_exp1 p) = p.
Proof.
  intros [n x]. unfold floor_add0_exp1_to_omega, floor_omega_to_add0_exp1. cbn [projT1 projT2].
  f_equal.
  pose proof (eq_rect_roundtrip (nat_to_ord n) _ (eq_sym (add_zero_mul_one_numeral n)) x) as H.
  rewrite eq_sym_involutive in H. exact H.
Qed.

Lemma floor_add0_exp1_omega_id :
  forall q : Floor (ord_add OZero (ord_exp omega (OSucc OZero))),
    floor_omega_to_add0_exp1 (floor_add0_exp1_to_omega q) = q.
Proof.
  intros [n y]. unfold floor_omega_to_add0_exp1, floor_add0_exp1_to_omega. cbn [projT1 projT2].
  f_equal.
  exact (eq_rect_roundtrip _ _ (add_zero_mul_one_numeral n) y).
Qed.

(** Inside omega_tower 1 = ord_exp omega omega, stage 2 -> stage 2 -> stage 1 is
    literally OSucc (ord_add OZero (ord_exp omega (OSucc OZero)))! *)
Lemma succ_omega_copy_inside_omega_tower_1 :
  lim_below (OSucc (ord_add OZero (ord_exp omega (OSucc OZero)))) (omega_tower 1).
Proof.
  set (e1 := ord_exp omega (OSucc OZero)).
  assert (H1 : lim_sub (OSucc (ord_add OZero e1)) (ord_mul e1 (nat_to_ord 2))).
  { change (ord_mul e1 (nat_to_ord 2))
      with (OLim (fun k => ord_add (ord_add OZero e1) (ord_mul (OSucc OZero) (nat_to_ord k)))).
    exact (lsub_stage (fun k => ord_add (ord_add OZero e1) (ord_mul (OSucc OZero) (nat_to_ord k))) 1). }
  assert (H2 : lim_sub (ord_mul e1 (nat_to_ord 2)) (ord_exp omega (nat_to_ord 2))).
  { change (ord_exp omega (nat_to_ord 2)) with (OLim (fun m => ord_mul e1 (nat_to_ord m))).
    exact (lsub_stage (fun m => ord_mul e1 (nat_to_ord m)) 2). }
  assert (H3 : lim_sub (ord_exp omega (nat_to_ord 2)) (omega_tower 1)).
  { change (omega_tower 1) with (OLim (fun n => ord_exp omega (nat_to_ord n))).
    exact (lsub_stage (fun n => ord_exp omega (nat_to_ord n)) 2). }
  apply rt_trans with (y := ord_mul e1 (nat_to_ord 2)); [ apply rt_step; exact H1 | ].
  apply rt_trans with (y := ord_exp omega (nat_to_ord 2));
    [ apply rt_step; exact H2 | apply rt_step; exact H3 ].
Qed.

Lemma succ_omega_copy_inside_epsilon_0 :
  lim_below (OSucc (ord_add OZero (ord_exp omega (OSucc OZero)))) epsilon_0.
Proof.
  apply rt_trans with (y := omega_tower 1); [ exact succ_omega_copy_inside_omega_tower_1 | ].
  unfold epsilon_0. apply rt_step. exact (lsub_stage omega_tower 1).
Qed.

(** ★ Floor omega does NOT cover Floor (omega_tower 1) (omega^omega)! *)
Theorem floor_omega_does_not_cover_omega_tower_1 :
  forall F : Floor omega -> Floor (omega_tower 1),
    exists p : Floor (omega_tower 1), forall x : Floor omega, F x <> p.
Proof.
  intro F.
  destruct (no_floor_covers_along_lim_below
              (ord_add OZero (ord_exp omega (OSucc OZero)))
              (omega_tower 1)
              succ_omega_copy_inside_omega_tower_1
              (fun q => F (floor_add0_exp1_to_omega q))) as [p Hp].
  exists p. intros x Hx.
  apply (Hp (floor_omega_to_add0_exp1 x)).
  rewrite floor_omega_add0_exp1_id. exact Hx.
Qed.

(** ★ Neither any finite floor Level n NOR Floor omega covers Floor epsilon_0,
    and over Floor epsilon_0 the ascent continues through OSucc epsilon_0 and epsilon_0 + omega! *)
Theorem no_finite_floor_covers_epsilon_0 :
  forall (n : nat) (F : Level n -> Floor epsilon_0),
    exists p : Floor epsilon_0, forall x : Level n, F x <> p.
Proof.
  intro n.
  rewrite <- (finite_floors_are_levels n).
  intro F.
  apply (no_floor_covers_along_lim_below (nat_to_ord n) epsilon_0).
  apply rt_trans with (y := omega).
  - unfold omega. apply rt_step. exact (lsub_stage nat_to_ord (S n)).
  - unfold epsilon_0. apply rt_step. exact (lsub_stage omega_tower 0).
Qed.

Theorem floor_omega_does_not_cover_epsilon_0 :
  forall F : Floor omega -> Floor epsilon_0,
    exists p : Floor epsilon_0, forall x : Floor omega, F x <> p.
Proof.
  intro F.
  apply (non_covering_lifts_lim_sub (Floor omega) (omega_tower 1) epsilon_0).
  - unfold epsilon_0. exact (lsub_stage omega_tower 1).
  - exact floor_omega_does_not_cover_omega_tower_1.
Qed.

Theorem the_ascent_passes_omega_tower_and_epsilon_0 :
  (forall n (F : Level n -> Floor epsilon_0), exists p, forall x, F x <> p) /\
  (forall F : Floor omega -> Floor epsilon_0, exists p, forall x, F x <> p) /\
  (forall k (F : Floor (omega_tower k) -> Floor (OSucc (omega_tower k))),
      exists g, forall x, g x <> F x x) /\
  (forall F : Floor epsilon_0 -> Floor (OSucc epsilon_0),
      exists g, forall x, g x <> F x x) /\
  (forall F : Floor epsilon_0 -> Floor (ord_add epsilon_0 omega),
      exists p, forall x, F x <> p).
Proof.
  split; [ exact no_finite_floor_covers_epsilon_0 | ].
  split; [ exact floor_omega_does_not_cover_epsilon_0 | ].
  split; [ intro k; exact (diagonal_on_every_floor (omega_tower k)) | ].
  split; [ exact (diagonal_on_every_floor epsilon_0) | ].
  exact (floor_does_not_cover_its_plus_omega epsilon_0).
Qed.

(* ===================================================================== *)
(** ** 3. Constructive non-transitivity of non-covering across two steps *)
(* ===================================================================== *)

(** Pointwise non-covering on functional floors: Level 0 does not extensionally cover Level 1,
    and Level 1 does not extensionally cover Level 2 — BOTH with 0 axioms and 0 premises! *)
Lemma level0_does_not_extensionally_cover_level1 :
  forall e : Level 0 -> Level 1,
    exists g : Level 1, forall n : Level 0, exists k : nat, g k <> e n k.
Proof.
  intro e.
  exists (fun n => negb (e n n)).
  intro n. exists n. destruct (e n n); discriminate.
Qed.

Lemma level1_does_not_extensionally_cover_level2 :
  forall e : Level 1 -> Level 2,
    exists F : Level 2, forall g : Level 1, exists h : Level 1, F h <> e g h.
Proof.
  intro e.
  exists (fun g => negb (e g g)).
  intro g. exists g. destruct (e g g); discriminate.
Qed.

(** ★ Extensional non-covering across TWO steps (Level 0 -> Level 2) depends on the premise:
    under DecisionsReadBeginnings, table : Level 0 -> Level 2 DOES extensionally cover Level 2,
    whereas under FindsOrRefutes no list Level 0 -> Level 2 can. *)
Theorem non_covering_is_not_transitive_without_omniscience :
  (forall e : Level 0 -> Level 1, exists g : Level 1, forall n, exists k, g k <> e n k) /\
  (forall e : Level 1 -> Level 2, exists F : Level 2, forall g, exists h, F h <> e g h) /\
  (DecisionsReadBeginnings -> exists e : Level 0 -> Level 2, forall F : Level 2, exists n, forall g, e n g = F g) /\
  (FindsOrRefutes -> forall e : Level 0 -> Level 2, exists F : Level 2, forall n, exists g, F g <> e n g).
Proof.
  split; [ exact level0_does_not_extensionally_cover_level1 | ].
  split; [ exact level1_does_not_extensionally_cover_level2 | ].
  split.
  - intro H. exists table. exact (floor_2_is_listed_by_floor_0 H).
  - exact floor_2_is_not_listed_by_floor_0.
Qed.

(* ===================================================================== *)
(** ** 4. Sharp WLPO calibration: recognizers and injections Level 1 -> 2 *)
(* ===================================================================== *)

(** WLPO as a rule (in Type), WITHOUT numerical witness extraction! *)
Definition WLPO_rule : Type :=
  forall g : Level 1, {forall n : nat, g n = false} + {~ (forall n : nat, g n = false)}.

Lemma finds_or_refutes_gives_WLPO_rule : FindsOrRefutes -> WLPO_rule.
Proof.
  intros rule g.
  destruct (rule g) as [[n Hn] | Hall].
  - right. intro H0. rewrite (H0 n) in Hn. discriminate.
  - left. exact Hall.
Qed.

(** Given WLPO_rule, every thread g0 : Level 1 has an exact recognizer on Level 2! *)
Definition recognize_thread (wlpo : WLPO_rule) (g0 : Level 1) : Level 2 :=
  fun h => if wlpo (fun n => xorb (g0 n) (h n)) then true else false.

Lemma recognize_thread_spec : forall (wlpo : WLPO_rule) (g0 h : Level 1),
  recognize_thread wlpo g0 h = true <-> (forall n : nat, h n = g0 n).
Proof.
  intros wlpo g0 h. unfold recognize_thread.
  destruct (wlpo (fun n => xorb (g0 n) (h n))) as [Hall | Hnot].
  - split; [ intros _ n | intro; reflexivity ].
    specialize (Hall n). cbv beta in Hall.
    destruct (g0 n), (h n); simpl in Hall; congruence.
  - split; [ discriminate | intro Heq ].
    exfalso. apply Hnot. intro n. cbv beta.
    rewrite (Heq n), xorb_nilpotent. reflexivity.
Qed.

(** ★ WLPO_rule produces an explicit point of Level 2 that reads NO finite beginning! *)
Theorem WLPO_rule_builds_non_beginning_decision : forall wlpo : WLPO_rule,
  ~ reads_a_beginning (recognize_thread wlpo (fun _ => false)).
Proof.
  intros wlpo Hread.
  apply (no_reading_recognizes_a_thread (fun _ => false)
           (recognize_thread wlpo (fun _ => false)) Hread).
  intro h. apply recognize_thread_spec.
Qed.

(** ★ Strengthening TowerOfFloors.the_two_readings_exclude_each_other:
    DecisionsReadBeginnings is ALREADY refuted by WLPO_rule (no witness extraction needed)! *)
Theorem decisions_read_beginnings_refutes_WLPO_rule :
  DecisionsReadBeginnings -> WLPO_rule -> False.
Proof.
  intros Hdrb wlpo.
  exact (WLPO_rule_builds_non_beginning_decision wlpo
           (Hdrb (recognize_thread wlpo (fun _ => false)))).
Qed.

(** Extensional injectivity of an embedding E : Level 1 -> Level 2. *)
Definition extensionally_injective_1_to_2 (E : Level 1 -> Level 2) : Prop :=
  forall g1 g2 : Level 1,
    (forall n : nat, g1 n = g2 n) <-> (forall h : Level 1, E g1 h = E g2 h).

(** Under WLPO_rule, recognize_thread IS an extensional injection Level 1 -> Level 2! *)
Theorem WLPO_rule_embeds_level1_into_level2 : forall wlpo : WLPO_rule,
  extensionally_injective_1_to_2 (recognize_thread wlpo).
Proof.
  intros wlpo g1 g2. split.
  - intros Heq h.
    destruct (recognize_thread wlpo g2 h) eqn:E2.
    + apply recognize_thread_spec.
      pose proof (proj1 (recognize_thread_spec wlpo g2 h) E2) as H2.
      intro n. rewrite (H2 n), <- (Heq n). reflexivity.
    + destruct (recognize_thread wlpo g1 h) eqn:E1; [ | reflexivity ].
      pose proof (proj1 (recognize_thread_spec wlpo g1 h) E1) as H1.
      assert (H2 : recognize_thread wlpo g2 h = true).
      { apply recognize_thread_spec. intro n. rewrite (H1 n), (Heq n). reflexivity. }
      congruence.
  - intros Heq n.
    assert (Hg1 : recognize_thread wlpo g1 g1 = true)
      by (apply recognize_thread_spec; intro; reflexivity).
    rewrite (Heq g1) in Hg1.
    exact (proj1 (recognize_thread_spec wlpo g2 g1) Hg1 n).
Qed.

(** ★ Conversely, under DecisionsReadBeginnings, ANY extensional injection Level 1 -> Level 2
    forces WLPO (because equality on Level 2 is decidable when decisions read beginnings)! *)
Theorem extensional_injection_level1_to_level2_gives_WLPO :
  DecisionsReadBeginnings ->
  (exists E : Level 1 -> Level 2, extensionally_injective_1_to_2 E) ->
  WLPO.
Proof.
  intros Hdrb [E Hinj].
  apply equality_on_level1_without_a_witness_is_WLPO.
  intros f g.
  destruct (equality_of_readings_is_decided (E f) (E g) (Hdrb (E f)) (Hdrb (E g)))
    as [Heq | [h Hneq]].
  - left. exact (proj2 (Hinj f g) Heq).
  - right. intro Hfg. apply Hneq. exact (proj1 (Hinj f g) Hfg h).
Qed.

Corollary extensional_injection_with_MP_gives_LPO :
  DecisionsReadBeginnings -> MP ->
  (exists E : Level 1 -> Level 2, extensionally_injective_1_to_2 E) ->
  LPO.
Proof.
  intros Hdrb Hmp Hinj.
  apply lpo_iff_wlpo_and_mp.
  split; [ exact (extensional_injection_level1_to_level2_gives_WLPO Hdrb Hinj) | exact Hmp ].
Qed.

(* ===================================================================== *)
(** ** 5. Threads inside floor 3 and the price of equality on floor 3    *)
(* ===================================================================== *)

(** A thread is sent to floor 3 by evaluation: eval_at_thread g = fun F => F g.
    The readings bit_reading n ("read the n-th bit of the thread") tell threads apart,
    so the map is extensionally injective.  [table] itself is not injective: one
    reading has many rows. *)

Definition bit_reading (n : nat) : Level 2 := fun h : Level 1 => h n.

Lemma bit_reading_reads_a_beginning : forall n : nat, reads_a_beginning (bit_reading n).
Proof.
  intro n. exists (S n). intros g h H. unfold bit_reading. apply H. lia.
Qed.

(** Different bit indices n <> m yield extensionally distinct readings! *)
Lemma bit_reading_separates_indices : forall m n : nat,
  (forall h : Level 1, bit_reading m h = bit_reading n h) -> m = n.
Proof.
  intros m n Heq.
  destruct (Nat.eq_dec m n) as [E | Hne]; [ exact E | exfalso ].
  pose proof (Heq (Nat.eqb m)) as Hm. unfold bit_reading in Hm.
  rewrite Nat.eqb_refl in Hm.
  destruct (Nat.eqb m n) eqn:Emn; [ apply Nat.eqb_eq in Emn; contradiction | discriminate ].
Qed.

(** eval_at_thread g respects extensional equality of decisions, and
    eval_at_thread g (bit_reading n) = g n.  Hence two threads agree at every place
    iff their evaluations agree on every row of [table]: from rows to places by the
    readings bit_reading n, from places to rows because every row reads a finite
    beginning. *)

Definition eval_at_thread (g : Level 1) : Level 3 := fun F : Level 2 => F g.

Lemma eval_at_thread_respects_equality : forall g : Level 1,
  respects_equality (eval_at_thread g).
Proof.
  intros g F G HFG. unfold eval_at_thread. exact (HFG g).
Qed.

Lemma eval_at_thread_reads_bit : forall (g : Level 1) (n : nat),
  eval_at_thread g (bit_reading n) = g n.
Proof. reflexivity. Qed.

Lemma eval_at_thread_ext_on_readings : forall (g1 g2 : Level 1) (F : Level 2),
  reads_a_beginning F ->
  (forall n : nat, g1 n = g2 n) ->
  eval_at_thread g1 F = eval_at_thread g2 F.
Proof.
  intros g1 g2 F [N HN] Heq. unfold eval_at_thread.
  apply HN. intros i _. exact (Heq i).
Qed.

Theorem eval_at_thread_injective_on_table : forall g1 g2 : Level 1,
  (forall n : nat, g1 n = g2 n) <->
  (forall k : nat, eval_at_thread g1 (table k) = eval_at_thread g2 (table k)).
Proof.
  intros g1 g2. split.
  - intros Heq k.
    exact (eval_at_thread_ext_on_readings g1 g2 (table k) (table_reads_a_beginning k) Heq).
  - intros Htab n.
    destruct (every_reading_is_a_row (bit_reading n) (bit_reading_reads_a_beginning n)) as [k Hk].
    unfold eval_at_thread in Htab.
    pose proof (Htab k) as Ek.
    rewrite (Hk g1), (Hk g2) in Ek.
    exact Ek.
Qed.

(** ★★ Price of equality on floor 3 under DecisionsReadBeginnings:
    - equality on Floor 0 (nat) is decided with no premise; extensional equality on
      Floor 2 (Level 2) is decided under the premise;
    - equality on Floor 1 (Level 1) is equivalent to LPO (with a witness); extensional
      equality on Floor 3 (Level 3) is equivalent to LPO with a witness and to WLPO
      without one. *)
Theorem equality_on_floor3_with_witness_iff_LPO :
  DecisionsReadBeginnings ->
  ((forall P Q : Level 3, respects_equality P -> respects_equality Q ->
      (exists F : Level 2, P F <> Q F) \/ (forall F : Level 2, P F = Q F)) <-> LPO).
Proof.
  intro Hdrb. split.
  - intros H3.
    apply equality_on_level1_with_a_witness_is_LPO.
    intros g1 g2.
    destruct (H3 (eval_at_thread g1) (eval_at_thread g2)
                (eval_at_thread_respects_equality g1)
                (eval_at_thread_respects_equality g2)) as [[F HF] | Hall].
    + left.
      destruct (Hdrb F) as [N HN].
      destruct (finite_search (fun n => xorb (g1 n) (g2 n)) N) as [[k [_ Hk]] | Hsame].
      * exists k. intro E. rewrite E, xorb_nilpotent in Hk. discriminate.
      * exfalso. apply HF. unfold eval_at_thread. apply HN.
        intros i Hi. specialize (Hsame i Hi). cbv beta in Hsame.
        destruct (g1 i), (g2 i); simpl in Hsame; congruence.
    + right. intro n.
      exact (Hall (bit_reading n)).
  - intros lpo P Q HP HQ.
    destruct (lpo (fun n => xorb (P (table n)) (Q (table n)))) as [[n Hn] | Hall].
    + left. exists (table n). intro E.
      cbv beta in Hn. rewrite E, xorb_nilpotent in Hn. discriminate.
    + right. apply (floor_3_is_a_thread Hdrb P Q HP HQ).
      intro n. specialize (Hall n). cbv beta in Hall.
      destruct (P (table n)), (Q (table n)); simpl in Hall; congruence.
Qed.

Theorem equality_on_floor3_without_witness_iff_WLPO :
  DecisionsReadBeginnings ->
  ((forall P Q : Level 3, respects_equality P -> respects_equality Q ->
      (forall F : Level 2, P F = Q F) \/ ~ (forall F : Level 2, P F = Q F)) <-> WLPO).
Proof.
  intro Hdrb. split.
  - intros H3.
    apply equality_on_level1_without_a_witness_is_WLPO.
    intros g1 g2.
    destruct (H3 (eval_at_thread g1) (eval_at_thread g2)
                (eval_at_thread_respects_equality g1)
                (eval_at_thread_respects_equality g2)) as [Hall | Hneq].
    + left. intro n. exact (Hall (bit_reading n)).
    + right. intro Heq. apply Hneq. intro F.
      exact (eval_at_thread_ext_on_readings g1 g2 F (Hdrb F) Heq).
  - intros wlpo P Q HP HQ.
    destruct (wlpo (fun n => xorb (P (table n)) (Q (table n)))) as [Hall | Hnot].
    + left. apply (floor_3_is_a_thread Hdrb P Q HP HQ).
      intro n. specialize (Hall n). cbv beta in Hall.
      destruct (P (table n)), (Q (table n)); simpl in Hall; congruence.
    + right. intro Heq. apply Hnot. intro n. cbv beta.
      rewrite (Heq (table n)), xorb_nilpotent. reflexivity.
Qed.

(** Equality on floors 0-3 under DecisionsReadBeginnings, in one statement. *)
Theorem floor_equality_periodicity_0_to_3 :
  DecisionsReadBeginnings ->
  (forall x y : Level 0, x = y \/ x <> y) /\
  ((forall f g : Level 1, (exists n, f n <> g n) \/ (forall n, f n = g n)) <-> LPO) /\
  (forall F G : Level 2, (forall g, F g = G g) \/ (exists g, F g <> G g)) /\
  ((forall P Q : Level 3, respects_equality P -> respects_equality Q ->
      (exists F, P F <> Q F) \/ (forall F, P F = Q F)) <-> LPO).
Proof.
  intro Hdrb.
  split; [ intros x y; destruct (Nat.eq_dec x y); [left | right]; assumption | ].
  split; [ exact equality_on_level1_with_a_witness_is_LPO | ].
  split.
  - intros F G. exact (equality_of_readings_is_decided F G (Hdrb F) (Hdrb G)).
  - exact (equality_on_floor3_with_witness_iff_LPO Hdrb).
Qed.
