(* Приёмка C3. Собирается, только если в GroundedReturn.v стоят ровно эти утверждения,
   а определения совпадают с каркасом. Файл не менять: расхождение — вопрос C3-N.
   coqc -q -Q C:/Users/abary/tos-audit-build/src ToS GroundedReturn.v
   coqc -q -Q C:/Users/abary/tos-audit-build/src ToS Priemka.v *)
From Stdlib Require Import List Arith Lia Bool Relations.
Import ListNotations.
From ToS Require Import foundation.ReasoningConstitution.
From ToS Require Import foundation.StageProcess.
Require Import GroundedReturn.

(* Определения каркаса: каждое сверяется с определением файла *)
Module Skeleton.
Section Grounds.
  Variable given : list nat.
  Variable gs : list Ground.

  Definition revised (doubt : list nat) (x : nat) : Prop :=
    stands given gs [] x /\ ~ stands given gs doubt x.

  Definition memb (x : nat) (l : list nat) : bool := existsb (Nat.eqb x) l.

  (** The check in rounds: round [S n] adds to round [n] all that round [n] grounds. *)
  Fixpoint standing (doubt : list nat) (n : nat) : list nat :=
    match n with
    | O => filter (fun x => negb (memb x doubt)) given
    | S m =>
        let l := standing doubt m in
        l ++ map gr_to (filter (fun g =>
               negb (memb (gr_to g) doubt) && forallb (fun p => memb p l) (gr_from g)) gs)
    end.
End Grounds.

Definition table_grounds (last : nat) (tk : nat -> list nat) : list Ground :=
  map (fun k => mkGround (tk k) k) (seq 0 (S last)).

(** The example: 0 and 1 together, or 2 alone, ground 3; 3 grounds 4. *)
Definition two_paths : list Ground :=
  [mkGround [0; 1] 3; mkGround [2] 3; mkGround [3] 4].
(** The second path is a copy of what rests on 0. *)
Definition copied_path : list Ground :=
  [mkGround [0; 1] 3; mkGround [0] 2; mkGround [2] 3].
(** Two units that name each other as their ground. *)
Definition circle : list Ground := [mkGround [1] 0; mkGround [0] 1].
End Skeleton.

Goal Skeleton.memb = memb. Proof. reflexivity. Qed.
Goal Skeleton.standing = standing. Proof. reflexivity. Qed.
Goal Skeleton.revised = revised. Proof. reflexivity. Qed.
Goal Skeleton.table_grounds = table_grounds. Proof. reflexivity. Qed.
Goal Skeleton.two_paths = two_paths. Proof. reflexivity. Qed.
Goal Skeleton.copied_path = copied_path. Proof. reflexivity. Qed.
Goal Skeleton.circle = circle. Proof. reflexivity. Qed.

(* Запись и два индуктивных определения: конструкторы и полный набор случаев *)
Goal forall g, g = mkGround (gr_from g) (gr_to g). Proof. intros [a b]. reflexivity. Qed.
Goal forall given gs d x, In x given -> ~ In x d -> stands given gs d x.
Proof. exact stands_given. Qed.
Goal forall given gs d g, In g gs -> ~ In (gr_to g) d ->
  (forall p, In p (gr_from g) -> stands given gs d p) -> stands given gs d (gr_to g).
Proof. exact stands_ground. Qed.
Goal forall gs x, rests_on gs x x. Proof. exact rests_refl. Qed.
Goal forall gs g p d, In g gs -> In p (gr_from g) -> rests_on gs p d -> rests_on gs (gr_to g) d.
Proof. exact rests_step. Qed.
Goal forall gs (P : nat -> nat -> Prop), (forall x, P x x) ->
  (forall g p d, In g gs -> In p (gr_from g) -> rests_on gs p d -> P p d -> P (gr_to g) d) ->
  forall x y, rests_on gs x y -> P x y.
Proof. exact rests_on_ind. Qed.

(* Утверждения *)
Goal
  forall given gs d d' x, (forall y, In y d -> In y d') ->
    stands given gs d' x -> stands given gs d x.
Proof. exact fewer_doubts_keep_more. Qed.

Goal
  forall given gs d x, In x d -> ~ stands given gs d x.
Proof. exact doubted_does_not_stand. Qed.

Goal
  forall given gs d x, stands given gs d x ->
    In x given \/ exists g, In g gs /\ gr_to g = x /\
      forall p, In p (gr_from g) -> stands given gs d p.
Proof. exact stands_has_a_ground. Qed.

Goal
  forall given gs d (K : nat -> Prop),
    (forall x, In x given -> ~ In x d -> K x) ->
    (forall g, In g gs -> ~ In (gr_to g) d -> (forall p, In p (gr_from g) -> K p) -> K (gr_to g)) ->
    forall x, stands given gs d x -> K x.
Proof. exact stands_is_least. Qed.

Goal
  forall given gs d n x, In x (standing given gs d n) -> stands given gs d x.
Proof. exact round_is_sound. Qed.

Goal
  forall given gs d n x, In x (standing given gs d n) -> In x (standing given gs d (S n)).
Proof. exact rounds_only_add. Qed.

Goal
  forall given gs d x, stands given gs d x -> In x (standing given gs d (length gs)).
Proof. exact rounds_suffice. Qed.

Goal
  forall given gs d x, stands given gs d x <-> In x (standing given gs d (length gs)).
Proof. exact stands_decided. Qed.

Goal
  forall given gs d x, stands given gs d x \/ ~ stands given gs d x.
Proof. exact stands_or_not. Qed.

Goal
  forall given gs d x, ~ stands given gs d x <->
    In x d \/ (~ In x given /\ forall g, In g gs -> gr_to g = x ->
      exists p, In p (gr_from g) /\ ~ stands given gs d p).
Proof. exact falls_exactly_without_grounds. Qed.

Goal
  forall given gs d x, revised given gs d x -> exists y, In y d /\ rests_on gs x y.
Proof. exact revised_rests_on_a_doubted. Qed.

Goal
  forall given gs d x, stands given gs [] x ->
    (forall y, In y d -> ~ rests_on gs x y) -> stands given gs d x.
Proof. exact independent_stays. Qed.

Goal
  forall given gs d g, In g gs -> ~ In (gr_to g) d ->
    (forall p, In p (gr_from g) -> stands given gs [] p) ->
    (forall p y, In p (gr_from g) -> In y d -> ~ rests_on gs p y) ->
    stands given gs d (gr_to g).
Proof. exact another_ground_keeps. Qed.

Goal
  forall given gs,
    (forall g h, In g gs -> In h gs -> gr_to g = gr_to h -> g = h) ->
    (forall g, In g gs -> ~ In (gr_to g) given) ->
    forall d x y, In y d -> rests_on gs x y -> ~ stands given gs d x.
Proof. exact single_ground_falls. Qed.

Goal
  forall last tk, grounds_earlier last tk ->
    forall k, k <= last -> stands [] (table_grounds last tk) [] k.
Proof. exact table_stage_stands. Qed.

Goal
  forall last tk, grounds_earlier last tk -> forall j k, k <= last ->
    (stands [] (table_grounds last tk) [j] k <-> ~ rests_on (table_grounds last tk) k j).
Proof. exact table_return_keeps_exactly. Qed.

Goal
  forall last tk, grounds_earlier last tk ->
    forall j k, revised [] (table_grounds last tk) [j] k -> j <= k.
Proof. exact tail_return_misses_nothing. Qed.

Goal
  forall j k, 1 <= j <= 7 -> k <= 7 ->
    (stands [] (table_grounds 7 takes) [j] k <-> k < j).
Proof. exact pass_return_to_a_domain. Qed.

Goal
  forall k, k <= 7 ->
    (stands [] (table_grounds 7 takes) [0] k <-> 1 <= k <= 4).
Proof. exact pass_return_to_the_foundation. Qed.

Goal
  forall (Rec : Type) (s : PassState Rec) n, ps_recs Rec (go_back Rec s 0 n) = [].
Proof. exact go_back_to_the_foundation_keeps_nothing. Qed.

Goal
  stands [0; 1; 2] two_paths [0] 3 /\ stands [0; 1; 2] two_paths [0] 4.
Proof. exact second_path_keeps. Qed.

Goal
  stands [0; 1; 2] two_paths [0] 3 /\ stands [0; 1; 2] two_paths [2] 3 /\
    ~ stands [0; 1; 2] two_paths [0; 2] 3 /\ ~ stands [0; 1; 2] two_paths [0; 2] 4.
Proof. exact two_doubts_together. Qed.

Goal
  rests_on two_paths 3 0 /\ stands [0; 1; 2] two_paths [0] 3.
Proof. exact resting_is_not_falling. Qed.

Goal
  stands [0; 1] copied_path [] 3 /\ ~ stands [0; 1] copied_path [0] 3.
Proof. exact a_copy_restores_nothing. Qed.

Goal
  ~ stands [] circle [] 0 /\ ~ stands [] circle [] 1.
Proof. exact a_circle_grounds_nothing. Qed.

(* Цена: 25 раз «Closed under the global context» *)
Print Assumptions fewer_doubts_keep_more.
Print Assumptions doubted_does_not_stand.
Print Assumptions stands_has_a_ground.
Print Assumptions stands_is_least.
Print Assumptions round_is_sound.
Print Assumptions rounds_only_add.
Print Assumptions rounds_suffice.
Print Assumptions stands_decided.
Print Assumptions stands_or_not.
Print Assumptions falls_exactly_without_grounds.
Print Assumptions revised_rests_on_a_doubted.
Print Assumptions independent_stays.
Print Assumptions another_ground_keeps.
Print Assumptions single_ground_falls.
Print Assumptions table_stage_stands.
Print Assumptions table_return_keeps_exactly.
Print Assumptions tail_return_misses_nothing.
Print Assumptions pass_return_to_a_domain.
Print Assumptions pass_return_to_the_foundation.
Print Assumptions go_back_to_the_foundation_keeps_nothing.
Print Assumptions second_path_keeps.
Print Assumptions two_doubts_together.
Print Assumptions resting_is_not_falling.
Print Assumptions a_copy_restores_nothing.
Print Assumptions a_circle_grounds_nothing.
