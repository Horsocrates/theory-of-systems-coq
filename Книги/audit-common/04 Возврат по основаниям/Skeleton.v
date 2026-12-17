(* C3. Каркас GroundedReturn.v: определения. Имена и тела не менять — с ними сверяется Priemka.v. *)
From Stdlib Require Import List Arith Lia Bool Relations.
Import ListNotations.
From ToS Require Import foundation.ReasoningConstitution.
From ToS Require Import foundation.StageProcess.

(** One sufficient ground of a unit: the units it rests on, taken together.
    Several grounds with the same [gr_to] are alternatives. *)
Record Ground := mkGround { gr_from : list nat; gr_to : nat }.

Section Grounds.
  Variable given : list nat.        (* units accepted without a ground inside the record *)
  Variable gs : list Ground.        (* the recorded grounds *)

  (** A unit stands while the units of [doubt] are under revision. *)
  Inductive stands (doubt : list nat) : nat -> Prop :=
    | stands_given : forall x, In x given -> ~ In x doubt -> stands doubt x
    | stands_ground : forall g, In g gs -> ~ In (gr_to g) doubt ->
        (forall p, In p (gr_from g) -> stands doubt p) -> stands doubt (gr_to g).

  (** The unit stood before the doubt and does not stand under it. *)
  Definition revised (doubt : list nat) (x : nat) : Prop :=
    stands [] x /\ ~ stands doubt x.

  (** [rests_on x d]: the record leads from [x] down to [d]. *)
  Inductive rests_on : nat -> nat -> Prop :=
    | rests_refl : forall x, rests_on x x
    | rests_step : forall g p d, In g gs -> In p (gr_from g) -> rests_on p d ->
        rests_on (gr_to g) d.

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

(** A stage table read as a record of grounds: each stage rests on all it takes. *)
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
