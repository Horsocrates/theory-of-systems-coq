(* C2. Каркас StageProcess.v: определения. Имена и тела не менять — с ними сверяется Priemka.v. *)
From Stdlib Require Import List Arith Lia Bool Relations.
Import ListNotations.
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import foundation.ReasoningConstitution.

Section StageTable.
  Variable last : nat.                                 (* the last stage; the table has rows 0..last *)
  Variable tk : nat -> list nat.                       (* what a stage takes *)
  Variable ret : nat -> list nat.                      (* where a record of a stage may send the work back *)
  Variable Rec : Type.
  Variable B : Budgets.
  Variable rule : nat -> list (nat * option Rec) -> Rec -> Verdict.

  (** The conditions on the table: premises of theorems, only where needed. *)
  Definition grounds_earlier : Prop := forall k j, k <= last -> In j (tk k) -> j < k.
  Definition returns_go_earlier : Prop := forall k j, k <= last -> In j (ret k) -> j < k.
  Definition returns_stay_inside : Prop := forall k j, k <= last -> In j (ret k) -> j <= last.

  Definition stage_view (recs : list Rec) (k : nat) : list (nat * option Rec) :=
    map (fun j => (j, nth_error recs j)) (tk k).

  Definition stage_return_allowed (k to : nat) (why : list nat) : bool :=
    existsb (Nat.eqb to) (ret k) && nonempty why.

  Definition stage_accept (s : PassState Rec) (r : Rec) : PassState Rec :=
    mkPass Rec (S (ps_at Rec s)) (ps_recs Rec s ++ [r]) 0 (ps_returns Rec s)
      (ps_ledger Rec s ++ [(ps_at Rec s, r)])
      (if ps_at Rec s =? last then PassClosed else PassOpen).

  Definition stage_judge (s : PassState Rec) (r : Rec) : PassState Rec :=
    match rule (ps_at Rec s) (stage_view (ps_recs Rec s) (ps_at Rec s)) r with
    | VBlock => spend_round Rec B s
    | VAccept => stage_accept s r
    | VReturn to why =>
        if stage_return_allowed (ps_at Rec s) to why
        then if ps_returns Rec s <? returns_per_pass B
             then go_back Rec s to (S (ps_returns Rec s))
             else set_status Rec s (PassStopped (ReturnsExhausted (ps_at Rec s) to))
        else spend_round Rec B s
    end.

  Definition stage_step (s : PassState Rec) (e : PassEvent Rec) : PassState Rec :=
    match e with
    | ERecord _ r over =>
        match ps_status Rec s with
        | PassOpen => after_budget Rec (stage_judge s r) over
        | _ => s
        end
    | EOperator _ to why =>
        if operator_may Rec s to && nonempty why
        then go_back Rec s to (ps_returns Rec s) else s
    end.

  Definition stage_run (s : PassState Rec) (es : list (PassEvent Rec)) : PassState Rec :=
    fold_left stage_step es s.

  Definition stage_work_left (s : PassState Rec) : nat :=
    (returns_per_pass B - ps_returns Rec s) * ((last + 2) * S (rounds_per_step B))
    + (S last - ps_at Rec s) * S (rounds_per_step B)
    + (rounds_per_step B - ps_round Rec s).

  Definition StageInv (s : PassState Rec) : Prop :=
    length (ps_recs Rec s) = ps_at Rec s /\
    (ps_status Rec s = PassOpen -> ps_at Rec s <= last) /\
    (ps_status Rec s = PassClosed -> ps_at Rec s = S last) /\
    (forall w, ps_status Rec s = PassStopped w ->
       stop_step w = ps_at Rec s /\ ps_at Rec s <= last) /\
    (forall j r, nth_error (ps_recs Rec s) j = Some r ->
       rule j (stage_view (ps_recs Rec s) j) r = VAccept) /\
    (forall j r, nth_error (ps_recs Rec s) j = Some r -> In (j, r) (ps_ledger Rec s)) /\
    ps_returns Rec s <= returns_per_pass B.
End StageTable.

(** The table of the audit: 0 read, 1 compare, 2 hand over, 3 accept. *)
Definition audit_takes (k : nat) : list nat :=
  match k with 1 => [0] | 2 => [0; 1] | 3 => [0; 1; 2] | _ => [] end.
Definition audit_returns (k : nat) : list nat :=
  match k with 3 => [0; 1; 2] | _ => [] end.
(** An example rule: at acceptance [false] sends the work back to the comparison. *)
Definition audit_rule (k : nat) (_ : list (nat * option bool)) (r : bool) : Verdict :=
  match k, r with 3, false => VReturn 1 [0] | _, _ => VAccept end.
