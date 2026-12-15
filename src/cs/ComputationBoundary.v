(** * ComputationBoundary.v — Computation as the boundary of finitization, without premises

    Elements: runs with a budget; programs; integer matrices
    Roles:    criterion (a terminating procedure) and the question it answers
    Rules:    a budget makes a run finite; the negated diagonal is not a row

    computation_boundary joins both sides in one statement: what a terminating criterion draws, and what no
    program of WhileLanguage decides.  ComputationModel.v keeps the general arena, where the faces of the
    diagonal stand under the premise of a self-negating witness; here the witness is built.

    STATUS: 2 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Bool.
From ToS Require Import cs.BoundaryDecidability cs.WhileLanguage cs.WhileComplexity cs.OneDiagonal
                        foundation.RationalSpectrumDecidable.

(* a run of a program on an input, with a budget of steps *)
Definition bounded_run (r : prog * data * nat) : Prop := halts_by (snd r) (fst (fst r)) (snd (fst r)).

Theorem bounded_run_element_drawn : ElementDrawn bounded_run.
Proof.
  exists (fun r => halts_by_dec (snd r) (fst (fst r)) (snd (fst r))).
  intros [[p x] n]. apply halts_by_decided.
Qed.

(* COMPUTATION AS THE BOUNDARY OF FINITIZATION, with no premise left *)
Theorem computation_boundary :
  (* the side that is drawn by a terminating criterion *)
  (ElementDrawn bounded_run /\ ElementDrawn rational_eigenvalue)
  /\
  (* lifting the budget is the union of all budgets ... *)
  (forall p x, Halts p x <-> exists n, halts_by n p x)
  /\
  (* ... and no program of the language draws what lies beyond *)
  ((~ exists r, decides_halting r)
   /\ (forall P : prog -> Prop, (forall p q, same p q -> (P p <-> P q)) ->
         (exists p, P p) -> (exists p, ~ P p) -> ~ exists r, decides r P)
   /\ (~ exists r, decides_complex r))
  /\
  (* the root: the negated diagonal of a table is not its row *)
  (forall (A : Type) (R : A -> A -> Prop), ~ exists a0, forall a, R a0 a <-> ~ R a a).
Proof.
  split; [split; [exact bounded_run_element_drawn | exact rational_spectrum_element_drawn] |].
  split; [exact halts_iff_by |].
  split; [| exact negated_diagonal_is_not_a_row].
  split; [exact no_program_decides_halting |].
  split; [exact no_program_decides_semantics | exact no_program_decides_complexity].
Qed.
