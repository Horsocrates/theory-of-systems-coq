(** * PremiseCheck.v — Which premises "for every function" can hold, as ToS System
       Elements: boundaries on a domain (Side : Dom -> Prop); lambda-terms; programs of the
                 language of cs/WhileLanguage.v
       Roles:    decider as a function (Dom -> bool); decider as a program of the language
       Rules:    the axioms of the project give every boundary a deciding FUNCTION, therefore a
                 premise "for every function dec there is a d that contradicts it" fails
       Status:   theorems with such a premise are implications whose premise fails once the two
                 axioms are taken; the theorems about deciding PROGRAMS have no such premise
       STATUS: 11 Qed, 0 Admitted, 0 axioms (the axioms enter section 1 as hypotheses)
       Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import PeanoNat Lia.
From ToS Require Import cs.BoundaryDecidability.
From ToS Require Import cs.LambdaGrounding.
From ToS Require Import cs.SemanticRecursion.
From ToS Require Import cs.WhileLanguage.
From ToS Require Import cs.WhileComplexity.

(* ================================================================== *)
(** ** 1. What the two axioms of the project do to a boundary           *)
(* ================================================================== *)

(** Every proposition is decided by data. *)
Definition decided_by_data : Prop := exists f : Prop -> bool, forall P, f P = true <-> P.

(** The excluded middle together with "a proof of existence gives a witness". *)
Theorem two_axioms_decide :
  (forall P : Prop, P \/ ~ P) ->
  (forall (A : Type) (P : A -> Prop), (exists x, P x) -> {x : A | P x}) ->
  decided_by_data.
Proof.
  intros EM W.
  assert (H : forall P : Prop, {b : bool | b = true <-> P}).
  { intro P. apply W. destruct (EM P) as [HP | HP].
    - exists true. split; auto.
    - exists false. split; [discriminate | contradiction]. }
  exists (fun P => proj1_sig (H P)). intro P. exact (proj2_sig (H P)).
Qed.

(** Then every boundary is drawn by a function ... *)
Theorem every_boundary_drawn : decided_by_data ->
  forall (Dom : Type) (Side : Dom -> Prop), ElementDrawn Side.
Proof. intros [f Hf] Dom Side. exists (fun x => f (Side x)). intro x. apply Hf. Qed.

(** ... and no boundary contradicts every function. *)
Theorem self_negation_fails : decided_by_data ->
  forall (Dom : Type) (Side : Dom -> Prop),
    ~ (forall dec : Dom -> bool, exists d, Side d <-> dec d = false).
Proof.
  intros H Dom Side Hs. exact (diagonal_defeats_decider Dom Side Hs (every_boundary_drawn H Dom Side)).
Qed.

(* ================================================================== *)
(** ** 2. A fixed point of every function on lambda-terms               *)
(* ================================================================== *)

Lemma reduces_from_id : forall t, reduces id_term t -> t = id_term.
Proof. intros t H. inversion H; subst; [reflexivity | discriminate]. Qed.

Lemma reduces_from_Omega : forall a t, reduces a t -> a = Omega -> t = Omega.
Proof.
  induction 1 as [t | a b c Hs Hr IH]; intro E; [exact E |].
  apply IH. subst a. rewrite step_Omega in Hs. injection Hs. auto.
Qed.

(** One term does not reduce both to the identity and to Omega. *)
Lemma not_both : forall e t, reduces e t -> t = id_term -> reduces e Omega -> False.
Proof.
  induction 1 as [t | a b c Hs Hr IH]; intros E HO.
  - subst t. assert (H := reduces_from_id _ HO). discriminate H.
  - inversion HO as [t | a' b' c' Hs' Hr']; subst.
    + assert (H := reduces_from_Omega _ _ (red_step _ _ _ Hs Hr) eq_refl). discriminate H.
    + rewrite Hs in Hs'. injection Hs' as <-. exact (IH eq_refl Hr').
Qed.

(** The premise "every function f on terms has an e that reduces to f e" fails; the theorem
    [recursion_grounded] is about the functions given by a term. *)
Theorem full_semantic_recursion_fails : decided_by_data ->
  ~ (forall f : Term -> Term, exists e, reduces e (f e)).
Proof.
  intros [g Hg] H.
  destruct (H (fun e => if g (reduces e id_term) then Omega else id_term)) as [e He].
  destruct (g (reduces e id_term)) eqn:E.
  - exact (not_both e id_term (proj1 (Hg _) E) eq_refl He).
  - apply (proj2 (Hg _)) in He. rewrite E in He. discriminate He.
Qed.

(* ================================================================== *)
(** ** 3. The growing count of steps, decided by a program              *)
(* ================================================================== *)

(** How many of the budgets below n are too small for p on x. *)
Fixpoint waiting (p : prog) (x : data) (n : nat) : nat :=
  match n with
  | O => 0
  | S k => waiting p x k + (if halts_by_dec k p x then 0 else 1)
  end.

Definition waits_without_bound (p : prog) (x : data) : Prop :=
  forall B, exists n, B < waiting p x n.

Lemma halts_by_mono : forall m n p x, m <= n -> halts_by m p x -> halts_by n p x.
Proof. intros m n p x H [y [t [Ht Hr]]]. exists y, t. split; [lia | exact Hr]. Qed.

Theorem waits_iff_never_halts : forall p x, waits_without_bound p x <-> ~ Halts p x.
Proof.
  intros p x. split.
  - intros HW HH. apply halts_iff_by in HH. destruct HH as [N HN].
    assert (H : forall n, waiting p x n <= N).
    { intro n. destruct (Nat.le_gt_cases n N) as [Hle | Hgt].
      - apply Nat.le_trans with n; [| exact Hle].
        clear. induction n as [| n IH]; cbn [waiting]; [lia |]. destruct (halts_by_dec n p x); lia.
      - induction Hgt as [| n Hn IH]; cbn [waiting].
        + assert (HE : halts_by_dec N p x = true) by (apply halts_by_decided; exact HN).
          rewrite HE. clear. assert (H : forall m, waiting p x m <= m)
            by (induction m as [| m IHm]; cbn [waiting]; [lia |]; destruct (halts_by_dec m p x); lia).
          specialize (H N). lia.
        + assert (HE : halts_by_dec n p x = true)
            by (apply halts_by_decided; apply (halts_by_mono N); [lia | exact HN]).
          rewrite HE. lia. }
    destruct (HW N) as [n Hn]. specialize (H n). lia.
  - intros HN B. exists (S B).
    assert (H : forall n, waiting p x n = n).
    { induction n as [| n IH]; cbn [waiting]; [reflexivity |].
      destruct (halts_by_dec n p x) eqn:E; [| lia].
      exfalso. apply HN. apply halts_iff_by. exists n. apply halts_by_decided. exact E. }
    rewrite H. lia.
Qed.

(** No program of the language decides whether the count grows without bound. *)
Theorem no_program_decides_growth :
  ~ exists r, forall p x, (exec r (N (code p) x) tt_ /\ waits_without_bound p x)
                       \/ (exec r (N (code p) x) ff_ /\ ~ waits_without_bound p x).
Proof.
  intros [r Hr]. apply no_program_decides_halting_weakly. exists (Seq r Not). intros p x.
  destruct (Hr p x) as [[He Hw] | [He Hw]].
  - right. split; [apply (ex_seq _ _ _ _ _ He not_tt) | apply waits_iff_never_halts; exact Hw].
  - left. split; [apply (ex_seq _ _ _ _ _ He not_ff) |].
    intro HN. apply Hw. apply waits_iff_never_halts. exact HN.
Qed.

Theorem premise_check_capstone :
  (decided_by_data -> forall (Dom : Type) (Side : Dom -> Prop),
     ~ (forall dec : Dom -> bool, exists d, Side d <-> dec d = false)) /\
  (decided_by_data -> ~ (forall f : Term -> Term, exists e, reduces e (f e))) /\
  (~ exists r, forall p x, (exec r (N (code p) x) tt_ /\ waits_without_bound p x)
                        \/ (exec r (N (code p) x) ff_ /\ ~ waits_without_bound p x)).
Proof.
  split; [exact self_negation_fails |]. split; [exact full_semantic_recursion_fails |].
  exact no_program_decides_growth.
Qed.

Print Assumptions premise_check_capstone.
Print Assumptions two_axioms_decide.
