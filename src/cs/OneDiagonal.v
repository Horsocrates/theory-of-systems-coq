(** * OneDiagonal.v — One lemma about a table, and the diagonal results as its cases

    Elements: the entries of a table t a b
    Roles:    row and column: the same object stands in both parts
    Rules:    the twist f that moves every entry; for statements it is negation

    negated_diagonal_is_not_a_row -- the lemma.  Its cases: Lawvere, Cantor (up to pointwise
    equality), Russell (with separation -- no set of all sets), halting for the programs of
    WhileLanguage, Tarski for a language that can deny its own formulas.

    STATUS: 10 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: December 2026
*)

From Stdlib Require Import Bool.
From ToS Require Import cs.HaltingRoleLimit cs.LawvereFixedPoint cs.WhileLanguage.

(* A table t: the row a, the column b, the entry t a b.  The twisted diagonal a |-> f (t a a)
   is not a row as soon as f moves every entry. *)
Lemma twisted_diagonal_is_not_a_row : forall (A B : Type) (t : A -> A -> B) (f : B -> B),
  (forall b, f b <> b) -> ~ exists a0, forall a, t a0 a = f (t a a).
Proof. intros A B t f Hf [a0 H]. exact (Hf _ (eq_sym (H a0))). Qed.

(* the same for a relation: the entry is a statement, the twist is negation *)
Lemma negated_diagonal_is_not_a_row : forall (A : Type) (R : A -> A -> Prop),
  ~ exists a0, forall a, R a0 a <-> ~ R a a.
Proof. intros A R [a0 H]. destruct (H a0) as [H1 H2]. assert (K : ~ R a0 a0) by tauto. tauto. Qed.

(* FACE 1.  Lawvere: if some f moves every entry, not every function is a row *)
Theorem lawvere_from_the_table : forall (A B : Type) (phi : A -> (A -> B)) (f : B -> B),
  (forall b, f b <> b) -> ~ (forall g : A -> B, exists a, forall x, phi a x = g x).
Proof.
  intros A B phi f Hf Hs. apply (twisted_diagonal_is_not_a_row A B phi f Hf).
  exact (Hs (fun a => f (phi a a))).
Qed.

(* FACE 2.  Cantor: no list of all boolean predicates, even up to pointwise equality *)
Theorem cantor_from_the_table : forall (A : Type) (g : A -> (A -> bool)),
  exists d : A -> bool, forall a, ~ (forall x, g a x = d x).
Proof.
  intros A g. exists (fun a => negb (g a a)). intros a H.
  apply (twisted_diagonal_is_not_a_row A bool g negb).
  - intros []; discriminate.
  - exists a. exact H.
Qed.

(* FACE 3.  Russell: no set of all sets that are not members of themselves;
   with separation -- no set of all sets *)
Theorem russell_from_the_table : forall (A : Type) (mem : A -> A -> Prop),
  ~ exists R, forall x, mem x R <-> ~ mem x x.
Proof. intros A mem. exact (negated_diagonal_is_not_a_row A (fun a b => mem b a)). Qed.

Corollary no_set_of_all_sets : forall (A : Type) (mem : A -> A -> Prop),
  (forall u, exists R, forall x, mem x R <-> mem x u /\ ~ mem x x) ->
  ~ exists U, forall x, mem x U.
Proof.
  intros A mem Hsep [U HU]. apply (russell_from_the_table A mem).
  destruct (Hsep U) as [R HR]. exists R. intro x. rewrite (HR x). pose proof (HU x). tauto.
Qed.

(* FACE 4.  Halting: the row p of the table is "p halts on the code of q".  From a program
   that decides halting one builds the program whose row is the negated diagonal. *)
Lemma halting_row : forall r, decides_halting r ->
  forall q, Halts (diag r) (code q) <-> ~ Halts q (code q).
Proof.
  intros r Hr q. split.
  - intros [y Hy] Hh. unfold diag in Hy.
    apply seq_inv in Hy. destruct Hy as [u [Hu Hy]].
    apply fork_inv in Hu. destruct Hu as [a [b [-> [Ha Hb]]]].
    apply id_inv in Ha. apply id_inv in Hb. subst a b.
    apply seq_inv in Hy. destruct Hy as [v [Hv Hy]].
    destruct (Hr q (code q)) as [[He _] | [_ Hn]]; [| contradiction].
    assert (E : v = tt_) by (eapply exec_det; [exact Hv | exact He]). subst v.
    apply (loop_diverges tt_); [discriminate | exists y; exact Hy].
  - intro Hn. destruct (Hr q (code q)) as [[_ Hy] | [He _]]; [contradiction |].
    exists ff_. unfold diag.
    eapply ex_seq; [apply ex_fork; apply ex_id |].
    eapply ex_seq; [exact He |]. apply ex_stop. reflexivity.
Qed.

Theorem halting_from_the_table : ~ exists r, decides_halting r.
Proof.
  intros [r Hr]. apply (negated_diagonal_is_not_a_row prog (fun p q => Halts p (code q))).
  exists (diag r). exact (halting_row r Hr).
Qed.

(* FACE 5.  Tarski.  Form -- the formulas with one free place; app F a -- "F holds of the name
   of a"; name S -- the name of the sentence S; tv -- truth.  The language can deny a formula
   about the sentence a(a). *)
Section Tarski.
  Variables (Form Sent : Type) (app : Form -> Form -> Sent) (name : Sent -> Form) (tv : Sent -> Prop).
  Hypothesis denies : forall F, exists D, forall a, tv (app D a) <-> ~ tv (app F (name (app a a))).

  Theorem tarski_from_the_table : ~ exists F, forall S, tv (app F (name S)) <-> tv S.
  Proof.
    intros [F HF]. destruct (denies F) as [D HD].
    apply (negated_diagonal_is_not_a_row Form (fun a b => tv (app a b))).
    exists D. intro a. rewrite (HD a), (HF (app a a)). tauto.
  Qed.
End Tarski.

(* the hypothesis of the section holds somewhere: a language with two constant formulas *)
Example tarski_hypothesis_is_satisfiable :
  exists (Form Sent : Type) (app : Form -> Form -> Sent) (name : Sent -> Form) (tv : Sent -> Prop),
    forall F, exists D, forall a, tv (app D a) <-> ~ tv (app F (name (app a a))).
Proof.
  exists bool, bool, (fun F _ => F), (fun s => s), (fun s => s = true).
  intros [|]; [exists false | exists true]; intro a; split; congruence.
Qed.
