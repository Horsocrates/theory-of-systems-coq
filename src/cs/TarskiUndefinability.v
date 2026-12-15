(** * TarskiUndefinability.v — the LIMIT face: truth is not internally definable (Tarski) = Lawvere
      The deepest REACH of the one diagonal: the foundations of logic.  Tarski's undefinability of
      truth (1936) — no formal system with negation and self-reference can define its own truth
      predicate — is the SAME Lawvere diagonal, now at the level of sentences.  The Liar sentence G
      ("I am not true") is the diagonal witness; it forces tv G <-> ~ tv G.

      Chain (0 axioms):  LAWVERE → RECURSION → DIAGONAL LEMMA → TARSKI.
      The diagonal lemma (every sentence-transformer THAT THE LANGUAGE EXPRESSES has a
      truth-fixed-point) is Lawvere's argument: the code of "apply f to the self-application"
      is applied to itself.

      CORRECTED 2026-12-15 (audit, Part XV).  Until then the diagonal lemma was assumed for ALL
      functions Sent -> Sent.  Negation is one of them, so the hypothesis contradicted negation by
      itself, before any truth predicate (unrestricted_diagonal_contradicts_negation), and both
      theorems were empty.  Now the lemma is about the expressible transformers, and a language
      that satisfies all the hypotheses is exhibited (tarski_premises_are_satisfiable).

    ★★ HONEST SCOPE.  This is TARSKI's undefinability of TRUTH — the diagonal-lemma SIBLING of
    Gödel's first incompleteness, NOT a metamathematical incompleteness theorem about arithmetic
    (no arithmetisation of provability).  It says truth is a ROLE-LIMIT: "the truth of the whole" is
    not an internal Element-predicate of the system about itself.  This respects the project's
    deliberate avoidance of Gödel — it is about undefinability (a clean diagonal), not incompleteness.
    The Liar G is exactly Roles.v §XII's circular status (s = negb s) and the Liar of
    Architecture_of_Reasoning/ParadoxDissolution.v — now shown to BE the Lawvere diagonal.

    Honest level: Tarski 1936 is classical; the contribution is the unification
    (Tarski = Lawvere = recursion = the Liar), 0 axioms, machine-checked.

    Elements: sentences Sent; the truth value tv; negation neg; self-application app
    Roles:    an internal truth predicate Tr (the system's mirror-role of itself); the diagonal G
              (the Liar) = a witness-role of the limit; tv = a status-role of a sentence
    Rules:    the diagonal lemma (= Kleene recursion on sentences = Lawvere) gives self-reference;
              neg + Tr-adequacy force tv G <-> ~ tv G

    ============ E/R/R разбор ============
      Rules (L5): диагональная лемма (= рекурсия Клини на предложениях = Ловер) даёт само-ссылку;
                  neg + адекватность Tr → tv G <-> ~ tv G.
      Roles (L4): «внутренний предикат истины» Tr (роль-зеркало системы о себе); Лжец G —
                  роль-свидетель предела; tv = роль-статус предложения.
      Elements  : предложения Sent; истинностное значение tv; отрицание neg; само-применение app.
    ДИАГНОСТИКА (P4): самая глубокая грань-ПРЕДЕЛ — истина целого НЕ определима ВНУТРИ системы
      (Тарский), это role-limit; Лжец G = диагональный свидетель = Ловер при f=neg.  Та же диагональ,
      что Кантор/halting/Райс, у основания логики.  Честно: undefinability истины (чистая диагональ),
      НЕ неполнота арифметики — уважает анти-Гёделеву позицию проекта.  Вклад — унификация
      (Тарский = Ловер = рекурсия = Лжец из Roles §XII), 0 аксиом.

    STATUS: 6 Qed, 0 Admitted, 0 axioms
    Author: Horsocrates | Date: June 2026
*)

From Stdlib Require Import Setoid.

(** A proposition equivalent to its own negation is absurd (constructive — the Liar core). *)
Lemma iff_not_self_absurd : forall P : Prop, (P <-> ~ P) -> False.
Proof.
  intros P [H1 H2]. assert (np : ~ P) by (intro p; exact (H1 p p)).
  exact (np (H2 np)).
Qed.

Section Tarski.

  Variable Sent : Type.
  Variable tv  : Sent -> Prop.        (* the (external) truth of a sentence *)
  Variable neg : Sent -> Sent.        (* negation *)
  Hypothesis neg_ok : forall S, tv (neg S) <-> ~ tv S.

  (** Why the diagonal lemma has to be restricted: for ALL functions it contradicts negation. *)
  Lemma unrestricted_diagonal_contradicts_negation :
    ~ (forall f : Sent -> Sent, exists G, tv G <-> tv (f G)).
  Proof.
    intro diag. destruct (diag neg) as [G HG].
    apply (iff_not_self_absurd (tv G)). rewrite HG at 1. apply neg_ok.
  Qed.

  Variable expressed : (Sent -> Sent) -> Prop.   (* the transformers that the language expresses *)

  (** ★ TARSKI: a language that expresses the negation of what it expresses, and has the diagonal
      lemma for what it expresses, does not express its own truth predicate.
      The Liar G := "neg (Tr G)" forces tv G <-> ~ tv G. *)
  Theorem tarski_no_truth_predicate :
    (forall f, expressed f -> exists G, tv G <-> tv (f G)) ->
    (forall f, expressed f -> expressed (fun S => neg (f S))) ->
    ~ exists Tr : Sent -> Sent, expressed Tr /\ forall S, tv (Tr S) <-> tv S.
  Proof.
    intros diag expressed_neg [Tr [HTr Hadq]].
    destruct (diag _ (expressed_neg Tr HTr)) as [G HG]. cbv beta in HG.
    apply (iff_not_self_absurd (tv G)).
    rewrite HG at 1. rewrite (neg_ok (Tr G)), (Hadq G). reflexivity.
  Qed.

End Tarski.

(** The diagonal lemma is Lawvere's argument for the expressible transformers: if the language can
    apply a sentence to itself inside f, the code of x |-> f (app x x) applied to itself is a fixed
    point of f. *)
Lemma diagonal_lemma_from_self_application :
  forall (Sent : Type) (app : Sent -> (Sent -> Sent)) (f : Sent -> Sent),
    (exists c, forall x, app c x = f (app x x)) -> exists e, f e = e.
Proof.
  intros Sent app f [c Hc]. exists (app c c). symmetry. apply Hc.
Qed.

(** ★ THE CHAIN: LAWVERE'S ARGUMENT → DIAGONAL LEMMA → TARSKI.  A transformer is expressed when some
    sentence names it through app.  A language that can apply a sentence to itself and can negate
    what it expresses does not express its own truth. *)
Theorem tarski_from_lawvere :
  forall (Sent : Type) (tv : Sent -> Prop) (neg : Sent -> Sent)
         (app : Sent -> (Sent -> Sent)),
    let expressed := fun f : Sent -> Sent => exists c, forall x, app c x = f x in
    (forall f, expressed f -> expressed (fun x => f (app x x))) ->
    (forall f, expressed f -> expressed (fun x => neg (f x))) ->
    (forall S, tv (neg S) <-> ~ tv S) ->
    ~ exists Tr : Sent -> Sent, expressed Tr /\ forall S, tv (Tr S) <-> tv S.
Proof.
  intros Sent tv neg app expressed Hself Hneg neg_ok.
  apply (tarski_no_truth_predicate Sent tv neg neg_ok expressed); [| exact Hneg].
  intros f Hf.
  destruct (diagonal_lemma_from_self_application Sent app f (Hself f Hf)) as [e He].
  exists e. rewrite He. reflexivity.
Qed.

(** The hypotheses of tarski_from_lawvere are met by a language: two sentences, "true" and "false",
    where every sentence names a constant transformer. *)
Example tarski_premises_are_satisfiable :
  exists (Sent : Type) (tv : Sent -> Prop) (neg : Sent -> Sent) (app : Sent -> (Sent -> Sent)),
    let expressed := fun f : Sent -> Sent => exists c, forall x, app c x = f x in
    (forall f, expressed f -> expressed (fun x => f (app x x))) /\
    (forall f, expressed f -> expressed (fun x => neg (f x))) /\
    (forall S, tv (neg S) <-> ~ tv S) /\ (exists f, expressed f).
Proof.
  exists bool, (fun b => b = true), negb, (fun c _ => c). cbv zeta.
  split; [intros f [c Hc]; exists c; intro x; apply Hc |].
  split; [intros f [c Hc]; exists (negb c); intro x; rewrite <- (Hc x); reflexivity |].
  split; [intros []; simpl; split; congruence | exists (fun _ => true), true; reflexivity].
Qed.

(** So Cantor (set), halting & Rice (computation), and Tarski (truth) are ONE Lawvere diagonal;
    the Liar G here is Roles.v §XII's s = negb s.  The negative limits of self-reference across
    sets, programs and logic share the single root cs/LawvereFixedPoint.lawvere_fixed_point. *)

Print Assumptions tarski_no_truth_predicate.
Print Assumptions tarski_from_lawvere.
