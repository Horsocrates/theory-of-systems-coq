---
title: "Chapter 5. Type Safety as Fuel Finitization"
lang: en
translationOf: "math/Том Математика/15 Вычисления и граница финитизации/05 Типобезопасность как fuel-финитизация.md"
sourceBlob: 1e65b4e87a323deee666e4ef3294185372670d7d
translated: 2026-12-16
status: draft
---

## One More Face of Finitization

After the discriminant (15.4) comes one more *positive*, decidable instrument of the same boundary: *typed evaluation*. Without types the chain of reductions may be infinite, and the question “will it break off?” is, in general form, a role-limit (15.3). Our system takes it from two sides. *Fuel* cuts the run of *every* program down to a finite depth (P4). A *type* gives more: for a well-typed program the chain *breaks off by itself*, and at its end stands a value or an explicitly singled-out benign stuck state. In short:

> **fuel makes every run finite; a type makes the program itself finite.**

The type-safety result itself (preservation ${}+{}$ progress) is standard; our angle is to read fuel as P4 finitization, and the whole chapter as the *positive mirror* of the discriminant.

## Expressions, Types, Step

The language is given by three things. *Expressions* are inductive terms (constants, pairs, $\lambda$, application, system constructions). *Types* are the role that an expression is *permitted* to play (the typing judgment $\Gamma\vdash e : T$). The *step* is the small-step reduction relation $e \to e'$: it is precisely the ORDER of steps (L5) that turns a term into a *computation*, and its iteration into a chain $e \to e_1 \to
e_2 \to …$[^1]

In E/R/R terms this is again the familiar triad: expressions are *elements*, the step is a *rule* (L5), the type is a *role* (L4). The question of the chapter is when a run by the rule is safe and how to make it finite.

## Type Preservation and Progress

Type safety stands on two halves. *Preservation* (subject reduction): the type is not lost in a step—if $\Gamma\vdash e:T$ and $e\to e'$, then $\Gamma\vdash e':T$. *Progress*: a well-typed closed expression is either already a value or can take a step—it cannot get stuck “unexpectedly” (the only stuck states are *benign*, singled out by a separate predicate). Together:

$$
\text{well typed}
  \quad\Longrightarrow\quad
  \text{the run never hits an unexpected stuck state.}
$$

This is “well-typed programs don’t get stuck,” by machine.[^2]

## Fuel Finitizes Reduction

Preservation and progress speak of *each* step. But the chain of steps can be arbitrarily long—and here **fuel** (`fuel`) comes in. `eval_fuel` $n$ applies the step *at most* $n$ times:

$$
\texttt{eval\_fuel}\;0\;e = e,
  \quad
  \texttt{eval\_fuel}\;(n{+}1)\;e =
    \begin{cases}
      e, & e \text{ has no step},\\
      \texttt{eval\_fuel}\;n (\text{step }e), & \text{otherwise.}
    \end{cases}
$$

This is *the same* P4 unfolding as `run` $n$ for halting (15.1): the infinite chain is a role-limit, and `eval_fuel` $n$ is its finite approximation. And the two halves of §15.5.3 carry over to the run with fuel: the type is preserved along the whole run, and safe evaluation is *sound*—a well-typed program within the budget gives a value or an honest partial result with a progress status, but *never* steps outside the proved type discipline and never gets stuck *unexpectedly*.[^3]

Termination stands here in two forms. A run with fuel is always finite, by construction: at every stage the result is at hand, and it is decided whether it is a value or not yet (`P4_evaluation_terminates`). And a well-typed closed program terminates *by itself*: there is a supply of fuel after which the result no longer changes (`well_typed_terminates`). Without types this is false: the term $(\lambda x.\,x\,x)(\lambda x.\,x\,x)$ steps into itself at every stage—and it has no type.[^4] Halting is not decided by this: the self-application $x\,x$, on which the diagonal (15.3) rests, receives no type, and therefore a language with types is poorer than a language with a loop.

## The Mirror of the Discriminant

Type safety is the same positive move as the discriminant (15.4): *to reduce a role-limit question to a terminating procedure*. The discriminant reduces “is the spectrum rational?” to the perfect-square test; type checking reduces “will the reduction break off?” to a finite analysis of the program text itself. The question “does the program have a type?” is itself also decided by a terminating procedure—for terms with Church annotations (`expr_has_type_iff_ann`) and for $\lambda$-expressions without annotations, through unification (`infer_type_iff`, `typability_decidable`, `curry_typability_element_drawn`). Both criteria are on the *positive* side of the boundary. The analogy is exact with a caveat: the discriminant *decides* the question in both directions, and the type in one: a typed program terminates, while an untyped one may terminate or may not.

It matters what the chapter does *not* claim. The diagonal (15.3) rules out a decider of termination for a language with self-application, and the type system does *not* get around this exclusion—it singles out a class of programs where termination is ensured by construction: fuel makes every run finite (P4), and the type makes every typed program finite. This is the honest sense of “computation is the finitization boundary”: where there is no total answer, there is a *finite procedure with a guarantee*.

## E/R/R Analysis and What the Chapter Has Prepared

**Rules (L5).**  The small step $e\to e'$ constitutes computation; `eval_fuel` $n$ is its P4 unfolding to a finite depth; preservation ${}+{}$ progress is the rule that makes the run safe.

**Roles (L4).**  The *type* is the role an expression is permitted to play; type checking is a role-criterion (a decidable one); “value / benign stuck state / step” are the statuses of progress.

**Elements (L1${}+{}$P4).**  Concrete expressions, runs `eval_fuel` $n$, values. *Not* an element: an infinite completed chain of reductions—a role-limit finitized by fuel.

| **Component** | **What it determines** | **E/R/R category** |
|---|---|---|
| step $e\to e'$; `eval_fuel` $n$; preservation ${}+{}$ progress | the constitution and safety of the run | Rule (L5) |
| type as a role; type checking; progress statuses | roles and the criterion | Role (L4) |
| expressions; runs `eval_fuel` $n$; values | finitely actual bearers | Element (L1${}+{}$P4) |

**P4 diagnostics.**  Fuel is an *explicit* finitization: infinite chain $\to$ finite run; type safety is the guarantee that the finitization is *meaningful* (it will not get stuck; it is not paradoxical). This is the positive side of the boundary: decidable ${}={}$ finitizable.

**What the chapter has prepared.** Typed evaluation has been presented as one more face of the positive side: preservation ${}+{}$ progress ${}+{}$ fuel ${}={}$ a safe finite run; everything is by machine and 0-axiom (the result is standard; our angle is P4 finitization). Next comes Chapter 15.6: *complexity as a price*—when computation is possible and safe, its *cost* remains; and the finale, 15.7, will bring both master structures together: *diagonal $\oplus$ terminating criterion—one finitization boundary*.

---

[^1]: Machine-checked, **0 axioms**: `src/Expressions.v` (the type `Expr`), `src/Typing_Expr.v` (the typing judgment `expr_has_type`), `src/Reduction.v` (the relation `step`, its determinism `step_deterministic`, and `multi_step`).
[^2]: Machine-checked, **0 axioms**: `src/SubjectReduction.subject_reduction` (preservation of the type under a step); `src/Progress.progress` (a value or a step) with `is_benign_stuck` (benign stuck states) and `no_unexpected_stuck`.
[^3]: Machine-checked, **0 axioms**: `src/Reduction.v` (25 `Qed`)—`eval_fuel`, `eval_fuel_terminates`; `SubjectReduction.eval_fuel_preservation` (`src/SubjectReduction.v`, 17 `Qed`); `src/TypeSafety.v` (13 `Qed`)—`type_safety` and `P4_evaluation_terminates` (at every stage of fuel it is decidable whether the result is a value); `safety_implies_no_paradox` in the same file is a *bridging formulation of type preservation* under `eval_fuel` (a separate “no paradox” predicate is not introduced); `src/TypeChecker.v` (26 `Qed`: the basic `typecheck` rejects unannotated $\lambda$-terms by `typecheck_lam_none`, whereas for the Church-annotated terms `ExprAnn` it is `typecheck_ann` that works), `src/Evaluator.v` (20 `Qed`: `safe_eval`, `safe_eval_sound`, `safe_eval_ann`, `verified_pipeline`), and the extraction of the computable pipeline `src/ToS_Lang_Extraction.v` (6 `Qed`).
[^4]: Machine-checked, **0 axioms**: `src/TypedTermination.v` (22 `Qed`)—`well_typed_terminates`, `try_step_complete` (the step function finds every step), `omega_runs_forever`, `omega_has_no_type`, `self_apply_has_no_type`. The two-sided completeness of annotated Church checking, the termination of `safe_eval_ann` (including $\lambda$-abstractions), Robinson’s unification algorithm with a most general unifier, and decidable Curry type inference for the unannotated terms `Expr` are proved in `src/cs/TypeInferenceDecidable.v` (48 `Qed`, **0 axioms**: `expr_has_type_iff_ann`, `safe_eval_ann_terminates_to_finished`, `unify_mgu`, `infer_type_iff`, `check_type_iff`, `typability_decidable`, `curry_typability_element_drawn`).

---

Part: [[15 Computation and the Finitization Boundary|Part XV. Computation and the Finitization Boundary]] · Volume: [[math/index|“Mathematics”]]

Concepts: [[Paradox]]

Navigation: ← [[math/Volume/15 Computation and the Finitization Boundary/04 One Discriminant Reduction Atlas and the Decidable Side|Chapter 4. One Discriminant: The Reduction Atlas and the Decidable Side]] · [[math/Volume/15 Computation and the Finitization Boundary/06 Complexity as the Price of Finitization|Chapter 6. Complexity as the Price of Finitization]] →
