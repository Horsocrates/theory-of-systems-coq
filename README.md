# Theory of Systems — formalization in Rocq

[![Rocq](https://img.shields.io/badge/Rocq-9.0.1-blue.svg)](https://rocq-prover.org/)
[![Admitted](https://img.shields.io/badge/Admitted-0-brightgreen.svg)]()
[![Axioms](https://img.shields.io/badge/Axioms-2-green.svg)]()
[![License](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> The formal layer of the Theory of Systems: 1,368 files, 25,171 proofs.
> Every proof is checked by Rocq 9.0.1. No `Admitted`. Two axioms.

## What this is

The Theory of Systems is a philosophical framework. It reads every system
through three aspects — Rules, Roles, Elements — and it treats infinity as a
process: a real number is a process of rational approximations, and an
irrational number is a role-limit — the rule is given, no element is selected.

This repository is the formal layer of that framework: definitions and
theorems written in Rocq, each one checked by the compiler.

It is a foundation. It records what is proved, and it names what is still the
horizon.

## What is proved

### Logic and the core

- `src/TheoryOfSystems_Core_ERR.v` — systems with levels. A system is never its
  own element (`P1_no_self_membership`); Russell's set does not form
  (`russell_paradox_blocked`).
- `src/foundation/BinarityVsTotality.v` — the law of excluded middle read as
  two statements. Binarity is a theorem with no axioms
  (`L3_binarity : forall P, ~ ~ (P \/ ~ P)`); totality is the part that uses
  the axiom `classic`.
- `src/Roles.v`, `src/IntensionalIdentity.v`, `src/L5Resolution.v` — roles and
  the well-formedness of a system, identity by constitution, resolution by
  order.

### Numbers as processes

- `src/CauchyReal.v` — `RealProcess := nat -> Q`. This is the definition of a
  real number here. The `Reals` library of Rocq is never imported.
- The calculus chain over these processes: completeness, differentiation, the
  mean value theorem, Riemann integration, the fundamental theorem of calculus,
  Taylor series, uniform convergence, and the Banach fixed point
  (`iterate_is_cauchy` in `src/FixedPoint.v`).
- Three classical theorems in the form that holds over rational numbers:
  the intermediate value theorem as "for every ε > 0 there is x with
  |f(x)| < ε" (`src/IVT_CauchyReal.v`); the extreme value theorem with the
  maximum taken by index (`src/EVT_idx.v`); Heine–Borel under a Lebesgue-number
  premise (`src/HeineBorel_ERR.v`).

### Uncountability without a completed infinity

- `src/ShrinkingIntervals_ERR.v` — the unit interval is uncountable, by
  shrinking intervals (`unit_interval_uncountable_trisect_v2`).
- `src/ProcessDiagonal.v` — binary processes cannot be enumerated
  (`binary_processes_not_enumerable`).

### Sets, ordinals, algebra, number theory, categories

- `src/settheory/` — Cantor's theorem in general form, cardinality without the
  axiom of choice, and a map of what each use of choice costs.
- `src/foundation/TransfiniteInduction.v` — the order on the ordinals of this
  file is well-founded (`wf_ord_lt`).
- `src/algebra/` — the Galois correspondence for ℚ(√2, √3) worked out in full
  (`GaloisQ23.v`, `GaloisCorrespondenceQ23.v`, `GaloisDegreeQ23.v`).
- `src/numbertheory/`, `src/combinatorics/` — classical number theory and
  combinatorics.
- `src/SystemCategory.v`, `src/LevelFunctors.v`, `src/LevelAdjunction.v`,
  `src/category/` — systems as a category, functors between levels, and the
  adjunction between them (`level_adjunction`).

### Computation and a small verified language

- `src/Expressions.v`, `src/Reduction.v`, `src/Progress.v`,
  `src/SubjectReduction.v`, `src/TypeSafety.v`, `src/TypeChecker.v`,
  `src/Evaluator.v` — a typed expression language with progress, subject
  reduction and type safety; a type checker; an evaluator with fuel, which
  terminates by construction. The OCaml extraction is in `extraction/`, the
  command-line tool in `tos_lang/`.
- `src/cs/` — the boundary of computation: bounded halting, decidability, the
  Chomsky hierarchy.

### Architecture of Reasoning

- `Architecture_of_Reasoning/` — a taxonomy of fallacies and a catalogue of
  paradoxes. A paradox is read as an error of construction: in a well-formed
  system it does not form.

### Libraries

- `src/process/` — process mathematics; `src/stdlib/` — the standard library
  (primes, gcd, graphs, automata and more); `src/analysis/`, `src/zeta/`,
  `src/information/`, `src/nonstandard/`, `src/geometry/`.

## What is the horizon

- **Physics.** The physics branch was removed from this repository on
  2027-01-01. Some of the remaining files still carry names and comments from
  physics; their statements are mathematics. Deriving physical laws and
  measured values is the horizon.
- **Exact statements over the continuum.** An exact zero in the intermediate
  value theorem and Heine–Borel without a premise are out of reach over
  rational numbers. The files state the forms that hold.
- **The Riemann zeta function.** `src/zeta/` holds finite computations and the
  reflection symmetry of the critical strip. The analytic functional equation
  is not formalized.

## Axioms

| Axiom | Statement | Where |
|---|---|---|
| `classic` | `forall P, P \/ ~P` | the standard library (`Classical_Prop`), re-exported by `src/ToS_Axioms.v` |
| `L4_witness` | `(exists x, P x) -> {x \| P x}` | `src/ToS_Axioms.v` |

`L4_witness` is the only `Axiom` declaration in `src/`. From the two axioms the
file `src/ToS_Axioms.v` proves `L3_informative` (`{P} + {~P}`), `L4_definite`
and `NNPP_from_L3`. There is no functional extensionality and no `Reals`.

## Build

    git clone https://github.com/Horsocrates/theory-of-systems-coq.git
    cd theory-of-systems-coq
    coq_makefile -f _CoqProject -o Makefile && make

Counts:

    grep -r 'Qed\.' src/ Architecture_of_Reasoning/ --include="*.v" | wc -l
    grep -rn '^Admitted\.' src/ Architecture_of_Reasoning/ --include="*.v" | wc -l

The first command also counts the word inside a few comments, so it prints a
slightly larger number than 25,171. The second prints 0.

## How to check a claim

1. Read the statement, not the name: a name is a label.
2. Ask the compiler what the statement rests on: `Print Assumptions <name>.`
3. Read the record of the file in `docs/database/`: what the file proves and
   its score on a scale from 1 (exposition) to 5 (new theorem).

Names and comments are being audited against the statements. Where a name
says more than its statement, the statement is what counts.

## Philosophical foundation

**Logical realism.** Logic is the structure of being, not a tool of thought.

**Rules, Roles, Elements.** Every system is read through these three aspects.
A role is a function, a task; an element is selected for a role.

**Infinity as process (P4).** There is no completed infinity. Numbers are
processes; computations are step-indexed.

**Identity by constitution (P3).** Two systems with the same constitution are
identical.

## Publications

### Foundational

- **[Theory of Systems](https://philpapers.org/archive/HORTOS.pdf)**
- **[The Laws of Logic as Conditions of Existence](https://philpapers.org/archive/HORTLO-18.pdf)**
- **[The Law of Order](https://philpapers.org/archive/HORTLO-19.pdf)**

### Reasoning architecture

- **[The Architecture of Error](https://philpapers.org/archive/HORTAO-17.pdf)**
- **[Domain Violations: A Systematic Taxonomy](https://philpapers.org/rec/HORDVA)**
- **[Paradox Dissolution Through Hierarchical Analysis](https://philpapers.org/rec/HORPDT)**

## Citation

    @software{theory_of_systems_coq,
      author = {Horsocrates},
      title = {Theory of Systems — Formal Verification},
      year = {2026},
      url = {https://github.com/Horsocrates/theory-of-systems-coq}
    }

## License

MIT License — see [LICENSE](LICENSE).
