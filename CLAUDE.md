# CLAUDE.md — Theory of Systems Coq Project

## Stats (as of 2026-06-04)
- **Qed:** 23,103 (tracked, = origin/main)
- **Admitted:** 0
- **True placeholders:** 0
- **Files:** 1,639
- **Compiler:** Rocq 9.0.1 (Coq rebrand)
- **Build:** `make` (uses `_CoqProject`)

**Two repositories.** `site/`, `Книги/` and `cabinet/` belong to a separate private repository. Commit them from inside the folder: `git -C site add …`, `git -C site commit`, `git -C site push`. In the root, never run `git reset --hard` or `git checkout -f` on commits made before the switch (2026-12-22): they overwrite files in these folders.

## Latest: Том II Parts X & XI — Set Theory w/o AC + Algebra/Galois (June 2026)

Book Том II «Математика» prose advanced through Part XI; each part backed by new
src/ formalization (all 0 axioms):

  Part X «Set theory without AC» (committed 9a1a4fd): 5 files, 36 Qed in
    src/settheory/ + src/foundation/ — general Cantor, cardinality without choice,
    transfinite induction on levels, structural well-orders, choice-price map.

  Part XI «Algebra, fields, Galois» (committed bd5515c): 8 files, 94 Qed in
    src/algebra/ — real V4 Galois correspondence for Q[sqrt2,sqrt3] (GaloisQ23),
    splitting field, degree [E:Q]=|Gal|=4 with genuine independence sqrt3 not-in
    Q[sqrt2], F_p (F5/F7+Fermat), general Gauss / rational-root test, solvability
    engine (perfect nontrivial => not solvable; Abel-Ruffini group core), and the
    algebraic closure of Q AS A PROCESS (ascending tower, no maximal rung).

  Prose: Part X (6 ch) + Part XI (6 ch) written, all GPT-reviewed, compile clean.
  Flagship reframing: Q-bar is a process, not a completed-object wall.

## Earlier: E/R/R Three Formulas Re-derivation (April 2026)

14 new files in `src/foundation/` totaling 304 Qed, re-deriving physics
in pure E/R/R three-formula form:

  Single systems: SHO, Qubit, Photon, Acoustic chain (4 files, 85 Qed)
  Atomic composition: H, H structure, He, Li, C (5 files, 120 Qed)
  Numerical predictions: sin^2(theta_W)=3/13, Morse, Planck/Balmer,
                          Apéry zeta(3) (4 files, 66 Qed)
  Cross-bridge: 6 bridges to existing library (1 file, 33 Qed)

Key verifiable: sin^2(theta_W) = 3/13 (0.19% from PDG), H2 fundamental
4159 cm^-1 (0.05%), Lyman/Balmer ratio = 27/5 (exact), zeta(3) bracket
1202/1000 < a_3 < 1203/1000 (machine-verified), periodic table row
lengths 2, 8, 18, 32 = 2n^2.

## Build Commands

```bash
# Full build
coq_makefile -f _CoqProject -o Makefile && make

# Single file (with correct paths)
ROCQLIB="C:\\Coq\\Rocq-Platform~9.0~2025.08\\lib\\coq" \
  "C:\\Coq\\Rocq-Platform~9.0~2025.08\\bin\\coqc.exe" \
  -Q src ToS -Q Architecture_of_Reasoning ToS_Arch src/<FILE>.v

# Verify counts
grep -rc 'Qed\.' src/ Architecture_of_Reasoning/ | awk -F: '{s+=$2}END{print s}'
grep -rc 'Admitted\.' src/ Architecture_of_Reasoning/ | awk -F: '{s+=$2}END{print s}'

# Regenerate docs
bash generate_docs.sh
```

## Conventions

1. **Every lemma: Qed** — ZERO new Admitted
2. If unprovable: **simplify statement**, don't Admit
3. Standard E/R/R header on every file:
   ```coq
   (** * FileName.v — Description as ToS System
       Elements: ...
       Roles:    ...
       Rules:    ...
       Status:   ...
       STATUS: N Qed, 0 Admitted, 0 axioms
       Author: Horsocrates | Date: March 2026
   *)
   ```
4. Stdlib files go in `src/stdlib/`
5. After creating file: compile, count Qed, update `_CoqProject`
   WARNING: `_CoqProject` is a LOST-UPDATE HOTSPOT (verified 2026-06-10:
   parallel sessions + OneDrive sync twice committed it from a stale base,
   silently wiping other sessions' fresh registrations — commits 20712aa
   and e2c0cd9 each deleted the src/nonstandard block; there is NO
   regenerator script, the old "regeneration dropped them" guess was wrong).
   Rules: only APPEND your own lines, never rebuild the file from an old
   copy; run `powershell -File tools/check_coqproject.ps1` before any commit
   touching .v files (exit 0 = registry matches disk); on mismatch restore
   with `tools/regen_coqproject.ps1` (deterministic, idempotent).
6. Use `From ToS Require Import ...` (not bare `Require Import`)

## Rocq 9.0.1 Quirks

### Q arithmetic
- `lra` CANNOT handle `Qge` — convert to `Qle` first
- `lra` CANNOT handle `Qeq` (`==`) for rewriting inside products — use `Qmult_comp` + `transitivity`
- `lra` CANNOT reason about `Qabs` terms — use explicit `Qle_trans` chains
- `ring` fails on Q division — use `field; lra`
- `replace ... by ring` may fail for `Qeq` — use `assert Heq ... by ring. rewrite Heq.`

### Nat arithmetic
- `Nat.div_exact` deprecated — use `Nat.div_mod` + rewrite
- `Nat.gcd_1_l`, `Nat.gcd_1_r` don't exist — use `simpl. reflexivity.` or `rewrite Nat.gcd_comm. simpl. reflexivity.`
- `Nat.mod_add` deprecated (now `Div0.mod_add`), expects `(a + b * c) mod c` form
- `Nat.mod_same` deprecated (now `Div0.mod_same`)
- `Nat.mod_small : a < b -> a mod b = a` — direction is `a mod b = a`, NOT `a = a mod b`
- `Nat.divide` uses `exists k, n = k * d` (not `n = d * k`) — bridge with `rewrite Nat.mul_comm`
- `0 mod (S m)` doesn't compute by `reflexivity` for abstract `m` — use `Nat.mod_small`
- `nia` regression on nonlinear Z*positive — use `Z.mul_le_mono_nonneg + lia`

### General
- `ring` may fail for Z — use `Z.mul_comm/Z.mul_assoc/lia`
- `tauto` may fail — try `intuition`
- `Qed` vs `Defined`: use `Defined` for anything needing `Eval compute`
- `cbv beta` instead of `simpl` to avoid unfolding Fixpoints
- `set ... in *` lambda matching unreliable — set from GOAL directly
- `cbv zeta in HN` required after `set ... in *` to eliminate `let` wrappers
- `repeat split` HANGS (non-terminating, looks like a stuck coqc) on a goal that
  contains an `exists` — it keeps splitting the `ex` single-constructor with fresh
  evars. Use an explicit chain `split; [ | split; [ | split ] ]` for conjunctions
  that contain an existential (verified 2026-06-12, foundation/MetaPairStrength.v capstone).
- `lra` (Lqa) fails ("Cannot find witness") on a GROUND strict `#`-literal inequality
  like `1#2 < 1` — use `rewrite Qlt_alt; reflexivity` (or `Qle_alt; discriminate`),
  which decides via `Qcompare` (verified 2026-06-12, foundation/RoleLimitSpecies.v).

## Import Pattern

```coq
(* Always use From ToS *)
From ToS Require Import TheoryOfSystems_Core_ERR.
From ToS Require Import stdlib.TMap.
From ToS_Arch Require Import Architecture_of_Reasoning.

(* If import fails in standalone file: replicate needed definitions with comment *)
(* Replicated from Core_ERR.v to avoid circular dependency *)
```

## Key Definitions (for imports)

| Definition | File |
|-----------|------|
| `Level`, `System`, `Criterion` | `TheoryOfSystems_Core_ERR.v` |
| `RoleAssignment`, `ERR_WellFormed`, `ElemOf` | `Roles.v` (canonical; `ElemOf` re-defined in `SystemMorphism.v` to avoid a circular dep) |
| `CriterionOver`, `ext_equiv`, `int_equiv` | `IntensionalIdentity.v` |
| `GenProcess`, `observe` | `ProcessGeneral.v` |
| `DecTotalOrder`, `l5_resolve_gen` | `L5Resolution.v` |
| `SystemMorphism`, `compose_morphism` | `SystemMorphism.v` |
| `PiSystem`, `SigmaElem` | `DependentSystems.v` |
| `FinitelyGenerated` | `InductiveSystems.v` |
| `Observable` | `CoinductiveSystems.v` |
| `DecidableConstitution` | `ConstitutionChecking.v` |
| `Expr`, `step`, `eval_fuel` | `Expressions.v`, `Reduction.v` |
| `typecheck_ann`, `safe_eval` | `TypeChecker.v`, `Evaluator.v` |
| `is_contraction`, `banach_convergence` | `FixedPoint.v` |
| `BinProcess`, `BinCollection`, `is_enumerable` | `ProcessTypes.v` |
| `diagonal`, `binary_processes_not_enumerable` | `ProcessDiagonal.v` |
| `process_continuum_hypothesis` | `ProcessContinuumHypothesis.v` |
| `SystemCat`, `empty_system`, `unit_system` | `SystemCategory.v` |
| `embed_obj`, `EmbedFunctor`, `is_forgettable`, `forget_obj` | `LevelFunctors.v` |
| `adj_forward`, `adj_backward`, `level_adjunction` | `LevelAdjunction.v` |
| `ElementsFunctor`, `P3_separation_categorical` | `ERR_Categorical.v` |
| `Distinction`, `distinction_of`, `positive`, `negative` | `foundation/Distinction.v` |
| `NestedDistinction`, `sm_distinction`, `gauge_generators` | `foundation/NestedDistinction.v` |
| `n_cp_phases`, `has_cp_violation`, `min_generations_for_cp` | `foundation/GenerationsFromL4.v` |
| `vacuum_energy`, `cc_process` | `foundation/VacuumNecessity.v` |
| `distinction_sharpness`, `coherence` | `foundation/DistinctionProcess.v` |
| `divides`, `is_prime`, `sieve` | `stdlib/Primes.v` |
| `gcd`, `coprime`, `lcm` | `stdlib/GCD.v` |
| `Graph`, `has_node`, `has_edge` | `stdlib/Graph.v` |
| `DFA`, `dfa_accepts` | `stdlib/Automata.v` |

## File Organization

```
src/                    — core files (76 .v files): axioms, types, analysis, compiler
src/foundation/        — formal foundation (73 .v files): Distinction → SM → L5 → Ordinals → Cayley
src/process/           — P4 process mathematics (325 .v files, 4367 Qed)
src/gauge/             — Yang-Mills mass gap (114 .v files, 2176 Qed)
src/stdlib/            — standard library (465 .v files, 7436 Qed)
  src/stdlib/qchem/    — quantum chemistry (25 files, 281 Qed): H, He, H₂, HF, BCS, graphene
  src/stdlib/topology/ — topological phases (6 files, 77 Qed): SSH, Chern, Hall
  src/stdlib/quantum/  — quantum computing (6 files, 67 Qed): Grover, error codes
  src/stdlib/graph/    — graph foundation (9 files, 96 Qed): 7 graphs, Anderson, propagator
  src/stdlib/heisenberg/ — Heisenberg uncertainty (18 files, 220 Qed)
  src/stdlib/qphysics/ — quantum physics (25 files, 287 Qed): Born rule, entanglement
  src/stdlib/complexity/ — P vs NP (15 files, 185 Qed)
  src/stdlib/foundations/ — thermodynamics (10 files, 113 Qed): Second law, majorization
  src/stdlib/molecule/ — molecular structure (8 files, 87 Qed)
  src/stdlib/qed/      — QED corrections (1 file, 11 Qed)
src/lattice/           — lattice QFT from distinction (25 .v files, 247 Qed): Weinberg angle, β function, one-loop
src/zeta/              — Riemann zeta (30 .v files, 683 Qed): arithmetic Heisenberg
src/physics/           — quantum physics (14 .v files, 356 Qed)
src/linalg/            — linear algebra (6 .v files, 130 Qed)
src/navier_stokes/     — Navier-Stokes (34 .v files, 869 Qed)
Architecture_of_Reasoning/ — fallacy/paradox taxonomy (6 .v files)
tos_lang/               — OCaml extraction + parser + CLI
extraction/             — extracted OCaml modules
examples/               — .tos example files
docs/                   — auto-generated documentation
```

## For Agent Teams

- Each teammate owns their files — no overlap
- If you need a definition from another's file: define locally
  with `(* Will be replaced by import from X.v *)`
- Report: file, Qed count, key theorems
- Compile individually first, then full `make`
- After batch: run `bash generate_docs.sh` to update docs

---

## Local Invariants (per key file)

### ToS_Axioms.v
INVARIANTS:
- Declares `L4_witness` (here, ToS_Axioms.v:105) and re-exports `classic` from the standard
  library (`Classical_Prop`). Since 2026-11-13 `classic` is declared ONCE in the whole
  project: Distinction.v and BorelDeterminacy.v re-export the same library declaration.
- Exactly 2 core axioms. Do NOT add new axioms without discussion.
- All files that need LEM or constructive witnesses import from here.

STYLE:
- Axiom declarations only. No proofs in this file.

DO NOT:
- Add axioms (even "harmless" ones like Extensionality, FunExt)
- Remove or rename existing axioms (breaks 40+ downstream files)

### TheoryOfSystems_Core_ERR.v
INVARIANTS:
- `Level` inductive type: L1, LS. Do not change constructors.
- `level_lt` fixpoint must remain decidable and well-founded.
- `P1_no_self_membership` must compile (tests hierarchy correctness).
- `russell_paradox_blocked` must compile.

STYLE:
- Core definitions first, then properties, then E/R/R record.

DO NOT:
- Add universe polymorphism without testing all downstream
- Change `Level` or `System` types (breaks 53+ files)
- Add Admitted (previously had 3, all closed by weakening statements)

### ShrinkingIntervals_ERR.v
INVARIANTS:
- Only `classic` axiom (via ToS_Axioms). No other axioms.
- Sync invariant: `2 * delta < w / 3` at every trisection step.
- Exported names (unit_interval_uncountable_trisect_v2) used by PCH — do not rename.

STYLE:
- Long file (~3600 lines). Work in sections. `unfold`-heavy proofs.

DO NOT:
- Switch to digit-based diagonal (digit stability issue over Q is fundamental)
- Rename exported theorems (ProcessContinuumHypothesis.v depends on them)
- Add axioms beyond classic

### EVT_idx.v
INVARIANTS:
- Argmax by INDEX (nat), not by value (Q). This is a deliberate design choice.
- L5 constitutive order assigns argmax status to first position with max value.
- `grid_point` and `grid_list` are bottleneck definitions (used by 5+ files).

STYLE:
- Grid refinement proofs use `vm_compute. reflexivity.` for concrete cases.
- Lipschitz bound controls error between grids.

DO NOT:
- Switch to value-based argmax (Qeq vs Leibniz equality makes proofs impossible)
- Change grid_point formula (downstream files depend on exact definition)

### IVT_CauchyReal.v
INVARIANTS:
- Epsilon-IVT formulation: `forall eps > 0, exists x: |f(x)| < eps`
- Cannot prove exact zero (impossible over Q) — this is fundamental, not a limitation.

STYLE:
- Bisection with Lipschitz error control.

DO NOT:
- Try to prove `f(x) = 0` (impossible over Q without R completeness)
- Remove Lipschitz hypothesis (needed for error bound)

### CauchyReal.v
INVARIANTS:
- `RealProcess := nat -> Q` — this IS the definition of real numbers in ToS.
- Do NOT import Coq's `Reals` library. Ever.
- Arithmetic operations preserve Cauchy property.

STYLE:
- All real operations defined pointwise on processes.

DO NOT:
- Import `From Stdlib Require Import Reals` (ontological incompatibility with P4)
- Change RealProcess type definition (breaks 333+ files via ProcessCore)

### HeineBorel_ERR.v
INVARIANTS:
- Previously had 2 Admitted (Q-limitation). Now proved with Lebesgue number assumption.
- [0,1] over Q is genuinely NOT compact — Lebesgue number hypothesis is honest, not a hack.

STYLE:
- Grid-based finite cover extraction.

DO NOT:
- Try to prove full Heine-Borel without Lebesgue number (impossible over Q)
- Spend time attempting R-completeness proof (research_level problem)

### FixedPoint.v
INVARIANTS:
- `iterate_is_cauchy` (Banach fixed-point) used by ReasoningConvergence.v — do not change signature.
- `is_contraction` definition must match: `|f(x) - f(y)| <= r * |x - y|` with `0 < r < 1`.

STYLE:
- Geometric series bound for contraction rate.

DO NOT:
- Change `is_contraction` or `iterate_is_cauchy` signatures (Regulus bridge depends on them)
- Remove `Defined` from any extraction-needed terms

---

## Context Window Guide

### Task: Add new stdlib module
LOAD: CLAUDE.md (this file), src/stdlib/TMap.v (template)
ALSO: TheoryOfSystems_Core_ERR.v (for ERR types if needed)
NOTE: Follow E/R/R header convention. All Qed, no Admitted. Update _CoqProject after.

### Task: Work on Process Physics (Phases 13A+)
LOAD: src/process/ProcessCore.v, src/process/ProcessArithmetic.v
ALSO: src/process/ProcessGeomCategory.v, src/process/ProcessGaugeCategory.v
NOTE: Process files import from process/ directory. Avoid cross-importing from stdlib/ or foundation/ (stale .vo issues). Replicate small definitions locally if needed.

### Task: Refactor Core
LOAD: TheoryOfSystems_Core_ERR.v, ToS_Axioms.v, IntensionalIdentity.v, L5Resolution.v, Roles.v
CRITICAL: Run `Print Assumptions` after EVERY change
SKIP: Everything not in core_philosophy cluster
NOTE: Core changes cascade to 53+ files. Test compilation of at least 3 downstream files.

### Task: Add new analysis theorem
LOAD: src/analysis/ directory listing, CauchyReal.v, Completeness.v
ALSO: FixedPoint.v, Differentiation.v (for tactics patterns)
NOTE: All analysis works over Q-Cauchy processes. No R. Use Lipschitz bounds for error control.

### Task: Regulus integration
LOAD: FixedPoint.v, ReasoningConvergence.v
ALSO: extraction/ directory (OCaml), tos_lang/ (parser/printer)
NOTE: Check sync_status — Coq may be ahead of Regulus Python.

### Task: Work on foundation/ files
LOAD: src/foundation/Distinction.v (has classic axiom), src/foundation/NestedDistinction.v
ALSO: ToS_Axioms.v, TheoryOfSystems_Core_ERR.v
NOTE: Foundation files build the chain Distinction -> Gauge -> SM. Read the chain before modifying.

### Task: Work on gauge/ or physics/
LOAD: src/gauge/ directory listing, src/process/ProcessCore.v
ALSO: src/process/ProcessBounds.v (has_process_mass_gap)
NOTE: Gauge files use concrete Q lattice computations. `vm_compute. reflexivity.` is the standard proof pattern.

---

## File Clusters (co-load together)

### uncountability
ShrinkingIntervals_ERR.v, Countability_Q.v, Archimedean_ERR.v, SchroederBernstein_ERR.v, ProcessContinuumHypothesis.v

### calculus_chain
CauchyReal.v -> RealField.v -> Completeness.v -> Differentiation.v -> MeanValueTheorem.v -> RiemannIntegration.v -> analysis/FTC.v -> TaylorSeries.v -> UniformConvergence.v -> FixedPoint.v

### core_philosophy
ToS_Axioms.v, TheoryOfSystems_Core_ERR.v, IntensionalIdentity.v, L5Resolution.v, Roles.v, ProcessGeneral.v, SystemMorphism.v

### type_theory
Expressions.v, Reduction.v, Typing_Expr.v, SubjectReduction.v, Progress.v, TypeSafety.v, TypeChecker.v, Evaluator.v, AIInterface.v, ErasureTheory.v

### reasoning_architecture
Architecture_of_Reasoning/ (all 6 files): CompleteFallacyTaxonomy, ParadoxDissolution, AI_FallacyDetector, DomainViolations_Complete, ERR_Fallacies

### process_physics
process/ProcessCore.v -> ProcessArithmetic.v -> ProcessBounds.v -> ProcessGeomCategory.v -> ProcessGaugeCategory.v -> ProcessGeomGaugeFunctor.v -> ProcessGGAdjProcess.v -> ProcessPhysicsSynthesis.v

### gauge_lattice
gauge/LatticeStructure.v -> GaugeField.v -> WilsonAction.v -> TransferMatrix.v -> MassGapProcess.v -> SU2Group.v -> ... -> ProcessMassGap.v

### foundation_chain
foundation/Distinction.v -> NestedDistinction.v -> GenerationsFromL4.v -> VacuumNecessity.v -> DistinctionProcess.v -> ... -> SMParticles.v

### convergence
FixedPoint.v, IteratedContraction.v, ReasoningConvergence.v, GradientDescent.v, SeriesConvergence.v, MonotoneConvergence.v

### category_systems
SystemCategory.v, LevelFunctors.v, LevelAdjunction.v, ERR_Categorical.v, process/ProcessCategory.v, process/ProcessAdjunction.v

### optimal_transport
stdlib/ProcessOptimalTransport.v, stdlib/WassersteinConvergence.v, stdlib/WassersteinRefinement.v, stdlib/ConvergenceSynthesis.v

### navier_stokes
stdlib/GridFunction.v -> FiniteDifference.v -> GalerkinSystem.v -> EnergyEstimate.v -> ProcessNS.v -> Vorticity.v -> ... -> MillenniumComplete.v -> NSComplete.v

---

## Decision Log

### 2026-01-17: Initial migration to GitHub
Created theory-of-systems-coq repo. ~240 Qed, ~10 Admitted.

### 2026-01-18: Intervals replace Diagonal for uncountability
REASON: Digit stability (Qfloor discontinuous) unresolvable over Q.
REJECTED: Fix Qfloor lemmas; switch to ternary intervals.
IMPACT: DiagonalArgument superseded. ShrinkingIntervals = primary.
REVERSIBLE: No.

### 2026-01-18: argmax by index for EVT
REASON: Qeq vs Leibniz equality — index gives reflexivity.
REJECTED: setoid_rewrite everywhere; custom Qeq-aware max.
IMPACT: EVT_idx.v: 23 Qed, 0 Admitted.
REVERSIBLE: Yes (but unnecessary).

### 2026-01: E/R/R Framework integration into Core
REASON: E/R/R is the structural triad of ToS — needs formal representation.
IMPACT: Core_ERR.v (+7 Qed). FunctionalSystem Record.

### 2026-02: Axiom refactoring to ToS_Axioms.v
REASON: Centralize classic (L3) + L4_witness in one file.
IMPACT: All files import ToS_Axioms instead of local axiom declarations.

### 2026-02: Lean formalization premature
REASON: Mathlib Axiom of Infinity ontologically incompatible with P4 (Finite Actuality).
REVERSIBLE: Yes (if Lean gets AoI-free mode).

### 2026-02: Phase 3A Process Physics
REASON: PCH naturally extends to QM — observable as process, measurement as approximation.
IMPACT: 7 new files, 160 Qed. SpectralDichotomy = key result.

### 2026-02: REGULUS_CORE.md separate from ERR_CATALOGUE.md
REASON: Domain-specific hints must not contaminate general reasoning principles.
IMPACT: Two files where there was one.

### 2026-02: Close all Admitted
REASON: 6 Admitted in Core_ERR/EVT_ERR/HeineBorel_ERR blocking project credibility.
APPROACH: Weaken statements (Core_ERR universe-level), add assumptions (HeineBorel Lebesgue number), deprecate (EVT_ERR -> EVT_idx).
IMPACT: 0 Admitted across 776 files. 13038 Qed.

### 2026-02: P4 Process Mathematics framework
REASON: All mathematics should flow through processes (nat->Q). Process = potential, not actual infinity.
IMPACT: ProcessCore.v becomes bottleneck hub (333 imports). RealProcess := nat -> Q.

### 2026-03: RG + Mass Gap + Millennium problems
REASON: Lattice gauge theory is a natural application of process-finite methods.
APPROACH: Exact Q arithmetic on small lattices. Transfer matrix eigenvalues. Continuum limit via process sequences.
IMPACT: 60+ files in gauge/, process/, stdlib/ for YM mass gap and NS regularity.

### 2026-03: Stale .vo avoidance via local replication
REASON: Cross-importing between process/ and stdlib/ causes "inconsistent assumptions" errors when .vo files are stale.
APPROACH: Replicate small definitions locally with comment `(* Replicated from X.v *)` instead of importing.
IMPACT: Reliable compilation of individual files without full `make`.

### 2026-03: Open Scope Q_scope + nat pattern matches
REASON: `Open Scope Q_scope` makes `0`, `1` etc. parsed as Q constructors in match arms.
APPROACH: Always use `O`, `S O`, `S (S O)` in pattern matches; use `%nat` on function arguments.
IMPACT: All stdlib/ files with Q computations follow this convention.

### 2026-03-20: Knowledge graph AI annotations
REASON: Enable AI agents to understand deductive structure, classical counterparts, and proof strategies.
IMPACT: annotations.json with 15 landmark + 9 bottleneck annotations. CLAUDE.md updated with invariants, clusters, context guide.

---

## Axioms (complete list)

### Core (2) — the only axioms of the project
| Axiom | Declared in | ToS Law | Statement |
|-------|-------------|---------|-----------|
| `classic` | standard library, `Classical_Prop.classic` (re-exported by ToS_Axioms.v, foundation/Distinction.v, settheory/BorelDeterminacy.v) | L3 | forall P, P \/ ~P |
| `L4_witness` | ToS_Axioms.v:105 | P4 | ex -> sig |

Since 2026-11-13 `classic` is declared ONCE: the local `Axiom classic` lines in
Distinction.v and BorelDeterminacy.v were replaced by the import of the standard
library. `Print Assumptions` names only `Classical_Prop.classic` and
`ToS_Axioms.L4_witness`. The only `Axiom` line in src/ is `L4_witness`; there
are no `Parameter` lines.

### Domain-specific (0; was 2)
Since 2026-11-13 the Navier-Stokes declarations are PREMISES, not axioms: the
class `NSCoupling` (navier_stokes/GalerkinSystem.v) with fields `B_raw`, `C_B`,
`C_B_positive`, `B_raw_antisym_bounded`. 32 files are wrapped in
`Section WithNSCoupling` with ``Context `{nsc : NSCoupling}``; the theorems take
the record as an implicit argument and are closed. `B_coeff_bounded` is a Lemma
(TriadicInteraction.v); proofs use the coupling bound only inside that file
(`forcing_bound`: the sum of absolute values of the terms). NS regularity stays
CONDITIONAL — on the premises of the regularity theorems themselves
(`region_invariant_iter`: the nonlinear term in the region is bounded by the
boundary damping; `regularity_3d_small_data`: `conditionally_regular`), not on
the field `B_raw_antisym_bounded`: the theorems that need a bound on the coupling
take it as a separate premise (`small_data_forward_triad_trap_invariant`,
`no_stretching_traj_apriori`) (corrected 2026-12-24). A file outside the section that uses
coupling-dependent definitions must have an instance of `NSCoupling` in context.

### History
ELIMINATED 2026-06-10 (Axiom -> Lemma, same names/statements, downstream unchanged):
- `B_antisym` (was GalerkinSystem.v Axiom): `B_coeff` is now the ANTISYMMETRIZATION of an
  abstract raw coupling — `B_coeff k l m := B_raw k l m - B_raw k m l` — so antisymmetry is
  a Lemma by `ring`. CORRECTED 2026-11-23: with this antisymmetry (in the last two slots) the
  nonlinear term of EVERY mode is zero, since a_l*a_m is (l,m)-symmetric (`nl_mode_zero`,
  navier_stokes/GalerkinAdvection.v); energy conservation with nonzero transport is the
  antisymmetry in the first and the third slot (`adv_energy_zero`, same file). Grid-space
  descent of the conservation (0-axiom): navier_stokes/AdvectionEnergyConservation.v.
- `functional_equation_structure` (was zeta/FunctionalEquation.v Axiom): now a 2-line Lemma —
  `in_strip_cauchy` (until 2026-12-04 `is_nontrivial_zero`) is FORMALLY `Cauchy /\ critical strip` (no vanishing condition), and
  both conjuncts are reflection-stable (reflect_zero_cauchy + reflect_zero_critical_strip).
  The axiom's NAME promised the analytic FE; its statement was free. The ANALYTIC functional
  equation (about actual zeta vanishing) remains unformalized — in prose, honestly flagged.

As of 2026-06-10 (superseded 2026-11-13, when the Navier-Stokes declarations became
premises): `millennium_reading2_capstone` / `ns_galerkin_bound_chain`
(renamed 2026-06-10 from millennium_complete_final / navier_stokes_millennium) rest on
`C_B_positive` (+ Parameter `C_B`) only; `reflect_zero_nontrivial` /
`strip_on_line_symmetric` (until 2026-12-04 `RH_critical_strip_symmetric`; its premise is a
refutable statement about strip processes, not RH — see zeta/RH_Forms.v) are "Closed under the
global context" (0 axioms).

Until 2026-11-13 the section had two axioms (`C_B_positive` — harmless input;
`B_coeff_bounded` — then called LOAD-BEARING) and two abstract `Parameter`s (`B_raw`, `C_B`),
and `classic` was declared in three places (standard library, Distinction.v:36,
BorelDeterminacy.v:21). `eval_program` (foundation/P4_Eliminates_Pi11.v) is a section
variable since the audit of Part X.

REMOVED 2026-06-05 — these names NEVER existed in src/ (documentation drift, now fixed):
`ns_viscosity_axiom`, `ns_forcing_axiom` (claimed stdlib/GalerkinSystem.v); `zeta_euler_product`
(claimed stdlib/ComplexZeta.v); `zeta_log_derivative` (claimed stdlib/LogZeta.v).

---

## Admitted & True — Priority List

**0 Admitted** across 1,309 files (closed 2026-03-19).
**0 True placeholders** across 1,309 files (closed 2026-03-30).

Previously existed Admitted (all resolved):
- HeineBorel_ERR: proved with Lebesgue number assumption
- Core_ERR (3): weakened statements to be provable within Coq's type system
- EVT_ERR: deprecated in favor of EVT_idx

Previously existed True (42 total, all resolved 2026-03-30):
- 11 converted to real propositions (Weinberg sum, Born, Bell, chirality, etc.)
- 15 converted to plain comments (pedagogy, deprecated, commentary)
- 13 honest limitations: each now proves WHAT IS derived (not just `True`)
- 3 future work: each now has concrete nat/Q verification
