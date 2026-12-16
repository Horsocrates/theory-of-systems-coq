---
title: "Chapter 2. Countability Is Constructive; Uncountability Is a Rule about Processes"
lang: en
translationOf: "math/Том Математика/10 Теория множеств без аксиомы выбора/02 Счётность конструктивна; несчётность — правило о процессах.md"
sourceBlob: c494f988ee98cb99241906c2e66c95f7f6c02b54
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

### The Center of Part X

Chapter 10.1 rearranged the ontology: a set is a role-System, membership is a role. The present chapter applies this to two notions that the classical theory holds to be *sizes of completed sets*—countability and uncountability. The textbook picture is this: $ℕ$ and $ℚ$ have size $\aleph_0$, the continuum has size $2^{\aleph_0}$, and these are *properties* of ready objects, cardinal-numbers.

ToS reads both notions not as sizes but as *rules about processes*:

- *countability* is a rule-traversal: a procedure that assigns each item a number (and back). It is an *action* that can be run, not a size label;
- *uncountability* is a rule of distinction: a procedure that, from *any* enumeration, generates a process different from every enumerated one (the diagonal). It is a statement that processes *resist* enumeration, not the size of a ready set.

Neither is a cardinal-object. The diagnosis is the same as in Chapter 4.4 (“uncountability as a rule”), now at the level of set theory itself: $\aleph_0$ and $2^{\aleph_0}$ *as things* are a reified role of comparison.

### The Intellectual Centerpiece: The Asymmetry of the Axiom Price

The main observation of the chapter is an *asymmetry*, and the `Print Assumptions` check has drawn it more exactly than expected: the countability of ℚ, the whole diagonal result over $2^{ℕ}$, and the uncountability of the interval $[0,1]$ in the trisection version are *constructive* (0 axioms; `Countability_Q.v` does not even load classical logic), whereas the *structural* statement about the completed side—the dichotomy “at most countable or contains a perfect subset” (Chapter 4.5)—rests on classical logic (L3) and witness extraction.[^1] The boundary where the constructive passes into the classical runs between *resistance to enumeration* and the *classification of the completed side*. L3 is needed neither for the diagonal scheme $\forall f$ over binary processes nor for the trisection: both are built step by step; L3 enters where a closed collection of processes is said to be such-and-such *as a whole*. There are two lines here, and this will run through the whole chapter: the finitization boundary separates a process equal to a finite datum from a process equal to none; the price, for its part, enters where the question is asked not about one process but about the whole totality at once.

*Countability and uncountability are role-modes of comparison, not sizes of completed sets. The constructive core (the traversal of ℚ, the diagonal, the trisection) is free of axioms; classical logic enters where the completed side is classified as a whole.*

## Countability as a Rule-Traversal (Constructively)

That $ℚ$ is “countable” means in ToS: there is an *explicit traversal*—a bijection between $ℕ$ and the rationals. It is built by the Calkin–Wilf tree: every positive rational is obtained from $1/1$ by a unique finite path of left/right steps, and the numbering of the nodes $1,2,3,…$ lists all irreducible positive fractions *exactly once*.[^2] The sign is added trivially, and the traversal covers all of $ℚ$.

What matters is *how* this is understood. Countability is not the statement “$ℚ$ is a set of size $\aleph_0$” but a *rule*: a computable procedure that matches each rational with a unique number and each number with a rational. It is a process that can be *executed*: give me a number—I return a fraction; give me a fraction—I return a number. No completed collection of “all rationals as an object” is required for this; only a finite-step traversal is needed. Therefore the countability of ℚ costs not a single axiom: neither choice, nor infinity, nor even the excluded middle.

*Countability is the role “being enumerable,” realized by a constructive rule-traversal (`enum_QPos`); it is an executable procedure, not a size label of a ready set.*

## The Diagonal as a Rule of Distinction

Let us pass to binary processes—functions $ℕ \to \{0,1\}$ (or $ℕ\to\mathtt{bool}$). Let $f$ be any enumeration of such processes, $f : ℕ \to (ℕ\to\mathtt{bool})$. We build the *diagonal*: a process $d$ that at the point $n$ takes the value of $f(n)$ at the same point $n$ and *flips* it,

$$
d(n) \;=\; \mathrm{flip}\bigl(f(n)(n)\bigr).
$$

Then $d$ differs from every $f(n)$ at least at the point $n$: by construction $d(n)\neq
f(n)(n)$.[^3]

The diagonal is a *rule*, not a size. Give it an enumeration—it returns a *fresh* process that is not in the enumeration. It works as a *refuter*: it generates difference on demand, constructively, by one bit flip at each stage. Here there is as yet neither an “uncountable set” nor a cardinal—there is only a procedure that, for any $ℕ$-indexed enumeration, builds a process different from every row; at each finite front this is seen as a finite set of differences already presented.

*The diagonal is a role-refuter: a rule that constructively generates a process different from every enumerated one. At this level there are 0 axioms, a pure generating step.*

## Uncountability as a Rule about Processes

From `diagonal_differs` it follows at once: no enumeration *exhausts* the binary processes—for any $f$ the diagonal $d$ is equal to no $f(n)$. This is Cantor’s result over $2^{ℕ}$.[^4] Here $2^{ℕ}$ is the *space of binary processes*, not an already built power set $\mathcal{P}(ℕ)$ in the ZFC sense (10.3 will continue this motif). For the real numbers the same device works in continuous form—*trisection*: from an enumeration of the points of $[0,1]$ one builds a nested sequence of intervals that cuts off every enumerated point, and the process it determines lies in $[0,1]$ but outside the enumeration. This is how one proves that the interval is uncountable.[^5] The price depends on what is known about the rate of convergence of the enumerated processes. If the rate is given, there are no assumptions. If it is known only that the processes converge, the rate has to be extracted from the convergence condition itself: with excluded middle, the *least* rate is extracted—the witness is unique; without excluded middle, some rate is taken, and this costs L4 at full strength.

Here is where the honest boundary runs—and it lies neither between “the step” and “the quantifier” nor between *binary processes* and the *real interval*. Over $2^{ℕ}$ everything is constructive, including the quantifier $\forall f$: `binary_processes_not_enumerable` and `cantor_for_processes` are proved by a pure application of the 0-axiom `diagonal_differs`, without L3. The *real* trisection version is constructive as well: for a given rate of convergence of the enumerated processes, the formal theorem of the uncountability of $[0,1]$ has been checked with the command `Print Assumptions` and rests on no assumption at all—the difference between the diagonal process and every member of the enumeration is exhibited by an explicit stable gap, without classical resolution. In other words, both diagonal results are free of axioms; L3 measures out the next step—the dichotomy of the completed side (Chapter 4.5).

Uncountability, then, is not the size $2^{\aleph_0}$ of some ready set but a *rule*: “processes resist every enumeration.” This rule is constructive in full—both over binary processes and over the processes of the interval with a given rate of convergence; the law of excluded middle is needed where the rate has to be extracted, and where the completed side is classified *as a whole*.

*Uncountability is the role “resisting enumeration”: for any traversal, the rule-diagonal generates a process outside it. The rule is constructive in full (0 axioms)—over $2^{ℕ}$ and over the interval at a given rate of convergence; what is classical (L3) is the dichotomy of the completed side. The price enters with the question about the whole totality at once.*

## E/R/R Analysis

| **Layer** | **Content** |
|---|---|
| *Rules* (L5) | the rule-traversal (enumeration-bijection, Calkin–Wilf); the rule-distinction (the diagonal over bits, trisection over intervals) |
| *Roles* (L4) | countability ${}={}$ the role “enumerable”; uncountability ${}={}$ the role “resists enumeration”; the diagonal ${}={}$ the role-refuter |
| *Elements* (L1${}+{}$P4) | at each stage, a finite datum: a rational (a node of the tree), a finite bit/path, a nested interval; the “uncountable set” is not a completed Element |

**Well-formedness.** The traversal is well-formed as a bijection (injectivity ${}+{}$ surjectivity,
`Q_positive_countable`); the diagonal is well-formed as a total function different from every row (`diagonal_differs`).

**What it yields.** The countability of ℚ is an executable procedure (0 axioms); Cantor’s result over $2^{ℕ}$ is a consequence of the 0-axiom diagonal; the uncountability of $[0,1]$ is a trisection theorem, likewise without assumptions.

**Diagnosis.** In the P4 ontology of ToS, $\aleph_0$ and $2^{\aleph_0}$ *as cardinal-objects* are a reification of the role of comparison. The question “what is the size of the continuum as a thing” substitutes an Element (a cardinal-number) for a role (resistance to enumeration).

**Honest boundaries.** The asymmetry of the axioms is not cosmetic: the constructive core (the traversal, the diagonal, the trisection) and the classical superstructure (the dichotomy of the completed side) are separated exactly by the boundary of P4. ToS does not build completed $\aleph$-cardinals; “the cardinality of the continuum as a number” is here not an object but a role-limit question.

*Countability is a constructive rule-traversal; uncountability is a rule-resistance, likewise constructive; only the classification of the completed side is classical. Cardinal-numbers are reified roles of comparison, not Elements.*

## Summary and Transition

Countability and uncountability have ceased to be sizes of ready sets. The countability of ℚ is a constructive traversal (`enum_QPos`, 0 axioms); uncountability is the rule-diagonal (`diagonal_differs`, 0 axioms at the step), carried to a statement about the interval by trisection (`unit_interval_uncountable_trisect_v2`, likewise 0 axioms). Classical logic enters later—in the dichotomy of the completed side, where the question is asked about the whole totality at once. The finitization boundary and the boundary of constructivity are two lines: Part X will keep returning to this observation, and Chapter 20.1 draws it together.

Chapter 10.3 will take the next step: *comparing* cardinalities without the Axiom of Choice. If countability and uncountability are roles, then their ordering (*injection* as “$\le$”) is a rule; Schröder–Bernstein makes this $\le$ antisymmetric up to bijection, and Cantor’s general theorem shows that there is no maximal cardinality—and all this without choice.

*Countability is an executable traversal, uncountability a resistance to enumeration; both are rules about processes, not sizes of completed sets. The constructive core is free of axioms; classical logic measures out exactly the classification of the completed side—not a step more.*

---

[^1]: Countability: `Countability_Q.v`, header “AXIOMS: NONE (not even classic!)”. The diagonal: `diagonal_differs` (`ProcessDiagonal.v`)—the file explicitly prints `Print Assumptions` and gets “Closed under the global context.” The uncountability of $[0,1]$: `unit_interval_uncountable_trisect_v2` (`ShrinkingIntervals_ERR.v`)—`Print Assumptions` gives “Closed under the global context.” The dichotomy: `process_continuum_hypothesis` (`ProcessContinuumHypothesis.v`)—`classic` (L3) and `L4_witness`.
[^2]: `enum_QPos` (`Countability_Q.v`): $ℕ \to$ irreducible positive pairs; `enum_injective` and `enum_surjective` give a bijection, assembled in `Q_positive_countable`; the signed extension to all of $ℚ$ is `enum_Q`. Fully constructive, **0 axioms**.
[^3]: `diagonal` and `diagonal_differs` (`ProcessDiagonal.v`): $\forall f n,\ \lnot \texttt{bp\_eq} (\texttt{diagonal}  f) (f n)$. Only the fact that `flip` (Boolean negation) leaves no value in place is used (`flip_neq`: $\texttt{flip}\ b \neq b$); **0 axioms**—the file prints this.
[^4]: `binary_processes_not_enumerable` and `cantor_for_processes` (`ProcessDiagonal.v`)—both rest on the 0-axiom `diagonal_differs`.
[^5]: `unit_interval_uncountable_trisect_v2` (`ShrinkingIntervals_ERR.v`) is the main theorem of the file: no *regular* enumeration (each member a process in $[0,1]$ with the bound $|R_m - R_k| \le 1/m + 1/k$) exhausts the processes of the interval. There are no assumptions: the file imports the classical module, but `classic` is not applied in the proof. In `UnitIntervalUncountableGeneral.v` the condition is weakened. Any given rate of convergence: `unit_interval_uncountable_modulated`, 0 axioms. Arbitrary convergent processes: `unit_interval_uncountable_general_definite` (from excluded middle and the extraction of a unique witness as premises, 0 axioms) and `unit_interval_uncountable_general` (without excluded middle; the price is one `L4_witness`).

---

Part: [[10 Set Theory without the Axiom of Choice|Part X. Set Theory without the Axiom of Choice]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/10 Set Theory without the Axiom of Choice/01 Set as a System Not an Object|Chapter 1. Set as a System, Not an Object]] · [[math/Volume/10 Set Theory without the Axiom of Choice/03 Comparing Cardinalities without Choice Schroeder Bernstein and Cantor|Chapter 3. Comparing Cardinalities without Choice: Schröder–Bernstein and Cantor’s Theorem]] →
