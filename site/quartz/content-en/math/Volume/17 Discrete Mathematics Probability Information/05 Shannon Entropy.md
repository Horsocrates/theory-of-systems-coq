---
title: "Chapter 5. Shannon Entropy"
lang: en
translationOf: "math/Том Математика/17 Дискретная математика, вероятность, информация/05 Энтропия Шеннона.md"
sourceBlob: 9c4ba29e7f802f6a051a2395e87f6cae9460d02a
translated: 2026-12-16
status: draft
---

## Where the Chapter Stands

Combinatorics counted distinctions (Chapter 1), probability distributed them (Chapter 3), the Markov process mixed them (Chapter 4). Shannon entropy *measures* them: it is the quantitative measure of acts of distinction—the central thread of the part.

*The flagship: information is the number of acts of distinction, and Shannon entropy is the **unique** measure of distinctions with four rules: addition for independent systems, the normalization $H(2)=1$, growth with the number of outcomes, and grouping. On the powers of two it is an exact number, an Element; in the general case it is a process, and already for three equiprobable outcomes it is a role-limit. Uniqueness is machine-proved for all rational distributions.*

Entropy is $H=-\sum_i p_i \log p_i$. The chapter leads from “entropy as a count of distinctions” through the measures of connection (mutual information, KL, cross-entropy) to the uniqueness theorem and closes with the finitization boundary: the dyadic is exact (Element), the irrational (the trit) is a role-limit, and Landauer’s principle links information with physics.

## Entropy as the Number of Distinctions

At the base is an identity of counting. To distinguish one of $2^n$ equiprobable outcomes means to ask $n$ binary questions; the number of configurations is $2^n$, and the entropy is exactly $n$ bits, that is, $n$ acts of distinction[^1]. This gives entropy a direct ToS meaning: it is about the *number of distinctions* needed to specify an outcome, not about “disorder.”

Hence at once two structural properties. The number of configurations is *multiplicative* over independent systems ($2^{n+m}=2^n\cdot 2^m$), and entropy is *additive* ($n+m$ bits for a pair of independent systems)[^2]. The information content of a single outcome (for $p>0$) is $-\log p$, and a certain outcome ($p=1$) carries zero information[^3]—one who already knows distinguishes nothing.

## Measures of Connection: Mutual Information, KL, Cross-Entropy

Over entropy a family of measures of connection is built, and all of them are structural identities over ℚ (with an abstract $\log$ as a parameter: for these identities a logarithmic symbol and the algebra of *differences* of entropies suffice): mutual information $I(X;Y)=H(X)+H(Y)-H(X,Y)$ is symmetric; the Kullback–Leibler divergence vanishes on coinciding distributions; the cross-entropy of a distribution with itself coincides with its entropy; the chain rule works[^4]. These identities are the rules by which distinctions are *connected* between systems: how many distinctions are shared, how many are redundant.

The inequalities are proved without the logarithm at all. If a distribution is given by integers $n_1,\dots,n_k$ with sum $N$, then $N\cdot H$ is the logarithm of the fraction $N^N/\prod n_i^{n_i}$, and the comparison of entropies becomes a comparison of two integers. Gibbs’ inequality ($D_{KL}\ge 0$, with equality only for coinciding distributions) is a comparison of products of powers. From it: the uniform distribution has the greatest entropy, and only it; mutual information is nonnegative and equals zero exactly for independent systems[^8].

## Entropy Is the Unique Measure

Why exactly $-\sum p_i\log p_i$ and not some other formula? Because there is no other measure with the same rules. The proof goes in two steps: first equiprobable outcomes, then all rational distributions.

Take a measure $f$ on “$n$ equiprobable outcomes,” additive under independent union ($f(m n)=f(m)+f(n)$) and normalized by a fair coin ($f(2)=1$). Then it is *forced* to coincide with $\log_2$ on the whole multiplicative lattice: $f(2^k)=k$, and in general $f(b^k)=k f(b)$—this is proved, and any two such measures coincide on the dyadic lattice[^5].

*Additivity is the same as in the counting of distinctions (Section 5.2): the information of independent systems adds up. On the powers of two it and normalization suffice.*

Outside the powers of two the two rules are not enough: they leave $f(3)$ free. For example, “how many times $n$ is divisible by two” is an additive and normalized measure with $f(3)=0$. A third rule is needed—*growth*: more outcomes, no less information. And here the finitization boundary enters. A rational measure with the three rules does not exist: $f(3)=a/b$ would give $2^a=3^b$. The measure exists as a *process*: at stage $k$ one takes the number of binary digits of $n^{2^k}$ minus one, divided by $2^k$, and the error of the stage is at most $1/2^k$. Such a measure is unique on all $n$[^9].

It remains to pass from equiprobable outcomes to any rational distribution. This is done by the fourth rule, *grouping*: to name one of $N$ equiprobable outcomes is to name its group and then its place in it. The rule forces $H(n_1,\dots,n_k)=\log_2 N-\sum \tfrac{n_i}{N}\log_2 n_i$, that is, $-\sum p_i\log_2 p_i$. A measure with these four rules exists, and it is unique—on all rational distributions[^10]. Continuity is not needed for this: the distributions are rational, and the values are processes.

## The Dyadic Is an Element, the Irrational a Role-Limit; Landauer

Where does entropy cross the finitization boundary? Along the decidability of the logarithm. The dyadic case is exact: $\log_2 2^k = k$—a finite bit length, Element. The trit case is not: $\log_2 3$ is irrational, it has no finite bit representation, it is a role-limit[^6]. There is a rule, and every stage of it is a rational number; there is no rational number that would fill this role. Comparing $\log_2 n$ with a fraction $a/b$ can moreover be done in one finite step: it is a comparison of the integers $2^a$ and $n^b$[^9].

The same holds for the entropy of a distribution: whether it equals some fraction is decided by a single computation—whether $N^N/\prod n_i^{n_i}$ is a power of two. The shares themselves need not be powers of two: for the shares $9, 8, 6, 1$ out of $24$ the entropy equals exactly $\tfrac74$, as for $\tfrac12,\tfrac14,\tfrac18,\tfrac18$. An Element is determined by equality to a finite datum, not by the form of the record[^11].

And entropy is linked with physics: Landauer’s principle—the erasure of one bit has an energy cost, in physical units $kT\ln 2$[^7]. Information is not an abstraction: an act of distinction has an energy cost, and this links the part with physics.

## E/R/R Analysis: Entropy as a System

Let us analyze by E/R/R in the generating order Rules $\to$ Roles $\to$ Elements.

**Rules (L5).** The holding rules are the rules of the measure of information: additivity under independent union, normalization, growth with the number of outcomes, grouping; from them the uniqueness theorem forces the form $-\sum p\log p$. Information is a quantity *structured by a logarithmic Rule*: a rule that translates the multiplication of configurations into the addition of measures.

**Roles (L4).** Entropy is the role-measure of uncertainty; mutual information, KL, and cross-entropy are roles of connections between systems; the dyadic value is an Element role (exact bits), the irrational one a role-limit role (a process).

**Elements (L1 + P4).** The bearers are finite distributions over ℚ, concrete numbers of configurations $2^n$, dyadic lengths. Under P4 it is they that are actual; the true $\log_2$ of the non-dyadic (the trit) and the full real-valued measure are role-limits, not completed objects. A distribution whose probabilities are themselves processes with a positive rational lower bound stands on the role-limit side: its entropy and the Kullback–Leibler divergence are processes, and Gibbs’ inequality is proved for them[^8].

**Well-formedness check.** The axioms of the measure and the uniqueness theorem are Rules; entropy and the measures of connection are Roles; finite distributions and dyadic lengths are Elements; there are no overlaps. There is no self-application: the axioms of the measure stand above the distributions.

**What the analysis yields.** It unfolds the flagship: entropy is the number of acts of distinction, and it is unique precisely because the logarithm is the unique *increasing* function that translates the multiplicativity of configurations into the additivity of the measure. And it names the boundary: the dyadic is exact (Element), the irrational is a role-limit; the same finitization boundary, now in the very measure of information.

The Shannon measure is statistical: it is about a *distribution*. In the next chapter a second measure of information appears—the algorithmic, Kolmogorov measure: about a *concrete string*—and we will build a bridge between the two measures on the two sides of the boundary.

---

[^1]: `entropy_count_is_definitional` (in `src/foundation/EntropyCountDefinitional.v`, 5 `Qed`): `config_count` ($n \mapsto 2^n$), `entropy_bits` ($n \mapsto n$), and $2^{\mathtt{entropy\_bits}\;n}=\mathtt{config\_count}\;n$—entropy is the $\log_2$ of the number of configurations *by the definition of counting*. Machine-checked, 0 axioms.
[^2]: `W_multiplicative` and `entropy_additive` (in `src/foundation/EntropyCountDefinitional.v`, 5 `Qed`): the number of configurations is multiplicative, entropy is additive under independent union. Machine-checked, 0 axioms.
[^3]: `info_content` ($p \mapsto -\log p$ for $p>0$) and `info_content_certain` ($-\log 1 = 0$, in `src/stdlib/InformationTheory.v`, 20 `Qed`). Zero probability is a boundary, excluded case (the content is unbounded), not a finite Element content. Machine-checked, 0 axioms.
[^4]: `mutual_info` ($=H_x+H_y-H_{xy}$, `mutual_info_symmetric`), `kl_divergence` (`kl_divergence_self_zero`—precisely the *self*-zero $D_{KL}(p\|p)=0$), `cross_entropy` (`cross_entropy_self_eq_entropy`), `chain_rule_entropy`, `mutual_info_via_cond` (in `src/stdlib/InformationTheory.v`, 20 `Qed`), and on three sample states of four modes the linear entropy grows from the pure state to the uniform one—`information_from_modes_synthesis` (in `src/information/InformationFromModes.v`, 11 `Qed`). Machine-checked, 0 axioms.
[^5]: `f_two_pow` ($f(2^k)=k$), `f_pow_self` ($f(b^k)=k f(b)$), `uniqueness_dyadic` (any two additive normalized measures coincide on $2^k$)—in `src/information/ShannonUniqueness.v` (9 `Qed`). Machine-checked, 0 axioms.
[^6]: `src/stdlib/ShannonSynthesis.v` (6 `Qed`): the dyadic ($2^k$) is an Element (an exact length of $k$ bits), the trit case ($\log_2 3$) is a role-limit (irrational); it relies on `src/stdlib/DyadicBits.v` (6 `Qed`, `log2_3_irrational`); that no fraction is the limit of the process is `no_rational_fills_log_three` (in `src/information/LogarithmProcess.v`, 25 `Qed`). For the rational measure $S_2$ of Chapter 4 the maximum at $\tfrac12$ is proved on the whole segment: `binary_entropy_max`, strictly—`binary_entropy_strict_below` (in `src/information/ChannelCapacity.v`, 13 `Qed`). Machine-checked, 0 axioms.
[^7]: `src/information/LandauerConnection.v` (8 `Qed`): what is machine-closed is the *proportionality structure* of the erasure cost—$\mathtt{landauer\_cost}\;T\;b = T\cdot b$ (the cost is $\propto T$, $\propto$ the number of bits, zero at $T=0$; `landauer_cost`, `landauer_connection_synthesis`); the factor $k\ln 2$ is absorbed into natural units. This is a structural/symbolic law linking information and energy, not a full thermodynamic model—a bridge to physics. Machine-checked, 0 axioms.
[^8]: `gibbs`, `gibbs_equality`, `uniform_is_greatest`, `uniform_is_the_only_greatest`, `mutual_information_nonneg`, `mutual_information_zero_iff`, `joint_at_most_the_sum` (in `src/information/EntropyInequalities.v`, 33 `Qed`)—in integers; for the entropy-process—`entropy_is_one_comparison` and `entropy_at_most_even`. The data-processing inequality is proved in whole-number form (`data_processing_inequality_whole`; after the logarithm it reads as $I(X;Z)\le I(X;Y)$), and Shannon entropy and Gibbs’ inequality $D_{KL}(P\|Q)\ge 0$ are carried over to distributions whose probabilities are Cauchy processes with a positive rational lower bound (`ProcessDist`, `real_shannon_ln`, `real_shannon_bits`, `real_kl_ln`, `real_gibbs_kl_nonneg`, `real_gibbs_bits_nonneg`)—in `src/information/ShannonSecondLawAndProcessDistributions.v` (52 `Qed`). Machine-checked, 0 axioms.
[^9]: `src/information/LogarithmProcess.v` (25 `Qed`): `additivity_leaves_three_free`, `no_rational_measure`, the process `lg` with the error `lg_settles`, `lg_is_a_measure`, the uniqueness `measure_is_unique`, the comparison with a fraction `lg_compared_with_a_fraction`. The clamp $1<f(3)<2$ in `src/information/ShannonUniqueness.v` (9 `Qed`, `mono_traps_three`) concerns a measure with all three rules, and there is no rational such measure; it is read as a statement about the process. Machine-checked, 0 axioms.
[^10]: `src/information/EntropyUniqueness.v` (19 `Qed`): `entropy_is_unique`, `shannon_is_an_entropy`, `shannon_is_the_only_one`; the error of a stage is `shannon_settles`, the dependence on probabilities alone is `shannon_by_frequencies`. Machine-checked, 0 axioms.
[^11]: `src/information/EntropyExactness.v` (12 `Qed`): `entropy_is_an_element_iff` and `exactness_is_decided`—the criterion and its computation, `entropy_value`—the value itself; examples are `entropy_of_9_8_6_1` and `entropy_of_three_is_no_element`. Machine-checked, 0 axioms.

---

Part: [[17 Discrete Mathematics Probability Information|Part XVII. Discrete Mathematics, Probability, Information]] · Volume: [[math/index|“Mathematics”]]

Navigation: ← [[math/Volume/17 Discrete Mathematics Probability Information/04 Random Processes and Markov Chains|Chapter 4. Random Processes and Markov Chains]] · [[math/Volume/17 Discrete Mathematics Probability Information/06 Kolmogorov Complexity and Algorithmic Information|Chapter 6. Kolmogorov Complexity and Algorithmic Information]] →
