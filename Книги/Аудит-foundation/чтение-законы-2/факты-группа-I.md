# Механические факты, группа I — Исключённое третье и Непротиворечие

Подсказки, не истина. Отметка пробы — повод посмотреть; она бывает и безобидной.

| Файл | строк | Qed | строка STATUS | утверждений на допущениях | отметок пробы |
|---|---|---|---|---|---|
| DeterminacyAscent.v | 119 | 6 | STATUS: 6 Qed, 0 Admitted, 0 axioms | 0 из 9 | 0 |
| H1CubicConstructivity.v | 178 | 13 | STATUS: 13 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralCbrt) | 0 из 16 | 4 |
| H1GeneralDegreeConstructivity.v | 183 | 15 | STATUS: 15 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralRoot) | 0 из 17 | 0 |
| H1RationalDegreeUniform.v | 179 | 14 | STATUS: 14 Qed, 0 Admitted, 0 axioms  (builds on stdlib.GeneralRoot + foundation.H1GeneralDegreeConstructivity | 0 из 16 | 0 |
| HierarchyDepthLadder.v | 71 | 4 | STATUS: 4 Qed, 0 Admitted, 0 axioms | 0 из 5 | 2 |
| RoleLimitSpecies.v | 475 | 39 | STATUS: 39 Qed, 0 Admitted, 0 axioms beyond `classic` (L3) | 4 из 53 | 3 |
| KnowledgeDistinctionGrounding.v | 208 | 12 | STATUS: 12 Qed, 0 Admitted, 0 axioms | 0 из 14 | 8 |
| ChiralityFromL2.v | 286 | 17 | STATUS: 17 Qed, 0 Admitted, 0 new axioms | 0 из 20 | 5 |
| L2DiracSynthesis.v | 144 | 9 | STATUS:    9 Qed, 0 Admitted, 0 new axioms | 0 из 9 | 5 |
| BitString.v | 90 | 7 | STATUS: 7 Qed, 0 Admitted, 0 axioms | 0 из 15 | 1 |
| BitStringCount.v | 402 | 30 | STATUS: 30 Qed, 0 Admitted, 0 axioms | 0 из 33 | 1 |
| ThetaFromL2L3.v | 236 | 13 | STATUS:   13 Qed, 0 Admitted, 0 new axioms | 0 из 17 | 0 |

## DeterminacyAscent.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.

## H1CubicConstructivity.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `cube_rolelimit_2` стр. 135 — ALIAS; `cube_rolelimit_3` стр. 138 — ALIAS; `cube_rolelimit_5` стр. 141 — ALIAS; `cube_rolelimit_9` стр. 145 — ALIAS.

## H1GeneralDegreeConstructivity.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.

## H1RationalDegreeUniform.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.

## HierarchyDepthLadder.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `level0_decidable` стр. 38 — ALIAS; `level1_decision_is_LPO` стр. 46 — TAUT.

## RoleLimitSpecies.v

На допущениях: `not_regular_singular` (стр. 56:  classic), `species_dichotomy` (стр. 68:  classic), `ns_is_classified` (стр. 440:  classic), `role_limit_species_capstone` (стр. 447:  classic).
Отметки пробы: `not_regular_singular` стр. 56 — EQV; `species_dichotomy` стр. 68 — EQV; `ns_is_classified` стр. 440 — EQV.

## KnowledgeDistinctionGrounding.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `unknown_claims_nothing` стр. 90 — COMP,UNUSEDV (не читается: #0 data: Distinction.Distinction); `positive_side_claimed` стр. 94 — TAUT; `negative_side_claimed` стр. 98 — TAUT; `settled_no_both` стр. 108 — EQV; `claim_grounds_exclusion` стр. 113 — EQV; `knowable_not_yet_known` стр. 125 — PART; `settled_knowledge_persists` стр. 131 — ALIAS; `knowledge_is_distinction` стр. 170 — PART.

## ChiralityFromL2.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `sm_is_chiral_strong` стр. 47 — DUP; `vectorlike_not_chiral` стр. 69 — DUP; `L2_implies_chirality` стр. 101 — UNUSED (не читается: #0 prop: forall A : Prop, ~ (A /\ ~ A)); `vectorlike_rejected` стр. 119 — DUP,ALIAS; `sm_passes_chirality` стр. 124 — DUP,ALIAS.

## L2DiracSynthesis.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `chain_step1_L2_to_chirality` стр. 43 — ALIAS; `chain_step2_chirality_to_spin` стр. 52 — ALIAS; `chain_step3_spin_to_dirac` стр. 60 — ALIAS; `chain_step4_lattice_zero_mode` стр. 68 — ALIAS; `no_chirality_no_dirac` стр. 78 — ALIAS.

## BitString.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `add_bit_increments_length` стр. 56 — UNUSEDV (не читается: #0 data: BitString.Bit).

## BitStringCount.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `one_bit_is_least_positive_count` стр. 144 — TAUT.

## ThetaFromL2L3.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.
