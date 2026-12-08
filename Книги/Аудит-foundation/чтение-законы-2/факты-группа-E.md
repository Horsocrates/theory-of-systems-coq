# Механические факты, группа E — Порядок I: L5, уровни, стрела

Подсказки, не истина. Отметка пробы — повод посмотреть; она бывает и безобидной.

| Файл | строк | Qed | строка STATUS | утверждений на допущениях | отметок пробы |
|---|---|---|---|---|---|
| L5_Conservation.v | 223 | 24 | (* STATUS: 24 Qed, 0 Admitted, 0 axioms *) | 0 из 32 | 1 |
| L5_CoreSynthesis.v | 153 | 15 | (* STATUS: 15 Qed, 0 Admitted, 0 axioms *) | 0 из 20 | 0 |
| L5_Indivisible.v | 243 | 20 | STATUS: 20 Qed, 0 Admitted, 0 axioms | 0 из 32 | 1 |
| L5_NatFromHierarchy.v | 115 | 15 | (* STATUS: 15 Qed, 0 Admitted, 0 axioms *) | 0 из 23 | 0 |
| L5_PhasesSynthesis.v | 85 | 8 | (* STATUS: 8 Qed, 0 Admitted, 0 axioms *) | 0 из 11 | 3 |
| L5_StructurePreservation.v | 143 | 15 | (* STATUS: 15 Qed, 0 Admitted, 0 axioms *) | 0 из 25 | 0 |
| L5CausalOrder.v | 164 | 10 | STATUS:   10 Qed, 0 Admitted, 0 new axioms | 0 из 15 | 0 |
| LevelAscent.v | 362 | 26 | STATUS: 26 Qed, 0 Admitted, 0 axioms | 0 из 28 | 0 |
| LevelStructure.v | 47 | 5 | STATUS:   5 Qed, 0 Admitted, 0 new axioms | 0 из 9 | 0 |
| NestedDimensionsOpenTower.v | 185 | 12 | STATUS: 12 Qed, 0 Admitted, 0 axioms  (self-contained: Stdlib only; Level replicated from Core_ERR) | 0 из 19 | 1 |
| ArrowFromDistinction.v | 203 | 16 | STATUS: 16 Qed, 0 Admitted, 0 new axioms | 0 из 22 | 7 |
| CausalStructureSynthesis.v | 166 | 8 | STATUS:    8 Qed, 0 Admitted, 0 new axioms | 0 из 8 | 5 |
| GaugeLevelSeparation.v | 114 | 10 | STATUS: 10 Qed, 0 Admitted, 0 new axioms | 0 из 14 | 1 |

## L5_Conservation.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `conservation_monotone` стр. 149 — UNUSED (не читается: #4 prop: L5_Conservation.L5_pres D).

## L5_CoreSynthesis.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.

## L5_Indivisible.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `L5_implies_indivisible` стр. 144 — UNUSED (не читается: #1 prop: L5_Indivisible.L5_monotone L5_Indivisible.H1 ;; #2 ).

## L5_NatFromHierarchy.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.

## L5_PhasesSynthesis.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `synth_ph6_resolution_total` стр. 56 — UNUSEDV (не читается: #1 data: list nat); `synth_ph6_resolution_deterministic` стр. 60 — EMPTY; `phases_consistent` стр. 80 — UNUSED (не читается: #0 prop: L5_PhasesSynthesis.SContent <> L5_PhasesSynthesis.S).

## L5_StructurePreservation.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.

## L5CausalOrder.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.

## LevelAscent.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.

## LevelStructure.v

На допущениях: нет — все утверждения файла без аксиом.
Отметок пробы нет.

## NestedDimensionsOpenTower.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `floor_L1` стр. 115 — TAUT.

## ArrowFromDistinction.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `time_goes_forward` стр. 61 — EQV; `entropy_increases` стр. 82 — DUP,EQV; `second_law` стр. 88 — TAUT; `entropy_monotone` стр. 93 — TAUT; `distinction_creates_arrow` стр. 127 — UNUSED (не читается: #0 prop: exists _ : Distinction.Distinction, True); `thermodynamic_arrow` стр. 160 — DUP,EQV,ALIAS; `cosmological_arrow` стр. 165 — ALIAS.

## CausalStructureSynthesis.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `step1_L5_to_partial_order` стр. 32 — ALIAS; `step4_one_time_dimension` стр. 84 — ALIAS; `step4_signature_3plus1` стр. 89 — EMPTY; `no_backward_causation` стр. 126 — ALIAS; `not_euclidean` стр. 139 — ALIAS.

## GaugeLevelSeparation.v

На допущениях: нет — все утверждения файла без аксиом.
Отметки пробы: `separation_not_confinement` стр. 79 — UNUSED (не читается: #1 prop: QArith_base.Qlt {| QArith_base.Qnum := BinNums.Z0; ).
