// Второе чтение (порядок 96-а): остальные файлы кластера «Законы Логики».
// Строит по группе файл механических фактов: строки, Qed, строка STATUS, отметки пробы, утверждения на допущениях.
//   node rd2-facts.cjs           — пишет чтение-законы-2/факты-группа-<буква>.md для всех групп
const fs = require('fs');
const path = require('path');
const NL = String.fromCharCode(10);
const CR = String.fromCharCode(13);
const TAB = String.fromCharCode(9);
const R = 'C:/Users/abary/OneDrive/Desktop/theory-of-systems-coq/';
const OUT = R + 'Книги/Аудит-foundation/чтение-законы-2/';
const GROUPS = {
  E: { title: 'Порядок I: L5, уровни, стрела', files: ['L5_Conservation', 'L5_CoreSynthesis', 'L5_Indivisible', 'L5_NatFromHierarchy', 'L5_PhasesSynthesis', 'L5_StructurePreservation', 'L5CausalOrder', 'LevelAscent', 'LevelStructure', 'NestedDimensionsOpenTower', 'ArrowFromDistinction', 'CausalStructureSynthesis', 'GaugeLevelSeparation'] },
  F: { title: 'Порядок II: E/R/R, наблюдатель, время, фон', files: ['BackgroundIndependence', 'DiffeoIsRelabeling', 'ERRBeingAndStatus', 'ERRDynamics', 'ERRDynamicsArrow', 'ObserverFoundation', 'ObserverSynthesis', 'ObserverSystemTime', 'QuantumGravityCategoryError', 'StatusFromERR', 'TimeFromObservation', 'KnowledgeInteraction', 'ComparisonLevels', 'ConnectionClosesGap'] },
  G: { title: 'Тождество', files: ['DOFCounting', 'DoublyStochasticForkBridge', 'GaugeFromDistinctionSynthesis', 'L1_DoublyStochastic', 'MetricDOFJustification', 'TeleportationCarrierSwap', 'DistinctionRepetition', 'GaugePositReduction', 'NestedDistinction', 'NontrivialDepth'] },
  H: { title: 'Достаточное основание и Логика в целом', files: ['AsymptoticFreedomBound', 'GenerationsFromL4', 'GenerationsPositReduction', 'GenerationsSynthesis', 'KnowledgeBelief', 'VariationalEinsteinSourced', 'ERRLawsCorrespondence', 'IndivisibleDistinction', 'KnowledgeReasoningLaws', 'ZFCAxiomLedger', 'ERRKnowledgeBase'] },
  I: { title: 'Исключённое третье и Непротиворечие', files: ['DeterminacyAscent', 'H1CubicConstructivity', 'H1GeneralDegreeConstructivity', 'H1RationalDegreeUniform', 'HierarchyDepthLadder', 'RoleLimitSpecies', 'KnowledgeDistinctionGrounding', 'ChiralityFromL2', 'L2DiracSynthesis', 'BitString', 'BitStringCount', 'ThetaFromL2L3'] },
};
const split = (p) => fs.readFileSync(p, 'utf8').split(CR).join('').split(NL).map((l) => l.split(TAB));
const pa = split('C:/Users/abary/tos-audit-build/pa-all.tsv');
const mech = split(R + 'Книги/Аудит-foundation/механический-слой.tsv');
const stripComments = (t) => { let s = '', d = 0; for (let i = 0; i < t.length; i++) { if (t.startsWith('(*', i)) { d++; i++; } else if (d > 0 && t.startsWith('*)', i)) { d--; i++; } else if (d === 0) s += t[i]; } return s; };
fs.mkdirSync(OUT, { recursive: true });
let all = 0;
const seen = new Set();
for (const g of Object.keys(GROUPS)) {
  const o = ['# Механические факты, группа ' + g + ' — ' + GROUPS[g].title, '',
    'Подсказки, не истина. Отметка пробы — повод посмотреть; она бывает и безобидной.', '',
    '| Файл | строк | Qed | строка STATUS | утверждений на допущениях | отметок пробы |', '|---|---|---|---|---|---|'];
  const detail = [];
  let lines = 0;
  for (const b of GROUPS[g].files) {
    if (seen.has(b)) throw new Error('файл в двух группах: ' + b);
    seen.add(b);
    const rel = 'src/foundation/' + b + '.v';
    const t = fs.readFileSync(R + rel, 'utf8');
    const n = t.split(NL).length; lines += n; all++;
    const qed = stripComments(t).split('Qed.').length - 1;
    const st = (t.split(NL).find((l) => l.indexOf('STATUS:') >= 0) || '(строки STATUS нет)').split(CR).join('').trim().slice(0, 110);
    const paRows = pa.filter((r) => r[0] === rel);
    const ax = paRows.filter((r) => r[4] && r[4].indexOf('Closed under the global context') < 0);
    const marks = mech.filter((r) => r[0] === rel);
    o.push('| ' + b + '.v | ' + n + ' | ' + qed + ' | ' + st.split('|').join('/') + ' | ' + ax.length + ' из ' + paRows.length + ' | ' + marks.length + ' |');
    detail.push('', '## ' + b + '.v', '');
    detail.push(ax.length ? 'На допущениях: ' + ax.map((r) => '`' + r[3] + '` (стр. ' + r[1] + ': ' + (r[4].indexOf('L4_witness') >= 0 ? 'L4_witness' : '') + (r[4].indexOf('classic') >= 0 ? ' classic' : '') + (r[4].indexOf('L4_witness') < 0 && r[4].indexOf('classic') < 0 ? r[4].slice(0, 60) : '') + ')').join(', ') + '.' : 'На допущениях: нет — все утверждения файла без аксиом.');
    detail.push(marks.length ? 'Отметки пробы: ' + marks.map((r) => '`' + r[3] + '` стр. ' + r[1] + ' — ' + r[4] + (r[6] ? ' (не читается: ' + r[6].slice(0, 60) + ')' : '')).join('; ') + '.' : 'Отметок пробы нет.');
  }
  fs.writeFileSync(OUT + 'факты-группа-' + g + '.md', o.concat(detail).join(NL) + NL);
  console.log('группа ' + g + ': файлов ' + GROUPS[g].files.length + ', строк ' + lines);
}
console.log('всего файлов: ' + all);
