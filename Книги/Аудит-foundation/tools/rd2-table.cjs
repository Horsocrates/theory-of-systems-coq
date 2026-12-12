// Второе чтение (порядок 96-а): сборка таблицы расхождений по 60 файлам кластера «Законы Логики».
// Читает findings.json (его пишет blk-findings.cjs с RD_DIR=…/read2/), копирует отчёты групп в хранилище,
// пишет находки.tsv и файл «06 Второе чтение … — таблица расхождений.md».
//   RD_DIR=C:/Users/abary/tos-audit-build/_fnd/read2/ node tools/blk-findings.cjs E F G H I
//   node tools/rd2-table.cjs
const fs = require('fs');
const NL = String.fromCharCode(10);
const CR = String.fromCharCode(13);
const TAB = String.fromCharCode(9);
const R = 'C:/Users/abary/OneDrive/Desktop/theory-of-systems-coq/';
const A = R + 'Книги/Аудит-foundation/';
const RD = 'C:/Users/abary/tos-audit-build/_fnd/read2/';
const OUT = A + 'чтение-законы-2/';
const GROUPS = [
  ['E', 'Порядок I: L5, уровни, стрела'],
  ['F', 'Порядок II: E/R/R, наблюдатель, время, фон'],
  ['G', 'Тождество'],
  ['H', 'Достаточное основание и Логика в целом'],
  ['I', 'Исключённое третье и Непротиворечие'],
];
// одна строка на файл с существенной находкой — написана аудитом по отчётам и сверена по файлам
const LINE = {
  'L5_CoreSynthesis.v': '`L5_grand_synthesis` — 17 конъюнктов о пяти вписанных списках под словами о стреле времени и втором начале.',
  'L5_Indivisible.v': '`L5_implies_indivisible` — посылки о монотонности L5 не читаются; заключение есть посылка о чувствительности, применённая к двум вписанным спискам.',
  'L5_PhasesSynthesis.v': '«Grand unification» — четыре не связанных факта; `synth_ph6_resolution_deterministic` есть x = x; `phases_consistent` — частный случай собственной посылки.',
  'LevelStructure.v': '«n_metric = 10 is DERIVED» — 10 есть значение вписанной формулы D(D+1)/2 при вписанном D = 4; `U1_is_level0` верно по определению.',
  'ArrowFromDistinction.v': '`second_law` при `entropy t := t` есть A -> A; `distinction_creates_arrow` не читает посылку о различении; асимметрия различения в доказательствах не участвует; правил, названных в шапке, в `src/` нет.',
  'CausalStructureSynthesis.v': '«Сигнатура Минковского вынуждена L5 + P4» — знаки (−,+,+,+) вписаны в определения; `step4_signature_3plus1` есть x = x; «цепочка» — конъюнкция независимых фактов.',
  'GaugeLevelSeparation.v': '`separation_not_confinement` — переменная «энергия» в заключение не входит; «разделение уровней» — вписанная таблица из трёх значений.',
  'BackgroundIndependence.v': '«Независимость от фона» — формула говорит одно: скалярное произведение не есть постоянная функция.',
  'DiffeoIsRelabeling.v': '«Диффеоморфизмы = Aut(E/R/R)» — группы автоморфизмов, P3 и L5 в формулах нет; доказана инвариантность суммы при перестановке меток.',
  'ERRBeingAndStatus.v': '«Лестница трёх уровней бытия вынуждена» — первый конъюнкт венца есть посылка раздела.',
  'ObserverSynthesis.v': '«Grand Synthesis» — 13 замкнутых вычислений на литералах; `void_unchanged` есть x = x; `logic_unchanged` — длина списка не убывает.',
  'ObserverSystemTime.v': '`no_causal_loop` читает только вписанное в определение `e <> f`; ацикличность и частичный порядок не доказаны.',
  'QuantumGravityCategoryError.v': '`category_error_is_irreflexivity` после развёртки есть A <-> A; «неперенормируемость = категорная ошибка» ни одной формулой не связана.',
  'StatusFromERR.v': '`uniqueness` не читает посылок о списке и о `find_primary`; «не более одного» и «ровно один» не доказаны.',
  'TimeFromObservation.v': '«Время — следствие наблюдения» — `moment := nat`; с наблюдением момент формулой не связан.',
  'KnowledgeInteraction.v': '`laws_universal` и `rules_tiered` равны посылкам раздела; «законы универсальны, правила ярусны» стоит в списке доказанного.',
  'ConnectionClosesGap.v': '«Квантовая теория — следствие Теории Систем» — суммы вписанных дробей (8 тождеств под 18 именами) и два списка; матриц и законов L1, L5 в формулах нет.',
  'DoublyStochasticForkBridge.v': '«L1-forced» матрица — файл `L1_DoublyStochastic.v` не импортирован, L1 в формулах нет.',
  'GaugeFromDistinctionSynthesis.v': 'Заголовок «SM = unique nested distinction» при доказанной в этом же файле неединственности (`valid_nd_does_not_force_231`); у `sm_minimal_depth2` граница стоит в посылке.',
  'TeleportationCarrierSwap.v': '«Тождество телепортации» — обратимость четырёх преобразований Паули (состояние Боба вписано определением `bob_pre`); «перенос-не-копия» без формулы.',
  'DistinctionRepetition.v': '«L1 forbids repetition» — определение без теоремы о законе; `is_minimal_nd` не содержит минимальности; `depth2_minimum_is_3` — проекция посылки, «ровно 3» в формуле нет.',
  'GaugePositReduction.v': '«Пол постулатов сосчитан = 3» — число листьев дерева, написанного рукой; `gauge_grounded` — конъюнкция трёх `True`.',
  'NestedDistinction.v': '«Двоичность» и «не меньше 3» названы обоснованными фактами; в файле это определения-ограничения.',
  'NontrivialDepth.v': '«Нетривиальность вынуждает [3,2,1]» — замкнутые вычисления и равенства 3 = 3 для вписанных констант.',
  'AsymptoticFreedomBound.v': '`N_strong_is_3` — три факта о подставленной тройке; условие асимптотической свободы тем же файлом доказано для всех N_c ≥ 2.',
  'GenerationsFromL4.v': '`L4_stops_at_3` — доказаны нижняя граница и арифметика; закона L4 в формуле нет.',
  'GenerationsPositReduction.v': '«Цена постулата сосчитана» — счёт листьев дерева, написанного рукой; нижняя граница и единственность минимума доказаны честно.',
  'GenerationsSynthesis.v': '`three_generations_derived` (первый конъюнкт) и `experimental_match` — 3 = 3 по определению константы.',
  'IndivisibleDistinction.v': '`all_four_necessary` — существование различения (дубль `every_prop_distinguishes`); `without_exhaustive_gap` — сама `classic`; в `quantization_from_distinction` различения нет.',
  'ERRKnowledgeBase.v': '«Закрытие десяти расхождений» — чтение вписанных чисел и таблиц: 0 = 0 и 1 = 1 под четырьмя именами, спецификация булева «меньше», «n < m влечёт n ≤ m».',
  'DeterminacyAscent.v': '`determinacy_ascent_height_is_omega` — ω = ω по определению индекса.',
  'HierarchyDepthLadder.v': '`level1_decision_is_LPO` — `decide_level1` есть формула LPO, записанная через `Level 1`; равносильность верна по определению.',
  'KnowledgeDistinctionGrounding.v': '`claim_grounds_exclusion` («L4») — то же поле `exclusive`, что `settled_no_both` («L2»); `knowable_not_yet_known` — поле исчерпания и `True` по определению.',
  'ChiralityFromL2.v': 'В `L2_implies_chirality` посылка-L2 отброшена (`intros _`); `chirality_respects_L2` есть A -> A.',
  'L2DiracSynthesis.v': '«Цепь L2 → хиральность → спин → Дирак, каждый шаг необходим» — конъюнкция независимых вычислений; первый шаг — «1 < 2» при вписанном `min_chiral_dim := 2`.',
  'ThetaFromL2L3.v': '«θ = 1 — теорема из L2 + L3» — θ² = 1 стоит посылкой; звенья цепи до sin²θ_W = 3/13 — тождества со вписанными числами.',
};
const QUEUE = [
  ['Числа «выведены»: поколения, цвет, угол смешивания', ['GenerationsFromL4.v', 'GenerationsSynthesis.v', 'GenerationsPositReduction.v', 'AsymptoticFreedomBound.v', 'ThetaFromL2L3.v']],
  ['Вложенное различение и калибровочная группа', ['NestedDistinction.v', 'NontrivialDepth.v', 'DistinctionRepetition.v', 'GaugeFromDistinctionSynthesis.v', 'GaugePositReduction.v']],
  ['Хиральность и уравнение Дирака', ['ChiralityFromL2.v', 'L2DiracSynthesis.v']],
  ['Стрела времени и своды L5', ['ArrowFromDistinction.v', 'L5_CoreSynthesis.v', 'L5_Indivisible.v', 'L5_PhasesSynthesis.v']],
  ['Причинность, уровни, сигнатура', ['CausalStructureSynthesis.v', 'LevelStructure.v', 'GaugeLevelSeparation.v']],
  ['Наблюдатель и время', ['ObserverSynthesis.v', 'ObserverSystemTime.v', 'TimeFromObservation.v']],
  ['Гравитация и фон', ['BackgroundIndependence.v', 'DiffeoIsRelabeling.v', 'QuantumGravityCategoryError.v']],
  ['Квантовая теория', ['ConnectionClosesGap.v', 'TeleportationCarrierSwap.v', 'DoublyStochasticForkBridge.v']],
  ['E/R/R и знание', ['ERRKnowledgeBase.v', 'ERRBeingAndStatus.v', 'StatusFromERR.v', 'KnowledgeInteraction.v', 'KnowledgeDistinctionGrounding.v']],
  ['Различение и определённость', ['IndivisibleDistinction.v', 'DeterminacyAscent.v', 'HierarchyDepthLadder.v']],
];
const findings = JSON.parse(fs.readFileSync(RD + 'findings.json', 'utf8'));
const groupsFiles = require('./rd2-groups.json');
const split = (p) => fs.readFileSync(p, 'utf8').split(CR).join('').split(NL).map((l) => l.split(TAB));
const pa = split('C:/Users/abary/tos-audit-build/pa-all.tsv');
const stripComments = (t) => { let s = '', d = 0; for (let i = 0; i < t.length; i++) { if (t.startsWith('(*', i)) { d++; i++; } else if (d > 0 && t.startsWith('*)', i)) { d--; i++; } else if (d === 0) s += t[i]; } return s; };
const per = new Map();
let totalLines = 0, totalQed = 0, onClassic = 0, onL4 = 0, filesClassic = new Set(), decls = 0;
for (const [g] of GROUPS) for (const b of groupsFiles[g]) {
  const f = b + '.v';
  const t = fs.readFileSync(R + 'src/foundation/' + f, 'utf8');
  const lines = t.split(NL).length; totalLines += lines;
  const qed = stripComments(t).split('Qed.').length - 1; totalQed += qed;
  const rows = pa.filter((r) => r[0] === 'src/foundation/' + f); decls += rows.length;
  for (const r of rows) { if (r[4] && r[4].indexOf('classic') >= 0) { onClassic++; filesClassic.add(f); } if (r[4] && r[4].indexOf('L4_witness') >= 0) onL4++; }
  const fs2 = findings.filter((x) => x.file === f);
  per.set(f, { g, lines, qed, s: fs2.filter((x) => x.weight === 'существенно').length, u: fs2.filter((x) => x.weight === 'умеренно').length, m: fs2.filter((x) => x.weight === 'мелко').length, q: fs2.filter((x) => !['существенно', 'умеренно', 'мелко'].includes(x.weight)).length });
}
if (per.size !== 60) throw new Error('файлов не 60: ' + per.size);
for (const x of findings) if (!per.has(x.file)) throw new Error('находка о файле вне списка: ' + x.file);
for (const [f, p] of per) { if (p.q) throw new Error('находка без веса: ' + f); if (p.s > 0 && !LINE[f]) throw new Error('нет строки для файла с существенной находкой: ' + f); if (p.s === 0 && LINE[f]) throw new Error('строка есть, существенных находок нет: ' + f); }
const inQueue = new Set(QUEUE.flatMap((q) => q[1]));
for (const [f, p] of per) { if (p.s > 0 && !inQueue.has(f)) throw new Error('файл с существенной находкой вне очереди: ' + f); if (p.s === 0 && inQueue.has(f)) throw new Error('в очереди файл без существенных находок: ' + f); }
const kind = (p) => (p.s > 0 ? 'существенное расхождение' : p.u > 0 ? 'ядро доказано, слова шире' : p.m > 0 ? 'только мелкие' : 'находок нет');
const cnt = (k) => [...per.values()].filter((p) => kind(p) === k).length;
const tot = { s: 0, u: 0, m: 0 }; for (const p of per.values()) { tot.s += p.s; tot.u += p.u; tot.m += p.m; }
const cls = {}; for (const x of findings) for (const k of x.cls.split('/').join(',').split(',').map((s) => s.trim()).filter(Boolean)) cls[k] = (cls[k] || 0) + 1;

// 1. отчёты групп — в хранилище
fs.mkdirSync(OUT, { recursive: true });
for (const [g] of GROUPS) fs.copyFileSync(RD + 'group-' + g + '.md', OUT + 'группа-' + g + '.md');
// 2. находки.tsv
const tsv = [['файл', 'номер', 'класс', 'строки', 'имена', 'вес', 'уверенность', 'группа'].join(TAB)];
for (const x of findings) tsv.push([x.file, x.n, x.cls, x.line, x.names.join(', '), x.weight, x.conf, x.group].join(TAB));
fs.writeFileSync(OUT + 'находки.tsv', tsv.join(NL) + NL);
// 3. таблица
const o = [];
o.push('# Аудит `src/foundation`: второе чтение — остальные файлы кластера «Законы Логики», таблица расхождений');
o.push('');
o.push('Шаг аудита по решению автора 96-а (вторым читается остаток кластера «Законы Логики»). Чтение 08.12.2026, после');
o.push('шага 34. Ни один файл `.v` и ни одна страница на этом шаге не менялись: шаг даёт таблицу, правки — по слову автора.');
o.push('');
o.push('## 1. Итог');
o.push('');
o.push('Прочитаны целиком ' + per.size + ' файлов слоя — те файлы кластера «Законы Логики», что не входят в блок сайта «Код');
o.push('формализации» (' + totalLines + ' строк, ' + totalQed + ' `Qed`). Вопрос к каждому файлу один: доказывает ли он то, что обещают его');
o.push('шапка, имена теорем и комментарии.');
o.push('');
o.push('- **Компилятор.** Все ' + per.size + ' файлов собираются; `Admitted` нет; аксиом сверх двух проектных нет. Из ' + decls + ' объявлений на');
o.push('  `classic` стоят ' + onClassic + ' (файлов: ' + filesClassic.size + '), на `L4_witness` — ' + onL4 + '; остальные замкнуты. Счёт `Qed` в шапках верен (шаг 33).');
o.push('- **Смысл.** Находок ' + findings.length + ': существенных ' + tot.s + ', умеренных ' + tot.u + ', мелких ' + tot.m + '.');
o.push('  - ' + cnt('находок нет') + ' файла без находок: ' + [...per].filter(([, p]) => kind(p) === 'находок нет').map(([f]) => '`' + f + '`').join(', ') + '.');
o.push('  - ' + cnt('только мелкие') + ' файлов только с мелкими находками: ' + [...per].filter(([, p]) => kind(p) === 'только мелкие').map(([f]) => '`' + f + '`').join(', ') + '.');
o.push('  - ' + cnt('ядро доказано, слова шире') + ' файлов: ядро доказано, слова местами шире формул (существенных находок нет).');
o.push('  - ' + cnt('существенное расхождение') + ' файлов: есть существенное расхождение — главное обещание шапки или имени формулой не выражено.');
o.push('- **По родам:** ' + Object.entries(cls).sort((a, b) => b[1] - a[1]).map(([k, v]) => k + ' — ' + v).join(', ') + ' (у находки бывает два рода).');
o.push('');
o.push('Отчёты пяти помощников (на модели сессии) сверены так. Цитаты формул и имён — скриптом по тексту файлов: 1175');
o.push('цитат, все найдены дословно. Самые весомые находки каждой группы (по три — семь на группу, всего около тридцати)');
o.push('проверены аудитом по самим файлам и подтверждены. Остальные существенные находки проверены по дословным цитатам');
o.push('формул и определений; умеренные и мелкие — по цитатам.');
o.push('');
o.push('## 2. Сквозные наблюдения');
o.push('');
o.push('1. **Закон стоит в имени, а не в формуле.** В десяти файлах группы «Тождество» закон L1 не входит ни в одну формулу');
o.push('   и ни в одно доказательство: он стоит в именах (`L1_doubly_stochastic`, `L1_posit`), в подписях к определениям');
o.push('   (`no_repetition`, `depth2_no_repeat`) и в комментариях. В группе «Порядок I» закон L5 записан формулой только как');
o.push('   посылка монотонности в трёх файлах. В файлах о поколениях закона L4 нет ни в одной формуле.');
o.push('2. **Число вписано, а названо выведенным.** «Ровно три поколения», «N = 3», «θ = 1» и цепь до sin²θ_W = 3/13,');
o.push('   «n_metric = 10», разложение [3,2,1], сигнатура (−,+,+,+): значение стоит в определении или в посылке, теорема');
o.push('   его читает. Доказанное ядро при этом есть — нижние границы и арифметика (например, для CP-нарушения нужно не');
o.push('   меньше трёх поколений).');
o.push('3. **Свод как перечень.** «Grand synthesis», «chain», «each step is necessary» — конъюнкции независимых замкнутых');
o.push('   вычислений; связи между звеньями формулой не выражены.');
o.push('4. **Имя над пустой формулой.** x = x, A -> A, A <-> A, проекция посылки, не читаемая посылка: `second_law`,');
o.push('   `step4_signature_3plus1`, `synth_ph6_resolution_deterministic`, `void_unchanged`, `chirality_respects_L2`,');
o.push('   `category_error_is_irreflexivity`, `experimental_match` и другие.');
o.push('5. **Честные границы уже названы** в ряде файлов (`LevelAscent.v`, `GenerationsPositReduction.v`,');
o.push('   `GaugePositReduction.v`, теорема `valid_nd_does_not_force_231`): там шапка или заголовок отстали от собственного');
o.push('   текста файла.');
o.push('6. **Слова против канона автора** (слово 08.12.2026: закон логики сломать нельзя). В комментариях стоит «identity');
o.push('   violation», «L1 violation», «violates L4», «violates L3», «violates L2», «L2/L3 violations = paradoxes» —');
o.push('   `DistinctionRepetition.v` (строки 36, 104, 170), `NestedDistinction.v` (98), `ThetaFromL2L3.v` (36–37),');
o.push('   `ChiralityFromL2.v` (4, 31, 94), `ERRKnowledgeBase.v` (231); слово «dissolves» — `ArrowFromDistinction.v` (34),');
o.push('   `RoleLimitSpecies.v` (471). Замены приносятся автору вместе с шагом соответствующего файла.');
o.push('');
o.push('## 3. Таблица по файлам');
o.push('');
for (const [g, title] of GROUPS) {
  o.push('### Группа ' + g + ' — ' + title);
  o.push('');
  o.push('| Файл | строк | Qed | находки (сущ / умер / мелк) | итог | главное |');
  o.push('|---|---|---|---|---|---|');
  for (const b of groupsFiles[g]) { const f = b + '.v'; const p = per.get(f); o.push('| `' + f + '` | ' + p.lines + ' | ' + p.qed + ' | ' + p.s + ' / ' + p.u + ' / ' + p.m + ' | ' + kind(p) + ' | ' + (LINE[f] || '') + ' |'); }
  o.push('');
}
o.push('## 4. Очередь исправлений (предложение)');
o.push('');
o.push('По одному шагу за обмен, как в первой очереди. В каждом шаге — готовые «было — стало»: слова приводятся к');
o.push('формулам, а где обещанное можно доказать без аксиом — добавляется содержательное утверждение. Имена теорем,');
o.push('на которые ссылаются том, свод и другие файлы, сохраняются; новое утверждение сверяется по `src/` по содержанию.');
o.push('');
let n = 0;
for (const [title, files] of QUEUE) { n++; o.push(n + '. **' + title + '** — ' + files.map((f) => '`' + f + '`').join(', ') + '.'); }
n++;
o.push(n + '. **Слова шире формул** — остальные ' + (cnt('ядро доказано, слова шире') + cnt('только мелкие')) + ' файла с умеренными и мелкими находками, по темам.');
o.push('');
o.push('Порядок предложен от самого весомого обещания к менее весомому: первыми стоят файлы, где названо выведенным');
o.push('физическое число (слово автора 11.11.2026: отношение выведено, значения — горизонт).');
o.push('');
o.push('## 5. Приложения');
o.push('');
o.push('- Отчёты групп: `чтение-законы-2/группа-E.md` … `группа-I.md` (по разделу на файл, находки с цитатами).');
o.push('- Свод находок: `чтение-законы-2/находки.tsv` (' + findings.length + ' строк).');
o.push('- Задание помощникам: `чтение-законы-2/задание-помощникам.md`; механические факты: `чтение-законы-2/факты-группа-*.md`.');
o.push('- Инструменты: `tools/rd2-facts.cjs`, `tools/rd2-table.cjs`, `tools/blk-findings.cjs`, `tools/blk-check-quotes.cjs`.');
o.push('');
// раздел 6 «Ход исправлений» ведётся шагами (скрипты шагов дописывают строки); при пересборке таблицы он сохраняется
{
  const P6 = A + '06 Второе чтение («Законы Логики») — таблица расхождений.md';
  if (fs.existsSync(P6)) {
    const old = fs.readFileSync(P6, 'utf8').split(/\r?\n/);
    const i6 = old.findIndex((l) => l.startsWith('## 6. Ход исправлений'));
    if (i6 >= 0) { const keep = old.slice(i6); while (keep.length && keep[keep.length - 1] === '') keep.pop(); o.push(...keep, ''); }
  }
}
fs.writeFileSync(A + '06 Второе чтение («Законы Логики») — таблица расхождений.md', o.join(NL));
console.log('файлов ' + per.size + '; находок ' + findings.length + ' (' + tot.s + ' / ' + tot.u + ' / ' + tot.m + '); без находок ' + cnt('находок нет') + ', только мелкие ' + cnt('только мелкие') + ', слова шире ' + cnt('ядро доказано, слова шире') + ', существенное ' + cnt('существенное расхождение'));
console.log('объявлений ' + decls + '; на classic ' + onClassic + ' в ' + filesClassic.size + ' файлах; на L4_witness ' + onL4);
