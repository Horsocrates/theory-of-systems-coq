// Собирает описание правок шага 3 Части XII («Окружность и многообразие как процесс»; места 1.8, 2.5, 2.6,
// 6.2, 6.9): главы XII.1 и XII.2 (текст главы XII.6 не меняется).
// Формализация — src/geometry/CirclePolygonProcess.v, TriangulationRefinement.v,
// src/projective/ProjectiveLimitConstructive.v. «Было» берётся с живой страницы.
// Запуск: node make-step-03-spec.cjs [--q1] [--q2] [--q3]
//   --q1 — вопрос 1, вариант 1: в сноску 6 дописана фраза о числе π как имени предела процесса;
//   --q2 — вопрос 2, вариант 2: из основного текста XII.2 убраны слова «с измельчающимся шагом»;
//   --q3 — вопрос 3, вариант 1: доказательства двух лемм прежнего файла ProjectiveLimit.v заменены
//          (сноска 8 называет их без оговорки о classic).
// Итог: шаг-03-главы-XII1-XII2[-в…].txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const REL1 = DIR + '01 Геометрия как рациональная и решёточная структура.md';
const REL2 = DIR + '02 Кривизна как угловой дефект; многообразие как процесс.md';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const Q1 = process.argv.includes('--q1'), Q2 = process.argv.includes('--q2'), Q3 = process.argv.includes('--q3');

function loader(rel) {
  const page = fs.readFileSync(LIVE + rel, 'utf8').replace(/\r/g, '').split('\n');
  const old = (first, last, max) => {
    const hits = page.filter((l) => l.startsWith(first)).length;
    const i = page.findIndex((l) => l.startsWith(first));
    if (i < 0 || hits !== 1) throw new Error(rel + ': начало не найдено однозначно (' + hits + '): ' + first);
    let j = i; while (j < page.length && !page[j].startsWith(last)) j++;
    if (j >= page.length || j - i > (max || 20)) throw new Error(rel + ': конец не найден: ' + last);
    return page.slice(i, j + 1);
  };
  const inline = (first, a, b) => {
    const o = old(first, first);
    if (o[0].split(a).length !== 2) throw new Error(rel + ': кусок не найден однозначно: ' + a);
    return { old: o, neu: [o[0].replace(a, () => b)] };
  };
  const footAdd = (mark, add) => { const o = old(mark, mark); return { old: o, neu: [o[0] + add] }; };
  return { old, inline, footAdd };
}

const CPP = '`geometry/CirclePolygonProcess.v`', TR = '`geometry/TriangulationRefinement.v`';
const PLC = '`projective/ProjectiveLimitConstructive.v`';

// --- XII.1
const X1_FN1_A = 'отсутствие максимальной стадии у процесса-многообразия (`ManifoldAsLimit.v`)';
const X1_FN1_B = 'отсутствие последней стадии у процесса вписанных многоугольников (' + CPP + ')';
const X1_FN4_A = '`ManifoldAsLimit.v`: `no_maximal_stage` — у процесса нет последней стадии.';
const X1_FN4_B = 'Окружность как процесс — ' + CPP + L(': стадии — вписанные многоугольники с рациональными вершинами, вершины стадии входят в следующую, площадь строго растёт и остаётся меньше $4$ (`circle_is_a_polygon_process`); ни одна стадия не достигает верхней границы процесса (`poly_area_never_attains`).');

// --- XII.2
const FN3_A = L('рядом — пирамида с разными дефектами в вершинах, призма и тор с суммой $0$');
const FN3_B = L('рядом — пирамида с разными дефектами в вершинах и призма (у обеих сумма $4$), а также тор с суммой $0$');
const FN6_PI = L(' Число $¤pi$ входит сюда как имя предела этого процесса: о пределе доказаны фундаментальность и названные границы; с другими процессами формализации, носящими имя $¤pi$ (ряд Лейбница, формула Мэчина), он теоремой не связан.');
const FN6 = L('[^6]: `ManifoldAsLimit.v` (0 аксиом): `shoelace` (рациональная площадь по вершинам), `square_area`${}=2$, `dodeca_area`${}=74/25$. Сам процесс — ') + CPP
  + L(' (0 аксиом): вставка вершины между соседними вершинами вписанного многоугольника строго увеличивает площадь (`inscribed_refinement_grows`); стадия $n$ — многоугольник с $4¤cdot2^n$ рациональными вершинами на окружности, вершины стадии входят в следующую, квадрат стороны не больше $4¤cdot4^{-n}$ (`stage_sides_shrink`), площадь строго растёт, остаётся меньше $4$, а поздние стадии отличаются от стадии $n$ не больше чем на $¤tfrac83¤cdot4^{-n}$ (капстоун `circle_is_a_polygon_process`); площади образуют процесс Коши (`poly_area_is_cauchy`), и ни одна стадия не достигает верхней границы процесса (`poly_area_never_attains`); все площади меньше $22/7$, а с шестой стадии больше $223/71$ (`poly_area_archimedes_bounds`). Двенадцатиугольник страницы содержит вершины квадрата (`square_vertices_in_dodeca`), но стадией этого процесса не является (`dodeca_is_no_polygon_stage`): его площадь лежит между площадями стадий $1$ и $2$ — $14/5$ и $6486/2125$. Последовательность `approx` прежнего файла — схема $4-2¤cdot2^{-n}$ с пределом $4$ (`approx_tends_to_4`).')
  + (Q1 ? FN6_PI : '');
const FN7 = '[^7]: `ProcessManifold.v`: запись `ProcessManifold` (числа вершин и рёбер, длина ребра и суммарный дефект на стадии $K$), `pm_refining`, `pm_curvature_stable`; плоский и сферический примеры — записи с заданными формулами полей. Сами вложенные триангуляции — ' + TR
  + L(' (0 аксиом): шаг уточнения заменяет треугольник тремя треугольниками с новой вершиной; прежние вершины остаются и сохраняют дефект (`stellar_defect_old`), новая вершина плоская (`stellar_defect_new`), суммарный дефект не меняется (`stellar_total_defect`). Уточнения икосаэдра на всякой стадии имеют суммарный дефект $4$ (`sphere_stage_total_defect`), уточнения триангулированного тора плоски в каждой вершине (`flat_stage_flat_everywhere`); записи `sphere_manifold` и `flat_manifold` несут числа вершин и рёбер и дефект этих стадий, с приближением $¤pi¤approx22/7$ (`sphere_manifold_is_icosahedron_refinement`, `flat_manifold_is_torus_refinement`). Длина ребра — числовое поле записи, убывающее у обоих примеров (`flat_finer`, `sphere_finer`); с триангуляцией стадии оно теоремой не связано.');
const FN8_ADD = ' Экземпляр для окружности — ' + PLC + L(': дуги стадий образуют проективную систему (`arc_tower`), всякая последовательность двоичных выборов есть нить (`arc_thread`), дуги нити вложены (`thread_arcs_nested`), а их левые концы образуют процесс Коши с модулем $2^{-n}$ (`thread_is_cauchy_point`).')
  + (Q3
    ? L(' Частичные суммы расстояния Фреше фундаментальны, хвост за стадией $N$ не больше $2^{-N}$ (`frechet_partials_cauchy`, `frechet_tail_modulus`); 0 аксиом.')
    : ' Частичные суммы расстояния Фреше фундаментальны без аксиом (`frechet_partials_cauchy_constructive`, там же); две леммы прежнего файла с теми же утверждениями — `frechet_partials_cauchy` и `frechet_tail_vanishes` — стоят на `classic`.');

const e1 = [], e2 = [];
{
  const { inline } = loader(REL1);
  // 1. XII.1, сноска 1: процесс вписанных многоугольников (место 1.8)
  e1.push(inline('[^1]:', X1_FN1_A, X1_FN1_B));
  // 2. XII.1, сноска 4: окружность как процесс (место 1.8)
  e1.push(inline('[^4]:', X1_FN4_A, X1_FN4_B));
}
{
  const { old, inline, footAdd } = loader(REL2);
  // 3. XII.2, сноска 3: уточнение фразы шага 2 (призма — сумма 4, тор — сумма 0)
  e2.push(inline('[^3]:', FN3_A, FN3_B));
  // 4–6. XII.2, сноски 6–8 (места 2.5, 2.6, 6.9)
  e2.push({ old: old('[^6]:', '[^6]:'), neu: [FN6] });
  e2.push({ old: old('[^7]:', '[^7]:'), neu: [FN7] });
  e2.push(footAdd('[^8]:', FN8_ADD));
  // --- вопрос 2, вариант 2: слова «с измельчающимся шагом» в основном тексте
  if (Q2) e2.push(inline('последовательность вложенных триангуляций с измельчающимся шагом, у которой',
    'последовательность вложенных триангуляций с измельчающимся шагом, у которой', 'последовательность вложенных триангуляций, у которой'));
}

const out = []; let n = 0;
out.push('@@FILE ' + REL1); for (const x of e1) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
out.push('@@FILE ' + REL2); for (const x of e2) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
const suffix = [Q1 ? 'п' : '', Q2 ? 'ш' : '', Q3 ? 'к' : ''].join('');
const name = 'шаг-03-главы-XII1-XII2' + (suffix ? '-в-' + suffix : '') + '.txt';
fs.writeFileSync(path.join(__dirname, name), out.join('\n') + '\n');
console.log(name + ': правок ' + n);
