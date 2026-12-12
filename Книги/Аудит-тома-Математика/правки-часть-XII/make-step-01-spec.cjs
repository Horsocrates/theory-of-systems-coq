// Собирает описание правок шага 1 Части XII («Рациональная и решёточная геометрия»; места 1.1–1.5, 6.7, 6.8):
// глава XII.1. Формализация — src/geometry/RationalLoci.v, LatticePick.v, LatticeRegularPolygons.v.
// «Было» берётся с живой страницы. Запуск: node make-step-01-spec.cjs [--q1]
//   --q1 — «(а на решётке — целочисленная)» → «(а на решётке — полуцелая: …)» (вопрос 1, вариант 1).
// Итог: шаг-01-глава-XII1[-в1].txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const REL1 = DIR + '01 Геометрия как рациональная и решёточная структура.md';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const Q1 = process.argv.includes('--q1');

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
  // замена куска внутри одной строки: строка должна начинаться с first и содержать a ровно один раз
  const inline = (first, a, b) => {
    const o = old(first, first);
    if (o[0].split(a).length !== 2) throw new Error(rel + ': кусок не найден однозначно: ' + a);
    return { old: o, neu: [o[0].replace(a, () => b)] };
  };
  // дописать текст в конец однострочной сноски
  const footAdd = (mark, add) => { const o = old(mark, mark); return { old: o, neu: [o[0] + add] }; };
  return { old, inline, footAdd };
}

const RL = '`geometry/RationalLoci.v`', LPK = '`geometry/LatticePick.v`', LRP = '`geometry/LatticeRegularPolygons.v`';
const FN6 = L('[^6]: `PythagoreanTree.v`: три матрицы Барнинга, сохраняющие пифагоровость, корень $(3,4,5)$, первые потомки, `no_isosceles_pyth` ($a¤neq b$). Рост гипотенузы у всякого потомка всякого узла дерева, для всех трёх матриц, — `bnode_child_hyp_grows` (') + RL + '); всякий узел дерева — положительная пифагорова тройка (`bnode_positive_pyth`). Полное *покрытие* дерева — математическое чтение.';
const FN7 = L('[^7]: `RationalSphere.v`: `stereographic_on_sphere` (пифагорова четвёрка для целых $p$, $q$), конкретные точки и `no_integer_diagonal_sphere` (нет целой точки с $x=y=z$). Для рациональной пары и в обе стороны — ') + RL + L(': `stereographic_Q_on_sphere` (всякая рациональная пара даёт точку сферы), `stereographic_Q_complete` (всякая рациональная точка сферы, кроме полюса, получается из рациональной пары), `stereographic_Q_injective` (пара восстанавливается по точке); свод — `sphere_rational_points_exactly`. Рациональной точки с $x=y=z$ нет — `no_rational_diagonal_sphere`.');
const FN8 = L('[^8]: `ConicDuality.v`: `diophantus_circle`, `param_on_hyperbola` — формулы параметризации дают точки коник. Сама хорда и полнота — ') + RL + L(': прямая с рациональным наклоном через точку $(-1,0)$ пересекает окружность ещё ровно в одной точке, и она рациональна (`chord_second_intersection`); рациональные точки окружности — в точности $(-1,0)$ и образ параметризации (`circle_rational_points_exactly`); то же для гиперболы $g^2-s^2=1$ (`hyperbola_rational_points_exactly`); точки окружности занумерованы натуральными числами (`circle_points_enumerated`).');
const FN9 = L('[^9]: `PickTheorem.v`: `tarea_det` (площадь через определитель${}={}$шнуровку), инвариантность переноса. Случаи формулы Пика со счётом узлов — ') + LPK + L(': узлы прямоугольника перечислены списком без повторений и сосчитаны — внутренних $(w-1)(h-1)$, граничных $2(w+h)$ (`pick_rectangle_counted`), и счёт сведён с площадью по шнуровке (`pick_formula_rectangle`); в унимодулярном треугольнике узлов, кроме трёх вершин, нет, то есть $I=0$, $B=3$ (`pick_unimodular_triangle`); единичный треугольник — его частный случай (`pick_formula_unit_triangle`). В самом `PickTheorem.v` леммы `pick_rectangle` и `unimodular_triangle_doubled_one` — алгебраические тождества, в которые числа узлов подставлены формулами. Полная индуктивная теорема Пика для произвольного многоугольника — следующий слой.');
const FN10_ADD = ' В вершинах: трёх узлов решётки с попарно равными ненулевыми расстояниями нет — `no_lattice_equilateral_vertices` (' + LRP + ').';
const FN11 = L('[^11]: `LatticePolygons.v`: `square_on_lattice`, `no_lattice_pentagon` (уравнение $D^2-3DS+S^2=0$ не имеет целых решений с $S¤neq0$), `phi_sq_no_rational` ($¤varphi^2=d^2/s^2$ иррационально). Фигуры как наборы узлов — ') + LRP + ': из расстояний между четырьмя последовательными вершинами правильного пятиугольника выведено это уравнение (`pentagon_relation`), поэтому пяти узлов решётки, образующих правильный пятиугольник, нет (`no_regular_lattice_pentagon`); у правильного шестиугольника вершины через одну образуют равносторонний треугольник, поэтому нет и его (`no_regular_lattice_hexagon`, через `no_lattice_equilateral`).';
const FN12_ADD = L(' Равносторонний треугольник на этой решётке: точки $0$, $a+b¤omega$ и $(a+b¤omega)(1+¤omega)$ попарно на одном расстоянии — `eisenstein_lattice_equilateral` (') + LRP + ').';

const e1 = [];
{
  const { old, inline, footAdd } = loader(REL1);
  // 1. сфера: доказаны оба направления (место 1.2)
  e1.push({ old: old('параметризованное семейство (в классическом чтении оно покрывает все рациональные точки', 'даёт точку сферы.[^7]'),
    neu: ['параметризованное семейство: оно покрывает все рациональные точки сферы, кроме полюса.',
          'Формально доказаны оба направления: всякая рациональная пара даёт точку сферы, и всякая',
          'рациональная точка сферы, кроме полюса, получается из единственной рациональной пары.[^7]'] });
  // 2–8. сноски 6–12
  e1.push({ old: old('[^6]:', '[^6]:'), neu: [FN6] });
  e1.push({ old: old('[^7]:', '[^7]:'), neu: [FN7] });
  e1.push({ old: old('[^8]:', '[^8]:'), neu: [FN8] });
  e1.push({ old: old('[^9]:', '[^9]:'), neu: [FN9] });
  e1.push(footAdd('[^10]:', FN10_ADD));
  e1.push({ old: old('[^11]:', '[^11]:'), neu: [FN11] });
  e1.push(footAdd('[^12]:', FN12_ADD));
  // --- вопрос 1, вариант 1: площадь на решётке полуцелая
  if (Q1) e1.push(inline('(а на решётке — целочисленная) величина.', '(а на решётке — целочисленная)',
    '(а на решётке — полуцелая: удвоенная площадь есть целое число)'));
}

const out = []; let n = 0;
out.push('@@FILE ' + REL1); for (const x of e1) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
const name = 'шаг-01-глава-XII1' + (Q1 ? '-в1' : '') + '.txt';
fs.writeFileSync(path.join(__dirname, name), out.join('\n') + '\n');
console.log(name + ': правок ' + n);
