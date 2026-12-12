// Собирает описание правок шага 6 Части XII («Геодезические и гравитация»; места 1.9, 5.1–5.4, 5.6, 6.6):
// главы XII.5 и XII.1 (текст главы XII.6 не меняется).
// Формализация — src/geometry/DiscreteGeodesicsGravity.v. «Было» берётся с живой страницы.
// Запуск: node make-step-06-spec.cjs [--q1] [--q2]
//   --q1 — вопрос 1, вариант 1: абзац о приливах (XII.5) и скобка в «Что даёт» переписаны по доказанному;
//   --q2 — вопрос 2, вариант 1: конец фразы об уравнении поля (XII.5) назван по доказанному.
// Итог: шаг-06-главы-XII5-XII1[-в…].txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const REL1 = DIR + '01 Геометрия как рациональная и решёточная структура.md';
const REL5 = DIR + '05 Геодезические и гравитация дискретно.md';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const Q1 = process.argv.includes('--q1'), Q2 = process.argv.includes('--q2');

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
  return { old, inline };
}

const DGG = '`geometry/DiscreteGeodesicsGravity.v`';

// --- XII.5, сноски
const FN1_A = '`geodesic_insert` (инвариантность при измельчении).';
const FN1_B = '`geodesic_insert` (вставка точки между концами двухточечного пути). Измельчение целиком — ' + DGG
  + ': точка отрезка лежит между его концами (`on_segment_between`), и вставка такой точки в любое звено любого пути длины не меняет (`refinement_by_segment_point`); всякая монотонная «лесенка» — кратчайший путь (`staircase_is_shortest`); «путь не короче расстояния между концами» верно во всякой рациональнозначной метрике с неравенством треугольника (`glen_ge`).';
const FN2 = L('[^2]: `ProcessGeodesic.v`: `effective_potential` (потенциал без члена $-ML^2/r^3$), `isco_radius` (радиус оболочки $30$ при $M{=}5$ — значение, а не вывод), `kepler_T_sq_over_r3` и `kepler_ratio` (постоянная $4¤pi^2/M$ с приближением $¤pi¤approx22/7$), `freefall_velocity_sq` (скорость свободного падения на разных оболочках). Сам вывод — ') + DGG
  + L(': для потенциала Шварцшильда $V(u)=(1-2Mu)(1+L^2u^2)$, $u=1/r$, круговая орбита устойчива ровно при $r>6M$ (`stable_iff_outside_6M`); последняя устойчивая орбита — $r=6M$, $L^2=12M^2$ (`isco_is_6M`), при $M=5$ это радиус $30$ (`isco_M5`); третий закон Кеплера для круговой орбиты, $¤Omega^2r^3=M$, записан без деления (`kepler_third_law_circular`). У потенциала прежнего файла последней устойчивой орбиты нет (`file_potential_every_circular_orbit_stable`).');
const FN3 = '[^3]: `gravity/GeodesicDeviation.v`: `metric_deviation` и `curvature_shortens`, `zero_deviation_flat`, `equivalence_principle_local`, `gravitational_redshift` — значения модельных формул файла на выписанных числах. Сами утверждения — ' + DGG
  + L(': параллельные прямые пути на плоскости сохраняют разность (`flat_no_deviation`); при обходе вершины с дефектом с двух сторон разность путей растёт линейно (`cone_deviation_linear`), квадрат скорости расхождения равен $2(1-c)¤lVert v¤rVert^2$, где $(c,s)$ — поворот на угол дефекта, и равен нулю ровно при отсутствии дефекта (`cone_deviation_rate`, `deviation_zero_iff_no_deficit`); однородное поле выпадает из относительного движения двух тел (`uniform_field_cancels`), а градиент поля даёт относительное ускорение, пропорциональное расстоянию между ними (`field_gradient_gives_tide`); временное ребро решётки Шварцшильда растёт с номером оболочки (`time_edge_redshift`).');
const FN4_A1 = 'капстоун `regge_is_discrete_gr` (Редже как дискретный геометрический аналог действия Эйнштейна–Гильберта; динамика — предмет физики)';
const FN4_B1 = '`regge_is_discrete_gr` — вес плоской решётки равен $1$; аналогия действия Редже с действием Эйнштейна–Гильберта — чтение (динамика — предмет физики)';
const FN4_A2 = 'Дискретное вариационное чтение уравнения поля — `process/ProcessDiscreteEinstein.v`.';
const FN4_B2 = 'Вариация по общей длине ребра — `regge_equation_uniform` (`process/ProcessReggeVariation.v`; свод — `process/ProcessDiscreteEinstein.v`): действие стационарно ровно тогда, когда суммарный дефект равен нулю (`stationarity_iff_total_deficit_zero`, ' + DGG
  + '); для замкнутой триангуляции это условие $V-E+F=0$ (`closed_surface_stationary_iff_euler_zero`), и оно не означает плоской решётки (`stationary_not_flat`); теорема Гаусса–Бонне для решётки — `regge_gauss_bonnet` (`geometry/ReggeDeficit.v`). Уравнения поля на каждой петле в формализации нет.';

// --- XII.5, основной текст (вопросы)
const P_NEW = [
  'ToS держит и это дискретно и рационально. На плоском участке параллельные пути сохраняют расстояние',
  '(нулевая девиация); при обходе вершины с угловым дефектом с двух сторон пути расходятся линейно,',
  'и скорость расхождения нулевая ровно тогда, когда дефекта нет; однородное поле из относительного',
  'движения двух падающих тел выпадает (принцип эквивалентности), а градиент поля даёт относительное',
  'ускорение — прилив; ход часов на решётке Шварцшильда растёт с удалением от центра — это',
];
const P_LAST_A = 'величинами.[^3] Кривизна';
const P_LAST_B = '*гравитационное красное смещение*; всё — конечными рациональными величинами.[^3] Кривизна';
const T114_A = 'девиация — кривизна как приливы (укорочение, красное смещение, эквивалентность);';
const T114_B = 'девиация — кривизна как приливы (расхождение у вершины с дефектом, прилив, красное смещение, эквивалентность);';
const T87_A = 'рациональный дефект на петлях, чьё варьирование даёт дискретное уравнение поля.';
const T87_B = 'рациональный дефект на петлях; варьирование действия по общей длине ребра даёт условие стационарности — нулевой суммарный дефект, а уравнение поля на каждой петле остаётся горизонтом.';

// --- XII.1, сноска 5
const X1_FN5_A = '`DiscreteGeodesic.v`: `plen_ge` — любой путь не короче прямого расстояния.';
const X1_FN5_B = L('`DiscreteGeodesic.v`: `plen_ge` — любой путь не короче прямого расстояния (в метрике $¤ell^1$ — сумме модулей разностей координат); для всякой рациональнозначной метрики с неравенством треугольника — `glen_ge` (') + DGG + ').';

const e1 = [], e5 = [];
{
  const { old, inline } = loader(REL5);
  if (Q1) {
    // вопрос 1, вариант 1: абзац о приливах (место 5.3)
    const o = old('ToS держит и это дискретно и рационально. На плоском участке', 'величинами.[^3] Кривизна');
    if (o.length !== 6) throw new Error('абзац о приливах: ожидалось шесть строк, найдено ' + o.length);
    e5.push({ old: o, neu: [...P_NEW, o[5].replace(P_LAST_A, () => P_LAST_B)] });
  }
  if (Q2) e5.push(inline('геометрия*: рациональный дефект на петлях', T87_A, T87_B));
  if (Q1) e5.push(inline('(ISCO, Кеплер); девиация — кривизна как приливы', T114_A, T114_B));
  // сноски 1–4 (места 5.1, 5.2, 5.3, 5.4, 5.6)
  e5.push(inline('[^1]:', FN1_A, FN1_B));
  e5.push({ old: old('[^2]:', '[^2]:'), neu: [FN2] });
  e5.push({ old: old('[^3]:', '[^3]:'), neu: [FN3] });
  { const o = old('[^4]:', '[^4]:');
    if (o[0].split(FN4_A1).length !== 2 || o[0].split(FN4_A2).length !== 2) throw new Error('сноска 4: куски не найдены однозначно');
    e5.push({ old: o, neu: [o[0].replace(FN4_A1, () => FN4_B1).replace(FN4_A2, () => FN4_B2)] }); }
}
{
  const { inline } = loader(REL1);
  // XII.1, сноска 5 (место 1.9)
  e1.push(inline('[^5]:', X1_FN5_A, X1_FN5_B));
}

const out = []; let n = 0;
out.push('@@FILE ' + REL5); for (const x of e5) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
out.push('@@FILE ' + REL1); for (const x of e1) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
const suffix = [Q1 ? 'п' : '', Q2 ? 'у' : ''].join('');
const name = 'шаг-06-главы-XII5-XII1' + (suffix ? '-в-' + suffix : '') + '.txt';
fs.writeFileSync(path.join(__dirname, name), out.join('\n') + '\n');
console.log(name + ': правок ' + n);
