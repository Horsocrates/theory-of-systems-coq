// Часть XI, шаг 4, страницы (2026-12-01): 3 правки главы XI.3 — кристаллографическое ограничение как теорема о
// порядке целочисленной матрицы 2×2 (место 3.1). Запускать ПОСЛЕ внесения правок по слову автора.
// Формализация — новый src/stdlib/CrystallographicOrders.v; прежние файлы не менялись.
// Запуск: node patch-p11-step-04-pages.cjs  (затем relocate + merge по part11-ch03, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 01.12 (Часть XI, шаг 4, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const CO = 'src/stdlib/CrystallographicOrders.v';
const CR = 'src/stdlib/CrystallographicRestriction.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE3 = page('03 Конструктивность как достижимость степенью 2; греческие невозможности.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on3 = on(PAGE3, 'XI.3'), on6 = on(PAGE6, 'XI.6');

function open(name) {
  const p = path.join(__dirname, name + '.json');
  const j = JSON.parse(fs.readFileSync(p, 'utf8'));
  let n = 0, added = 0;
  const pick = (prefix, th, file) => {
    const hit = j.records.filter((r) => norm(r.claim).startsWith(prefix)
      && (th === undefined || (th === null ? !r.theorem : r.theorem === th))
      && (file === undefined || r.file === file));
    if (hit.length > 1) throw new Error(name + ': не одна запись: ' + prefix + ' / ' + th);
    return hit[0];
  };
  // правка считается, только если запись действительно изменилась
  const fix = (prefix, th, fields, file) => {
    const r = pick(prefix, th, file); if (!r) return;
    const before = JSON.stringify(r); Object.assign(r, { verdict: 'ok' }, fields);
    if (JSON.stringify(r) !== before) n++;
  };
  // только примечание (и то, что передано), вердикт не трогается
  const renote = (prefix, th, fields, file) => {
    const r = pick(prefix, th, file); if (!r) throw new Error(name + ': нет записи: ' + prefix + ' / ' + th);
    const before = JSON.stringify(r); Object.assign(r, fields);
    if (JSON.stringify(r) !== before) n++;
  };
  const claimOf = (prefix) => { const r = j.records.find((x) => norm(x.claim).startsWith(prefix)); if (!r) throw new Error(name + ': нет записи с началом: ' + prefix); return r.claim; };
  const add = (rec) => {
    if (j.records.some((r) => (r.theorem || null) === (rec.theorem || null) && (r.file || null) === (rec.file || null) && norm(r.claim) === norm(rec.claim))) return;
    j.records.push(Object.assign({ line: 0, page_price: '', verdict: 'ok', note: '' }, rec)); added++;
  };
  const save = () => {
    const seen = new Set(); const before = j.records.length;
    j.records = j.records.filter((r) => { const k = (r.theorem || '') + '|' + (r.file || '') + '|' + norm(r.claim); if (seen.has(k)) return false; seen.add(k); return true; });
    if (before !== j.records.length) console.log(name + '.json: снято дублей ' + (before - j.records.length));
    fs.writeFileSync(p, JSON.stringify(j, null, 1) + '\n');
    console.log(name + '.json: изменено ' + n + ', добавлено ' + added + ', всего ' + j.records.length + ', не «верно» ' + j.records.filter((r) => r.verdict !== 'ok').length);
  };
  return { j, fix, renote, add, claimOf, save };
}

// --- утверждения (номера строк — по src/stdlib/CrystallographicOrders.v)
const N_M2Z = 'Матрица — запись M2Z из четырёх целых чисел (CrystallographicOrders.v:301), произведение M_mul (:304), степень M_pow (:307), след M_tr (:309), определитель M_det (:310). Порядок: M_order A n := 1 <= n /\\ M_pow A n = M_id /\\ forall k, 1 <= k -> k < n -> M_pow A k <> M_id (:511) — первый номер, на котором степень равна единичной матрице.';
const N_MAIN = 'integer_matrix_orders_exactly (CrystallographicOrders.v:679): forall n : nat, (exists A : M2Z, M_order A n) <-> (n = 1 \\/ n = 2 \\/ n = 3 \\/ n = 4 \\/ n = 6). Посылки об определителе нет: конечный порядок вынуждает определитель ±1 (finite_order_det, :610); при определителе −1 квадрат матрицы единичен и порядок равен 2 (det_minus_one_order, :659). ' + CL + '.';
const N_TABLE = 'sl2z_order_trace (CrystallographicOrders.v:521): forall (A : M2Z) (n : nat), M_det A = 1 -> M_order A n -> (M_tr A = 2 /\\ n = 1) \\/ (M_tr A = -2 /\\ n = 2) \\/ (M_tr A = -1 /\\ n = 3) \\/ (M_tr A = 0 /\\ n = 4) \\/ (M_tr A = 1 /\\ n = 6). Таблица стоит на месте равенства «след равен 2cos(2π/n)»: пять её значений суть 2cos(2π/n) при n = 1, 2, 3, 4, 6; косинуса в формализации нет. ' + CL + '.';
const N_TAU = 'tau_is_trace_of_power (CrystallographicOrders.v:717): forall A : M2Z, M_det A = 1 -> forall k : nat, tau (inject_Z (M_tr A)) k == inject_Z (M_tr (M_pow A k)) — след k-й степени матрицы с определителем 1 есть k-й член последовательности tau от её следа (tau — из CrystallographicRestriction.v). Опирается на cayley_hamilton (:350) и tr_pow_cheb (:368). До шага 4 эта связь стояла в комментариях двух файлов. ' + CL + '.';
const N_CR = 'Theorem crystallographic_restriction (CrystallographicRestriction.v:196): forall (x : Q) (s t : Z), inject_Z s == x * inject_Z t -> Z.gcd s t = 1 -> 0 < t -> -2 <= x -> x <= 2 -> (exists n, 1 <= n /\\ tau x n == 2) -> x == -2 \\/ x == -1 \\/ x == 0 \\/ x == 1 \\/ x == 2. Та же теорема без посылок о несократимой записи и о границах — closing_trace_values (CrystallographicOrders.v:158; границы следуют из возврата: tau_closing_bound, :143). ' + CL + '.';
const N_RO = 'Theorem realizable_orders (CrystallographicRestriction.v:129): tau 2 1 == 2 /\\ tau (-2) 2 == 2 /\\ tau (-1) 3 == 2 /\\ tau 0 4 == 2 /\\ tau 1 6 == 2 — пять вычислений о возврате. Что названные шаги суть первые и что других порядков нет — trace_orders_exactly (CrystallographicOrders.v:239): рациональный след порядка n существует тогда и только тогда, когда n — одно из 1, 2, 3, 4, 6. ' + CL + '.';
const N_G5 = 'golden_trace_order_5 (CrystallographicOrders.v:283): в ℚ[√5] (пары из stdlib/ConstructiblePolygons.v) последовательность следов от величины (√5 − 1)/2 возвращается к 2 на пятом шаге и не возвращается на шагах 1–4. Над ℚ порядка следа 5 нет: no_trace_order_5 (:248). ' + CL + '.';
const N_NO5 = 'no_integer_matrix_of_order_5 (CrystallographicOrders.v:689): ~ (exists A : M2Z, M_order A 5). Следствие integer_matrix_orders_exactly (:679); посылки об определителе нет. ' + CL + '.';
const N_NO7 = 'no_integer_matrix_of_order_ge_7 (CrystallographicOrders.v:692): forall n : nat, 7 <= n -> ~ (exists A : M2Z, M_order A n). Следствие integer_matrix_orders_exactly (:679). ' + CL + '.';
const N_READ = 'Матричное чтение: «симметрия решётки» читается как целочисленная матрица 2×2 (запись симметрии в базисе решётки). Что симметрия плоской решётки в её базисе есть целочисленная матрица и что след поворота порядка n равен 2cos(2π/n), в формализации отсутствует (решётки как объекта и косинуса в src нет) — страница говорит это в сноске 7 и в «Честных границах» главы XI.3.';

// ================================================================ глава XI.3
{
  const { fix, renote, add, claimOf, save } = open('part11-ch03');
  const C86 = on3(L('Порядков $5$ и $¤geq7$ у решёточной симметрии не бывает — знаменитый запрет пятой оси.'));
  const C130A = on3(L('Формализовано также кристаллографическое ограничение — как теорема о целочисленных матрицах $2¤times2$: порядок такой матрицы есть ровно один из $1,2,3,4,6$;'));
  const C130B = on3(L('что симметрия плоской решётки в её базисе есть целочисленная матрица, а след поворота порядка $n$ равен $2¤cos¤tfrac{2¤pi}n$, — классическое чтение вне формализации.'));
  const F7A = on3(L('`stdlib/CrystallographicOrders.v`: порядок целочисленной матрицы $2¤times2$ — ровно один из $1,2,3,4,6$ (`integer_matrix_orders_exactly`);'));
  const F7B = on3(L('при определителе $1$ след задаёт порядок — $2¤mapsto1$, $-2¤mapsto2$, $-1¤mapsto3$, $0¤mapsto4$, $1¤mapsto6$ (`sl2z_order_trace`; таблица стоит на месте $2¤cos¤tfrac{2¤pi}{n}$, косинуса в формализации нет);'));
  const F7C = on3('след степени матрицы подчиняется рекурренте следов (`tau_is_trace_of_power`).');
  const F7D = on3(L('`stdlib/CrystallographicRestriction.v`: `crystallographic_restriction` (рациональный след, возвращающийся к $2$, есть целое из $¤{-2,-1,0,1,2¤}$) и `realizable_orders` (значения $2,-2,-1,0,1$ возвращаются на шагах $1,2,3,4,6$).'));
  const F7E = on3('Что симметрия плоской решётки в её базисе есть целочисленная матрица — классическое чтение: решётки как объекта в формализации нет.');
  const F8B = on3(L('В $ℚ[¤sqrt5]$ эта величина имеет порядок следа ровно $5$ (`golden_trace_order_5`, `stdlib/CrystallographicOrders.v`);'));
  const F8C = on3('целочисленной матрицы порядка $5$ нет, как нет и порядков начиная с седьмого (`no_integer_matrix_of_order_5`, `no_integer_matrix_of_order_ge_7`).');

  // --- стр. 85–86 (место 3.1): вывод «лишь при n ∈ {1,2,3,4,6}»
  fix('Значит $2', 'crystallographic_restriction',
    { theorem: 'integer_matrix_orders_exactly', file: CO, assumptions: CL,
      note: KEPT + 'вывод «лишь при n ∈ {1, 2, 3, 4, 6}» — теорема в матричном чтении: ' + N_MAIN + ' ' + N_M2Z + ' ' + N_READ });
  add({ theorem: 'sl2z_order_trace', file: CO, assumptions: CL, claim: claimOf('Значит $2'),
    note: 'На месте «2cos(2π/n) ∈ ℤ»: ' + N_TABLE });
  // --- стр. 86–87: запрет пятой оси
  add({ theorem: 'no_integer_matrix_of_order_5', file: CO, assumptions: CL, claim: C86, note: N_NO5 + ' ' + N_READ });
  add({ theorem: 'no_integer_matrix_of_order_ge_7', file: CO, assumptions: CL, claim: C86, note: N_NO7 });

  // --- стр. 89–90: порядок 5 и золотая величина (вердикт был «верно»; примечание обновлено)
  renote('Для порядка $5$ величина $2', 'no_rational_order5',
    { note: 'Theorem no_rational_order5 : ~ (exists x : Q, tau x 5 == 2 /\\ ~ (x == 2)) (:117): рационального x, отличного от 2, с возвратом последовательности tau на пятом шаге нет. С шага 4 Части XI: целочисленной матрицы порядка 5 нет (no_integer_matrix_of_order_5, CrystallographicOrders.v:689), а в ℚ[√5] величина (√5 − 1)/2 имеет порядок следа ровно 5 (golden_trace_order_5, :283; отдельная запись). Что эта величина есть 2cos 72°, предметом формализации не является (косинуса в ней нет). Closed under the global context.' });
  add({ theorem: 'golden_trace_order_5', file: CO, assumptions: CL, claim: claimOf('Для порядка $5$ величина $2'),
    note: '«Золотая» величина как след порядка 5: ' + N_G5 });
  // --- стр. 92–94: один факт, два правила
  renote('Один и тот же алгебраический факт — одна геометрия его пускает', 'pentagon_no_rational',
    { note: 'В формализации это буквально одно утверждение, доказанное дважды: pentagon_no_rational (ConstructiblePolygons.v:93) и no_rational_golden (CrystallographicRestriction.v:105) — оба ~ (exists q : Q, q * q + q - 1 == 0), оба из иррациональности √5 (analysis/Sqrt5Irrational.v). Одноимённая no_rational_golden в GoldenFibonacci.v:137 — о другом многочлене (q² = q + 1). С шага 4 Части XI обе стороны стоят и в общих теоремах: «пускает» — pentagon_root_on_first_floor (algebra/QuadraticTower.v:401), «запрещает» — no_integer_matrix_of_order_5 (stdlib/CrystallographicOrders.v:689); «целый след» — след записи M2Z есть целое число по определению (M_tr, :309).' });

  // --- стр. 130–133: «Честные границы»
  fix('Формализовано также кристаллографическое ограничение.', 'crystallographic_restriction',
    { claim: C130A, theorem: 'integer_matrix_orders_exactly', file: CO, assumptions: CL,
      note: DONE + ': названо, что именно формализовано. ' + N_MAIN + ' ' + N_M2Z });
  add({ theorem: null, file: null, claim: C130B,
    note: DONE + ': граница названа. Верно: решётки как объекта в src нет; утверждения «симметрия решётки в её базисе есть целочисленная матрица» нет; косинус встречается только в комментариях (stdlib/CrystallographicRestriction.v, stdlib/CrystallographicTrace.v, stdlib/AngleTrisection.v). На месте равенства со следом — таблица sl2z_order_trace (CrystallographicOrders.v:521).' });

  // --- сноска 7
  fix('`stdlib/CrystallographicRestriction.v`: `crystallographic_restriction` (условие целочисленности следа)', 'crystallographic_restriction',
    { claim: F7D, assumptions: CL, note: DONE + ': слова о теореме заменены точными. ' + N_CR });
  fix('`stdlib/CrystallographicRestriction.v`: `crystallographic_restriction` (условие целочисленности следа)', 'realizable_orders',
    { claim: F7D, assumptions: CL, note: DONE + ': «ровно {1,2,3,4,6}» заменено точными словами. ' + N_RO });
  add({ theorem: 'integer_matrix_orders_exactly', file: CO, assumptions: CL, claim: F7A, note: DONE + ': сноска переписана. ' + N_MAIN + ' ' + N_M2Z });
  add({ theorem: 'sl2z_order_trace', file: CO, assumptions: CL, claim: F7B, note: N_TABLE });
  add({ theorem: 'tau_is_trace_of_power', file: CO, assumptions: CL, claim: F7C, note: N_TAU });
  add({ theorem: null, file: null, claim: F7E,
    note: DONE + ': граница названа. Верно: решётки как объекта и утверждения о записи её симметрии целочисленной матрицей в src нет.' });

  // --- сноска 8 (прежние записи о order5_forces_golden и no_rational_order5 остаются)
  renote('`order5_forces_golden` и `no_rational_order5`', 'order5_forces_golden',
    { note: 'Lemma order5_forces_golden : forall x : Q, tau x 5 == 2 -> ~ (x == 2) -> x*x + x - 1 == 0 (:89), через tau5_closed и разложение τ5 − 2 = (x − 2)(x² + x − 1)². Лемма стоит над ℚ, где её посылка не выполняется ни для одного x (это и утверждает no_rational_order5); она служит шагом опровержения, и страница подаёт обе вместе. В ℚ[√5] возврат на пятом шаге есть — golden_trace_order_5 (CrystallographicOrders.v:283; отдельная запись к продолжению сноски). Closed under the global context.' });
  add({ theorem: 'golden_trace_order_5', file: CO, assumptions: CL, claim: F8B, note: DONE + ': сноска дополнена. ' + N_G5 });
  add({ theorem: 'no_integer_matrix_of_order_5', file: CO, assumptions: CL, claim: F8C, note: N_NO5 });
  add({ theorem: 'no_integer_matrix_of_order_ge_7', file: CO, assumptions: CL, claim: F8C, note: N_NO7 });

  save();
}

// ================================================================ глава XI.6 (текст страницы не менялся)
{
  const { renote, add, claimOf, save } = open('part11-ch06');
  on6('кристаллографическое ограничение, норменные формы');

  // стр. 34: «пятая ось для решётки»
  renote('*запрещено* (кубический ярус для циркуля, пятая ось для решётки)', 'no_rational_order5',
    { note: 'no_rational_order5 (:117): ~ (exists x : Q, tau x 5 == 2 /\\ ~ (x == 2)), где tau — последовательность следов τ_{k+1} = x·τ_k − τ_{k−1}. С шага 4 Части XI запрет стоит и для матриц: no_integer_matrix_of_order_5 (stdlib/CrystallographicOrders.v:689; отдельная запись). Решётки как объекта в формализации нет (связь матрицы с симметрией решётки — чтение; глава XI.3, сноска 7). О «кубическом ярусе для циркуля» — запись к стр. 29. Closed under the global context.' });
  add({ theorem: 'no_integer_matrix_of_order_5', file: CO, assumptions: CL, claim: claimOf('*запрещено* (кубический ярус для циркуля, пятая ось для решётки)'),
    note: '«Пятая ось для решётки» в матричном чтении: ' + N_NO5 + ' ' + N_READ });

  // стр. 92: строка «Построено (0 аксиом)»
  renote('кристаллографическое ограничение, норменные формы', 'crystallographic_restriction',
    { note: 'crystallographic_restriction (:196): рациональное x из [−2, 2] в несократимой записи s/t, у которого последовательность следов возвращается к 2 (tau x n == 2 при некотором n >= 1), есть одно из −2, −1, 0, 1, 2; realizable_orders (:129) — пять значений дают возврат на шагах 1, 2, 3, 4, 6. С шага 4 Части XI ограничение стоит и теоремой о матрицах: integer_matrix_orders_exactly (stdlib/CrystallographicOrders.v:679; отдельная запись). Решётки как объекта в формализации нет. Норменные формы — one_square, two_square, four_square, eight_square (HurwitzTower.v). Closed under the global context.' });
  add({ theorem: 'integer_matrix_orders_exactly', file: CO, assumptions: CL, claim: claimOf('кристаллографическое ограничение, норменные формы'),
    note: '«Кристаллографическое ограничение» построено как теорема о порядке целочисленной матрицы: ' + N_MAIN + ' ' + N_READ });

  // стр. 118: «целочисленность следа» среди правил
  renote(L('критерий конструктивности (ярус $2^k$) и целочисленность следа'), 'crystallographic_restriction',
    { note: 'Целочисленность следа — crystallographic_restriction (:196); с шага 4 Части XI правило стоит в матричной форме: след задаёт порядок (sl2z_order_trace, stdlib/CrystallographicOrders.v:521), порядок — ровно из {1, 2, 3, 4, 6} (integer_matrix_orders_exactly, :679). Критерий «построимо ⇔ ярус 2^k» в src не формализован (нет определения построимости); Глава 11.3, сноска 1, это оговаривает, а здесь он назван правилом теории, а не доказанным. Closed under the global context.' });

  save();
}
