// Часть XI, шаг 2, страницы (2026-11-25): 6 правок главы XI.2 — неприводимость и степень, ярус ∛2 (место 2.1).
// Запускать ПОСЛЕ внесения правок по слову автора.
// Формализация — новые src/algebra/IrreducibilityQ.v, FieldCbrt2.v; прежние файлы не менялись.
// Запуск: node patch-p11-step-02-pages.cjs  (затем relocate + merge по part11-ch02). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 25.11 (Часть XI, шаг 2, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const IRR = 'src/algebra/IrreducibilityQ.v';
const CB = 'src/algebra/FieldCbrt2.v';
const FE = 'src/algebra/FieldExtension.v';
const CRL = 'src/stdlib/CubicRoleLimit.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const PAGE2 = norm(fs.readFileSync(LIVE + '02 Алгебраическое число как роль-предел; минимальный многочлен.md', 'utf8'));
const onPage = (c) => { if (!PAGE2.includes(norm(c))) throw new Error('цитаты нет на странице XI.2: ' + c.slice(0, 80)); return c; };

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
  const fix = (prefix, th, fields, file) => { const r = pick(prefix, th, file); if (!r) return; Object.assign(r, { verdict: 'ok' }, fields); n++; };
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
  return { j, fix, add, claimOf, save };
}

// --- утверждения (номера строк — по src)
const N_DEF = 'irreducible_Q (IrreducibilityQ.v:153): старший коэффициент не нуль (lead_nz, :145), степень не ниже первой, и нет разложения на два множителя степени не ниже первой (reducible_Q, :148; произведение списков — poly_mul, :97).';
const N_IRR2 = 'sqrt2_poly_irreducible (IrreducibilityQ.v:373): irreducible_Q sqrt2_poly /\\ poly_degree sqrt2_poly = 2. ' + N_DEF + ' ' + CL + '.';
const N_IRR3 = 'cbrt2_poly_irreducible (IrreducibilityQ.v:385): irreducible_Q cbrt2_poly /\\ poly_degree cbrt2_poly = 3. Цепочка: cbrt2_from_test (:334) ⟹ cbrt2_poly_no_root (:365) ⟹ no_root_irreducible_deg23 (:182). ' + N_DEF + ' ' + CL + '.';
const N_GOLD = 'golden_poly_irreducible (IrreducibilityQ.v:401): irreducible_Q golden_poly /\\ poly_degree golden_poly = 2, где golden_poly := [-1; -1; 1] (:396); отсутствие корня — из no_rational_golden (stdlib/GoldenFibonacci.v:137). ' + CL + '.';
const N_IFF2 = 'quadratic_irreducible_iff_no_root (IrreducibilityQ.v:202): forall c0 c1 c2, ~ c2 == 0 -> (irreducible_Q [c0; c1; c2] <-> forall x, ~ is_root [c0; c1; c2] x). ' + CL + '.';
const N_IFF3 = 'cubic_irreducible_iff_no_root (IrreducibilityQ.v:224): forall c0 c1 c2 c3, ~ c3 == 0 -> (irreducible_Q [c0; c1; c2; c3] <-> forall x, ~ is_root [c0; c1; c2; c3] x). ' + CL + '.';
const N_Q4 = 'quartic_no_root_but_reducible (IrreducibilityQ.v:419): (forall x, ~ is_root [-4; 0; 0; 0; 1] x) /\\ reducible_Q [-4; 0; 0; 0; 1] — множители [-2; 0; 1] и [2; 0; 1]; свод — no_root_criterion_fails_at_degree_4 (:440). ' + CL + '.';
const N_TEST = 'Q_nth_root_integer (IrreducibilityQ.v:280): forall (r : Q) (m : Z) (k : nat), qpow r (S k) == inject_Z m -> exists z : Z, r == inject_Z z /\\ zpow z (S k) = m; выведено из nth_root_integer_or_irrational (RationalRootTest.v:62). ' + CL + '.';
const N_RUNG = 'cbrt2_rung_three (FieldCbrt2.v:390) — конъюнкция: всякий ненулевой элемент Cbrt обратим (Cb_is_field, :289); t·t·t = 2, и нет рационального r с r·r·r = 2; 1, t, t² порождают Cbrt над ℚ и линейно независимы (Cb_basis, :340); cbrt2_poly неприводим, степени 3; многочлен степени не выше второй с рациональными коэффициентами обращается в нуль в t, только если он нулевой (cbrt2_poly_is_minimal, :363). Cbrt (:145) — тройки рациональных чисел с правилом t³ = 2; обратимость — через норму: Cbnorm_zero (:266), спуск norm3_descent (:74). ' + CL + '.';
const fromTest = (name, line, what) => name + ' (IrreducibilityQ.v:' + line + '): ' + what + ' — из Q_nth_root_integer (:280), без отдельного спуска. ' + CL + '.';

// ================================================================ глава XI.2
{
  const { fix, add, claimOf, save } = open('part11-ch02');

  // новые цитаты страницы
  const C74 = onPage('Минимальность же доказывается отдельно от степени списка: в `FieldExtension.v` многочлен задан как *опорный* и его степень *вычислена*, а *неприводимость* — отдельные теоремы.');
  const C109 = onPage(L('Общая лемма Гаусса — одно правило вместо многих спусков: корень $n$-й степени из целого есть целое или иррациональное. Оно разом решает иррациональность и — при степенях 2 и 3 — фиксирует ярус ($¤sqrt[3]2$ — ярус 3, недостижимый квадратичной башней).'));
  const C138 = onPage(L('Минимальность многочлена в строгом смысле — через отсутствие рационального корня: при степенях 2 и 3 это равносильно неприводимости (для $¤sqrt2$ это иррациональность); при степени 4 и выше отсутствие рационального корня неприводимости не даёт, и общего критерия здесь нет.'));
  const C154 = onPage('Общая лемма Гаусса дала единый критерий иррациональности вместо россыпи отдельных спусков, обобщив прежний кубический тест на любую степень; при степенях 2 и 3 тот же критерий задаёт и ярус.');
  const F3A = onPage('`FieldExtension.v`: `sqrt2_poly`${}=x^2-2$, `cbrt2_poly`${}=x^3-2$ (как списки коэффициентов), `eval_poly`, `is_root`, `poly_degree`.');
  const F3B = onPage('Степень списка сама яруса не задаёт; его задаёт неприводимость — `IrreducibilityQ.v`: $x^2-2$, $x^3-2$ и $x^2-x-1$ неприводимы над $ℚ$ (`sqrt2_poly_irreducible`, `cbrt2_poly_irreducible`, `golden_poly_irreducible`).');
  const F3C = onPage(L('$¤sqrt[3]2$ — ярус 3: тройки $a+bt+ct^2$ с правилом $t^3=2$ образуют поле с базисом $¤{1,t,t^2¤}$, и у $t$ нет правила степени ниже третьей (`cbrt2_rung_three`, `FieldCbrt2.v`).'));
  const F7A = onPage('`IrreducibilityQ.v`: при степенях 2 и 3 неприводимость над $ℚ$ равносильна отсутствию рационального корня (`quadratic_irreducible_iff_no_root`, `cubic_irreducible_iff_no_root`); при степени 4 это уже неверно — $x^4-4=(x^2-2)(x^2+2)$ не имеет рационального корня и разлагается (`quartic_no_root_but_reducible`).');
  const F7B = onPage(L('Иррациональность $¤sqrt2$, $¤sqrt3$, $¤sqrt5$ и $¤sqrt[3]2$ выведена из одного теста на уровне рациональных чисел (`Q_nth_root_integer`; `sqrt2_from_test`, `sqrt3_from_test`, `sqrt5_from_test`, `cbrt2_from_test`).'));

  // --- основной текст: фразы не менялись, стали верны
  const P67 = 'Степень правила — это ровно ярус из 11.1';
  fix(P67, 'ext_degree_sqrt2_is_2', { theorem: 'cbrt2_rung_three', file: CB, assumptions: CL,
    note: KEPT + '«x³ − 2 — ярус 3» в смысле главы 11.1 (число координат поля): ' + N_RUNG });
  add({ theorem: 'sqrt2_poly_irreducible', file: IRR, assumptions: CL, claim: claimOf(P67),
    note: '«x² − 2 — ярус 2»: ' + N_IRR2 + ' Поле ℚ[√2] степени 2 — Qsqrt2_field, QD_basis (QuadraticFieldsQ.v:147, :124).' });
  fix(L('Для $¤sqrt2$: неприводимость $x^2-2$ над'), 'no_rational_sqrt2', { theorem: 'sqrt2_poly_irreducible', file: IRR, assumptions: CL,
    note: KEPT + N_IRR2 + ' «Квадратный многочлен без рационального корня неприводим» — ' + N_IFF2 });
  const P99 = 'Правило-ярус и правило-иррациональность здесь сливаются';
  fix(P99, 'cbrt2_irrational', { theorem: 'cubic_irreducible_iff_no_root', file: IRR, assumptions: CL,
    note: KEPT + '«для кубика отсутствие рационального корня равносильно неприводимости» — ' + N_IFF3 });
  add({ theorem: 'cbrt2_from_test', file: IRR, assumptions: CL, claim: claimOf(P99),
    note: '«Тест говорит, что ∛2 иррационально»: ' + fromTest('cbrt2_from_test', 334, 'forall r : Q, ~ (r * r * r == 2)') + ' Спуском то же — cbrt2_irrational (stdlib/CubicRoleLimit.v:172).' });
  add({ theorem: 'cbrt2_poly_irreducible', file: IRR, assumptions: CL, claim: claimOf(P99),
    note: '«Минимальный многочлен имеет степень 3 (ярус 3)»: ' + N_IRR3 + ' У t нет правила меньшей степени — cbrt2_poly_is_minimal (FieldCbrt2.v:363).' });

  // --- стр. 74: минимальность
  fix('Минимальность же здесь — математическое чтение', null, { claim: C74, theorem: 'cbrt2_poly_irreducible', file: IRR, assumptions: CL,
    note: DONE + ': страница отставала в скромную сторону — неприводимость опорных многочленов теперь доказана. ' + N_IRR3 + ' В FieldExtension.v по-прежнему только списки и их длина.' });

  // --- стр. 109–111: итоговая фраза раздела (первая половина закрыта; вторая — место 2.2, шаг 3)
  const P109 = 'Общая лемма Гаусса — одно правило вместо многих спусков';
  fix(P109, 'ext_degree_cbrt2_is_3', { claim: C109, verdict: 'mismatch-statement', theorem: 'cbrt2_not_in_Qsqrt2', file: CRL,
    note: 'Первая половина исправлена 25.11 (Часть XI, шаг 2, слово автора — вариант 1 вопроса): вставлено «при степенях 2 и 3»; «∛2 — ярус 3» теперь теорема cbrt2_rung_three (FieldCbrt2.v:390). Вторая половина — «недостижимый квадратичной башней» — место 2.2, шаг 3: в src доказан один этаж, cbrt2_not_in_Qsqrt2 (:211); теоремы о башне нет.' });
  add({ theorem: 'cbrt2_rung_three', file: CB, assumptions: CL, claim: C109,
    note: DONE + ': «фиксирует ярус (∛2 — ярус 3)» при степенях 2 и 3. ' + N_RUNG });

  // --- стр. 138–140: честные границы
  fix('Минимальность многочлена в строгом смысле — через отсутствие рационального корня (для', null, { claim: C138, theorem: 'no_root_criterion_fails_at_degree_4', file: IRR, assumptions: CL,
    note: DONE + ': «общий разбор неприводимости — рациональным корневым тестом» заменено точным. ' + N_IFF2 + ' ' + N_IFF3 + ' ' + N_Q4 });

  // --- стр. 154–156: итог главы
  fix('Общая лемма Гаусса дала единый критерий иррациональности и яруса', 'nth_root_integer_or_irrational', { claim: C154,
    note: DONE + ': «и яруса … на любую степень» разделено — критерий иррациональности для любой степени (nth_root_integer_or_irrational, RationalRootTest.v:62; на уровне ℚ — Q_nth_root_integer, IrreducibilityQ.v:280), ярус — при степенях 2 и 3.' });
  add({ theorem: 'cubic_irreducible_iff_no_root', file: IRR, assumptions: CL, claim: C154,
    note: '«При степенях 2 и 3 тот же критерий задаёт и ярус»: ' + N_IFF3 + ' ' + N_IFF2 + ' При степени 4 — нет: ' + N_Q4 });

  // --- сноска 3
  const OLD3 = '`FieldExtension.v`: `sqrt2_poly`${}=x^2-2$, `cbrt2_poly`${}=x^3-2$ (как списки коэффициентов), `eval_poly`, `is_root`, `poly_degree`;';
  for (const th of ['sqrt2_poly', 'cbrt2_poly', 'eval_poly', 'is_root', 'poly_degree']) fix(OLD3, th, { claim: F3A });
  fix('`ext_degree_cbrt2_is_3` (', 'ext_degree_cbrt2_is_3', { claim: F3C, theorem: 'cbrt2_rung_three', file: CB, assumptions: CL,
    note: DONE + ': вместо леммы о длине списка (ext_degree_cbrt2_is_3, FieldExtension.v:161) — поле. ' + N_RUNG });
  add({ theorem: 'sqrt2_poly_irreducible', file: IRR, assumptions: CL, claim: F3B, note: N_IRR2 });
  add({ theorem: 'cbrt2_poly_irreducible', file: IRR, assumptions: CL, claim: F3B, note: N_IRR3 });
  add({ theorem: 'golden_poly_irreducible', file: IRR, assumptions: CL, claim: F3B, note: N_GOLD });

  // --- сноска 7 (новая)
  add({ theorem: 'quadratic_irreducible_iff_no_root', file: IRR, assumptions: CL, claim: F7A, note: DONE + ': сноска добавлена. ' + N_IFF2 });
  add({ theorem: 'cubic_irreducible_iff_no_root', file: IRR, assumptions: CL, claim: F7A, note: N_IFF3 });
  add({ theorem: 'quartic_no_root_but_reducible', file: IRR, assumptions: CL, claim: F7A, note: N_Q4 });
  add({ theorem: 'Q_nth_root_integer', file: IRR, assumptions: CL, claim: F7B, note: N_TEST });
  add({ theorem: 'sqrt2_from_test', file: IRR, assumptions: CL, claim: F7B, note: fromTest('sqrt2_from_test', 313, 'forall r : Q, ~ (r * r == 2)') });
  add({ theorem: 'sqrt3_from_test', file: IRR, assumptions: CL, claim: F7B, note: fromTest('sqrt3_from_test', 320, 'forall r : Q, ~ (r * r == 3)') });
  add({ theorem: 'sqrt5_from_test', file: IRR, assumptions: CL, claim: F7B, note: fromTest('sqrt5_from_test', 327, 'forall r : Q, ~ (r * r == 5)') });
  add({ theorem: 'cbrt2_from_test', file: IRR, assumptions: CL, claim: F7B, note: fromTest('cbrt2_from_test', 334, 'forall r : Q, ~ (r * r * r == 2)') });

  save();
}
