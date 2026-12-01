// Часть XI, шаг 3, страницы (2026-11-25): 11 правок глав XI.2, XI.3, XI.6 — квадратичная башня и три
// греческих уравнения (места 2.2, 6.3). Запускать ПОСЛЕ внесения правок по слову автора.
// Формализация — новый src/algebra/QuadraticTower.v; прежние файлы не менялись.
// Запуск: node patch-p11-step-03-pages.cjs  (затем relocate + merge по part11-ch02, -ch03, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 25.11 (Часть XI, шаг 3, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const QT = 'src/algebra/QuadraticTower.v';
const IRR = 'src/algebra/IrreducibilityQ.v';
const CB = 'src/algebra/FieldCbrt2.v';
const CRL = 'src/stdlib/CubicRoleLimit.v';
const AT = 'src/stdlib/AngleTrisection.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE2 = page('02 Алгебраическое число как роль-предел; минимальный многочлен.md');
const PAGE3 = page('03 Конструктивность как достижимость степенью 2; греческие невозможности.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on2 = on(PAGE2, 'XI.2'), on3 = on(PAGE3, 'XI.3'), on6 = on(PAGE6, 'XI.6');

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

// --- утверждения (номера строк — по src)
const N_TOWER = 'QuadTower (QuadraticTower.v:212) — этаж башни вместе с вложением ℚ: нулевой этаж — Q_field с тождественным вложением (qt_base); следующий — QuadExt F d Hd над предыдущим этажом F по любому его элементу d с посылкой fld_nonsquare F d (qt_step). Каждый этаж — запись Field (общая теорема QuadExt, QuadraticExtension.v:445). Вложение аддитивно, переводит 0 в 0, 1 в 1, и в нуль — только нуль (tower_iota_hom, :219).';
const N_STEP = 'cubic_root_descends (QuadraticTower.v:116): над любым полем F и любым его элементом d кубическое уравнение с коэффициентами в F и ненулевым старшим коэффициентом, не имеющее корня в F, не имеет корня среди пар a + b√d над F. Довод: если b = 0, корень a лежит в F; иначе в F лежит третий корень −(c₂ + 2a·c₃)/c₃. Неквадратность d и разрешимость равенства не нужны. ' + CL + '.';
const N_MAIN = 'cubic_no_root_in_tower (QuadraticTower.v:241): forall F iota, QuadTower F iota -> forall c0 c1 c2 c3 : Q, ~ c3 == 0 -> (forall r : Q, ~ c0 + r * (c1 + r * (c2 + r * c3)) == 0) -> forall x : fld_car F, ~ fld_eq F (fld_cubic F (iota c0) (iota c1) (iota c2) (iota c3) x) (fld_0 F). Индукция по высоте башни; шаг — cubic_root_descends (:116). ' + CL + '.';
const N_CBRT = 'no_cbrt2_in_quadratic_tower (QuadraticTower.v:265): forall F iota, QuadTower F iota -> forall x : fld_car F, ~ fld_eq F (fld_mul F x (fld_mul F x x)) (iota 2). Из cubic_no_root_in_tower (:241) и cbrt2_from_test (IrreducibilityQ.v:334). ' + CL + '.';
const N_TRI = 'no_trisection_root_in_quadratic_tower (QuadraticTower.v:283): forall F iota, QuadTower F iota -> forall x, ~ x·x·x = 3·x + 1 на этаже F (в записи fld_eq, fld_mul, fld_add; коэффициенты — образы iota 3, iota 1). Из cubic_no_root_in_tower (:241) и trisection_no_rational (stdlib/AngleTrisection.v:91). ' + CL + '.';
const N_HEPT = 'no_heptagon_root_in_quadratic_tower (QuadraticTower.v:308): forall F iota, QuadTower F iota -> forall x, ~ x·x·x + x·x = 2·x + 1 на этаже F. Из cubic_no_root_in_tower (:241) и heptagon_no_rational (stdlib/AngleTrisection.v:139). ' + CL + '.';
const N_GREEK = 'greek_cubics_no_root_in_tower (QuadraticTower.v:334) — конъюнкция для всякого этажа F всякой башни QuadTower: нет x с x·x·x = 2; нет x с x·x·x = 3·x + 1; нет x с x·x·x + x·x = 2·x + 1. ' + N_TOWER + ' ' + CL + '.';
const N_PENT = 'pentagon_root_on_first_floor (QuadraticTower.v:401): exists F iota, QuadTower F iota /\\ exists x : fld_car F, fld_eq F (fld_add F (fld_mul F x x) x) (iota 1) — этаж Qsqrt5_field (:396), x = −1/2 + (1/2)√5; pentagon_no_rational_root (:410): forall q : Q, ~ q * q + q == 1. ' + CL + '.';
const N_HALF = 'Доказана алгебраическая половина. Геометрическая половина (построимое циркулем и линейкой лежит в квадратичной башне; 2cos 20° и 2cos(2π/7) суть корни названных уравнений) в формализации отсутствует — страница говорит это в «Честных границах» главы XI.3 и в её сноске 1, карта границ главы XI.6 называет связь алгебры с геометрией построений в строке «Труд-бэклог».';
const N_FLOOR1 = 'Theorem cbrt2_not_in_Qsqrt2 : ~ (exists x : RQ, req (rcube x) (2, 0)) (CubicRoleLimit.v:211) — первый этаж; из теоремы о башне он получается как cbrt2_first_floor (QuadraticTower.v:418). ' + CL + '.';
const N_IFF3 = 'cubic_irreducible_iff_no_root (IrreducibilityQ.v:224): forall c0 c1 c2 c3, ~ c3 == 0 -> (irreducible_Q [c0; c1; c2; c3] <-> forall x, ~ is_root [c0; c1; c2; c3] x). ' + CL + '.';
const N_RUNG = 'cbrt2_rung_three (FieldCbrt2.v:390) — конъюнкция: всякий ненулевой элемент Cbrt обратим; t·t·t = 2, и нет рационального r с r·r·r = 2; 1, t, t² порождают Cbrt над ℚ и линейно независимы; cbrt2_poly неприводим, степени 3; многочлен степени не выше второй с рациональными коэффициентами обращается в нуль в t, только если он нулевой. ' + CL + '.';
const N_IRR3 = 'cbrt2_poly_irreducible (IrreducibilityQ.v:385): irreducible_Q cbrt2_poly /\\ poly_degree cbrt2_poly = 3. ' + CL + '.';
const N_NOCOS = 'Косинус в src встречается только в комментариях (stdlib/AngleTrisection.v: шапка, :90, :137, :159–160); объявлений о тригонометрических величинах нет.';

// ================================================================ глава XI.2
{
  const { fix, add, save } = open('part11-ch02');
  const C104 = on2(L('Если $¤sqrt[3]2$ — ярус 3, то оно недостижимо квадратичной башней (ярусами вида $2^k$): доказано, что числа с кубом $2$ нет ни на одном этаже никакой квадратичной башни над $ℚ$, в частности $¤sqrt[3]2¤notinℚ[¤sqrt2]$.[^6]'));
  const F6A = on2('`no_cbrt2_in_quadratic_tower` (`algebra/QuadraticTower.v`): ни на одном этаже никакой башни квадратичных расширений над $ℚ$ нет числа с кубом $2$.');
  const F6B = on2('Общая теорема — `cubic_no_root_in_tower`: кубическое уравнение с рациональными коэффициентами без рационального корня не имеет корня ни на одном этаже.');

  // стр. 104–105 (место 2.2): фраза дополнена
  fix(L('Если $¤sqrt[3]2$ — ярус 3, то оно недостижимо квадратичной башней (ярусами вида $2^k$): доказано, что $'), 'cbrt2_not_in_Qsqrt2',
    { claim: C104, theorem: 'no_cbrt2_in_quadratic_tower', file: QT, assumptions: CL,
      note: DONE + ': доказан был один этаж; теперь — всякая башня. ' + N_CBRT + ' ' + N_TOWER });
  add({ theorem: 'cbrt2_not_in_Qsqrt2', file: CRL, assumptions: CL, claim: C104, note: '«В частности ∛2 ∉ ℚ[√2]»: ' + N_FLOOR1 });

  // стр. 105–107: «невозможность тут — теорема о ярусе»
  fix('Удвоение куба, трисекция угла, гептагон — всё это попытки закрыть', 'greek_impossibilities',
    { theorem: 'greek_cubics_no_root_in_tower', file: QT, assumptions: CL,
      note: KEPT + N_GREEK + ' ' + N_HALF + ' Отсутствие рационального корня — greek_impossibilities (stdlib/AngleTrisection.v:161).' });

  // стр. 109–111: вторая половина итоговой фразы раздела
  fix('Общая лемма Гаусса — одно правило вместо многих спусков', 'cbrt2_not_in_Qsqrt2',
    { theorem: 'no_cbrt2_in_quadratic_tower', file: QT, assumptions: CL,
      note: KEPT + '«недостижимый квадратичной башней» — ' + N_CBRT + ' Первая половина фразы исправлена на шаге 2 (вставка «при степенях 2 и 3»; cbrt2_rung_three, FieldCbrt2.v:390).' });

  // стр. 131: «ярус 3 vs квадратичная башня»
  fix('Степень — ярус, сразу дающий препятствие', 'cbrt2_not_in_Qsqrt2',
    { theorem: 'cubic_no_root_in_tower', file: QT, assumptions: CL,
      note: KEPT + 'препятствие доказано для всякой квадратичной башни. ' + N_MAIN });

  // сноска 6 (прежняя запись о cbrt2_not_in_Qsqrt2 остаётся: её слова стоят в сноске как «первый этаж»)
  add({ theorem: 'no_cbrt2_in_quadratic_tower', file: QT, assumptions: CL, claim: F6A, note: DONE + ': сноска дополнена. ' + N_CBRT });
  add({ theorem: 'cubic_no_root_in_tower', file: QT, assumptions: CL, claim: F6B, note: N_MAIN });

  save();
}

// ================================================================ глава XI.3
{
  const { fix, renote, add, claimOf, save } = open('part11-ch03');
  const C56 = on3(L('Его не достаёт ни один квадратичный шаг: доказано, что числа с кубом $2$ нет ни на одном этаже никакой квадратичной башни над $ℚ$.[^3]'));
  const C125A = on3(L('Формализована алгебраическая половина: три кубических уравнения не имеют корня ни на одном этаже никакой квадратичной башни над $ℚ$, а пятиугольное уравнение имеет корень на первом этаже $ℚ[¤sqrt5]$.'));
  const C125B = on3(L('Геометрическая половина — что построение циркулем и линейкой остаётся в такой башне и что $2¤cos20^¤circ$, $2¤cos¤tfrac{2¤pi}7$ суть корни названных уравнений — классическое сведение вне формализации.'));
  const C125C = on3('Формализовано также кристаллографическое ограничение.');
  const F1A = on3(L('Полный критерий Гаусса–Ванцеля (конструктивно $¤Leftrightarrow$ степень есть $2^k$, через башню квадратичных расширений) в репозитории как общая теорема не формализован: не формализована его геометрическая половина — что построение циркулем и линейкой остаётся в такой башне.'));
  const F1B = on3('Алгебраическая половина формализована — `algebra/QuadraticTower.v`: башня квадратичных расширений над $ℚ$, каждый этаж которой есть поле (`QuadTower`), и теорема о том, что кубическое уравнение с рациональными коэффициентами без рационального корня не имеет корня ни на одном её этаже (`cubic_no_root_in_tower`).');
  const F2 = on3(L('В терминах башни: уравнение $x^2+x=1$ не имеет рационального корня и имеет корень на первом этаже $ℚ[¤sqrt5]$ (`pentagon_root_on_first_floor`, `algebra/QuadraticTower.v`).'));
  const F3A = on3('`no_cbrt2_in_quadratic_tower` (`algebra/QuadraticTower.v`): ни на одном этаже никакой башни квадратичных расширений над $ℚ$ нет числа с кубом $2$; первый этаж — `cbrt2_not_in_Qsqrt2` (`stdlib/CubicRoleLimit.v`).');
  const F3B = on3('Доказано спуском корня на этаж ниже, без закона умножения степеней.');
  const F3C = on3(L('Ярус 3 числа $¤sqrt[3]2$ — `cbrt2_rung_three` (`algebra/FieldCbrt2.v`), неприводимость $x^3-2$ — `cbrt2_poly_irreducible` (`algebra/IrreducibilityQ.v`), см. 11.2.'));
  const F4B = on3('Кубик без рационального корня неприводим (`cubic_irreducible_iff_no_root`, см. 11.2) и не имеет корня ни на одном этаже квадратичной башни над $ℚ$ (`no_trisection_root_in_quadratic_tower`, `algebra/QuadraticTower.v`).');
  const F4C = on3(L('Что $2¤cos20^¤circ$ есть корень этого уравнения — классическое сведение, в формализации его нет.'));
  const F5 = on3(L('`heptagon_no_rational` (`stdlib/AngleTrisection.v`): $¤lnot¤exists q¤inℚ,¤ q^3=-q^2+2q+1$; корня нет и ни на одном этаже квадратичной башни над $ℚ$ (`no_heptagon_root_in_quadratic_tower`, `algebra/QuadraticTower.v`).'));
  const F6 = on3('`greek_impossibilities` (`stdlib/AngleTrisection.v`) — синтез: у трёх кубиков нет рационального корня; `greek_cubics_no_root_in_tower` (`algebra/QuadraticTower.v`) — у них нет корня ни на одном этаже никакой квадратичной башни над $ℚ$.');

  // --- стр. 37–39: критерий как чтение (примечание обновлено)
  renote('Это классический критерий Гаусса–Ванцеля; ToS читает его как определение', null,
    { note: 'Критерий подан как классический и как чтение; сноска 1 и раздел «Честные границы» прямо говорят, что общей теоремой он не формализован. С шага 3 Части XI в src есть башня квадратичных расширений над ℚ (QuadTower, QuadraticTower.v:212) и теорема о кубических уравнениях в ней; определения построимого числа и степени расширения как размерности в общем виде нет.' });

  // --- стр. 56–57: удвоение куба
  fix('Уже первый квадратичный шаг его не достаёт', 'cbrt2_not_in_Qsqrt2',
    { claim: C56, theorem: 'no_cbrt2_in_quadratic_tower', file: QT, assumptions: CL,
      note: DONE + ': страница отставала в скромную сторону — доказан был один этаж, теперь всякая башня. ' + N_CBRT });
  fix('Любая построимая величина имеет над', null,
    { theorem: 'no_cbrt2_in_quadratic_tower', file: QT, assumptions: CL,
      note: KEPT + 'вывод «∛2 вне любой квадратичной башни» — теорема: ' + N_CBRT + ' Получена спуском корня на этаж ниже; классический довод фразы — через степени («степень построимой величины делит 2ⁿ») — не формализован, и сноска 3 это говорит («без закона умножения степеней»). «Куб не удваивается» — геометрическое чтение: ' + N_HALF });

  // --- стр. 61–66: трисекция
  renote('Этот кубик *не имеет рационального корня*; а кубик без рационального корня неприводим', 'trisection_no_rational',
    { note: 'Первая часть — trisection_no_rational (:91). «Кубик без рационального корня неприводим» — cubic_irreducible_iff_no_root (IrreducibilityQ.v:224); «вне квадратичной башни» — no_trisection_root_in_quadratic_tower (QuadraticTower.v:283); отдельные записи к той же фразе. Что 2cos 20° есть корень этого уравнения — вне формализации (сноска 4).' });
  const P63 = claimOf('Этот кубик *не имеет рационального корня*; а кубик без рационального корня неприводим');
  add({ theorem: 'cubic_irreducible_iff_no_root', file: IRR, assumptions: CL, claim: P63, note: '«Кубик без рационального корня неприводим над ℚ»: ' + N_IFF3 });
  add({ theorem: 'no_trisection_root_in_quadratic_tower', file: QT, assumptions: CL, claim: P63, note: '«Вне квадратичной башни» — для корней уравнения q³ = 3q + 1: ' + N_TRI + ' ' + N_HALF });

  // --- стр. 68–69: семиугольник
  renote('Он требует $2', 'heptagon_no_rational',
    { note: '«Без рационального корня» — heptagon_no_rational (:139). «Ярус 3»: кубик без рационального корня неприводим (cubic_irreducible_iff_no_root, IrreducibilityQ.v:224) и не имеет корня ни на одном этаже квадратичной башни (no_heptagon_root_in_quadratic_tower, QuadraticTower.v:308; отдельная запись). Что 2cos(2π/7) есть корень этого кубика, предметом формализации не является (косинуса в ней нет); «Честные границы» главы это говорят.' });
  add({ theorem: 'no_heptagon_root_in_quadratic_tower', file: QT, assumptions: CL, claim: claimOf('Он требует $2'), note: N_HEPT + ' ' + N_HALF });

  // --- стр. 71–74: единый диагноз
  renote('Единый диагноз[^6]', 'greek_impossibilities',
    { note: 'За сноской 6 — две теоремы: greek_impossibilities (:161) — у трёх кубиков нет рационального корня; greek_cubics_no_root_in_tower (QuadraticTower.v:334) — нет корня ни на одном этаже никакой квадратичной башни над ℚ (отдельная запись). ' + N_HALF });
  add({ theorem: 'greek_cubics_no_root_in_tower', file: QT, assumptions: CL, claim: claimOf('Единый диагноз[^6]'), note: '«Ярус 3 структурно недостижим квадратичной башней» — для трёх названных уравнений: ' + N_GREEK + ' ' + N_HALF });

  // --- стр. 124–131: честные границы
  renote(L('Полный критерий Гаусса–Ванцеля (конструктивно $¤Leftrightarrow$ $2^k$) и теория построений'), null,
    { note: 'Верно: определения построимого числа и общей теоремы о построениях в src нет. Оговорка стоит честно; с шага 3 Части XI следующие фразы раздела называют, какая половина формализована (алгебраическая, QuadraticTower.v) и какая нет (геометрическая).' });
  fix('формализованы *конкретные* достижимость', 'greek_impossibilities',
    { claim: C125A, theorem: 'greek_cubics_no_root_in_tower', file: QT, assumptions: CL,
      note: DONE + ': перечень заменён точным. ' + N_GREEK });
  add({ theorem: 'pentagon_root_on_first_floor', file: QT, assumptions: CL, claim: C125A, note: '«Пятиугольное уравнение имеет корень на первом этаже ℚ[√5]»: ' + N_PENT });
  add({ theorem: null, file: null, claim: C125B,
    note: DONE + ': граница названа. Верно: в src нет ни определения построимого числа, ни утверждения о том, что построение остаётся в квадратичной башне. ' + N_NOCOS });
  fix('формализованы *конкретные* достижимость', 'crystallographic_restriction',
    { claim: C125C, verdict: 'mismatch-statement' });

  // --- стр. 141–143: итог
  fix('Греческие невозможности оказались не нерешёнными задачами', null,
    { theorem: 'greek_cubics_no_root_in_tower', file: QT, assumptions: CL,
      note: KEPT + 'алгебраическая половина «теорем о ярусе» — ' + N_GREEK + ' ' + N_HALF + ' О словах «прямым следствием рационального корневого теста из 11.2»: тест даёт отсутствие рационального корня, теорема о башне — остальное; о самих словах «тест из 11.2» — запись к стр. 73 и заметки, сомнительное место 1.' });

  // --- сноска 1
  fix(L('Полный критерий Гаусса–Ванцеля (конструктивно $¤Leftrightarrow$ степень есть $2^k$, через башню квадратичных расширений) в репозитории как общая теорема не формализован;'), null,
    { claim: F1A,
      note: DONE + ': сноска уточнена. Верно: слова constructib в src встречаются только в комментариях; определения построимого числа и утверждения о том, что построение остаётся в квадратичной башне, нет.' });
  add({ theorem: 'QuadTower', file: QT, assumptions: CL, claim: F1B, note: N_TOWER + ' Этажи существуют: Qsqrt2_in_tower (:355), Qsqrt2_sqrt3_in_tower (:359), Q4rt2_in_tower (:380), Qsqrt5_in_tower (:398). ' + CL + '.' });
  add({ theorem: 'cubic_no_root_in_tower', file: QT, assumptions: CL, claim: F1B, note: N_MAIN });

  // --- сноска 2 (прежние записи о pentagon_in_Qsqrt5 и pentagon_no_rational остаются)
  add({ theorem: 'pentagon_root_on_first_floor', file: QT, assumptions: CL, claim: F2, note: DONE + ': сноска дополнена. ' + N_PENT });

  // --- сноска 3
  fix(L('`cbrt2_not_in_Qsqrt2` (`stdlib/CubicRoleLimit.v`): ни один $a+b'), 'cbrt2_not_in_Qsqrt2',
    { claim: F3A, assumptions: CL, note: '«Первый этаж»: ' + N_FLOOR1 });
  add({ theorem: 'no_cbrt2_in_quadratic_tower', file: QT, assumptions: CL, claim: F3A, note: DONE + ': сноска переписана. ' + N_CBRT });
  add({ theorem: 'cubic_root_descends', file: QT, assumptions: CL, claim: F3B,
    note: N_STEP + ' Закон умножения степеней ([M:K] = [M:L]·[L:K]) в общем виде в src не доказан; для ℚ ⊂ ℚ[√2] ⊂ ℚ[√2,√3] — tower_law_Q23 (FieldQ23.v:398).' });
  fix('`ext_degree_cbrt2_is_3` (`FieldExtension.v`) фиксирует', 'ext_degree_cbrt2_is_3',
    { claim: F3C, theorem: 'cbrt2_rung_three', file: CB, assumptions: CL,
      note: DONE + ': вместо леммы о длине списка (ext_degree_cbrt2_is_3, FieldExtension.v:161) — поле. ' + N_RUNG });
  add({ theorem: 'cbrt2_poly_irreducible', file: IRR, assumptions: CL, claim: F3C, note: N_IRR3 });

  // --- сноска 4 (прежняя запись о trisection_no_rational остаётся)
  fix('Связка «кубик без рационального корня', null,
    { claim: F4B, theorem: 'cubic_irreducible_iff_no_root', file: IRR, assumptions: CL,
      note: DONE + ': связка была доводом теории; теперь обе её части — теоремы. ' + N_IFF3 });
  add({ theorem: 'no_trisection_root_in_quadratic_tower', file: QT, assumptions: CL, claim: F4B, note: N_TRI });
  add({ theorem: null, file: AT, claim: F4C, note: DONE + ': граница названа. Верно: ' + N_NOCOS });

  // --- сноска 5
  fix(L('`heptagon_no_rational` (`stdlib/AngleTrisection.v`): $¤lnot¤exists q¤inℚ,¤ q^3=-q^2+2q+1$.'), 'heptagon_no_rational', { claim: F5 });
  add({ theorem: 'no_heptagon_root_in_quadratic_tower', file: QT, assumptions: CL, claim: F5, note: DONE + ': сноска дополнена. ' + N_HEPT });

  // --- сноска 6
  fix('`greek_impossibilities` (`stdlib/AngleTrisection.v`) — синтез: все три', 'greek_impossibilities', { claim: F6 });
  add({ theorem: 'greek_cubics_no_root_in_tower', file: QT, assumptions: CL, claim: F6, note: DONE + ': сноска дополнена. ' + N_GREEK });

  save();
}

// ================================================================ глава XI.6
{
  const { fix, add, save } = open('part11-ch06');
  const C93 = on6('связь алгебры с геометрией построений (что построимое циркулем и линейкой лежит в квадратичной башне)');

  fix('конструктивность как достижимость ярусом $2$ и греческие невозможности как теоремы о ярусе (11.3)', 'greek_impossibilities',
    { theorem: 'greek_cubics_no_root_in_tower', file: QT, assumptions: CL,
      note: KEPT + N_GREEK + ' Достижимость ярусом 2 — pentagon_root_on_first_floor (:401). ' + N_HALF });
  fix('*конструктивность* — достижимость ярусом $2$; греческие невозможности', 'cbrt2_not_in_Qsqrt2',
    { theorem: 'cubic_no_root_in_tower', file: QT, assumptions: CL,
      note: KEPT + '«структурно вне квадратичной башни» — для всякой башни и всех трёх уравнений: ' + N_MAIN + ' Свод по трём уравнениям — greek_cubics_no_root_in_tower (:334). ' + N_HALF });
  fix('степень-ярус, греческие невозможности', 'greek_impossibilities',
    { theorem: 'greek_cubics_no_root_in_tower', file: QT, assumptions: CL,
      note: KEPT + 'построено: ' + N_GREEK + ' ' + N_HALF });
  add({ theorem: null, file: null, claim: C93,
    note: DONE + ' (вопрос 1 — вариант 1): строка «Труд-бэклог» дополнена. Статус «не сделано» честен: в src нет ни определения построимого числа, ни утверждения о том, что построение циркулем и линейкой остаётся в квадратичной башне; алгебраическая половина — QuadraticTower.v.' });
  fix('Конструктивность оказалась достижимостью ярусом $2$, а греческие невозможности — теоремами о', 'greek_impossibilities',
    { theorem: 'greek_cubics_no_root_in_tower', file: QT, assumptions: CL,
      note: KEPT + N_GREEK + ' Достижимость ярусом 2 — pentagon_root_on_first_floor (:401), pentagon_in_Qsqrt5 (stdlib/ConstructiblePolygons.v). ' + N_HALF });
  // стр. 128 — смешанная: «невозможности» закрыты, «конечные поля» остаются до шага 5
  fix('ярусы, невозможности, нормы, конечные поля,', null,
    { verdict: 'mismatch-statement',
      note: '«Невозможности» закрыты на шаге 3 Части XI (25.11): три кубических уравнения не имеют корня ни на одном этаже никакой квадратичной башни над ℚ (greek_cubics_no_root_in_tower, QuadraticTower.v:334). Остаётся «конечные поля» — 𝔽₅ и 𝔽₇ (заметки, расхождение 2; шаг 5). Нормы и степени многочленов — как сказано. Цена верна.' });

  save();
}
