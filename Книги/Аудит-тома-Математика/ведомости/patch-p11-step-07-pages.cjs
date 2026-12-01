// Часть XI, шаг 7, страницы (2026-12-01): 13 правок глав XI.6 и XI.1 — замыкание ℚ как процесс
// (места 6.1, 1.3; вопрос 1 — вариант 1) и строки вступления Части о соответствии Галуа и простоте A₅.
// Запускать ПОСЛЕ внесения правок. Формализация — новый src/algebra/RadicalTower.v; прежние файлы не менялись.
// Запуск: node patch-p11-step-07-pages.cjs  (затем relocate + merge по part11-ch01, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 01.12 (Часть XI, шаг 7, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const RT = 'src/algebra/RadicalTower.v';
const ACP = 'src/algebra/AlgebraicClosureProcess.v';
const GC = 'src/algebra/GaloisCorrespondenceQ23.v';
const PG = 'src/algebra/PermutationGroups.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE1 = page('01 Поле как роль-расширение; степень как ярус.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on1 = on(PAGE1, 'XI.1'), on6 = on(PAGE6, 'XI.6');

function open(name) {
  const p = path.join(__dirname, name + '.json');
  const j = JSON.parse(fs.readFileSync(p, 'utf8'));
  let n = 0, added = 0, dropped = 0;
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
  // запись снимается: её фразы на странице больше нет
  const drop = (prefix, th) => {
    const r = pick(prefix, th); if (!r) return;
    j.records = j.records.filter((x) => x !== r); dropped++;
  };
  const add = (rec) => {
    if (j.records.some((r) => (r.theorem || null) === (rec.theorem || null) && (r.file || null) === (rec.file || null) && norm(r.claim) === norm(rec.claim))) return;
    j.records.push(Object.assign({ line: 0, page_price: '', verdict: 'ok', note: '' }, rec)); added++;
  };
  const save = () => {
    const seen = new Set(); const before = j.records.length;
    j.records = j.records.filter((r) => { const k = (r.theorem || '') + '|' + (r.file || '') + '|' + norm(r.claim); if (seen.has(k)) return false; seen.add(k); return true; });
    if (before !== j.records.length) console.log(name + '.json: снято дублей ' + (before - j.records.length));
    fs.writeFileSync(p, JSON.stringify(j, null, 1) + '\n');
    console.log(name + '.json: изменено ' + n + ', добавлено ' + added + ', снято ' + dropped + ', всего ' + j.records.length + ', не «верно» ' + j.records.filter((r) => r.verdict !== 'ok').length);
  };
  return { j, fix, drop, add, save };
}

// --- утверждения (номера строк — по src/algebra/RadicalTower.v)
const N_RUNG = 'Fixpoint rung (n : nat) : Rung (RadicalTower.v:175): rung 0 = rung0 — поле ℚ с выделенным элементом 2 (:166); rung (S k) = rung_step (rung k) — квадратичное расширение по выделенному элементу, новый выделенный элемент — присоединённый корень (:170). Запись Rung (:153): поле (запись Field шага 1 Части XI) и элемент, у которого ни он сам, ни противоположный ему не квадраты в этом поле. Первая ступень есть ℚ[√2] шага 1: rung1_is_Qsqrt2 (:186).';
const N_NOMAX = 'radical_tower_no_maximal_rung (RadicalTower.v:207): forall n : nat — вложение qx_of ступени n в ступень n + 1 отражает равенство (инъективно) и сохраняет сложение, умножение и единицу; forall z, ~ fld_eq (rF (rung n)) (fld_mul (rF (rung n)) z z) (rt (rung n)) — у выделенного элемента ступени n нет в ней квадратного корня; fld_eq (rF (rung (S n))) (fld_mul … (rt (rung (S n))) (rt (rung (S n)))) (qx_of (rF (rung n)) (rt (rung n))) — на ступени n + 1 корень есть; forall a, ~ fld_eq (rF (rung (S n))) (rt (rung (S n))) (qx_of (rF (rung n)) a) — и в образ ступени n он не попадает. ' + CL + '.';
const N_RAISE = 'raise_embedding (RadicalTower.v:255): forall n d : nat — отображение raise n d ступени n в ступень d + n (:247) отражает и сохраняет равенство, сохраняет сложение, умножение и единицу: элемент при подъёме на любое число ступеней остаётся тем же. ' + CL + '.';
const N_GREEK = 'no_greek_roots_in_radical_tower (RadicalTower.v:301): forall n : nat — на ступени n нет x с x³ = 2, нет x с x³ = 3x + 1, нет x с x³ + x² = 2x + 1 (числа — образы rung_iota n). Из rung_in_tower (:292): QuadTower (rF (rung n)) (rung_iota n), и greek_cubics_no_root_in_tower (QuadraticTower.v:334). ' + CL + '.';
const N_PAGE3 = 'page_tower_three_floors (RadicalTower.v:445): QuadTower Qsqrt2_field _ /\\ QuadTower Qsqrt2_sqrt3_field _ /\\ QuadTower Qsqrt235_field _ /\\ (forall r : Q, ~ r * r == 2) /\\ fld_nonsquare Qsqrt2_field three_in_Qsqrt2 /\\ fld_nonsquare Qsqrt2_sqrt3_field five_in_Q23. Qsqrt235_field (:434) — квадратичное расширение поля ℚ[√2][√3] по числу 5. ' + CL + '.';
const N_FIVE = 'five_nonsquare_in_E (RadicalTower.v:384): forall u : E, ~ Eeq (Emul u u) (Eofq 5); то же для поля из вложенных пар — five_nonsquare_in_Q23 (:423). Довод: элемент с квадратом 5 каждая из симметрий либо оставляет на месте, либо переводит в противоположный; остаются случаи a, b√2, c√3, k√6, то есть рациональные корни из 5, 10, 15, 30 (no_sq_10, no_sq_15, no_sq_30, :359–:373). ' + CL + '.';
const N_INST = 'Definition radical_tower : AlgebraicClosureProcess.AlgTower (RadicalTower.v:325): носители ступеней — fld_car (rF (rung n)), пометка — 2 ^ n, вложения — qx_of; radical_tower_is_process (:332) — три прежних утверждения на этом экземпляре. ' + CL + '.';
const N_SYN = 'closure_process_tower (RadicalTower.v:464): forall n : nat — QuadTower (rF (rung n)) (rung_iota n); у выделенного элемента ступени n нет в ней квадратного корня; на ступени n + 1 корень есть и в образ ступени n не попадает; вложение в следующую ступень инъективно. ' + CL + '.';
const N_NOT = 'Вне формализации: само алгебраическое замыкание ℚ — что корни всякого рационального многочлена лежат на какой-то ступени (на ступенях башни rung лежат корни степени 2ⁿ из двух и их рациональные сочетания, не более); мультиквадратичная башня √2, √3, √5, … дальше третьего этажа (независимость корней из всех простых); прямой предел башни как одно поле; многочлены над полем и присоединение корня произвольного многочлена (шапка RadicalTower.v, «NOT claimed»).';
const N_PRICE = 'Цена верна: Print Assumptions всех 32 объявлений RadicalTower.v — Closed under the global context (_p11step7/VerifyStep7.v).';
// прежний файл
const N_OLD = 'Record AlgTower (AlgebraicClosureProcess.v:52): carrier : nat -> Type, cdim : nat -> nat, cemb, cemb_inj, cdim_grows — семейство типов, инъективные отображения и строго растущая числовая пометка, не связанная с носителем; полей, многочленов и корней в записи нет.';
const N_OLD_NM = 'no_maximal_rung (AlgebraicClosureProcess.v:69): forall (T : AlgTower) n, exists m, cdim T n < cdim T m — повторяет поле записи cdim_grows (свидетель S n).';
const N_OLD_GERM = 'germ_finitely_sited (AlgebraicClosureProcess.v:91): forall (T : AlgTower) (g : Germ T), exists n (x : carrier T n), g = germ_of T n x; Germ T := { n : nat & carrier T n } (:85) — несвязное объединение ступеней, утверждение есть разбор пары.';
// шаг 6
const N_GSYN = 'galois_correspondence_Q23 (GaloisCorrespondenceQ23.v:746) — конъюнкция шести утверждений: группа симметрий есть V4; подгрупп ровно пять; неподвижное множество подгруппы — подполе; Stab (Fix S) = S; включение обращается в обе стороны; промежуточная подалгебра при посылке о трёх корнях есть неподвижное множество одной из пяти подгрупп. ' + CL + '.';
const N_A5P = 'A5_perfect (PermutationGroups.v:460): Perfect A5, где A5 : GroupStr (:421) — чётные перестановки пяти точек. Доказано перебором: всякая чётная перестановка есть коммутатор двух чётных (A5_all_commutators, :443). ' + CL + '.';
const N_S5NS = 'S5_not_solvable (PermutationGroups.v:555): ~ Solvable S5 — из derived_perfect_not_solvable (:176), S5_derived_is_A5 (:535), A5sub_perfect (:526). ' + CL + '.';
const N_ENG = 'quintic_group_engine (PermutationGroups.v:576) — конъюнкция: движок без посылки о равенстве; Perfect A5, NonAbelianFull A5, ~ Solvable A5; IsDerived S5 (fullS S5) A5sub, IsDerived S5 A5sub A5sub; ~ Solvable S5, ~ Perfect S5; длины списков 120 и 60. ' + CL + '.';

// ================================================================ глава XI.1 (место 1.3 и закрытие Части)
{
  const { fix, add, save } = open('part11-ch01');
  const C42 = on1(L('для расширения $ℚ[¤sqrt2,¤sqrt3]$ построено *настоящее* соответствие Галуа: четыре явных автоморфизма, их группа Клейна $V_4$, вычисленные неподвижные подполя и конкретная таблица соответствия «подгруппа $¤leftrightarrow$ подполе» (таблица доказана в обе стороны) — не счётчики (глава 11.5);[^2]'));
  const C46 = on1(L('Чего ToS *не* делает: не строит абстрактное соответствие $L/K¤mapsto¤Aut(L/K)$ для *произвольного* $L/K$ (только конкретно для конкретных расширений); не доказывает общую теорему Абеля–Руффини и Основную теорему в полной общности; простоту группы $A_5$ не доказывает (движку она не нужна: доказана совершенность $A_5$, а с ней неразрешимость $S_5$).'));
  const F1ADD = on1('То же верно для файлов, добавленных при сверке Части XI: `QuadraticExtension`, `QuadraticFieldsQ`, `FieldQ23`, `IrreducibilityQ`, `FieldCbrt2`, `QuadraticTower`, `PrimeField`, `NormTowerUnits`, `GaloisCorrespondenceQ23`, `PermutationGroups`, `RadicalTower` (`algebra/`) и `CrystallographicOrders` (`stdlib/`).');
  const F2ADD = on1('Соответствие в обе стороны — `galois_correspondence_Q23` (`GaloisCorrespondenceQ23.v`).');
  const F3ADD = on1(L('Применение к $A_5$ и $S_5$ — `quintic_group_engine` (`PermutationGroups.v`).'));
  const F4A = on1(L('`RadicalTower.v` (0 аксиом): бесконечная башня полей над $ℚ$, в которой «нет максимальной ступени» — теорема о полях (`radical_tower_no_maximal_rung`).'));
  const F4B = on1(L('Само замыкание $ℚ$ — что корни всякого рационального многочлена лежат на какой-то ступени — не формализовано.'));
  const F4C = on1('Прежний `AlgebraicClosureProcess.v` (14 Qed, 0 аксиом) — схема башни: `no_maximal_rung`, `germ_finitely_sited`.');

  // стр. 42: соответствие Галуа — «таблица доказана в обе стороны»
  fix(L('для расширения $ℚ[¤sqrt2,¤sqrt3]$ построено *настоящее* соответствие Галуа'), 'fix_V4_iff',
    { claim: C42, theorem: 'galois_correspondence_Q23', file: GC, assumptions: CL,
      note: DONE + ': «(полная биекция — её математическое чтение)» → «(таблица доказана в обе стороны)». ' + N_GSYN + ' Полнота списка промежуточных полей — при посылке о трёх корнях (intermediate_classification, :694); подробно — ведомость главы 11.5.' });

  // стр. 44: замыкание как процесс (место 1.3) — фраза не менялась
  fix(L('алгебраическое замыкание $ℚ$ оказывается *не стеной, а процессом*'), 'no_maximal_rung',
    { theorem: 'radical_tower_no_maximal_rung', file: RT, assumptions: CL,
      note: KEPT + 'словам «восходящая башня конечных расширений, у которой нет максимальной ступени» теперь отвечает теорема о полях: ' + N_NOMAX + ' ' + N_RUNG + ' Прежняя ' + N_OLD_NM + ' ' + N_NOT + ' Сноска 4 страницы называет и то, и другое.' });

  // стр. 46–49: «Чего ToS не делает» — простота A₅
  fix('Чего ToS *не* делает: не строит абстрактное соответствие', 'quintic_galois_group_not_solvable',
    { claim: C46, theorem: 'A5_perfect', file: PG, assumptions: CL,
      note: DONE + ': «простоту группы A₅ (тяжёлую конечную комбинаторику) подаёт как явную посылку, а не выводит в движке» → «не доказывает (движку она не нужна: доказана совершенность A₅, а с ней неразрешимость S₅)». ' + N_A5P + ' Простоты A₅ (перебора нормальных подгрупп) в src нет. Абстрактного соответствия для произвольного расширения, общей теоремы Абеля–Руффини и Основной теоремы в общем виде в src нет.' });
  add({ theorem: 'S5_not_solvable', file: PG, assumptions: CL, claim: C46, note: '«…а с ней неразрешимость S₅»: ' + N_S5NS });

  // сноска 1: файлы сверки
  add({ theorem: null, file: RT, claim: F1ADD, page_price: 'Closed under the global context (0 аксиом)',
    assumptions: 'все 675 объявлений двенадцати файлов сверки Части XI: Closed under the global context',
    note: DONE + ': сноска дополнена. Верно: Print Assumptions всех объявлений двенадцати файлов (QuadraticExtension 66, QuadraticFieldsQ 27, FieldQ23 61, IrreducibilityQ 39, FieldCbrt2 49, QuadraticTower 28, CrystallographicOrders 63, PrimeField 67, NormTowerUnits 88, GaloisCorrespondenceQ23 70, PermutationGroups 85, RadicalTower 32 — всего 675) — Closed under the global context (пробные файлы Verify*.v в папках _p11step1 … _p11step7); в файлах 493 строки Qed; строк Axiom, Parameter, Admitted нет.' });

  // сноска 2
  add({ theorem: 'galois_correspondence_Q23', file: GC, assumptions: CL, claim: F2ADD, note: DONE + ': сноска дополнена. ' + N_GSYN });
  // сноска 3
  add({ theorem: 'quintic_group_engine', file: PG, assumptions: CL, claim: F3ADD, note: DONE + ': сноска дополнена. ' + N_ENG });

  // сноска 4 (место 1.3)
  add({ theorem: 'radical_tower_no_maximal_rung', file: RT, assumptions: CL, page_price: '0 аксиом', claim: F4A,
    note: DONE + ': сноска переписана. ' + N_NOMAX + ' ' + N_PRICE });
  add({ theorem: null, file: null, claim: F4B, note: DONE + ': граница названа. Верно. ' + N_NOT });
  fix('`AlgebraicClosureProcess.v` (14 Qed, 0 аксиом): `no_maximal_rung`', 'no_maximal_rung',
    { claim: F4C, assumptions: CL,
      note: DONE + ': файл назван прежним и схемой башни. Число и цена верны: 14 строк Qed (три из них — Example); Closed under the global context. ' + N_OLD_NM + ' ' + N_OLD });
  fix('`AlgebraicClosureProcess.v` (14 Qed, 0 аксиом): `no_maximal_rung`', 'germ_finitely_sited',
    { claim: F4C, assumptions: CL,
      note: DONE + ': файл назван прежним и схемой башни. ' + N_OLD_GERM + ' Closed under the global context.' });

  save();
}

// ================================================================ глава XI.6 (место 6.1; вопрос 1 — вариант 1)
{
  const { fix, drop, add, save } = open('part11-ch06');
  const C66 = on6('у которой *нет максимальной ступени* и в которой *каждый* элемент локализован на какой-то конечной ступени.[^1]');
  const C75A = on6(L('Формализация доказывает именно *башенную онтологию* процесса — на бесконечной башне настоящих полей $ℚ¤subsetℚ[2^{1/2}]¤subsetℚ[2^{1/4}]¤subset¤cdots$: каждая ступень — поле, вложение в следующую — инъективный гомоморфизм, и максимальной ступени нет: на каждой ступени есть элемент без квадратного корня, а на следующей корень есть.'));
  const C75B = on6('Первые три этажа башни, выписанной выше, тоже построены как поля.');
  const C75C = on6('Чего формализация *не* доказывает: что корни всякого рационального многочлена лежат на какой-то ступени (само замыкание), и полный алгоритм факторизации и присоединения всех корней');
  const C96 = on6(L('**бесконечная башня полей без максимальной ступени** (модель замыкания $ℚ$ как процесса) | нет |'));
  const C97 = on6(L('само замыкание $ℚ$ — что корни всякого рационального многочлена лежат на какой-то ступени башни'));
  const C112 = on6('построено (0 аксиом, включая башню полей без максимальной ступени)');
  const C133 = on6(L('движок неразрешимости (совершенная неабелева$ ¤Rightarrow$ не разрешима), и бесконечную башню полей — модель замыкания как процесса.'));
  const C141 = on6(L('**Честные границы.** Перечислены в карте (§11.6.4): абстрактный функтор для произвольного $L/K$, $A_5$-простота, полный Абель–Руффини — труд/роль-пределы'));
  const F1A = on6(L('`algebra/RadicalTower.v` (0 аксиом): башня полей `rung` — $ℚ$, а на каждом шаге присоединяется квадратный корень из выделенного элемента ($2$, $¤sqrt2$, $¤sqrt[4]2$, …).'));
  const F1B = on6('`radical_tower_no_maximal_rung`: вложение ступени в следующую есть инъективный гомоморфизм; у выделенного элемента на своей ступени квадратного корня нет, на следующей он есть и в образ прежней ступени не попадает.');
  const F1C = on6('`raise_embedding` — то же для вложения в любую следующую ступень;');
  const F1D = on6('`no_greek_roots_in_radical_tower` — ни на одной ступени нет корня трёх греческих кубических уравнений;');
  const F1E = on6(L('`page_tower_three_floors` — три выписанных этажа $ℚ[¤sqrt2]$, $ℚ[¤sqrt2,¤sqrt3]$, $ℚ[¤sqrt2,¤sqrt3,¤sqrt5]$ суть поля с собственными шагами'));
  const F1F = on6(L('(`five_nonsquare_in_E`: $5$ не квадрат в $ℚ[¤sqrt2,¤sqrt3]$)'));
  const F1G = on6('запись `AlgTower` (ступени, вложения, растущая числовая пометка)');
  const F1H = on6('`no_maximal_rung` (рост пометки)');
  const F1I = on6('схема башни: запись `AlgTower` (ступени, вложения, растущая числовая пометка), `no_maximal_rung` (рост пометки), `tower_unbounded`');
  const F1J = on6('`germ_finitely_sited` (всякий элемент объединения ступеней есть пара «номер ступени, элемент»)');
  const F1K = on6('пример `multiquadratic` — списки рациональных с пометками $2^n$, без умножения.');
  const F1L = on6('Башня полей есть экземпляр этой записи (`radical_tower`).');
  const F1M = on6(L('Четвёртый и следующие этажи мультиквадратичной башни (независимость корней из всех простых) и само замыкание $ℚ$ — что корни всякого рационального многочлена лежат на какой-то ступени — не формализованы.'));

  // стр. 66: «нет максимальной ступени», «каждый элемент локализован» — фраза не менялась
  fix('у которой *нет максимальной ступени* и в которой *каждый* элемент локализован', 'no_maximal_rung',
    { theorem: 'radical_tower_no_maximal_rung', file: RT, assumptions: CL,
      note: KEPT + 'в прежнем файле «нет максимальной ступени» было ростом числовой пометки записи AlgTower; теперь это теорема о полях: ' + N_NOMAX + ' Башня формализации — корни степени 2ⁿ из двух; три первых этажа башни, выписанной на странице, — page_tower_three_floors (:445); следующий абзац страницы и сноска 1 называют это прямо. ' + N_NOT });
  add({ theorem: 'raise_embedding', file: RT, assumptions: CL, claim: C66,
    note: '«Каждый элемент локализован на какой-то конечной ступени»: элемент башни по построению есть элемент ступени rung n (вложенные пары рациональных), и при подъёме он остаётся тем же: ' + N_RAISE });

  // стр. 75–81: что доказывает формализация о башне
  fix('Формальный файл доказывает именно *башенную онтологию* процесса', 'closure_is_a_process',
    { claim: C75A, theorem: 'radical_tower_no_maximal_rung', file: RT, assumptions: CL,
      note: DONE + ': абзац переписан — названа башня, на которой доказана «башенная онтология». ' + N_NOMAX + ' «Каждая ступень — поле»: rF (rung n) : Field по типу записи Rung (:153).' });
  add({ theorem: 'closure_process_tower', file: RT, assumptions: CL, claim: C75A, note: 'Свод: ' + N_SYN });
  add({ theorem: 'page_tower_three_floors', file: RT, assumptions: CL, claim: C75B, note: DONE + ': фраза добавлена. ' + N_PAGE3 + ' ' + N_FIVE });
  add({ theorem: null, file: null, claim: C75C, note: DONE + ': граница названа. Верно. ' + N_NOT });

  // стр. 96: строка «Построено» (вопрос 1 — вариант 1)
  fix(L('**замыкание $ℚ$ как процесс** | нет |'), 'closure_is_a_process',
    { claim: C96, theorem: 'radical_tower_no_maximal_rung', file: RT, assumptions: CL,
      note: DONE + ' (вопрос 1 — вариант 1): «замыкание ℚ как процесс» → «бесконечная башня полей без максимальной ступени (модель замыкания ℚ как процесса)». ' + N_NOMAX + ' ' + N_PRICE });

  // стр. 97: строка «Труд-бэклог» (вопрос 1 — вариант 1)
  add({ theorem: null, file: null, claim: C97,
    note: DONE + ' (вопрос 1 — вариант 1): строка «Труд-бэклог» дополнена. Статус «не сделано» честен. ' + N_NOT });

  // стр. 112: курсивная строка о карте (вопрос 1 — вариант 1)
  fix('построено (0 аксиом, включая замыкание-процесс)', null,
    { claim: C112, theorem: 'radical_tower_no_maximal_rung', file: RT, assumptions: CL, page_price: '0 аксиом',
      note: DONE + ' (вопрос 1 — вариант 1): «включая замыкание-процесс» → «включая башню полей без максимальной ступени». ' + N_PRICE });

  // стр. 133: «Что даёт» (вопрос 1 — вариант 1)
  fix(L('движок неразрешимости (совершенная неабелева$ ¤Rightarrow$ не разрешима), и замыкание как процесс.'), 'perfect_nonabelian_not_solvable_nodec',
    { claim: C133,
      note: DONE + ' (вопрос 1 — вариант 1): «и замыкание как процесс» → «и бесконечную башню полей — модель замыкания как процесса». Движок: perfect_nonabelian_not_solvable_nodec (PermutationGroups.v:165): forall G : GroupStr, Perfect G -> NonAbelianFull G -> ~ Solvable G. Closed under the global context. Башня — отдельная запись к той же фразе. Цена верна.' });
  add({ theorem: 'radical_tower_no_maximal_rung', file: RT, assumptions: CL, page_price: '0 новых аксиом по Print Assumptions', claim: C133,
    note: '«Бесконечную башню полей — модель замыкания как процесса»: ' + N_NOMAX + ' ' + N_PRICE });

  // стр. 141: «Честные границы» разбора
  add({ theorem: null, file: null, claim: C141,
    note: DONE + ': «A₅-простота в движке» → «A₅-простота». Верно: простота A₅ не доказывается и движку не нужна — доказана совершенность (A5_perfect, PermutationGroups.v:460); абстрактного соответствия для произвольного расширения и полной теоремы Абеля–Руффини в src нет.' });

  // сноска 1: новый файл
  add({ theorem: 'rung', file: RT, assumptions: CL, page_price: '0 аксиом', claim: F1A, note: DONE + ': сноска переписана. ' + N_RUNG + ' ' + N_PRICE });
  add({ theorem: 'radical_tower_no_maximal_rung', file: RT, assumptions: CL, claim: F1B, note: N_NOMAX });
  add({ theorem: 'raise_embedding', file: RT, assumptions: CL, claim: F1C, note: N_RAISE });
  add({ theorem: 'no_greek_roots_in_radical_tower', file: RT, assumptions: CL, claim: F1D, note: N_GREEK });
  add({ theorem: 'page_tower_three_floors', file: RT, assumptions: CL, claim: F1E, note: N_PAGE3 });
  add({ theorem: 'five_nonsquare_in_E', file: RT, assumptions: CL, claim: F1F, note: N_FIVE });
  add({ theorem: 'radical_tower', file: RT, assumptions: CL, claim: F1L, note: N_INST });
  add({ theorem: null, file: null, claim: F1M, note: 'Верно. ' + N_NOT });

  // сноска 1: прежний файл — слова приведены к тому, что в нём стоит
  fix('абстрактная башня `AlgTower` (ступени, размерности, вложения со строгим ростом)', 'AlgTower',
    { claim: F1G, assumptions: CL,
      note: DONE + ': «абстрактная башня (ступени, размерности, вложения со строгим ростом)» → «запись (ступени, вложения, растущая числовая пометка)». ' + N_OLD });
  fix('`no_maximal_rung` (нет максимальной ступени)', 'no_maximal_rung',
    { claim: F1H, assumptions: CL,
      note: DONE + ': «(нет максимальной ступени)» → «(рост пометки)». ' + N_OLD_NM + ' Closed under the global context.' });
  fix('`tower_unbounded` (размерности превосходят любую границу)', 'tower_unbounded',
    { claim: F1I, assumptions: CL,
      note: DONE + ': пояснение в скобках снято, теорема названа в перечне схемы. tower_unbounded (AlgebraicClosureProcess.v:73): forall (T : AlgTower) b, exists n, b < cdim T n — о числовой пометке cdim. Одноимённое объявление есть в foundation/ERRLevelTower.v:103; глава называет этот файл. Closed under the global context.' });
  fix('`germ_finitely_sited` (каждый элемент копредела локализован на конечной ступени)', 'germ_finitely_sited',
    { claim: F1J, assumptions: CL,
      note: DONE + ': «каждый элемент копредела локализован на конечной ступени» → «всякий элемент объединения ступеней есть пара „номер ступени, элемент“». ' + N_OLD_GERM + ' Closed under the global context.' });
  fix('капстоун `closure_is_a_process`', 'closure_is_a_process',
    { assumptions: CL,
      note: DONE + ' (текст слов не менялся; изменено окружение): теорема названа капстоуном прежнего файла-схемы. closure_is_a_process (AlgebraicClosureProcess.v:106) — конъюнкция no_maximal_rung, tower_unbounded, germ_finitely_sited для произвольной записи AlgTower; на башне полей — radical_tower_is_process (RadicalTower.v:332). Closed under the global context.' });
  fix('Конкретный экземпляр `multiquadratic` — мультиквадратичная башня размерностей', 'multiquadratic',
    { claim: F1K, assumptions: CL,
      note: DONE + ': «мультиквадратичная башня размерностей 2ⁿ» → «списки рациональных с пометками 2ⁿ, без умножения». Definition multiquadratic (AlgebraicClosureProcess.v:149): carrier := fun _ => list Q, cdim := fun n => 2 ^ n, cemb — дополнение списка нулями; умножения и корней √2, √3, √5 нет. Closed under the global context.' });
  // фраза «её ступень 2 совпадает по размерности с [ℚ[√2,√3]:ℚ]=4» со страницы снята
  drop('её ступень 2 совпадает по размерности с', 'rung2_dim');

  save();
}
