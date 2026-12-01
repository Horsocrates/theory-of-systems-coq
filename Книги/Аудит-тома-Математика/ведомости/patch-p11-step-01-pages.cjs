// Часть XI, шаг 1, страницы (2026-11-25): 6 правок главы XI.1 — поля ℚ[√d] и ℚ[√2,√3], степень, закон башни
// (места 1.1, 1.2); место 6.5 главы XI.6 закрыто формализацией без правки страницы.
// Запускать ПОСЛЕ внесения правок по слову автора.
// Формализация — новые src/algebra/QuadraticExtension.v, QuadraticFieldsQ.v, FieldQ23.v; прежние файлы не менялись.
// Запуск: node patch-p11-step-01-pages.cjs  (затем relocate + merge по part11-ch01, part11-ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 25.11 (Часть XI, шаг 1, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const QE = 'src/algebra/QuadraticExtension.v';
const QF = 'src/algebra/QuadraticFieldsQ.v';
const F23 = 'src/algebra/FieldQ23.v';
const GD = 'src/algebra/GaloisDegreeQ23.v';
const RF = 'src/stdlib/RingField.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const PAGE1 = norm(fs.readFileSync(LIVE + '01 Поле как роль-расширение; степень как ярус.md', 'utf8'));
const onPage = (c) => { if (!PAGE1.includes(norm(c))) throw new Error('цитаты нет на странице XI.1: ' + c.slice(0, 80)); return c; };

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
const N_BASIS = "E_basis_over_Q (FieldQ23.v:310): (forall u, Eeq u (combo4 (c0 u) (c1 u) (c2 u) (c3 u))) /\\ (forall a b c k a' b' c' k', Eeq (combo4 a b c k) (combo4 a' b' c' k') -> a == a' /\\ b == b' /\\ c == c' /\\ k == k'); combo4 (:300) — комбинация 1, r2, r3, r2·r3 с рациональными коэффициентами. " + CL + '.';
const N_FIELD = 'E_is_field (FieldQ23.v:259): forall u, ~ Eeq u Ezero -> exists v, Eeq (Emul u v) Eone. E_field (:277) — запись E как экземпляр Field; обратный Einv (:239) приходит из поля ℚ[√2][√3] по изоморфизму E_is_iterated_quadratic (:220); E_integral (:280) — нет делителей нуля. ' + CL + '.';
const N_FOUR = 'galois_group_exactly_four (FieldQ23.v:520): forall f, Q_alg_endo f -> f совпадает на всех элементах с a_id, либо с a_sig, либо с a_tau, либо с a_st; Q_alg_endo (:478) — согласовано с Eeq, сохраняет Eadd и Emul, неподвижно на Eofq. Попарная различность четырёх — galois_group_four_distinct (GaloisDegreeQ23.v:46). ' + CL + '.';
const N_SUM = 'degree_and_galois_order_Q23 (FieldQ23.v:568) — конъюнкция шести утверждений о записи E: 1, √2, √3, √6 порождают E над ℚ; они линейно независимы; всякий ненулевой элемент обратим; четыре отображения — гомоморфизмы над ℚ; они попарно различны; других нет. ' + CL + '.';
const N_TOWER = 'tower_law_Q23 (FieldQ23.v:398) — конъюнкция трёх пар «порождает / единственность»: {1, r2} — для нижнего этажа inK (:326) над ℚ; {1, r3} — для E над нижним этажом; четыре попарных произведения — для E над ℚ. Нижний этаж — подполе: K_is_subfield (:333). ' + CL + '.';
const N_T2 = 'tower2_basis (QuadraticExtension.v:531): для поля F, d — не квадрат в F, e — не квадрат в F[√d] всякий элемент верхнего этажа есть комбинация 1, √d, √e, √d·√e с коэффициентами из F (t2_comb), и равенство двух комбинаций влечёт равенство коэффициентов. ' + CL + '.';
const N_THREE = 'three_nonsquare_in_Qsqrt2 (FieldQ23.v:160): fld_nonsquare Qsqrt2_field (3, 0) — выведено из sqrt3_not_in_Qsqrt2 (IndependenceQ23.v:34). Qsqrt2_sqrt3_field (:169) := tower2_top Q_field 2 … — второй этаж общей теоремы. ' + CL + '.';
const N_ISO = 'E_is_iterated_quadratic (FieldQ23.v:220): to_pairs и of_pairs взаимно обратны, согласованы с равенством (Eeq u v <-> равенство в Qsqrt2_sqrt3_field), сохраняют сложение, умножение и единицу. ' + CL + '.';
const N_QD = 'QD_field (QuadraticFieldsQ.v:72): forall d, Qnonsquare d -> Field, := QuadExt Q_field d Hd — пары рациональных чисел с правилом «корень в квадрате равен d». Экземпляры: Qsqrt2_field, Qsqrt3_field, Qsqrt6_field (:147–149), Qi_field (:155), QsqrtZ_field (:165 — всякое целое, не являющееся квадратом). ' + CL + '.';
const N_QE = 'QuadExt (QuadraticExtension.v:445): forall (F : Field) (d : fld_car F), fld_nonsquare F d -> Field — пары над F; обратимость ненулевых — qx_inv_r (:425), через норму: qx_norm_nonzero (:408). ' + CL + '.';
const N_EF = 'E_field (FieldQ23.v:277) := mkField E_ring Einv Einv_compat Einv_r — запись E из GaloisQ23.v как экземпляр записи Field. ' + CL + '.';
const N_01 = 'Record Field (RingField.v:54): кольцо с обратным для ненулевых; условия 0 ≠ 1 в записи нет — Field_record_allows_one_eq_zero (QuadraticFieldsQ.v:218). Для построенных полей оно доказано: QD_nontrivial (QuadraticFieldsQ.v:139), E_nontrivial (FieldQ23.v:262), в общем виде — QuadExt_nontrivial (QuadraticExtension.v:448).';
const N_FORM = 'QD_formulas (QuadraticFieldsQ.v:75): в QD_field d Hd сумма пар (a,b), (c,e) есть (a + c, b + e), произведение — (a*c + d*(b*e), a*e + b*c), обратный к (a,b) — (a / (a*a − d*(b*b)), −b / (a*a − d*(b*b))); равенства по определению. ' + CL + '.';
const N_INV = 'QD_invertible (QuadraticFieldsQ.v:97): forall d, Qnonsquare d -> forall a b, ~ (a == 0 /\\ b == 0) -> exists c e, a*c + d*(b*e) == 1 /\\ a*e + b*c == 0. ' + CL + '.';
const N_SPLIT = 'E_is_splitting_field (FieldQ23.v:456) — конъюнкция: всякий ненулевой элемент E обратим; x·x = 2 в E тогда и только тогда, когда x = r2 или x = −r2; то же для 3 и r3; всякий элемент E есть комбинация 1, r2, r3, r2·r3 с рациональными коэффициентами. Опирается на sqrt_in_E_pm (:429). ' + CL + '.';

// ================================================================ глава XI.1
{
  const { fix, add, claimOf, save } = open('part11-ch01');

  // новые цитаты страницы
  const C68 = onPage(L('(a,b)¤cdot(c,e) = (ac+d¤,be,¤;ae+bc),'));
  const C195 = onPage('Общий закон башни для произвольных расширений не доказан — только для башни из двух квадратичных этажей (над любым полем).');
  const F5 = onPage('Для всякого $d$, не являющегося квадратом рационального числа, правила пар, норма и обратный — `QuadraticFieldsQ.v`: `QD_formulas`, `QD_invertible`.');
  const F9A = onPage(L('`FieldQ23.v`: $¤{1,¤sqrt2,¤sqrt3,¤sqrt6¤}$ — базис записи `E` над $ℚ$, порождает и линейно независим (`E_basis_over_Q`); `E` — поле (`E_is_field`); четыре автоморфизма попарно различны (`galois_group_four_distinct`, `GaloisDegreeQ23.v`), и других нет: всякое отображение `E` в себя, сохраняющее сложение, умножение и $ℚ$, совпадает с одним из четырёх (`galois_group_exactly_four`); свод — `degree_and_galois_order_Q23`.'));
  const F9B = onPage(L('Закон башни для этой башни — утверждение о базисах (`tower_law_Q23`): $¤{1,¤sqrt2¤}$ — базис $ℚ[¤sqrt2]$ над $ℚ$, $¤{1,¤sqrt3¤}$ — базис `E` над $ℚ[¤sqrt2]$, четыре попарных произведения — базис `E` над $ℚ$; то же для двух квадратичных этажей над любым полем — `tower2_basis` (`QuadraticExtension.v`).'));
  const F9C = onPage('Степень $4$ здесь — число элементов этого базиса; что всякий другой базис состоит из стольких же элементов, отдельно не доказывалось.');
  const F10A = onPage(L('Из неё выведено, что запись `E` — поле: `E` есть квадратичное расширение поля $ℚ[¤sqrt2]$ по числу $3$, которое в нём не квадрат (`three_nonsquare_in_Qsqrt2`, `E_is_iterated_quadratic`, `E_is_field`; `FieldQ23.v`).'));
  const F10B = onPage('Это и делает степень $4$ подлинной, а не формальной размерностью.');
  const F11A = onPage(L('`RingField.v`: `Record Ring` и `Record Field` с аксиомами кольца и поля; условия $0¤neq1$ в записи нет — оно доказано для каждого построенного поля.'));
  const F11B = onPage(L('Экземпляры: $ℚ$ (`Q_field`); $ℚ[¤sqrt d]$ для всякого рационального $d$, не являющегося квадратом рационального числа (`QD_field`, `QuadraticFieldsQ.v`), — в их числе $ℚ[¤sqrt2]$, $ℚ[¤sqrt3]$, $ℚ[¤sqrt6]$, $ℚ[i]$; $ℚ[¤sqrt2,¤sqrt3]$ (`E_field`, `FieldQ23.v`).'));
  const F11C = onPage('Шаг «присоединить корень из неквадрата» доказан сразу для любого уже построенного поля: квадратичное расширение поля по неквадрату есть поле (`QuadExt`, `QuadraticExtension.v`); оба этажа башни — его применения.');

  // --- место 1.1: основной текст (фразы не менялись, стали верны)
  const P124 = 'Ярусы складываются по закону башни.';
  fix(P124, 'tower_law', { theorem: 'tower_law_Q23', file: F23, assumptions: CL,
    note: KEPT + '«невырожденная башня 2·2: каждый этаж есть честное расширение степени 2» — ' + N_TOWER });
  const P129 = 'В формализации это оформлено как *совпадение* размерности базиса';
  fix(P129, 'ext_degree', { theorem: 'degree_and_galois_order_Q23', file: F23, assumptions: CL,
    note: KEPT + N_SUM + ' Прежние ext_degree, galois_order (GaloisDegreeQ23.v:62–63) — числа из определений; страница на них больше не ссылается.' });
  const P147 = '*Степень — ярус роли-расширения:';
  fix(P147, 'galois_order', { theorem: 'galois_group_exactly_four', file: F23, assumptions: CL,
    note: KEPT + '«четыре автоморфизма = порядок группы»: ' + N_FOUR });
  add({ theorem: 'tower_law_Q23', file: F23, assumptions: CL, claim: claimOf(P147), note: '«Башня 2·2»: ' + N_TOWER });
  add({ theorem: 'E_basis_over_Q', file: F23, assumptions: CL, claim: claimOf(P147), note: '«[ℚ[√2,√3]:ℚ] = 4» как число элементов базиса: ' + N_BASIS + ' «[ℚ[√2]:ℚ] = 2» — QD_basis (QuadraticFieldsQ.v:124), K_basis_over_Q (FieldQ23.v:353).' });
  fix('Степень — ярус с доказанным законом башни', 'tower_law', { theorem: 'tower_law_Q23', file: F23, assumptions: CL,
    note: KEPT + 'закон башни доказан для этой башни как утверждение о базисах: ' + N_TOWER });
  fix('Общий закон башни для произвольных расширений не доказан — только для конкретных', 'tower_law', { claim: C195, theorem: 'tower2_basis', file: QE, assumptions: CL,
    note: DONE + ': «для конкретных квадратичных семейств» заменено точным — «для башни из двух квадратичных этажей (над любым полем)». ' + N_T2 + ' Для башни ℚ ⊂ ℚ[√2] ⊂ ℚ[√2,√3] — tower_law_Q23 (FieldQ23.v:398). Общий закон башни не доказан.' });
  fix('Башня $ℚ', 'ext_degree', { theorem: 'degree_and_galois_order_Q23', file: F23, assumptions: CL,
    note: KEPT + '«степень 4 доказана через четыре автоморфизма и независимость»: ' + N_SUM + ' Независимость — посылка, из которой выведено, что E поле: ' + N_THREE });

  // --- место 1.2: основной текст (фразы не менялись, стали верны)
  fix('Классика *начинает* с абстрактного поля', 'Q_field', { theorem: 'QD_field', file: QF, assumptions: CL,
    note: KEPT + '«проверка, что конкретные ℚ[√d] и впрямь удовлетворяют аксиомам» — ' + N_QD });
  fix('Каркас инстанцируется конкретными расширениями', 'Q_field', { theorem: 'E_field', file: F23, assumptions: CL,
    note: KEPT + 'экземпляры записи Field теперь есть: ' + N_EF + ' ' + N_QD + ' Цена верна: все 154 объявления трёх новых файлов — ' + CL + '.' });
  fix('*Абстрактная структура поля — роль-каркас', 'Field', {
    note: KEPT + 'запись Field (RingField.v:54) удостоверяет ℚ[√d] (QD_field, QuadraticFieldsQ.v:72) и ℚ[√2,√3] (E_field, FieldQ23.v:277). «А не первичный объект» — тезис автора.' });
  fix('Абстрактное поле — подтверждающий каркас, а не источник.', 'Q_field', { theorem: 'E_field', file: F23, assumptions: CL,
    note: KEPT + 'каркас подтверждает расширения: ' + N_EF + ' «А не источник» — тезис автора; в формализации оба этажа получены общей теоремой QuadExt (QuadraticExtension.v:445), о чём сказано в сноске 11.' });
  fix('а абстрактная запись поля играет роль подтверждающего каркаса', 'Q_field', { theorem: 'E_field', file: F23, assumptions: CL,
    note: KEPT + N_EF });

  // --- формула пар (стр. 68–69) и сноска 5
  add({ theorem: 'QD_formulas', file: QF, assumptions: CL, claim: C68,
    note: DONE + ': вторая пара записана как (c, e) — буква d обозначала и координату, и подкоренное число. ' + N_FORM });
  add({ theorem: 'QD_formulas', file: QF, assumptions: CL, claim: F5, note: DONE + ': отсылка добавлена. ' + N_FORM });
  add({ theorem: 'QD_invertible', file: QF, assumptions: CL, claim: F5, note: N_INV });

  // --- сноска 9
  const OLD9 = '`GaloisDegreeQ23.v`: `galois_group_four_distinct` (четыре автоморфизма попарно различны), `ext_degree`';
  fix(OLD9, 'galois_group_four_distinct', { claim: F9A,
    note: DONE + ': сноска переписана. galois_group_four_distinct (GaloisDegreeQ23.v:46): шесть отрицаний Eeq — id/σ, id/τ, id/στ, σ/τ, σ/στ, τ/στ, на элементах r2 и r3. ' + CL + '.' });
  fix(OLD9, 'ext_degree', { claim: F9A, theorem: 'E_basis_over_Q', file: F23, assumptions: CL, note: DONE + ': вместо числа ext_degree := 4 — базис. ' + N_BASIS });
  fix(OLD9, 'galois_order', { claim: F9A, theorem: 'galois_group_exactly_four', file: F23, assumptions: CL, note: DONE + ': вместо числа galois_order := 4 — теорема о том, что других автоморфизмов нет. ' + N_FOUR });
  fix(OLD9, 'tower_law', { claim: F9B, theorem: 'tower_law_Q23', file: F23, assumptions: CL, note: DONE + ': вместо равенства 2 * 2 = 4 — утверждение о базисах. ' + N_TOWER });
  add({ theorem: 'E_is_field', file: F23, assumptions: CL, claim: F9A, note: N_FIELD });
  add({ theorem: 'degree_and_galois_order_Q23', file: F23, assumptions: CL, claim: F9A, note: N_SUM });
  add({ theorem: 'tower2_basis', file: QE, assumptions: CL, claim: F9B, note: N_T2 });
  fix('Степень $4$ здесь — размерность формальной модели', 'generation', { claim: F9C, theorem: 'E_basis_over_Q', file: F23, assumptions: CL,
    note: DONE + ': оговорка уточнена. Степень 4 — число элементов базиса {1, √2, √3, √6} (E_basis_over_Q, FieldQ23.v:310). Инвариантность размерности (всякий базис E над ℚ состоит из четырёх элементов) в формализации не доказана — страница говорит это сама.' });

  // --- сноска 10
  fix('Вместе с `GaloisDegreeQ23.v` это делает степень', 'degree_equals_galois_order', { claim: F10A, theorem: 'three_nonsquare_in_Qsqrt2', file: F23, assumptions: CL,
    note: DONE + ': связь «независимость ⇒ поле» стала теоремой. ' + N_THREE });
  add({ theorem: 'E_is_iterated_quadratic', file: F23, assumptions: CL, claim: F10A, note: N_ISO });
  add({ theorem: 'E_is_field', file: F23, assumptions: CL, claim: F10A, note: N_FIELD });
  add({ theorem: 'E_is_field', file: F23, assumptions: CL, claim: F10B,
    note: '«Подлинной, а не формальной размерностью»: четырёхмерная запись есть поле, и это выведено из независимости. ' + N_FIELD });

  // --- сноска 11
  fix('`RingField.v`: `Record Ring` и `Record Field` с полным набором аксиом.', 'Field', { claim: F11A,
    note: DONE + ': сняты слова «с полным набором аксиом». ' + N_01 });
  add({ theorem: 'Q_field', file: RF, assumptions: CL, claim: F11B, note: 'Q_field (RingField.v:314) := mkField Q_ring Qinv Q_field_inv_compat Q_field_inv_r. ' + CL + '.' });
  add({ theorem: 'QD_field', file: QF, assumptions: CL, claim: F11B, note: N_QD });
  add({ theorem: 'E_field', file: F23, assumptions: CL, claim: F11B, note: N_EF });
  add({ theorem: 'QuadExt', file: QE, assumptions: CL, claim: F11C,
    note: DONE + ' (вариант 1 вопроса шага): общая теорема названа словами о шаге башни. ' + N_QE + ' Оба этажа — её применения: QD_field (QuadraticFieldsQ.v:72) и Qsqrt2_sqrt3_field (FieldQ23.v:169).' });

  save();
}

// ================================================================ глава XI.6
{
  const { fix, save } = open('part11-ch06');
  // место 6.5: «конкретное поле разложения» (стр. 92) — текст не менялся
  fix('конкретное поле разложения', 'generation', { theorem: 'E_is_splitting_field', file: F23, assumptions: CL,
    note: KEPT + N_SPLIT + ' Что E — поле: ' + N_FIELD });
  save();
}
