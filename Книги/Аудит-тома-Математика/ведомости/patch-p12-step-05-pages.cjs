// Часть XII, шаг 5, страницы (2026-12-01): 9 правок — 8 в главе XII.4 и 1 в главе XII.6 — алгебра Ли и
// отображение Кэли (места 4.1–4.3, 6.4; вопрос 1 — вариант 1: знак формулы Кэли).
// Запускать ПОСЛЕ внесения правок. Формализация — новый src/geometry/LieAlgebraCayleyBridge.v;
// прежние файлы не менялись.
// Запуск: node patch-p12-step-05-pages.cjs  (затем relocate + merge по part12-ch04, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 01.12 (Часть XII, шаг 5, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const SIGN = DONE + ' (вопрос 1 — вариант 1): формула «(I−K)(I+K)⁻¹» заменена на «(I+K)(I−K)⁻¹». ';
const CL = 'Closed under the global context';
const LCB = 'src/geometry/LieAlgebraCayleyBridge.v';
const RG = 'src/geometry/RotationGroupsOverQ.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE4 = page('04 Алгебра Ли и инфинитезимальная структура.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on4 = on(PAGE4, 'XII.4'), on6 = on(PAGE6, 'XII.6');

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
  return { j, fix, add, save };
}

// --- утверждения (номера строк — по src)
const N_NUM = 'cay_num_is_numerator (LieAlgebraCayleyBridge.v:521): forall v, Meq (Mmul (cayN v) (ImK v)) (Mscale (den v) (IpK v)) /\\ Meq (Mmul (ImK v) (cayN v)) (Mscale (den v) (IpK v)); IpK v = I + hat v, ImK v = I − hat v, den v = 1 + |v|², cayN v — таблица cay_num. cay_is_cayley_transform (:557): forall v, Meq (cay v) (Mmul (IpK v) (ImK_inv v)), то есть cay v = (I + K)(I − K)⁻¹. Формуле (I − K)(I + K)⁻¹ отвечает транспонированная таблица (cayley_minus_plus_is_transpose, :527). ' + CL + '.';
const N_SO3 = 'cay_in_SO3 (LieAlgebraCayleyBridge.v:564): forall v, orthogonal (cay v) /\\ Mdet (cay v) == 1; cay v := Mscale (/ den v) (cayN v) (:135). ' + CL + '.';
const N_FO = 'cay_first_order_is_bracket (LieAlgebraCayleyBridge.v:604): forall (t : Q) (v w : V3), Veq (Mapply (cayN (Vscale t v)) w) (Vadd w (Vadd (Vscale (2 * t) (bracket v w)) (Vscale (t * t) (…)))) — точное тождество: линейный по t член есть скобка. ' + CL + '.';
const N_COMP = 'cayley_composition_law (LieAlgebraCayleyBridge.v:670): forall a b, ~ (vdot a b == 1) -> Meq (Mmul (cay a) (cay b)) (cay (Vscale (/ (1 - vdot a b)) (Vadd (Vadd a b) (bracket a b)))). ' + CL + '.';
const N_BIJ = 'cayley_bijection_onto_SO3_without_half_turns (LieAlgebraCayleyBridge.v:852): всякая cay v ортогональна, имеет определитель 1 и след, отличный от −1; cay инъективна; всякая ортогональная R с определителем 1 и следом, отличным от −1, есть cay v. ' + CL + '.';
const N_NC = 'cayley_image_not_closed (LieAlgebraCayleyBridge.v:729): Meq (Mmul (cay e1) (cay e1)) half_turn_x /\\ (forall v, ~ Meq (cay v) half_turn_x). ' + CL + '.';
const N_GEN = 'SO3Q_generated_by_cayley (LieAlgebraCayleyBridge.v:946): forall R, orthogonal R -> Mdet R == 1 -> exists a b : V3, Meq (Mmul (cay a) (cay b)) R. ' + CL + '.';
const N_ISO = 'so3_iso_su2 (LieAlgebraCayleyBridge.v:422): T(v) = v/2 (:150) переводит ℚ³ в чистые кватернионы; всякий чистый кватернион есть T v; T инъективно и линейно; Heq (Hcomm (T a) (T b)) (T (bracket a b)). Коммутатор кватернионов — скобка Ли (Hcomm_lie, :370). Матриц Паули над ℂ в формализации нет: su(2) — чистые кватернионы с коммутатором. ' + CL + '.';
const N_HAT = 'hat_bracket (LieAlgebraCayleyBridge.v:355): forall a b, Meq (hat (bracket a b)) (Mcomm (hat a) (hat b)); всякая кососимметрическая матрица есть hat v (skew_is_hat, :327). ' + CL + '.';
const N_2D = 'cayley2_in_SO2Q (LieAlgebraCayleyBridge.v:494): forall t : Q, NTU.SO2Q (NTU.rot (PT.px t, PT.py t)); полнота карты — cayley_complete (RotationGroupsOverQ.v:235). ' + CL + '.';

// ================================================================ глава XII.4
{
  const { fix, add, save } = open('part12-ch04');
  const C95 = on4(L('В трёх измерениях для кососимметричной матрицы $K=¤hat v$ (образ вектора $v¤inℚ^3$ — элемента $¤so(3)$) преобразование Кэли $$ R ¤;=¤; (I+K)(I-K)^{-1} $$ даёт *рациональную* матрицу вращения.'));
  const C111 = on4(L('Так алгебра Ли из §12.4.2 *соединяется* с группой вращений из 12.3 рациональным мостом Кэли — без всякой экспоненты.[^6]'));
  const C120 = on4(L('рациональная замена — Кэли: в 2D карта окружности, в 3D $R=(I+K)(I-K)^{-1}$ с кольцевым $N^{¤mathsf T}N=(1+¤norm{v}^2)^2 I$.'));
  const C130 = on4(L('преобразование Кэли $R=(I+K)(I-K)^{-1}$ как правило перехода алгебра${}¤to{}$группа'));
  const C161 = on4(L('ToS провёл *рационально*, отображением Кэли: в 2D — картой окружности, в 3D — $R=(I+K)(I-K)^{-1}$ с кольцевым тождеством $N^{¤mathsf T}N=(1+¤norm{v}^2)^2 I$.'));
  const F2 = on4(L('Полная таблица девяти скобок базиса с символом $¤varepsilon_{ijk}$ — `structure_constants_full`; скобка любых двух векторов восстанавливается из трёх скобок базиса — `bracket_from_structure_constants` (`geometry/LieAlgebraCayleyBridge.v`).'));
  const F3 = on4('Согласованность скобки с равенством векторов и законы векторного пространства $ℚ^3$ — `bracket_compat`, `V3_vector_space` (`geometry/LieAlgebraCayleyBridge.v`).');
  const F4A = on4(L('`LieAlgebraSO3.v`: базисные скобки `bracket_e1_e2` и т.д. суть структурные константы, общие для $¤so(3)$ и $¤su(2)$ (`structure_constant_123` — второе имя теоремы `bracket_e1_e2`).'));
  const F4B = on4(L('Изоморфизм — `geometry/LieAlgebraCayleyBridge.v`: $¤su(2)$ взята как чистые кватернионы с коммутатором, и коммутатор кватернионов есть скобка Ли (`Hcomm_lie`);'));
  const F4C = on4('$T(v)=v/2$ — линейная биекция $ℚ^3$ на чистые кватернионы, переводящая векторное произведение в коммутатор (`so3_iso_su2`);');
  const F4D = on4(L('$¤so(3)$ как кососимметрические матрицы с коммутатором — `hat_bracket`.'));
  const F4E = on4(L('Накрытие в первом порядке: сопряжение кватернионом $1+t T(v)$ действует как $w¤mapsto w+t [v,w]$ с точностью до $t^2$ (`cover_first_order`).'));
  const F4F = on4('Матриц Паули над $ℂ$ в формализации нет.');
  const F5A = on4('Двумерная карта при всяком рациональном $t$ — `cayley2_in_SO2Q` (`geometry/LieAlgebraCayleyBridge.v`) и `cayley_on_circle_Q`, `cayley_complete` (`geometry/RotationGroupsOverQ.v`);');
  const F5B = on4('`cayley_on_circle` (`RationalRotationGroup.v`) — тождество для целого $t$.');
  const F5C = on4(L('Мост целиком — `geometry/LieAlgebraCayleyBridge.v` (0 аксиом): таблица `cay_num` есть числитель матрицы $(I+K)(I-K)^{-1}$ при $K=¤hat v$ (`cay_num_is_numerator`, `cay_is_cayley_transform`);'));
  const F5D = on4(L('нормированная матрица лежит в $¤SO(3,ℚ)$ при всяком $v$ (`cay_in_SO3`);'));
  const F5E = on4('в первом порядке по $t$ действие матрицы Кэли от $tv$ на вектор $w$ есть $w+2t [v,w]$ (`cay_first_order_is_bracket`);');
  const F5F = on4(L('закон композиции — произведение матриц Кэли от $a$ и $b$ есть матрица Кэли от $(a+b+[a,b])/(1-a¤cdot b)$ (`cayley_composition_law`);'));
  const F5G = on4(L('образ — в точности повороты со следом, отличным от $-1$ (`cayley_bijection_onto_SO3_without_half_turns`), он не замкнут относительно умножения (`cayley_image_not_closed`), но всякая матрица из $¤SO(3,ℚ)$ есть произведение двух матриц Кэли (`SO3Q_generated_by_cayley`).'));

  // --- место 4.1: знак формулы Кэли
  fix(L('В трёх измерениях для кососимметричной матрицы $K=¤hat v$'), 'cay_num',
    { claim: C95, theorem: 'cay_is_cayley_transform', file: LCB, assumptions: CL, note: SIGN + N_NUM });
  add({ theorem: 'cay_in_SO3', file: LCB, assumptions: CL, claim: C95, note: '«Даёт рациональную матрицу вращения»: ' + N_SO3 });
  fix('рациональная замена — Кэли: в 2D карта окружности, в 3D', null,
    { claim: C120, theorem: 'cay_is_cayley_transform', file: LCB, assumptions: CL, note: SIGN + N_NUM });
  fix(L('преобразование Кэли $R=(I-K)(I+K)^{-1}$ как правило перехода'), null,
    { claim: C130, theorem: 'cay_is_cayley_transform', file: LCB, assumptions: CL, note: SIGN + N_NUM });
  fix('ToS провёл *рационально*, отображением Кэли: в 2D — картой окружности, в 3D —', null,
    { claim: C161, theorem: 'cay_is_cayley_transform', file: LCB, assumptions: CL, note: SIGN + N_NUM + ' Двумерная карта: ' + N_2D });

  // --- место 4.2: мост алгебра → группа
  fix('Группа восстанавливается из алгебры рациональным отображением Кэли;', null,
    { theorem: 'SO3Q_generated_by_cayley', file: LCB, assumptions: CL,
      note: KEPT + 'были доказаны два тождества о таблице числителя; теперь — ' + N_GEN + ' Закон композиции: ' + N_COMP + ' Образ: ' + N_BIJ });
  fix(L('Так алгебра Ли из §12.4.2 *соединяется* с группой вращений из 12.3 рациональным мостом Кэли'), null,
    { theorem: 'cayley_composition_law', file: LCB, assumptions: CL,
      note: KEPT + 'связь файлов стояла комментарием; теперь скобка входит в теоремы о Кэли: ' + N_COMP + ' ' + N_FO });
  add({ theorem: 'cay_first_order_is_bracket', file: LCB, assumptions: CL, claim: C111, note: N_FO });
  add({ theorem: 'cayley_numerator_is_Rq', file: RG, assumptions: CL, claim: C111,
    note: 'Связь с группами главы 12.3: cayley_numerator_is_Rq (RotationGroupsOverQ.v:967) — числитель Кэли есть матрица сопряжения кватернионом (1, x, y, z); cay_111_is_cyc (LieAlgebraCayleyBridge.v:579), cay_z_is_rot_z (:585). ' + CL + '.' });
  fix(L('Отображение Кэли — рациональный мост алгебра${}¤to{}$группа в 2D и 3D, 0 аксиом.'), null,
    { theorem: 'cayley_composition_law', file: LCB, assumptions: CL,
      note: KEPT + N_COMP + ' В 2D: ' + N_2D + ' Цена верна: Print Assumptions всех 122 объявлений LieAlgebraCayleyBridge.v — Closed under the global context (_p12step5/VerifyStep5.v).' });
  add({ theorem: 'cay_num_is_numerator', file: LCB, assumptions: CL, claim: F5C, page_price: '0 аксиом', note: DONE + ': сноска дополнена. ' + N_NUM });
  add({ theorem: 'cay_is_cayley_transform', file: LCB, assumptions: CL, claim: F5C, page_price: '0 аксиом', note: N_NUM });
  add({ theorem: 'cay_in_SO3', file: LCB, assumptions: CL, claim: F5D, note: N_SO3 });
  add({ theorem: 'cay_first_order_is_bracket', file: LCB, assumptions: CL, claim: F5E, note: N_FO });
  add({ theorem: 'cayley_composition_law', file: LCB, assumptions: CL, claim: F5F, note: N_COMP });
  add({ theorem: 'cayley_bijection_onto_SO3_without_half_turns', file: LCB, assumptions: CL, claim: F5G, note: N_BIJ });
  add({ theorem: 'cayley_image_not_closed', file: LCB, assumptions: CL, claim: F5G, note: N_NC });
  add({ theorem: 'SO3Q_generated_by_cayley', file: LCB, assumptions: CL, claim: F5G, note: N_GEN });

  // --- место 4.3: двумерная карта
  fix('Двумерная карта — `cayley_on_circle` (`RationalRotationGroup.v`).', 'cayley_on_circle',
    { claim: F5B, assumptions: CL,
      note: DONE + ': сноска 5 переписана — лемма названа тождеством для целого t, карта при рациональном t отнесена к новым теоремам. cayley_on_circle (stdlib/RationalRotationGroup.v:96): forall t : Z, ((1 - t * t) * (1 - t * t) + (2 * t) * (2 * t) = (1 + t * t) * (1 + t * t))%Z. ' + CL + '.' });
  add({ theorem: 'cayley2_in_SO2Q', file: LCB, assumptions: CL, claim: F5A, note: DONE + ': сноска дополнена. ' + N_2D });
  add({ theorem: 'cayley_on_circle_Q', file: RG, assumptions: CL, claim: F5A, note: 'cayley_on_circle_Q (RotationGroupsOverQ.v:231): forall t : Q, unit2 (cayley2 t). ' + CL + '.' });
  add({ theorem: 'cayley_complete', file: RG, assumptions: CL, claim: F5A, note: 'cayley_complete (RotationGroupsOverQ.v:235): forall x y : Q, x*x + y*y == 1 -> ~ x == - (1) -> exists t : Q, peq (x, y) (cayley2 t). ' + CL + '.' });

  // --- место 6.4 в этой главе: so(3) ≅ su(2) теоремой (сноска 4)
  fix(L('Векторное произведение на $ℚ^3$ — их общая рациональная реализация'), null,
    { theorem: 'so3_iso_su2', file: LCB, assumptions: CL, note: KEPT + 'совпадение было чтением; теперь — ' + N_ISO });
  fix(L('`LieAlgebraSO3.v`: базисные скобки `bracket_e1_e2` и т.д. суть структурные константы, общие для'), 'structure_constant_123',
    { claim: F4A, assumptions: CL,
      note: DONE + ': «(определение `structure_constant_123`)» → «(`structure_constant_123` — второе имя теоремы `bracket_e1_e2`)». Definition structure_constant_123 : Veq (bracket e1 e2) e3 := bracket_e1_e2 (LieAlgebraSO3.v:121). ' + CL + '.' });
  fix(L('Формализована рациональная $¤so(3)$-модель'), null,
    { claim: F4F, file: LCB,
      note: DONE + ': фраза о «математическом чтении» заменена — изоморфизм теперь теорема (so3_iso_su2, LieAlgebraCayleyBridge.v:422), а об отсутствии матриц Паули сказано отдельно. su(2) в формализации — чистые кватернионы с коммутатором.' });
  add({ theorem: 'Hcomm_lie', file: LCB, assumptions: CL, claim: F4B,
    note: DONE + ': сноска дополнена. Hcomm_lie (LieAlgebraCayleyBridge.v:370): коммутатор кватернионов антисимметричен, аддитивен и однороден по первому аргументу, удовлетворяет тождеству Якоби. ' + CL + '.' });
  add({ theorem: 'so3_iso_su2', file: LCB, assumptions: CL, claim: F4C, note: N_ISO });
  add({ theorem: 'hat_bracket', file: LCB, assumptions: CL, claim: F4D, note: N_HAT });
  add({ theorem: 'cover_first_order', file: LCB, assumptions: CL, claim: F4E,
    note: 'cover_first_order (LieAlgebraCayleyBridge.v:450): сопряжение кватернионом 1 + t·T(v) переводит w в w + t[v, w] + t²(…) — точное тождество. ' + CL + '.' });
  add({ theorem: 'structure_constants_full', file: LCB, assumptions: CL, claim: F2,
    note: DONE + ': сноска дополнена. structure_constants_full (LieAlgebraCayleyBridge.v:303): forall i j, (i < 3)%nat -> (j < 3)%nat -> Veq (bracket (basis i) (basis j)) (сумма eps i j k · e_k); eps — символ Леви-Чивиты. ' + CL + '.' });
  add({ theorem: 'bracket_from_structure_constants', file: LCB, assumptions: CL, claim: F2,
    note: 'bracket_from_structure_constants (LieAlgebraCayleyBridge.v:315): скобка любых a, b есть линейная комбинация трёх скобок базиса. ' + CL + '.' });
  add({ theorem: 'bracket_compat', file: LCB, assumptions: CL, claim: F3,
    note: DONE + ': сноска дополнена. bracket_compat (LieAlgebraCayleyBridge.v:278): Veq a a\' -> Veq b b\' -> Veq (bracket a b) (bracket a\' b\'). ' + CL + '.' });
  add({ theorem: 'V3_vector_space', file: LCB, assumptions: CL, claim: F3,
    note: 'V3_vector_space (LieAlgebraCayleyBridge.v:287): восемь законов векторного пространства для Vadd, Vscale, Vzero, Vneg. ' + CL + '.' });
  save();
}

// ================================================================ глава XII.6 (место 6.4 и формула Кэли)
{
  const { fix, save } = open('part12-ch06');
  const C99 = on6(L('Кэли $(I+K)(I-K)^{-1}$'));
  fix(L('$¤so(3)¤cong¤su(2)$ над $ℚ$ как $(ℚ^3,¤times)$'), 'structure_constant_123',
    { theorem: 'so3_iso_su2', file: LCB, assumptions: CL, note: KEPT + 'в формализации была одна алгебра (ℚ³, ×); теперь — ' + N_ISO });
  fix(L('алгебра Ли $¤so(3)¤cong¤su(2)$'), 'bracket_e1_e2',
    { theorem: 'so3_iso_su2', file: LCB, assumptions: CL, note: KEPT + N_ISO + ' Цена верна.' });
  fix(L('Кэли $(I-K)(I+K)^{-1}$'), 'cay_identity',
    { claim: C99, theorem: 'cay_is_cayley_transform', file: LCB, assumptions: CL, note: SIGN + N_NUM });
  save();
}
