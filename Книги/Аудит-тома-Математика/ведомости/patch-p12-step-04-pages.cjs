// Часть XII, шаг 4, страницы (2026-12-01): 15 правок — 13 в главе XII.3 и 2 в главе XII.1 — группы вращений
// над Q (места 1.6, 1.7, 3.1–3.7, 6.3, 6.5; вопросы 1 и 2 — первые варианты); текст главы XII.6 не менялся.
// Запускать ПОСЛЕ внесения правок. Формализация — новые src/geometry/RotationGroupsOverQ.v,
// FiniteRotationSubgroups.v; прежние файлы не менялись.
// Запуск: node patch-p12-step-04-pages.cjs  (затем relocate + merge по part12-ch01, -ch03, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 01.12 (Часть XII, шаг 4, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const FOOT = DONE + ' (текст фразы не менялся; сноска переписана): ';
const CL = 'Closed under the global context';
const RG = 'src/geometry/RotationGroupsOverQ.v';
const FS = 'src/geometry/FiniteRotationSubgroups.v';
const CO = 'src/stdlib/CrystallographicOrders.v';
const QR = 'src/geometry/QuaternionRotation.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE1 = page('01 Геометрия как рациональная и решёточная структура.md');
const PAGE3 = page('03 Группы вращений над Q SO(2), кватернионы, SU(2).md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on1 = on(PAGE1, 'XII.1'), on3 = on(PAGE3, 'XII.3'), on6 = on(PAGE6, 'XII.6');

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
const N_SO2 = 'SO2Q_Group (RotationGroupsOverQ.v:197) — экземпляр записи Group (stdlib/GroupTheory.v): носитель — рациональные точки единичной окружности, умножение rcompose, единица (1, 0), обратный (c, −s); законы — поля записи. Коммутативность — SO2Q_Group_commutative (:208); носитель — те же матрицы, что SO2Q в algebra/NormTowerUnits.v (SO2Q_Group_is_matrix_group, :213). ' + CL + '.';
const N_SU2 = 'SU2_Group (RotationGroupsOverQ.v:558) — экземпляр записи Group: носитель — единичные кватернионы записи SU2Group.Quaternion, умножение qmul, единица qid, обратный — сопряжённый (su2_inv_l); ассоциативность — поле записи (из qmul_assoc). Некоммутативность — SU2_Group_not_commutative (:575). Комплексных матриц 2 × 2 в формализации нет: SU(2) — имя группы единичных кватернионов. ' + CL + '.';
const N_REC = 'quaternion_records_agree (RotationGroupsOverQ.v:588): перевод toH из записи SU2Group.Quaternion в запись H сохраняет умножение, сопряжение и норму; согласована и третья запись (RationalQuaternions). ' + CL + '.';
const N_MAT = 'conjugation_is_matrix (RotationGroupsOverQ.v:787): forall (q : H) (x y z : Q), Heq (conjugate_action q (pureH x y z)) (Mvec (Rq q) x y z); Rq_SO3Q (:805): forall q : H, Hunit q -> SO3Q (Rq q), SO3Q A := orthogonal A /\\ Mdet A == 1 (:711). ' + CL + '.';
const N_HOM = 'Rq_mul (RotationGroupsOverQ.v:815): forall p q : H, Meq (Rq (Hmul p q)) (Mmul (Rq p) (Rq q)); Rq_one (:820): Meq (Rq Hone) Mid. ' + CL + '.';
const N_KER = 'Rq_kernel (RotationGroupsOverQ.v:843): forall q : H, Hunit q -> Meq (Rq q) Mid -> Heq q Hone \\/ Heq q (Hneg Hone). ' + CL + '.';
const N_FIB = 'Rq_fibre (RotationGroupsOverQ.v:859): forall p q : H, Hunit p -> Hunit q -> Meq (Rq p) (Rq q) -> Heq p q \\/ Heq p (Hneg q); обратно — Rq_neg (:824): Meq (Rq (Hneg q)) (Rq q). Отображение q ↦ Rq q — гомоморфизм в SO(3,ℚ) (Rq_SO3Q :805, Rq_mul :815). ' + CL + '.';
const N_QT = 'quarter_turn_not_covered (RotationGroupsOverQ.v:916): ~ (exists q : H, Hunit q /\\ Meq (Rq q) (rot_z 0 1)); при этом SO3Q (rot_z 0 1) (quarter_turn_in_SO3Q); она получается из неединичного кватерниона (1, 0, 0, 1) нормы 2 (quarter_turn_from_nonunit, :927). ' + CL + '.';
const N_BOUND = 'Над ℚ отображение — два к одному на свой образ: образ единичных рациональных кватернионов — не вся SO(3,ℚ) (quarter_turn_not_covered, :916); страница это называет (основной текст и сноска 5 главы 12.3).';
const N_O3 = 'Rq_qhalf_order_3 (RotationGroupsOverQ.v:1170): SO3Q (Rq qhalf) /\\ Morder cyc 3 /\\ Meq (Rq qhalf) cyc; Morder (:1089) — первый номер возврата к единичной матрице; ось (1, 1, 1) неподвижна — qhalf_fixes_axis (:894). Угол 120° в формализации не объявлен: доказаны порядок 3 и неподвижная ось. ' + CL + '.';
const N_SO2ORD = 'SO2Q_finite_order_points (RotationGroupsOverQ.v:369): точка единичной окружности, некоторая степень которой (n >= 1) есть (1, 0), — одна из (1, 0), (−1, 0), (0, 1), (0, −1); SO2Q_orders_exactly (:456): forall n, (exists z, unit2 z /\\ rorder z n) <-> (n = 1 \\/ n = 2 \\/ n = 4). ' + CL + '.';
const N_45 = 'no_rational_point_at_45 (RotationGroupsOverQ.v:270): ~ (exists c : Q, c*c + c*c == 1); no_rational_point_at_120 (:278): ~ (exists y : Q, (- (1#2)) * (- (1#2)) + y*y == 1). ' + CL + '.';
const N_CAY = 'cayley_on_circle_Q (RotationGroupsOverQ.v:231): forall t : Q, unit2 (cayley2 t); cayley_complete (:235): forall x y : Q, x*x + y*y == 1 -> ~ x == - (1) -> exists t : Q, peq (x, y) (cayley2 t). ' + CL + '.';
const N_ZM = 'integer_matrix_orders_exactly (stdlib/CrystallographicOrders.v:679): forall n : nat, (exists A : M2Z, M_order A n) <-> (n = 1 \\/ n = 2 \\/ n = 3 \\/ n = 4 \\/ n = 6); no_integer_matrix_of_order_5 (:689): ~ (exists A : M2Z, M_order A 5) — файл Части XI. ' + CL + '.';
const N_SO3ORD = 'SO3Q_orders_exactly (RotationGroupsOverQ.v:1150): forall n : nat, (exists A : M3, SO3Q A /\\ Morder A n) <-> (n = 1 \\/ n = 2 \\/ n = 3 \\/ n = 4 \\/ n = 6); SO3Q_order_is_trace_order (:1102): порядок поворота есть порядок его следа; SO3Q_no_order_5 (:1166): ~ (exists A : M3, SO3Q A /\\ Morder A 5). ' + CL + '.';
const N_FIN = 'finite_rotation_subgroups_over_Q (FiniteRotationSubgroups.v:378): cyc3, klein4, tetra12, cube24 суть конечные подгруппы SO(3,ℚ) (finite_rotation_subgroup, :193) из 3, 4, 12 и 24 элементов; попарная различность — в теоремах о каждой (:266, :276, :286, :328); образ всякой конечной подгруппы единичных кватернионов есть конечная подгруппа поворотов (image_of_unit_subgroup, :226). Классификация конечных подгрупп — горизонт. ' + CL + '.';
const N_TW = 'Hurwitz24_covers_tetra12_twice (FiniteRotationSubgroups.v:300): для всякого поворота из tetra12 ровно два из 24 единиц Гурвица дают его матрицу Rq. ' + CL + '.';
const N_CUBE = 'cube24_not_covered (FiniteRotationSubgroups.v:355): ~ (forall B, In B cube24 -> exists q : H, Hunit q /\\ Meq (Rq q) B) — в cube24 лежит четверть оборота (cube24_contains_quarter_turn, :343); no_order_5_in_rotation_subgroup (:370): в конечной подгруппе SO(3,ℚ) нет элемента порядка 5. ' + CL + '.';

// ================================================================ глава XII.3
{
  const { fix, add, save } = open('part12-ch03');
  const C16 = on3(L('«допустимый порядок симметрии» есть *роль-ограничение*: решётку сохраняют лишь вращения порядков $1,2,3,4,6$ — ось $5$ запрещена (кристаллографическое ограничение);'));
  const C46 = on3(L('(полный `Record Group` для $¤SO(2,ℚ)$ собран записью `SO2Q_Group`).[^1]'));
  const C81B = on3(L('Над $ℚ$ оно два к одному *на свой образ*: четверть оборота вокруг оси лежит в $¤SO(3,ℚ)$, но рациональным единичным кватернионом не задаётся — понадобился бы $¤sqrt2$; накрытие «на» всю группу есть роль-предельная сторона.'));
  const C82 = on3(L('а сопряжение им есть поворот на $120^¤circ$ вокруг оси $(1,1,1)$ — элемент *порядка 3* группы $¤SO(3,ℚ)$.'));
  const C103 = on3(L('Поэтому пятая ось несовместима с решёткой.[^8]'));
  const C127 = on3('групповые аксиомы (`Record Group`: экземпляры `SO2Q_Group`, `SU2_Group`);');
  const C131 = on3('**Корректность.** Группа корректна по аксиомам (замкнутость через мультипликативность нормы, единица, обратный-сопряжённый; запись `SU2_Group` с ассоциативностью).');
  const C154 = on3(L('повороты пространства — кватернионы над $ℚ$ с нормой четырёх квадратов, единичные из которых образуют $¤SU(2)$ и отображаются в $¤SO(3,ℚ)$ *два к одному* ($q$ и $-q$ — одно вращение).'));
  const F1A = on3(L('карта Кэли $¤bigl(¤tfrac{1-t^2}{1+t^2},¤tfrac{2t}{1+t^2}¤bigr)$ даёт явное рациональное семейство (`cayley_on_circle` — целочисленная подсемья $t¤inℤ$).'));
  const F1B = on3('Запись группы — `SO2Q_Group` (`geometry/RotationGroupsOverQ.v`), коммутативная (`SO2Q_Group_commutative`);');
  const F1C = on3('там же карта Кэли при всяком рациональном $t$ (`cayley_on_circle_Q`) и её полнота: всякая рациональная точка окружности, кроме $(-1,0)$, есть её значение (`cayley_complete`).');
  const F2A = on3(L('В `geometry/RotationGroupsOverQ.v`: рациональной точки окружности под углом $45^¤circ$ нет (`no_rational_point_at_45`), под углом $120^¤circ$ тоже (`no_rational_point_at_120`);'));
  const F2B = on3(L('элементы конечного порядка группы $¤SO(2,ℚ)$ — ровно четыре точки $(¤pm1,0)$, $(0,¤pm1)$, порядки — ровно $1,2,4$ (`SO2Q_finite_order_points`, `SO2Q_orders_exactly`).'));
  const F2C = on3(L('В `CircleRotation.v` угол записан долей оборота: `rotation_third` и `rotation_quarter` — равенства $3¤cdot¤tfrac13=1$ и $4¤cdot¤tfrac14=1$,'));
  const F2D = on3(L('`sqrt2_rotation_role_limit` — иррациональность $¤sqrt2$.'));
  const F3A = on3('Кватернионы — `SU2Group.v`: `Record Quaternion` (четыре рациональных поля), `qmul_assoc`, `qconj_involutive`, `is_unit`, `qnorm_mul` (норма мультипликативна) и `unit_closed` (единичные замкнуты относительно умножения).');
  const F3B = on3('Группа как запись — `SU2_Group` (`geometry/RotationGroupsOverQ.v`): единичные кватернионы суть экземпляр записи `Group`, некоммутативный (`SU2_Group_not_commutative`);');
  const F3C = on3('три записи кватернионов библиотеки несут одно умножение и одну норму (`quaternion_records_agree`).');
  const F3D = on3(L('Комплексных матриц $2¤times2$ в формализации нет: $¤SU(2)$ здесь — имя группы единичных кватернионов.'));
  const F4 = on3('Что это собственное вращение, а не отражение: сопряжение есть умножение на матрицу `Rq` (`conjugation_is_matrix`), ортогональную и с определителем $1$ при единичном $q$ (`Rq_SO3Q`) — `geometry/RotationGroupsOverQ.v`.');
  const F5A = on3(L('Отображение целиком — `geometry/RotationGroupsOverQ.v`: $q¤mapsto$ `Rq` переводит единичные кватернионы в $¤SO(3,ℚ)$ (`Rq_SO3Q`) и есть гомоморфизм (`Rq_mul`);'));
  const F5B = on3(L('его ядро — ровно $¤{1,-1¤}$ (`Rq_kernel`), а два единичных кватерниона дают одну матрицу только при $p=¤pm q$ (`Rq_fibre`).'));
  const F5C = on3(L('Над $ℚ$ это два к одному на свой образ: четверть оборота вокруг оси лежит в $¤SO(3,ℚ)$, но не получается ни из какого рационального единичного кватерниона — понадобилось бы $w^2=¤tfrac12$ (`quarter_turn_not_covered`).'));
  const F6A = on3('Что матрица сопряжения этим кватернионом есть `cyc` — `Rq_qhalf_is_cyc`;');
  const F6B = on3('что ось $(1,1,1)$ неподвижна — `qhalf_fixes_axis`;');
  const F6C = on3('что порядок равен ровно трём — `Rq_qhalf_order_3` (все — `geometry/RotationGroupsOverQ.v`);');
  const F6D = on3('`rotation_order3` — возврат одного вектора за три шага.');
  const F7 = on3('В группе точек окружности — `rot_345_infinite_order`; конечный порядок имеют ровно четыре её точки (`SO2Q_finite_order_points`) — `geometry/RotationGroupsOverQ.v`.');
  const F8A = on3(L('`CrystallographicRestriction.v`: следовая рекурсия `tau_rec`, `order5_forces_golden`, `no_rational_golden` ($¤nexists x¤inℚ:¤ x^2+x-1=0$), `no_rational_order5`;'));
  const F8B = on3('`realizable_orders` — возвраты следовой последовательности при следах $2,-2,-1,0,1$.');
  const F8C = on3(L('О порядке самих матриц — `stdlib/CrystallographicOrders.v`: порядок целочисленной матрицы $2¤times2$ — ровно $1,2,3,4$ или $6$ (`integer_matrix_orders_exactly`), порядка $5$ нет (`no_integer_matrix_of_order_5`).'));
  const F8D = on3('Для рациональных поворотов пространства — `geometry/RotationGroupsOverQ.v`: порядок поворота равен порядку его следа (`SO3Q_order_is_trace_order`), он ровно $1,2,3,4$ или $6$ (`SO3Q_orders_exactly`), порядка $5$ нет (`SO3Q_no_order_5`).');
  const F8E = on3('Конечные подгруппы — `geometry/FiniteRotationSubgroups.v`: циклическая порядка $3$, группа Клейна (образ группы кватернионов $Q_8$), $12$ поворотов тетраэдра (образ $24$ единиц Гурвица; каждый поворот получается ровно из двух единиц — `Hurwitz24_covers_tetra12_twice`) и $24$ поворота куба (свод `finite_rotation_subgroups_over_Q`);');
  const F8F = on3('рациональные единичные кватернионы группу куба не накрывают (`cube24_not_covered`), а элементов порядка $5$ в конечных подгруппах нет (`no_order_5_in_rotation_subgroup`).');
  const F8G = on3(L('См. также `NivenGeneral.v`: `niven_full` — при рациональном следе, отличном от $0$, $¤pm1$, $¤pm2$, следовая последовательность не возвращается ни на каком шаге; классическое чтение этой теоремы — $¤cos(r¤pi)¤inℚ¤Rightarrow ¤cos¤in¤{0,¤pm¤tfrac12,¤pm1¤}$ (косинуса и числа $¤pi$ в формализации нет).'));

  // --- место 3.1: группа единичных кватернионов как запись
  fix(L('$¤SO(2,ℚ)$ — рациональные точки окружности; кватернионы — рациональные четвёрки; $¤SU(2)$ — запись с аксиомами;'), 'Quaternion',
    { theorem: 'SU2_Group', file: RG, assumptions: CL, note: KEPT + 'записи группы не было; теперь — ' + N_SU2 });
  fix(L('они образуют $¤SU(2)¤cong¤Spin(3)$, оформленную в ToS как *запись* с доказанными аксиомами группы.[^3]'), 'Quaternion',
    { theorem: 'SU2_Group', file: RG, assumptions: CL, note: KEPT + N_SU2 });
  fix('групповые аксиомы (`Record Quaternion`);', 'Quaternion',
    { claim: C127, theorem: 'SU2_Group', file: RG, assumptions: CL,
      note: DONE + ': «(`Record Quaternion`)» → «(`Record Group`: экземпляры `SO2Q_Group`, `SU2_Group`)». ' + N_SU2 });
  add({ theorem: 'SO2Q_Group', file: RG, assumptions: CL, claim: C127, note: N_SO2 });
  fix('**Корректность.** Группа корректна по аксиомам (замкнутость через мультипликативность нормы, единица, обратный-сопряжённый; `Record Quaternion` с ассоциативностью).', 'Quaternion',
    { claim: C131, theorem: 'SU2_Group', file: RG, assumptions: CL,
      note: DONE + ': «`Record Quaternion` с ассоциативностью» → «запись `SU2_Group` с ассоциативностью». ' + N_SU2 + ' Для SO(2,ℚ) — SO2Q_Group (:197).' });
  for (const th of ['Quaternion', 'qmul_assoc', 'qconj_involutive', 'is_unit', 'qnorm_mul', 'unit_closed'])
    fix('Группа как запись — `SU2Group.v`: `Record Quaternion`, `qmul_assoc`', th,
      th === 'Quaternion'
        ? { claim: F3A, assumptions: CL, note: DONE + ': «Группа как запись — `SU2Group.v`: `Record Quaternion`» → «Кватернионы — `SU2Group.v`: `Record Quaternion` (четыре рациональных поля)». Record Quaternion (gauge/SU2Group.v:24) — четыре рациональных поля q0…q3. ' + CL + '.' }
        : { claim: F3A });
  add({ theorem: 'SU2_Group', file: RG, assumptions: CL, claim: F3B, note: DONE + ': сноска дополнена. ' + N_SU2 });
  add({ theorem: 'SU2_Group_not_commutative', file: RG, assumptions: CL, claim: F3B,
    note: 'SU2_Group_not_commutative (RotationGroupsOverQ.v:575): exists a b : g_carrier SU2_Group, ~ g_eq SU2_Group (g_op SU2_Group a b) (g_op SU2_Group b a) — свидетели i и j. ' + CL + '.' });
  add({ theorem: 'quaternion_records_agree', file: RG, assumptions: CL, claim: F3C, note: N_REC });
  add({ theorem: null, file: RG, claim: F3D, note: DONE + ': фраза дописана. Комплексных чисел как поля матричных элементов и матриц 2 × 2 над ними в формализации Части XII нет; группа записана единичными кватернионами (SU2_Group, :558).' });

  // --- место 3.7: запись Group для SO(2,Q)
  fix(L('(полный `Record Group` для $¤SO(2,ℚ)$ собирается как отдельный каркас).[^1]'), 'Group',
    { claim: C46, theorem: 'SO2Q_Group', file: RG, assumptions: CL,
      note: DONE + ': «собирается как отдельный каркас» → «собран записью `SO2Q_Group`». ' + N_SO2 });
  fix(L('карта Кэли $¤bigl(¤tfrac{1-t^2}{1+t^2},¤tfrac{2t}{1+t^2}¤bigr)$ даёт явное рациональное семейство (`cayley_on_circle` — машинно проверена'), 'cayley_on_circle', { claim: F1A });
  add({ theorem: 'SO2Q_Group', file: RG, assumptions: CL, claim: F1B, note: DONE + ': сноска дополнена. ' + N_SO2 });
  add({ theorem: 'SO2Q_Group_commutative', file: RG, assumptions: CL, claim: F1B, note: N_SO2 });
  add({ theorem: 'cayley_on_circle_Q', file: RG, assumptions: CL, claim: F1C, note: N_CAY });
  add({ theorem: 'cayley_complete', file: RG, assumptions: CL, claim: F1C, note: N_CAY });

  // --- место 3.2: отображение кватернионов в повороты
  fix(L('«двойное накрытие» $¤SU(2)¤to¤SO(3)$ — конкретное $2{:}1$ роль-отображение'), 'double_cover',
    { theorem: 'Rq_fibre', file: RG, assumptions: CL, note: KEPT + 'было доказано только совпадение действий q и −q; теперь — ' + N_FIB + ' ' + N_BOUND });
  fix(L('Это и есть вращение — Element-доказательство, без матриц и без $¤cos/¤sin$.[^4]'), 'rotation_preserves_norm',
    { theorem: 'Rq_SO3Q', file: RG, assumptions: CL,
      note: DONE + ' (текст фразы не менялся; сноска 4 дополнена): сохранение нормы доказано без матриц (rotation_preserves_norm, QuaternionRotation.v:144); что это собственное вращение, а не отражение, — ' + N_MAT });
  fix(L('Это *двойное накрытие* $¤SU(2)¤to¤SO(3)$ — ровно $2{:}1$.[^5]'), 'double_cover',
    { theorem: 'Rq_fibre', file: RG, assumptions: CL, note: KEPT + '«ровно 2:1»: ' + N_FIB + ' Ядро — ' + N_KER });
  add({ theorem: 'quarter_turn_not_covered', file: RG, assumptions: CL, claim: C81B, note: DONE + ' (вопрос 1 — вариант 1): фраза вписана в основной текст. ' + N_QT });
  fix(L('Накрытие корректно как $2{:}1$ отображение.'), 'double_cover',
    { theorem: 'Rq_fibre', file: RG, assumptions: CL, note: KEPT + N_FIB + ' ' + N_BOUND });
  fix(L('повороты пространства — кватернионы над $ℚ$ с нормой четырёх квадратов, единичные из которых образуют $¤SU(2)$ и накрывают'), 'double_cover',
    { claim: C154, theorem: 'Rq_fibre', file: RG, assumptions: CL,
      note: DONE + ' (вопрос 1 — вариант 1): «накрывают SO(3) вдвое» → «отображаются в SO(3,ℚ) два к одному». ' + N_FIB + ' ' + N_QT });
  add({ theorem: 'conjugation_is_matrix', file: RG, assumptions: CL, claim: F4, note: DONE + ': сноска дополнена. ' + N_MAT });
  add({ theorem: 'Rq_SO3Q', file: RG, assumptions: CL, claim: F4, note: N_MAT });
  add({ theorem: 'Rq_SO3Q', file: RG, assumptions: CL, claim: F5A, note: DONE + ': сноска дополнена. ' + N_MAT });
  add({ theorem: 'Rq_mul', file: RG, assumptions: CL, claim: F5A, note: N_HOM });
  add({ theorem: 'Rq_kernel', file: RG, assumptions: CL, claim: F5B, note: N_KER });
  add({ theorem: 'Rq_fibre', file: RG, assumptions: CL, claim: F5B, note: N_FIB });
  add({ theorem: 'quarter_turn_not_covered', file: RG, assumptions: CL, claim: F5C, note: N_QT });

  // --- место 3.3: элемент порядка 3
  fix(L('а сопряжение им есть поворот на $120^¤circ$ вокруг оси $(1,1,1)$ — элемент *порядка 3*'), 'rotation_order3',
    { theorem: 'Rq_qhalf_order_3', file: RG, assumptions: CL, note: KEPT + 'rotation_order3 давала возврат одного вектора; теперь — ' + N_O3 });
  add({ theorem: 'qhalf_fixes_axis', file: RG, assumptions: CL, claim: C82,
    note: 'qhalf_fixes_axis (RotationGroupsOverQ.v:894): Heq (conjugate_action qhalf (pureH 1 1 1)) (pureH 1 1 1). ' + CL + '.' });
  fix(L('`QuaternionRotation.v`: `qhalf_cube` ($q^3=-1$), `rotation_order3`.'), 'rotation_order3',
    { assumptions: CL, note: DONE + ' (сноска 6 дополнена: «`rotation_order3` — возврат одного вектора за три шага»). rotation_order3 (QuaternionRotation.v:171): три сопряжения кватернионом qhalf возвращают вектор pureH 1 0 0. Порядок — Rq_qhalf_order_3 (RotationGroupsOverQ.v:1170). ' + CL + '.' });
  add({ theorem: 'Rq_qhalf_is_cyc', file: RG, assumptions: CL, claim: F6A, note: DONE + ': сноска дополнена. Rq_qhalf_is_cyc (RotationGroupsOverQ.v:890): Meq (Rq qhalf) cyc. ' + CL + '.' });
  add({ theorem: 'qhalf_fixes_axis', file: RG, assumptions: CL, claim: F6B, note: 'qhalf_fixes_axis (RotationGroupsOverQ.v:894): Heq (conjugate_action qhalf (pureH 1 1 1)) (pureH 1 1 1). ' + CL + '.' });
  add({ theorem: 'Rq_qhalf_order_3', file: RG, assumptions: CL, claim: F6C, note: N_O3 });
  add({ theorem: 'rotation_order3', file: QR, assumptions: CL, claim: F6D, note: 'rotation_order3 (QuaternionRotation.v:171): возврат вектора pureH 1 0 0 после трёх сопряжений кватернионом qhalf. ' + CL + '.' });

  // --- место 3.4: 45°, 120°, порядки в SO(2,Q)
  fix(L('`CircleRotation.v`: `sqrt2_rotation_role_limit` ($45^¤circ$ нерационален);'), 'sqrt2_rotation_role_limit',
    { claim: F2D, assumptions: CL,
      note: DONE + ': сноска 2 переписана — «(45° нерационален)» → «иррациональность √2». sqrt2_rotation_role_limit (stdlib/CircleRotation.v:69): ~ (exists r : Q, r * r == 2). Точки под углом 45° нет — no_rational_point_at_45 (RotationGroupsOverQ.v:270). ' + CL + '.' });
  for (const th of ['rotation_third', 'rotation_quarter'])
    fix('зато `rotation_third`/`rotation_quarter` — повороты на', th,
      { claim: F2C, assumptions: CL,
        note: DONE + ': сноска 2 переписана — «повороты … возвращаются за конечное число шагов» → «равенства 3·(1/3) = 1 и 4·(1/4) = 1». rotation_third (stdlib/CircleRotation.v:48): inject_Z 3 * (1 # 3) == 1; rotation_quarter (:52): inject_Z 4 * (1 # 4) == 1. В группе точек окружности порядки — ровно 1, 2, 4 (SO2Q_orders_exactly, RotationGroupsOverQ.v:456). ' + CL + '.' });
  add({ theorem: 'no_rational_point_at_45', file: RG, assumptions: CL, claim: F2A, note: DONE + ': сноска дополнена. ' + N_45 });
  add({ theorem: 'no_rational_point_at_120', file: RG, assumptions: CL, claim: F2A, note: N_45 });
  add({ theorem: 'SO2Q_finite_order_points', file: RG, assumptions: CL, claim: F2B, note: N_SO2ORD });
  add({ theorem: 'SO2Q_orders_exactly', file: RG, assumptions: CL, claim: F2B, note: N_SO2ORD });
  add({ theorem: 'rot_345_infinite_order', file: RG, assumptions: CL, claim: F7,
    note: DONE + ': сноска дополнена. rot_345_infinite_order (RotationGroupsOverQ.v:322): forall n, (1 <= n)%nat -> ~ peq (circ_pow (3#5, 4#5) n) (1, 0). ' + CL + '.' });
  add({ theorem: 'SO2Q_finite_order_points', file: RG, assumptions: CL, claim: F7, note: N_SO2ORD });

  // --- место 3.5: кристаллографическое ограничение
  fix(L('«допустимый порядок симметрии» есть *роль-ограничение*: решётку сохраняют лишь вращения порядков'), null,
    { theorem: 'integer_matrix_orders_exactly', file: CO, assumptions: CL,
      note: FOOT + 'сноска 8 теперь называет теоремы о порядке матриц. ' + N_ZM });
  add({ theorem: 'SO3Q_orders_exactly', file: RG, assumptions: CL, claim: C16, note: 'То же для рациональных поворотов пространства: ' + N_SO3ORD });
  fix('Ответ — знаменитое *кристаллографическое ограничение*: только $1,2,3,4,6$.', 'crystallographic_restriction',
    { theorem: 'integer_matrix_orders_exactly', file: CO, assumptions: CL,
      note: FOOT + 'прежде назывался файл с теоремой о значениях следа (crystallographic_restriction, stdlib/CrystallographicRestriction.v:196); о порядке — ' + N_ZM + ' ' + N_SO3ORD });
  fix(L('Для оси $5$ нужен след $2¤cos72^¤circ='), 'no_rational_order5',
    { theorem: 'no_integer_matrix_of_order_5', file: CO, assumptions: CL,
      note: FOOT + 'следовая цепочка — order5_forces_golden, no_rational_golden, no_rational_order5 (stdlib/CrystallographicRestriction.v); вывод о матрицах — ' + N_ZM });
  add({ theorem: 'SO3Q_no_order_5', file: RG, assumptions: CL, claim: C103, note: N_SO3ORD });
  for (const th of ['tau_rec', 'order5_forces_golden', 'no_rational_golden', 'no_rational_order5'])
    fix('`CrystallographicRestriction.v`: следовая рекурсия `tau_rec`, `order5_forces_golden`', th, { claim: F8A });
  fix('`CrystallographicRestriction.v`: следовая рекурсия `tau_rec`, `order5_forces_golden`', 'realizable_orders',
    { claim: F8B, assumptions: CL,
      note: DONE + ': «`realizable_orders` (1, 2, 3, 4, 6 реализуемы)» → «возвраты следовой последовательности при следах 2, −2, −1, 0, 1». realizable_orders (stdlib/CrystallographicRestriction.v:129): tau 2 1 == 2 /\\ tau (-2) 2 == 2 /\\ tau (-1) 3 == 2 /\\ tau 0 4 == 2 /\\ tau 1 6 == 2. Порядки реализованы матрицами — SO3Q_orders_realized (RotationGroupsOverQ.v:1131). ' + CL + '.' });
  add({ theorem: 'integer_matrix_orders_exactly', file: CO, assumptions: CL, claim: F8C, note: DONE + ': сноска дополнена. ' + N_ZM });
  add({ theorem: 'no_integer_matrix_of_order_5', file: CO, assumptions: CL, claim: F8C, note: N_ZM });
  for (const th of ['SO3Q_order_is_trace_order', 'SO3Q_orders_exactly', 'SO3Q_no_order_5'])
    add({ theorem: th, file: RG, assumptions: CL, claim: F8D, note: N_SO3ORD });
  add({ theorem: 'finite_rotation_subgroups_over_Q', file: FS, assumptions: CL, claim: F8E, note: DONE + ': сноска дополнена. ' + N_FIN });
  add({ theorem: 'Hurwitz24_covers_tetra12_twice', file: FS, assumptions: CL, claim: F8E, note: N_TW });
  add({ theorem: 'cube24_not_covered', file: FS, assumptions: CL, claim: F8F, note: N_CUBE });
  add({ theorem: 'no_order_5_in_rotation_subgroup', file: FS, assumptions: CL, claim: F8F, note: N_CUBE });

  // --- место 3.6: теорема Нивена (вопрос 2 — вариант 1)
  fix(L('См. также `NivenGeneral.v`: $¤cos(r¤pi)¤inℚ'), 'niven_full',
    { claim: F8G, assumptions: CL,
      note: DONE + ' (вопрос 2 — вариант 1): формула оставлена классическим чтением, теорема названа. niven_full (stdlib/NivenGeneral.v:190): forall s t, 1 <= t -> Z.gcd s t = 1 -> (t = 1 -> 3 <= Z.abs s) -> forall q, (1 <= q)%nat -> c s t q <> 2 * tpow t q /\\ c s t q <> - (2 * tpow t q). Косинуса и числа π в формализации нет. ' + CL + '.' });
  save();
}

// ================================================================ глава XII.1 (места 1.6, 1.7)
{
  const { fix, add, save } = open('part12-ch01');
  const C157 = on1(L('$SO(2,ℚ)$, рациональные кватернионы и двойное накрытие $SU(2)¤to SO(3)$, конечные подгруппы и кристаллографическое ограничение (порядки $1,2,3,4,6$).'));
  const X1 = on1(L('двойное накрытие $SU(2)¤to SO(3)$ (`QuaternionRotation.v`; гомоморфизм, ядро и слой — `geometry/RotationGroupsOverQ.v`)'));
  const X2A = on1(L('отображение единичных кватернионов в $SO(3,ℚ)$ — гомоморфизм с ядром $¤{1,-1¤}$ (`Rq_mul`, `Rq_kernel`, `geometry/RotationGroupsOverQ.v`).'));
  const X2B = on1('Кристаллографическое ограничение: следовая сторона — `CrystallographicRestriction.v`;');
  const X2C = on1(L('порядок целочисленной матрицы $2¤times2$ — ровно $1,2,3,4$ или $6$, порядка $5$ нет (`integer_matrix_orders_exactly`, `no_integer_matrix_of_order_5`, `stdlib/CrystallographicOrders.v`);'));
  const X2D = on1('то же для рациональных поворотов пространства — `SO3Q_orders_exactly`, `SO3Q_no_order_5`.');

  fix(L('рациональные кватернионы с *двойным накрытием* $SU(2)¤to SO(3)$'), 'double_cover',
    { theorem: 'Rq_fibre', file: RG, assumptions: CL, note: KEPT + N_FIB + ' ' + N_BOUND });
  fix('*кристаллографическое ограничение* — допустимы лишь порядки $1,2,3,4,6$ (глава 12.3);[^2]', 'crystallographic_restriction',
    { theorem: 'integer_matrix_orders_exactly', file: CO, assumptions: CL, note: FOOT + 'сноска 2 теперь называет теоремы о порядке матриц. ' + N_ZM + ' ' + N_SO3ORD });
  fix(L('$SO(2,ℚ)$, рациональные кватернионы и двойное накрытие $SU(2)¤to SO(3)$, конечные подгруппы'), null,
    { theorem: 'finite_rotation_subgroups_over_Q', file: FS, assumptions: CL,
      note: KEPT + '«конечные подгруппы»: ' + N_FIN + ' «Двойное накрытие»: Rq_fibre (RotationGroupsOverQ.v:859). Порядки: SO3Q_orders_exactly (:1150).' });
  add({ theorem: 'Rq_fibre', file: RG, assumptions: CL, claim: C157, note: N_FIB + ' ' + N_BOUND });
  fix(L('Глава 12.3 строит группы вращений над $ℚ$ — кватернионы и двойное накрытие'), null,
    { theorem: 'Rq_fibre', file: RG, assumptions: CL, note: KEPT + N_FIB + ' ' + N_BOUND + ' Кристаллографическое ограничение: ' + N_SO3ORD });
  fix(L('двойное накрытие $SU(2)¤to SO(3)$ (`QuaternionRotation.v`)'), 'double_cover',
    { claim: X1, theorem: 'Rq_fibre', file: RG, assumptions: CL,
      note: DONE + ': в сноску 1 дописано «гомоморфизм, ядро и слой — geometry/RotationGroupsOverQ.v». ' + N_FIB + ' Цена названа верно: Print Assumptions всех 142 объявлений файла — Closed under the global context (_p12step4/VerifyStep4.v).' });
  fix('кристаллографическое ограничение и запрет оси 5 над решёткой — `CrystallographicRestriction.v`.', 'no_rational_order5',
    { claim: X2B, assumptions: CL,
      note: DONE + ': сноска 2 переписана — названный файл отнесён к следовой стороне. no_rational_order5 (stdlib/CrystallographicRestriction.v:117): ~ exists x : Q, tau x 5 == 2 /\\ ~ x == 2. ' + CL + '.' });
  add({ theorem: 'Rq_mul', file: RG, assumptions: CL, claim: X2A, note: DONE + ': сноска дополнена. ' + N_HOM });
  add({ theorem: 'Rq_kernel', file: RG, assumptions: CL, claim: X2A, note: N_KER });
  add({ theorem: 'integer_matrix_orders_exactly', file: CO, assumptions: CL, claim: X2C, note: N_ZM });
  add({ theorem: 'no_integer_matrix_of_order_5', file: CO, assumptions: CL, claim: X2C, note: N_ZM });
  add({ theorem: 'SO3Q_orders_exactly', file: RG, assumptions: CL, claim: X2D, note: N_SO3ORD });
  add({ theorem: 'SO3Q_no_order_5', file: RG, assumptions: CL, claim: X2D, note: N_SO3ORD });
  save();
}

// ================================================================ глава XII.6 (текст не менялся; места 6.3, 6.5)
{
  const { fix, add, save } = open('part12-ch06');
  const C31 = on6('конечные подгруппы');
  fix(L('кватернионы и двойное накрытие $¤SU(2)¤to¤SO(3)$'), 'double_cover',
    { theorem: 'Rq_fibre', file: RG, assumptions: CL, note: KEPT + N_FIB + ' ' + N_BOUND });
  fix(L('кватернионы${}+{}$двойное накрытие $¤SU(2)¤to¤SO(3)$'), 'double_cover',
    { theorem: 'Rq_fibre', file: RG, assumptions: CL, note: KEPT + N_FIB + ' ' + N_BOUND + ' Цена верна.' });
  fix('конечные подгруппы', 'cyc_order3',
    { theorem: 'finite_rotation_subgroups_over_Q', file: FS, assumptions: CL, note: KEPT + 'были только элементы порядка 3; теперь — ' + N_FIN + ' Цена верна.' });
  add({ theorem: 'cube24_not_covered', file: FS, assumptions: CL, claim: C31, page_price: '0 аксиом', note: N_CUBE });
  save();
}
