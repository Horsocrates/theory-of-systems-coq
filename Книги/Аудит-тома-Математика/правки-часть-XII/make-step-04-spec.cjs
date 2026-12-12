// Собирает описание правок шага 4 Части XII («Группы вращений над Q»; места 1.6, 1.7, 3.1–3.7, 6.3, 6.5):
// главы XII.3 и XII.1 (текст главы XII.6 не меняется).
// Формализация — src/geometry/RotationGroupsOverQ.v, FiniteRotationSubgroups.v. «Было» берётся с живой страницы.
// Запуск: node make-step-04-spec.cjs [--q1] [--q2]
//   --q1 — вопрос 1, вариант 1: в основной текст XII.3 вписана граница накрытия над Q (две правки);
//   --q2 — вопрос 2, вариант 2: формула Нивена с косинусом убрана из сноски 8.
// Итог: шаг-04-главы-XII3-XII1[-в…].txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/12 Геометрия, многообразия, группы Ли/';
const REL1 = DIR + '01 Геометрия как рациональная и решёточная структура.md';
const REL3 = DIR + '03 Группы вращений над Q SO(2), кватернионы, SU(2).md';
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
  const footAdd = (mark, add) => { const o = old(mark, mark); return { old: o, neu: [o[0] + add] }; };
  return { old, inline, footAdd };
}

const RG = '`geometry/RotationGroupsOverQ.v`', FS = '`geometry/FiniteRotationSubgroups.v`';

// --- XII.3, основной текст
const T47_A = 'собирается как отдельный каркас';
const T47_B = 'собран записью `SO2Q_Group`';
const T127_A = 'групповые аксиомы (`Record Quaternion`)';
const T127_B = 'групповые аксиомы (`Record Group`: экземпляры `SO2Q_Group`, `SU2_Group`)';
const T132_A = '`Record Quaternion` с ассоциативностью';
const T132_B = 'запись `SU2_Group` с ассоциативностью';
// вопрос 1, вариант 1
const T81_A = L('Это *двойное накрытие* $¤SU(2)¤to¤SO(3)$ — ровно $2{:}1$.[^5] Конкретный свидетель');
const T81_B = L('Это *двойное накрытие* $¤SU(2)¤to¤SO(3)$ — ровно $2{:}1$.[^5] Над $ℚ$ оно два к одному *на свой образ*: четверть оборота вокруг оси лежит в $¤SO(3,ℚ)$, но рациональным единичным кватернионом не задаётся — понадобился бы $¤sqrt2$; накрытие «на» всю группу есть роль-предельная сторона. Конкретный свидетель');
const T155_A = L('которых образуют $¤SU(2)$ и накрывают $¤SO(3)$ *вдвое* ($q$ и $-q$ — одно вращение).');
const T155_B = L('которых образуют $¤SU(2)$ и отображаются в $¤SO(3,ℚ)$ *два к одному* ($q$ и $-q$ — одно вращение).');

// --- XII.3, сноски
const FN1_A = L('(`cayley_on_circle` — машинно проверена целочисленная подсемья $t¤inℤ$; полная $t¤inℚ$ — математическое чтение).');
const FN1_B = L('(`cayley_on_circle` — целочисленная подсемья $t¤inℤ$). Запись группы — `SO2Q_Group` (') + RG + L('), коммутативная (`SO2Q_Group_commutative`); там же карта Кэли при всяком рациональном $t$ (`cayley_on_circle_Q`) и её полнота: всякая рациональная точка окружности, кроме $(-1,0)$, есть её значение (`cayley_complete`).');
const FN2 = L('[^2]: `RationalRotationGroup.v`: `no_rational_60` ($¤nexists y¤inℚ:¤ (¤tfrac12)^2+y^2=1$). В ') + RG
  + L(': рациональной точки окружности под углом $45^¤circ$ нет (`no_rational_point_at_45`), под углом $120^¤circ$ тоже (`no_rational_point_at_120`); элементы конечного порядка группы $¤SO(2,ℚ)$ — ровно четыре точки $(¤pm1,0)$, $(0,¤pm1)$, порядки — ровно $1,2,4$ (`SO2Q_finite_order_points`, `SO2Q_orders_exactly`). В `CircleRotation.v` угол записан долей оборота: `rotation_third` и `rotation_quarter` — равенства $3¤cdot¤tfrac13=1$ и $4¤cdot¤tfrac14=1$, `sqrt2_rotation_role_limit` — иррациональность $¤sqrt2$.');
const FN3 = L('[^3]: Скалярное тождество — `euler_four_square` (`RationalQuaternions.v`). Кватернионы — `SU2Group.v`: `Record Quaternion` (четыре рациональных поля), `qmul_assoc`, `qconj_involutive`, `is_unit`, `qnorm_mul` (норма мультипликативна) и `unit_closed` (единичные замкнуты относительно умножения). Группа как запись — `SU2_Group` (') + RG
  + L('): единичные кватернионы суть экземпляр записи `Group`, некоммутативный (`SU2_Group_not_commutative`); три записи кватернионов библиотеки несут одно умножение и одну норму (`quaternion_records_agree`). Комплексных матриц $2¤times2$ в формализации нет: $¤SU(2)$ здесь — имя группы единичных кватернионов.');
const FN4_ADD = ' Что это собственное вращение, а не отражение: сопряжение есть умножение на матрицу `Rq` (`conjugation_is_matrix`), ортогональную и с определителем $1$ при единичном $q$ (`Rq_SO3Q`) — ' + RG + '.';
const FN5_ADD = ' Отображение целиком — ' + RG + L(': $q¤mapsto$ `Rq` переводит единичные кватернионы в $¤SO(3,ℚ)$ (`Rq_SO3Q`) и есть гомоморфизм (`Rq_mul`); его ядро — ровно $¤{1,-1¤}$ (`Rq_kernel`), а два единичных кватерниона дают одну матрицу только при $p=¤pm q$ (`Rq_fibre`). Над $ℚ$ это два к одному на свой образ: четверть оборота вокруг оси лежит в $¤SO(3,ℚ)$, но не получается ни из какого рационального единичного кватерниона — понадобилось бы $w^2=¤tfrac12$ (`quarter_turn_not_covered`).');
const FN6_ADD = L(' Что матрица сопряжения этим кватернионом есть `cyc` — `Rq_qhalf_is_cyc`; что ось $(1,1,1)$ неподвижна — `qhalf_fixes_axis`; что порядок равен ровно трём — `Rq_qhalf_order_3` (все — ') + RG + '); `rotation_order3` — возврат одного вектора за три шага.';
const FN7_ADD = ' В группе точек окружности — `rot_345_infinite_order`; конечный порядок имеют ровно четыре её точки (`SO2Q_finite_order_points`) — ' + RG + '.';
const FN8_NIVEN = Q2
  ? ' См. также `NivenGeneral.v` (`niven_full`): рациональный след, отличный от $0$, $¤pm1$, $¤pm2$, не даёт возврата ни на каком шаге.'
  : ' См. также `NivenGeneral.v`: `niven_full` — при рациональном следе, отличном от $0$, $¤pm1$, $¤pm2$, следовая последовательность не возвращается ни на каком шаге; классическое чтение этой теоремы — $¤cos(r¤pi)¤inℚ¤Rightarrow ¤cos¤in¤{0,¤pm¤tfrac12,¤pm1¤}$ (косинуса и числа $¤pi$ в формализации нет).';
const FN8 = L('[^8]: `CrystallographicRestriction.v`: следовая рекурсия `tau_rec`, `order5_forces_golden`, `no_rational_golden` ($¤nexists x¤inℚ:¤ x^2+x-1=0$), `no_rational_order5`; `realizable_orders` — возвраты следовой последовательности при следах $2,-2,-1,0,1$. О порядке самих матриц — `stdlib/CrystallographicOrders.v`: порядок целочисленной матрицы $2¤times2$ — ровно $1,2,3,4$ или $6$ (`integer_matrix_orders_exactly`), порядка $5$ нет (`no_integer_matrix_of_order_5`). Для рациональных поворотов пространства — ') + RG
  + L(': порядок поворота равен порядку его следа (`SO3Q_order_is_trace_order`), он ровно $1,2,3,4$ или $6$ (`SO3Q_orders_exactly`), порядка $5$ нет (`SO3Q_no_order_5`). Конечные подгруппы — ') + FS
  + L(': циклическая порядка $3$, группа Клейна (образ группы кватернионов $Q_8$), $12$ поворотов тетраэдра (образ $24$ единиц Гурвица; каждый поворот получается ровно из двух единиц — `Hurwitz24_covers_tetra12_twice`) и $24$ поворота куба (свод `finite_rotation_subgroups_over_Q`); рациональные единичные кватернионы группу куба не накрывают (`cube24_not_covered`), а элементов порядка $5$ в конечных подгруппах нет (`no_order_5_in_rotation_subgroup`).')
  + L(FN8_NIVEN);

// --- XII.1, сноски
const X1_FN1_A = L('двойное накрытие $SU(2)¤to SO(3)$ (`QuaternionRotation.v`)');
const X1_FN1_B = L('двойное накрытие $SU(2)¤to SO(3)$ (`QuaternionRotation.v`; гомоморфизм, ядро и слой — ') + RG + ')';
const X1_FN2 = L('[^2]: `QuaternionRotation.v`: `double_cover` ($q$ и $-q$ задают один поворот); отображение единичных кватернионов в $SO(3,ℚ)$ — гомоморфизм с ядром $¤{1,-1¤}$ (`Rq_mul`, `Rq_kernel`, ') + RG
  + L('). Кристаллографическое ограничение: следовая сторона — `CrystallographicRestriction.v`; порядок целочисленной матрицы $2¤times2$ — ровно $1,2,3,4$ или $6$, порядка $5$ нет (`integer_matrix_orders_exactly`, `no_integer_matrix_of_order_5`, `stdlib/CrystallographicOrders.v`); то же для рациональных поворотов пространства — `SO3Q_orders_exactly`, `SO3Q_no_order_5`.');

const e1 = [], e3 = [];
{
  const { old, inline, footAdd } = loader(REL3);
  // 1. запись Group для SO(2,Q) (место 3.7)
  e3.push(inline('`Record Group` для $' + BS + 'SO(2,ℚ)$ собирается', T47_A, T47_B));
  // вопрос 1, вариант 1: граница накрытия над Q — в основном тексте (место 3.2)
  if (Q1) e3.push(inline('q v ' + BS + 'bar q$. Это *двойное накрытие*', T81_A, T81_B));
  // 2–3. «Record Quaternion» → запись группы (место 3.1)
  e3.push(inline('| *Rules* (L5) | норма $c^2+s^2=1$', T127_A, T127_B));
  e3.push(inline('единица, обратный-сопряжённый; `Record Quaternion` с ассоциативностью', T132_A, T132_B));
  if (Q1) e3.push(inline('которых образуют $' + BS + 'SU(2)$ и накрывают', T155_A, T155_B));
  // 4–11. сноски 1–8
  e3.push(inline('[^1]:', FN1_A, FN1_B));
  e3.push({ old: old('[^2]:', '[^2]:'), neu: [FN2] });
  e3.push({ old: old('[^3]:', '[^3]:'), neu: [FN3] });
  e3.push(footAdd('[^4]:', FN4_ADD));
  e3.push(footAdd('[^5]:', FN5_ADD));
  e3.push(footAdd('[^6]:', FN6_ADD));
  e3.push(footAdd('[^7]:', FN7_ADD));
  e3.push({ old: old('[^8]:', '[^8]:'), neu: [FN8] });
}
{
  const { old, inline } = loader(REL1);
  // XII.1, сноски 1 и 2 (места 1.6, 1.7)
  e1.push(inline('[^1]:', X1_FN1_A, X1_FN1_B));
  e1.push({ old: old('[^2]:', '[^2]:'), neu: [X1_FN2] });
}

const out = []; let n = 0;
out.push('@@FILE ' + REL3); for (const x of e3) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
out.push('@@FILE ' + REL1); for (const x of e1) { out.push('@@OLD', ...x.old, '@@NEW', ...x.neu, '@@END'); n++; }
const suffix = [Q1 ? 'н' : '', Q2 ? 'ф' : ''].join('');
const name = 'шаг-04-главы-XII3-XII1' + (suffix ? '-в-' + suffix : '') + '.txt';
fs.writeFileSync(path.join(__dirname, name), out.join('\n') + '\n');
console.log(name + ': правок ' + n);
