// Часть XI, шаг 5, страницы (2026-12-01): 18 правок главы XI.4 — норменные формы и конечные поля
// (места 4.1–4.4, 6.2; вопросы 1 и 2 — варианты 1). Запускать ПОСЛЕ внесения правок по слову автора.
// Формализация — новые src/algebra/PrimeField.v и src/algebra/NormTowerUnits.v; прежние файлы не менялись.
// Запуск: node patch-p11-step-05-pages.cjs  (затем relocate + merge по part11-ch04, -ch06). Повторяем.
// Внимание: L() превращает знак «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const DONE = 'исправлено 01.12 (Часть XI, шаг 5, слово автора)';
const KEPT = DONE + ' (формализацией; текст фразы не менялся): ';
const CL = 'Closed under the global context';
const PF = 'src/algebra/PrimeField.v';
const NTU = 'src/algebra/NormTowerUnits.v';
const FFP = 'src/algebra/FiniteFieldFp.v';
const EF = 'src/numbertheory/EulerFermat.v';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const norm = (s) => (s || '').replace(/\s+/g, ' ').trim();
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const page = (f) => norm(fs.readFileSync(LIVE + f, 'utf8'));
const PAGE4 = page('04 Группы симметрии над Q; норменные формы; конечные поля.md');
const PAGE6 = page('06 Синтез и карта границ.md');
const on = (P, name) => (c) => { if (!P.includes(norm(c))) throw new Error('цитаты нет на странице ' + name + ': ' + c.slice(0, 80)); return c; };
const on4 = on(PAGE4, 'XI.4'), on6 = on(PAGE6, 'XI.6');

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
// PrimeField.v
const N_FIELD = 'Fp_field (PrimeField.v:185): forall p, is_prime p -> Field — экземпляр записи Field (stdlib/RingField.v:54): носитель nat, равенство cong p a b := a mod p = b mod p (:71), действия — сложение и умножение натуральных чисел, противоположный fp_opp p a := p - a mod p (:103), обратный a ^ (p - 2); что стоит в записи — Fp_field_data (:192). Обратимость — fp_inv_r (:161): is_prime p -> ~ cong p a 0 -> cong p (a * a ^ (p - 2)) 1, из fermat_little (numbertheory/EulerFermat.v:174). 0 и 1 различны — Fp_nontrivial (:212). ' + CL + '.';
const N_RES = 'Fp_residues_field (PrimeField.v:341): для всякого простого p вычеты с fp_add, fp_mul (FiniteFieldFp.v:20–21) замкнуты; сложение и умножение коммутативны и ассоциативны; есть нуль, единица, противоположный; дистрибутивность; 0 <> 1 mod p; у всякого a из 1..p−1 обратный (a ^ (p - 2)) mod p лежит в 1..p−1; у нуля обратного нет. ' + CL + '.';
const N_CLASSES = 'Fp_exactly_p_classes (PrimeField.v:237): forall p, 1 <= p -> forall a, exists r, r < p /\\ cong p a r /\\ forall s, s < p -> cong p a s -> s = r. ' + CL + '.';
const N_ORDER = 'is_order p a k := 1 <= k /\\ (a ^ k) mod p = 1 /\\ forall j, 1 <= j < k -> (a ^ j) mod p <> 1 (PrimeField.v:379). residue_order_divides (:474): forall p a, is_prime p -> 1 <= a <= p - 1 -> exists k, is_order p a k /\\ Nat.divide k (p - 1); из order_divides_p_minus_1 (:420) и fermat_little (numbertheory/EulerFermat.v:174). ' + CL + '.';
const N_ORDIFF = 'order_pow_one_iff (PrimeField.v:410): forall p a k n, 2 <= p -> is_order p a k -> ((a ^ n) mod p = 1 <-> Nat.divide k n). ' + CL + '.';
const N_INV = 'fp_inv_r (PrimeField.v:161): forall p a, is_prime p -> ~ cong p a 0 -> cong p (a * a ^ (p - 2)) 1. Fp_has_inverses (:316): forall p, is_prime p -> has_inverses p (fun a => (a ^ (p - 2)) mod p) — в той же форме, что F5_field, F7_field. ' + CL + '.';
const N_TABLES = 'F5_orders (PrimeField.v:527): is_order 5 1 1 /\\ is_order 5 2 4 /\\ is_order 5 3 4 /\\ is_order 5 4 2; F7_orders (:536): порядки 1, 3, 6, 3, 6, 2 для a = 1..6. ' + CL + '.';
const N_GEN = 'F5_units_cyclic (PrimeField.v:556): forall a, 1 <= a <= 4 -> exists k, k < 4 /\\ (2 ^ k) mod 5 = a; F7_units_cyclic (:563): forall a, 1 <= a <= 6 -> exists k, k < 6 /\\ (3 ^ k) mod 7 = a. ' + CL + '.';
const N_CYC = 'Цикличность мультипликативной группы при произвольном простом p в src не доказана (теоремы о существовании образующей нет); для p = 5 и p = 7 — F5_units_cyclic (PrimeField.v:556), F7_units_cyclic (:563).';
// NormTowerUnits.v
const N_ONE = 'unit_one_closed (NormTowerUnits.v:115): forall a b : Q, a*a == 1 -> b*b == 1 -> (a*b)*(a*b) == 1; unit_one_is_pm1 (:118): a*a == 1 <-> (a == 1 \\/ a == - (1)). ' + CL + '.';
const N_SO2 = 'SO2Q A := Mat2_eq (Mat2_mul (Mat2_transpose A) A) Mat2_id /\\ Mat2_det A == 1 (NormTowerUnits.v:147; Mat2 — запись из четырёх рациональных чисел, :132). SO2Q_iff_unit_of_rung2 (:181): forall A, SO2Q A <-> (unit2 (e11 A, e21 A) /\\ Mat2_eq A (rot (e11 A, e21 A))), где rot z — матрица со строками (fst z, − snd z) и (snd z, fst z) (:151), unit2 z := fst z * fst z + snd z * snd z == 1 (:152). ' + CL + '.';
const N_ROTMUL = 'rot_mul (NormTowerUnits.v:206): forall z w, Mat2_eq (Mat2_mul (rot z) (rot w)) (rot (rcompose z w)); rcompose — произведение этажа 2 (stdlib/RationalRotationGroup.v:54). ' + CL + '.';
const N_SO2G = 'SO2Q_group (NormTowerUnits.v:279) — конъюнкция: SO2Q замкнута относительно Mat2_mul; SO2Q Mat2_id; единица слева и справа; ассоциативность Mat2_mul; для A из SO2Q транспонированная лежит в SO2Q и есть двусторонний обратный; A·B = B·A для A, B из SO2Q. ' + CL + '.';
const N_EIG = 'Mat2_eigen A lam := exists x y, ~ (x == 0 /\\ y == 0) /\\ e11 A * x + e12 A * y == lam * x /\\ e21 A * x + e22 A * y == lam * y (NormTowerUnits.v:308). eigenvalue_iff_charpoly_root (:333): forall A lam, Mat2_eigen A lam <-> charval (Mat2_tr A) (Mat2_det A) lam == 0. gap_matrix eps del := mkMat2 eps del del (- eps) (:381); gap_matrix_eigenvalue_iff (:389): (exists lam, Mat2_eigen (gap_matrix eps del) lam) <-> has_rat_eig (gap_tr eps del) (gap_det eps del).';
const N_GATE = 'gap_matrix_gate (NormTowerUnits.v:471): forall eps del : Q, ~ (eps == 0 /\\ del == 0) -> ((exists lam : Q, Mat2_eigen (gap_matrix eps del) lam) <-> exists g : Q, ~ g == 0 /\\ SO2Q (rot (eps / g, del / g))). Из gap_eig_iff_rational_circle_point (:444). ' + CL + '.';
const N_DEC = 'gap_matrix_eigenvalue_decidable_Z (NormTowerUnits.v:431): forall eps del : Z, { exists lam : Q, Mat2_eigen (gap_matrix (inject_Z eps) (inject_Z del)) lam } + { ~ exists lam : Q, Mat2_eigen (gap_matrix (inject_Z eps) (inject_Z del)) lam }. ' + CL + '.';
const N_EZ = 'gap_eig_iff_elementZ (NormTowerUnits.v:410): forall eps del : Z, has_rat_eig (gap_tr (inject_Z eps) (inject_Z del)) (gap_det (inject_Z eps) (inject_Z del)) <-> ElementZ (gap_disc_Z eps del) — связь, стоявшая в комментарии GapPythagoreanBoundary.v:121–122. ' + CL + '.';
const N_QGRP = 'unit_quaternions_form_group (NormTowerUnits.v:500) — конъюнкция: Hunit a -> Hunit b -> Hunit (Hmul a b); ассоциативность Hmul; Hunit Hone; единица слева и справа; для единичного a сопряжённый единичен и есть двусторонний обратный. Hunit q := Hnorm2 q == 1 (:492); H, Hmul, Hconj — geometry/QuaternionRotation.v. ' + CL + '.';
const N_ACT = 'qhalf_action_formula (NormTowerUnits.v:539): forall w x y z, Heq (conjugate_action qhalf (mkH w x y z)) (mkH w z x y); qhalf = (1/2, 1/2, 1/2, 1/2), conjugate_action q v := q v conj(q) (geometry/QuaternionRotation.v:159, :131). ' + CL + '.';
const N_ORD3 = 'qhalf_rotation_has_order_3 (NormTowerUnits.v:571): Hunit qhalf /\\ (forall v, Heq (conjugate_action qhalf (conjugate_action qhalf (conjugate_action qhalf v))) v) /\\ ~ Heq (conjugate_action qhalf qi) qi. Сам кватернион как элемент имеет порядок 6: q³ = −1 (qhalf_cube, QuaternionRotation.v:166; qhalf_cube_not_one, :534), q⁶ = 1 (qhalf_pow6, :529). ' + CL + '.';
const N_G5 = 'order5_quaternion_forces_golden (NormTowerUnits.v:627): forall q : H, hx (Hpow5 q) == 0 -> hy (Hpow5 q) == 0 -> hz (Hpow5 q) == 0 -> ~ (hx q == 0 /\\ hy q == 0 /\\ hz q == 0) -> exists g : Q, g * g == g + 1; Hpow5 q — пятая степень (:583). ' + CL + '.';
const N_NO5 = 'no_rational_quaternion_of_order5 (NormTowerUnits.v:656): forall q : H, hx (Hpow5 q) == 0 -> hy (Hpow5 q) == 0 -> hz (Hpow5 q) == 0 -> hx q == 0 /\\ hy q == 0 /\\ hz q == 0. Из order5_quaternion_forces_golden (:627) и order5_rotation_role_limit (stdlib/RationalQuaternions.v:103). ' + CL + '.';
const N_P5 = 'rational_quaternion_pow5_one (NormTowerUnits.v:694): forall q : H, Heq (Hpow5 q) Hone -> Heq q Hone. ' + CL + '.';
const N_MOUF = 'unit_octonions_moufang_loop (NormTowerUnits.v:839) — конъюнкция для умножения Omul (:719; восемь билинейных форм теоремы eight_square) на записи O8 (:712): единичные замкнуты; Ounit Oone; единица слева и справа; сопряжённый единичного единичен; conj(a)(a b) = b и (b a) conj(a) = b для единичного a; тождество Муфанг z(x(zy)) = ((zx)z)y (O_moufang, :808); ассоциативности на единичных нет (свидетель (e₂e₃)e₅ ≠ e₂(e₃e₅): octonion_not_associative, :771). ' + CL + '.';
const N_LADDER = 'norm_tower_units_ladder (NormTowerUnits.v:874) — конъюнкция: a*a == 1 <-> a == 1 \\/ a == - (1); SO2Q замкнута и коммутативна; единичные кватернионы замкнуты, умножение ассоциативно, коммутативности на единичных нет; единичные элементы O8 замкнуты, тождество Муфанг выполнено, ассоциативности на единичных нет. ' + CL + '.';
const N_HURW = 'Теоремы Гурвица (других размерностей с мультипликативной нормой нет) в src нет.';

// ================================================================ глава XI.4
{
  const { fix, renote, add, claimOf, save } = open('part11-ch04');
  const C15 = on4('в размерностях $1,2,4$ они образуют группу, в размерности $8$ — петлю Муфанг.');
  const C93A = on4('Для всякого простого $p$ обратный к ненулевому $a$ есть $a^{p-2}$ — по малой теореме Ферма.');
  const C93B = on4('Для $p=5$ и $p=7$ обратные предъявлены и явной таблицей, и проверено, что каждый ненулевой элемент имеет обратный.');
  const C103 = on4('для всякого простого $p$ доказано, что вычеты по модулю $p$ образуют поле — полный набор полевых законов, обратный $a^{p-2}$ у всякого ненулевого элемента, ровно $p$ классов, — и что порядок всякого ненулевого элемента делит $p-1$.');
  const C105A = on4('Простые $p=5,7$ стоят рядом как образцы с явными таблицами обратных и порядков.');
  const C105B = on4(L('Вне формализации остаются цикличность $¤FF_p^{¤times}$ при произвольном простом (для $p=5,7$ она проверена: образующие $2$ и $3$) и поля из $p^n$ элементов при $n>1$.'));
  const C109 = on4(L('ненулевые обратимы (доказано при всяком простом $p$), каждый ненулевой элемент конечного порядка, делящего $p-1$ (Ферма; цикличность $¤FF_p^{¤times}$ — классическая рамка).'));
  const C130 = on4(L('$¤FF_p$ — поле при всяком простом $p$: обратимость ненулевых, Ферма, порядок элемента делит $p-1$ (цикличность $¤FF_p^¤times$ при произвольном $p$ — классическая рамка).'));
  const C138A = on4(L('Исключительность башни Гурвица (*только* $1,2,4,8$) и цикличность $¤FF_p^{¤times}$ при произвольном простом — математические рамки;'));
  const C138B = on4(L('формализованы тождества $1,2,4,8$ и строение единичных на каждом этаже ($¤{1,-1¤}$ в размерности $1$, группа в размерностях $2$ и $4$, петля Муфанг в размерности $8$), а также поле $¤FF_p$ при всяком простом $p$ с порядком элемента ($¤FF_5,¤FF_7$ — образцы с таблицами).'));
  const C144 = on4(L('$¤FF_p$ (обратимость ненулевых и Ферма при всяком простом $p$).'));
  const C154 = on4(L('Конечные поля $¤FF_p$ (поле при всяком простом $p$; $p=5,7$ — явные образцы) показали конечную мультипликативную группу с малой теоремой Ферма — закрыв ранее отмеченный пробел «нет $¤FF_p$».'));
  const C164 = on4(L('$¤FF_p$ — обратимость ненулевых и Ферма (при всяком простом $p$).'));
  const F1B = on4(L('Порядки доказаны в том же отдельном слое: $i^4=1$ при $i^2¤ne1$ — `gi_order4`, `gi_not_invol` (`stdlib/CliffordCeiling.v`);'));
  const F1C = on4(L('$¤omega^3=1$ при $¤omega¤ne1$ — `omega_is_element` (`stdlib/EisensteinMUB.v`);'));
  const F1D = on4('$ℚ[i]$ как поле — `Qi_field` (`algebra/QuadraticFieldsQ.v`).');
  const F2A = on4(L('`order3_rational_quaternion` (`stdlib/RationalQuaternions.v`) формально доказывает $¤mathrm{qnorm4}(¤tfrac12,¤tfrac12,¤tfrac12,¤tfrac12)=1$ — рациональность и единичную норму.'));
  const F2B = on4(L('Порядок 3 доказан в `algebra/NormTowerUnits.v`: сопряжение этим кватернионом переставляет координаты циклически, $(w,x,y,z)¤mapsto(w,z,x,y)$ (`qhalf_action_formula`);'));
  const F2C = on4('три сопряжения подряд возвращают всякий кватернион, одно — нет (`qhalf_rotation_has_order_3`).');
  const F2D = on4(L('Чтение сопряжения как поворота пространства на $120^¤circ$ использует стандартную интерпретацию единичных кватернионов как двойного накрытия $SO(3)$.'));
  const F3A = on4(L('`order5_rotation_role_limit` (`stdlib/RationalQuaternions.v`) формально доказывает золотую обструкцию $¤lnot¤exists q¤inℚ,¤ q^2=q+1$ — эхо кристаллографического запрета пятой оси из 11.3.'));
  const F3B = on4('Что порядок 5 её вынуждает, доказано в `algebra/NormTowerUnits.v`: рациональный кватернион, пятая степень которого — скаляр, а сам он не скаляр, дал бы рациональный корень $x^2=x+1$ (`order5_quaternion_forces_golden`);');
  const F3C = on4('поэтому такого кватерниона нет (`no_rational_quaternion_of_order5`), и из $q^5=1$ следует $q=1$ (`rational_quaternion_pow5_one`).');
  const F3D = on4('Полный перечень порядков, достижимых рациональными кватернионами, здесь не строится.');
  const F8B = on4('В `algebra/NormTowerUnits.v` доказано, что единичные кватернионы образуют группу (`unit_quaternions_form_group`), а единичные элементы восьмимерного умножения — петлю Муфанг: двусторонняя единица, обратный через сопряжение, тождество Муфанг и отсутствие ассоциативности (`unit_octonions_moufang_loop`).');
  const F8C = on4('Умножение взято из тождества восьми квадратов; его совпадение со стандартной таблицей октонионов по таблице не сверялось.');
  const F9A = on4('единичные элементы этажа размерности 2 норменной башни замкнуты умножением (`n2_rung_is_SO2Q_closure`)');
  const F9B = on4(L('Что этот этаж *есть* $¤mathrm{SO}(2,ℚ)$, доказано в `algebra/NormTowerUnits.v`: матрица $2¤times2$ с ортонормированными столбцами и определителем $1$ есть в точности матрица умножения на единичный элемент этажа (`SO2Q_iff_unit_of_rung2`),'));
  const F9C = on4('произведение этажа есть произведение матриц (`rot_mul`),');
  const F9D = on4(L('и $¤mathrm{SO}(2,ℚ)$ — коммутативная группа (`SO2Q_group`).'));
  const F9E = on4(L('для бесследовой симметричной матрицы со строками $(¤varepsilon,¤delta)$ и $(¤delta,-¤varepsilon)$ рациональность собственного значения $¤Leftrightarrow$ пифагорейство ($¤varepsilon^2+¤delta^2$ есть квадрат рационального числа) $¤Leftrightarrow$ дискриминант есть полный квадрат (`gap_element_iff_pythagorean`, `gap_element_iff_disc_square`);'));
  const F9F = on4(L('Попадание на окружность и разрешимость над $ℤ$ — в `algebra/NormTowerUnits.v`: при $(¤varepsilon,¤delta)¤ne(0,0)$ рациональное собственное значение у этой матрицы есть тогда и только тогда, когда направление $(¤varepsilon,¤delta)$ нормируется в матрицу из $¤mathrm{SO}(2,ℚ)$ (`gap_matrix_gate`);'));
  const F9G = on4(L('для целых $¤varepsilon,¤delta$ вопрос о собственном значении разрешим (`gap_matrix_eigenvalue_decidable_Z`, через `gap_element_decidable_Z` и `gap_eig_iff_elementZ`).'));
  const F10B = on4('Замкнутость в размерности $1$ — `unit_one_closed`;');
  const F10C = on4('свод по этажам — `norm_tower_units_ladder` (`algebra/NormTowerUnits.v`): в размерности $2$ единичные образуют коммутативную группу, в размерности $4$ — некоммутативную группу, в размерности $8$ — неассоциативную петлю Муфанг.');
  const F11B = on4('Для всякого простого $p$ — `fp_inv_r` и `Fp_has_inverses` (`algebra/PrimeField.v`);');
  const F11C = on4('общий обратный $a^{p-2}$ совпадает с таблицами (`general_inverse_is_inv5`, `general_inverse_is_inv7`);');
  const F11D = on4(L('у нуля обратного нет при всяком модуле $p¤ge2$ (`zero_no_inverse_general`).'));
  const F12B = on4('Теоремой о порядке это записано для всякого простого $p$: `residue_order_divides` (`algebra/PrimeField.v`).');
  const F13A = on4(L('`algebra/PrimeField.v`: `Fp_field` — $¤FF_p$ как экземпляр той же записи `Field`, что $ℚ$ и квадратичные расширения из 11.1 (носитель — натуральные числа, равенство — сравнимость по модулю $p$, обратный — $a^{p-2}$, из `fermat_little`, `numbertheory/EulerFermat.v`);'));
  const F13B = on4('в записи вычетов $0,…,p-1$ — `Fp_residues_field`;');
  const F13C = on4('ровно $p$ классов — `Fp_exactly_p_classes`.');
  const F13D = on4('Порядок: показатель возвращает элемент к единице тогда и только тогда, когда порядок его делит (`order_pow_one_iff`);');
  const F13E = on4('порядок есть у всякого ненулевого вычета и делит $p-1$ (`residue_order_divides`).');
  const F13F = on4('Таблицы порядков и образующие для $p=5,7$ — `F5_orders`, `F7_orders`, `F5_units_cyclic`, `F7_units_cyclic`.');

  // --- вступление (вопрос 2 — вариант 1)
  add({ theorem: 'norm_tower_units_ladder', file: NTU, assumptions: CL, claim: C15,
    note: DONE + ' (вопрос 2 — вариант 1): вступление приведено к разделу о башне. ' + N_LADDER + ' Группы — SO2Q_group (:279), unit_quaternions_form_group (:500); размерность 1 — unit_one_is_pm1 (:118). «Но лишь в размерностях 1, 2, 4, 8»: ' + N_HURW });

  // --- стр. 33: порядки i и ω (примечания: теоремы теперь названы в сноске 1)
  renote('Число $i$ имеет *конечный мультипликативный порядок*', 'gi_order4',
    { note: 'Lemma gi_order4 : geq (gmul (gmul gi gi) (gmul gi gi)) g1 (stdlib/CliffordCeiling.v:94) и gi_not_invol (:98, i² ≠ 1) — на парах рациональных. С шага 5 Части XI сноска 1 называет эти теоремы. Closed under the global context.' });
  renote('Число $i$ имеет *конечный мультипликативный порядок*', 'omega_is_element',
    { note: 'Theorem omega_is_element : gwmul (gwmul gww gww) gww = gw1 /\\ gwmul gww gww = gww2 /\\ ~ (gww = gw1) (:67) — ω³ = 1, ω ≠ 1 на парах рациональных с умножением по правилу ω² = −1 − ω. С шага 5 Части XI сноска 1 называет эту теорему. Closed under the global context.' });

  // --- стр. 43–45: порядок 3 и порядок 5 у кватернионов
  fix('В этом геометрическом чтении он реализует поворот конечного порядка 3.', 'rotation_order3',
    { theorem: 'qhalf_rotation_has_order_3', file: NTU, assumptions: CL,
      note: KEPT + 'порядок 3 — теорема. ' + N_ORD3 + ' ' + N_ACT + ' Чтение сопряжения как поворота трёхмерного пространства — стандартная интерпретация (сноска 2).' });
  renote('А в стандартном (икосаэдральном) чтении порядок 5 рационально *недостижим*', 'order5_rotation_role_limit',
    { note: 'Theorem order5_rotation_role_limit : ~ (exists q : Q, q * q == q + 1) (:103) — отсутствие рационального корня. С шага 5 Части XI шаг «порядок 5 вынуждает x² = x + 1» для кватернионов — order5_quaternion_forces_golden (algebra/NormTowerUnits.v:627), «рационально недостижим» — no_rational_quaternion_of_order5 (:656); отдельные записи к той же фразе. Closed under the global context.' });
  const P44 = claimOf('А в стандартном (икосаэдральном) чтении порядок 5 рационально *недостижим*');
  add({ theorem: 'order5_quaternion_forces_golden', file: NTU, assumptions: CL, claim: P44, note: '«Он вынуждает золотую величину»: ' + N_G5 });
  add({ theorem: 'no_rational_quaternion_of_order5', file: NTU, assumptions: CL, claim: P44, note: '«Рационально недостижим»: ' + N_NO5 });
  renote('Порядок 3 рационально реализуем (единичный кватернион), порядок 5 — роль-предел (золотая).', null,
    { note: 'Итоговая строка раздела. С шага 5 Части XI обе половины — теоремы: порядок 3 — qhalf_rotation_has_order_3 (algebra/NormTowerUnits.v:571); порядок 5 — no_rational_quaternion_of_order5 (:656) вместе с order5_rotation_role_limit (RationalQuaternions.v:103).' });

  // --- стр. 68–74: башня; группа и петля Муфанг
  renote(L('размерность $8$ (октонионы): тождество *восьми* квадратов Дегена.'), 'eight_square',
    { note: 'Theorem eight_square (:77): сумма квадратов восьми билинейных форм c1…c8 равна произведению сумм восьми квадратов, для всех рациональных. С шага 5 Части XI формы c1…c8 взяты как умножение Omul на записи O8 (algebra/NormTowerUnits.v:719): двусторонняя единица, обратный через сопряжение, альтернативность, тождество Муфанг, неассоциативность — unit_octonions_moufang_loop (:839). Совпадение Omul со стандартной таблицей октонионов по таблице не сверялось (сноска 8). Closed under the global context.' });
  fix('В размерности $4$ (кватернионы) они образуют *группу*;', 'Hmul_assoc',
    { theorem: 'unit_quaternions_form_group', file: NTU, assumptions: CL,
      note: KEPT + N_QGRP });
  fix('в размерности $8$ (октонионы), где умножение неассоциативно', 'unit_octonion_closed',
    { theorem: 'unit_octonions_moufang_loop', file: NTU, assumptions: CL,
      note: KEPT + 'неассоциативность и тождество Муфанг стояли в комментариях HurwitzTower.v; теперь — теорема. ' + N_MOUF });

  // --- стр. 76–77 (место 4.3): замкнутость в 1, 2, 4, 8
  fix('Репозиторий доказывает, что башня *существует*', null,
    { theorem: 'unit_one_closed', file: NTU, assumptions: CL,
      note: KEPT + 'недоставало размерности 1. ' + N_ONE + ' Размерности 2, 4, 8 — n2_rung_is_SO2Q_closure (foundation/NormFormTowerBridge.v:60), unit_quaternion_closed (stdlib/RationalQuaternions.v:76), unit_octonion_closed (stdlib/HurwitzTower.v:98); четыре тождества — one_square, two_square, four_square, eight_square (HurwitzTower.v).' });
  add({ theorem: 'norm_tower_units_ladder', file: NTU, assumptions: CL, claim: claimOf('Репозиторий доказывает, что башня *существует*'),
    note: 'Свод по этажам: ' + N_LADDER });

  // --- стр. 93–95: обратимость
  fix('Для $p=5$ и $p=7$ обратные предъявлены явной функцией', 'F5_field', { claim: C93B });
  fix('Для $p=5$ и $p=7$ обратные предъявлены явной функцией', 'F7_field', { claim: C93B });
  add({ theorem: 'fp_inv_r', file: PF, assumptions: CL, claim: C93A, note: DONE + ': фраза добавлена. ' + N_INV });

  // --- стр. 98–102 (место 4.4): порядок делит p − 1
  fix('формальный же слой доказывает более скромный, но достаточный факт', 'fermat5',
    { theorem: 'residue_order_divides', file: PF, assumptions: CL,
      note: KEPT + 'доказан был возврат ровно за p − 1 шагов при p = 5, 7; теперь — порядок и его делимость при всяком простом p. ' + N_ORDER + ' ' + N_ORDIFF });
  fix('формальный же слой доказывает более скромный, но достаточный факт', 'fermat7',
    { theorem: 'fermat_little', file: EF, assumptions: CL,
      note: '«Малая теорема Ферма»: fermat_little (:174): forall p a, is_prime p -> ~ divides p a -> (a ^ (p - 1)) mod p = 1; в записи сравнимости — Fp_fermat (algebra/PrimeField.v:153). Для p = 5, 7 перебором — fermat5, fermat7 (algebra/FiniteFieldFp.v:53, :59). Closed under the global context.' });
  fix('Это закрывает пробел, который более ранний слой Части XI честно отмечал', null,
    { theorem: 'Fp_field', file: PF, assumptions: CL, note: KEPT + '«как поле построено» — ' + N_FIELD });

  // --- стр. 103–108 (место 6.2): оговорка о ярусах
  fix('«поле» здесь представлено через ключевую полевую роль', null,
    { claim: C103, theorem: 'Fp_field', file: PF, assumptions: CL, note: DONE + ': оговорка переписана. ' + N_FIELD });
  add({ theorem: 'Fp_residues_field', file: PF, assumptions: CL, claim: C103, note: '«Полный набор полевых законов» в записи вычетов: ' + N_RES });
  add({ theorem: 'Fp_exactly_p_classes', file: PF, assumptions: CL, claim: C103, note: '«Ровно p классов»: ' + N_CLASSES });
  add({ theorem: 'residue_order_divides', file: PF, assumptions: CL, claim: C103, note: '«Порядок всякого ненулевого элемента делит p − 1»: ' + N_ORDER });
  fix('Формализованы конкретные простые ($p=5,7$) с явными обратными и Ферма', 'fermat_little',
    { claim: C105A, theorem: 'F5_orders', file: PF, assumptions: CL,
      note: DONE + ': фраза переписана. ' + N_TABLES + ' Таблицы обратных — inv5, inv7 (algebra/FiniteFieldFp.v:29, :40).' });
  add({ theorem: 'F7_orders', file: PF, assumptions: CL, claim: C105A, note: N_TABLES });
  add({ theorem: null, file: null, claim: C105B,
    note: DONE + ': граница названа. Верно: ' + N_CYC + ' Полей из pⁿ элементов при n > 1 в src нет.' });
  add({ theorem: 'F5_units_cyclic', file: PF, assumptions: CL, claim: C105B, note: '«Для p = 5, 7 она проверена: образующие 2 и 3»: ' + N_GEN });
  add({ theorem: 'F7_units_cyclic', file: PF, assumptions: CL, claim: C105B, note: N_GEN });
  // курсивная строка раздела (вопрос 1 — вариант 1)
  fix('ненулевые обратимы (построено для', null,
    { claim: C109, theorem: 'fp_inv_r', file: PF, assumptions: CL,
      note: DONE + ' (вопрос 1 — вариант 1): «построено для p = 5, 7» → «доказано при всяком простом p». ' + N_INV + ' Порядок — residue_order_divides (:474). ' + N_CYC });

  // --- «Что даёт», «Честные границы», итоги
  fix(L('$¤FF_p$ — обратимость ненулевых и Ферма для $p=5,7$'), null,
    { claim: C130, theorem: 'Fp_field', file: PF, assumptions: CL,
      note: DONE + ': фраза переписана. ' + N_FIELD + ' Порядок — residue_order_divides (:474). ' + N_CYC });
  fix('Норменные формы — замкнутость единичных в', null,
    { theorem: 'norm_tower_units_ladder', file: NTU, assumptions: CL,
      note: KEPT + N_LADDER + ' Замкнутость в размерности 1 — unit_one_closed (:115); петля Муфанг — unit_octonions_moufang_loop (:839).' });
  fix('Исключительность башни Гурвица (*только* $1,2,4,8$) и общее', null,
    { claim: C138A, note: DONE + ': граница названа точно. Верно: ' + N_HURW + ' ' + N_CYC });
  add({ theorem: 'unit_one_is_pm1', file: NTU, assumptions: CL, claim: C138B, note: '«{1, −1} в размерности 1»: ' + N_ONE });
  add({ theorem: 'SO2Q_group', file: NTU, assumptions: CL, claim: C138B, note: '«Группа в размерности 2»: ' + N_SO2G });
  add({ theorem: 'unit_quaternions_form_group', file: NTU, assumptions: CL, claim: C138B, note: '«Группа в размерности 4»: ' + N_QGRP });
  add({ theorem: 'unit_octonions_moufang_loop', file: NTU, assumptions: CL, claim: C138B, note: '«Петля Муфанг в размерности 8»: ' + N_MOUF });
  add({ theorem: 'Fp_field', file: PF, assumptions: CL, claim: C138B, note: '«Поле при всяком простом p»: ' + N_FIELD });
  add({ theorem: 'residue_order_divides', file: PF, assumptions: CL, claim: C138B, note: '«С порядком элемента»: ' + N_ORDER });
  add({ theorem: 'fp_inv_r', file: PF, assumptions: CL, claim: C144,
    note: DONE + ' (вопрос 1 — вариант 1): курсивная строка разбора. ' + N_INV + ' Ферма — Fp_fermat (:153), fermat_little (numbertheory/EulerFermat.v:174).' });
  fix(L('Конечные поля $¤FF_p$ ($p=5,7$ построены явно)'), null,
    { claim: C154, theorem: 'Fp_field', file: PF, assumptions: CL,
      note: DONE + ': фраза дополнена. ' + N_FIELD + ' «Конечная мультипликативная группа»: ненулевые классы обратимы (fp_inv_r, :161), произведение ненулевых ненулевое (Fp_no_zero_divisors, :219), классов p (Fp_exactly_p_classes, :237).' });
  add({ theorem: 'fp_inv_r', file: PF, assumptions: CL, claim: C164,
    note: DONE + ' (вопрос 1 — вариант 1): последняя курсивная строка главы. ' + N_INV });

  // --- сноска 1
  add({ theorem: 'gi_order4', file: 'src/stdlib/CliffordCeiling.v', assumptions: CL, claim: F1B,
    note: DONE + ': сноска дополнена. Lemma gi_order4 : geq (gmul (gmul gi gi) (gmul gi gi)) g1 (:94). Closed under the global context.' });
  add({ theorem: 'gi_not_invol', file: 'src/stdlib/CliffordCeiling.v', assumptions: CL, claim: F1B,
    note: 'Lemma gi_not_invol : ~ geq (gmul gi gi) g1 (:98). Closed under the global context.' });
  add({ theorem: 'omega_is_element', file: 'src/stdlib/EisensteinMUB.v', assumptions: CL, claim: F1C,
    note: 'Theorem omega_is_element : gwmul (gwmul gww gww) gww = gw1 /\\ gwmul gww gww = gww2 /\\ ~ (gww = gw1) (:67). Closed under the global context.' });
  add({ theorem: 'Qi_field', file: 'src/algebra/QuadraticFieldsQ.v', assumptions: CL, claim: F1D,
    note: 'Definition Qi_field : Field := QD_field (-(1)) no_sq_neg1 (:155) — ℚ[i] как экземпляр записи Field (шаг 1 Части XI); пары те же, что GQ из CliffordField.v: Qi_field_is_GQ (:179). Closed under the global context.' });

  // --- сноска 2
  fix('`order3_rational_quaternion` (`stdlib/RationalQuaternions.v`) формально доказывает', 'order3_rational_quaternion', { claim: F2A });
  add({ theorem: 'qhalf_action_formula', file: NTU, assumptions: CL, claim: F2B, note: DONE + ': сноска переписана. ' + N_ACT });
  add({ theorem: 'qhalf_rotation_has_order_3', file: NTU, assumptions: CL, claim: F2C, note: N_ORD3 });
  add({ theorem: null, file: null, claim: F2D,
    note: 'Верно: поворота трёхмерного пространства как объекта (матрицы 3×3, угла) в src нет; conjugate_action (geometry/QuaternionRotation.v:131) действует на кватернионах; rotation_preserves_norm (:144) и double_cover (:151) — свойства этого действия.' });

  // --- сноска 3
  fix('`order5_rotation_role_limit` (', 'order5_rotation_role_limit', { claim: F3A });
  add({ theorem: 'order5_quaternion_forces_golden', file: NTU, assumptions: CL, claim: F3B, note: DONE + ': сноска переписана. ' + N_G5 });
  add({ theorem: 'no_rational_quaternion_of_order5', file: NTU, assumptions: CL, claim: F3C, note: N_NO5 });
  add({ theorem: 'rational_quaternion_pow5_one', file: NTU, assumptions: CL, claim: F3C, note: N_P5 });
  add({ theorem: null, file: null, claim: F3D, note: 'Верно: теоремы о множестве всех порядков, достижимых рациональными кватернионами, в src нет.' });

  // --- сноска 8
  fix('Сам `HurwitzTower.v` отмечает', null,
    { claim: F8B, theorem: 'unit_quaternions_form_group', file: NTU, assumptions: CL, note: DONE + ': вместо ссылки на комментарий — теоремы. ' + N_QGRP });
  add({ theorem: 'unit_octonions_moufang_loop', file: NTU, assumptions: CL, claim: F8B, note: N_MOUF });
  add({ theorem: null, file: NTU, claim: F8C,
    note: DONE + ': граница названа. Верно: Omul (:719) — дословно формы c1…c8 теоремы eight_square (stdlib/HurwitzTower.v:77), связь — Onorm_mult (:748); сверки с какой-либо таблицей умножения октонионов в src нет.' });

  // --- сноска 9 (места 4.1, 4.2)
  fix('этаж размерности 2 норменной башни *есть*', 'n2_rung_is_SO2Q_closure',
    { claim: F9A, assumptions: CL,
      note: DONE + ': слова о теореме заменены точными. Theorem n2_rung_is_SO2Q_closure (:60): x1*x1 + y1*y1 == 1 -> x2*x2 + y2*y2 == 1 -> (x1*x2 - y1*y2)*(x1*x2 - y1*y2) + (x1*y2 + y1*x2)*(x1*y2 + y1*x2) == 1; то же утверждение, что rotation_compose_closed (stdlib/RationalRotationGroup.v:64). Closed under the global context.' });
  add({ theorem: 'SO2Q_iff_unit_of_rung2', file: NTU, assumptions: CL, claim: F9B, note: DONE + ': «есть» получило теорему. ' + N_SO2 });
  add({ theorem: 'rot_mul', file: NTU, assumptions: CL, claim: F9C, note: N_ROTMUL });
  add({ theorem: 'SO2Q_group', file: NTU, assumptions: CL, claim: F9D, note: N_SO2G });
  fix(L('рациональность собственного значения $¤Leftrightarrow$'), 'gap_element_iff_pythagorean',
    { claim: F9E, assumptions: CL,
      note: DONE + ': матрица названа, пифагорейство раскрыто. Утверждение (:98): has_rat_eig (gap_tr eps del) (gap_det eps del) <-> exists g, g * g == gap_normsq eps del. Что has_rat_eig следа и определителя есть наличие собственного значения (ненулевого вектора) у матрицы gap_matrix eps del: ' + N_EIG + ' Closed under the global context.' });
  fix(L('рациональность собственного значения $¤Leftrightarrow$'), 'gap_element_iff_disc_square', { claim: F9E });
  add({ theorem: 'gap_matrix_gate', file: NTU, assumptions: CL, claim: F9F, note: DONE + ': «попадание на окружность» получило теорему. ' + N_GATE });
  fix('разрешимо над $ℤ$ (`gap_element_decidable_Z`)', 'gap_element_decidable_Z',
    { claim: F9G, assumptions: CL,
      note: DONE + ': названа как звено. Corollary gap_element_decidable_Z (:123): forall eps del : Z, { ElementZ (gap_disc_Z eps del) } + { ~ ElementZ (gap_disc_Z eps del) } — разрешимость свойства числа 4(ε² + δ²); связь с собственным значением — gap_eig_iff_elementZ (algebra/NormTowerUnits.v:410). Closed under the global context.' });
  add({ theorem: 'gap_matrix_eigenvalue_decidable_Z', file: NTU, assumptions: CL, claim: F9G, note: N_DEC + ' ' + N_EIG });
  add({ theorem: 'gap_eig_iff_elementZ', file: NTU, assumptions: CL, claim: F9G, note: N_EZ });
  renote('Машинно проверено, 0 аксиом.', null,
    { note: 'Print Assumptions всех объявлений NormFormTowerBridge.v и GapPythagoreanBoundary.v (PA.v) и всех 88 объявлений algebra/NormTowerUnits.v (_p11step5/VerifyStep5.v) — Closed under the global context.' });

  // --- сноска 10 (место 4.3)
  renote('То есть формальный слой — *положительный*', null,
    { note: 'Верно; замкнутость в размерности 1 — unit_one_closed (algebra/NormTowerUnits.v:115). ' + N_HURW });
  add({ theorem: 'unit_one_closed', file: NTU, assumptions: CL, claim: F10B, note: DONE + ': сноска дополнена. ' + N_ONE });
  add({ theorem: 'norm_tower_units_ladder', file: NTU, assumptions: CL, claim: F10C,
    note: N_LADDER + ' Групповые законы — SO2Q_group (:279), unit_quaternions_form_group (:500); петля — unit_octonions_moufang_loop (:839).' });

  // --- сноска 11
  renote('обратные заданы функциями `inv5`, `inv7`', 'inv5',
    { note: 'Definition inv5 (:29): 1 ↦ 1, 2 ↦ 3, 3 ↦ 2, 4 ↦ 4, прочее ↦ 0 — таблица. Совпадает с a³ mod 5: general_inverse_is_inv5 (algebra/PrimeField.v:503).' });
  renote('обратные заданы функциями `inv5`, `inv7`', 'inv7',
    { note: 'Definition inv7 (:40): 1 ↦ 1, 2 ↦ 4, 3 ↦ 5, 4 ↦ 2, 5 ↦ 3, 6 ↦ 6, прочее ↦ 0 — таблица. Совпадает с a⁵ mod 7: general_inverse_is_inv7 (algebra/PrimeField.v:509).' });
  renote('обратные заданы функциями `inv5`, `inv7`', 'zero_no_inverse_F7',
    { note: 'Theorem zero_no_inverse_F7 : forall b, fp_mul 7 0 b <> 1 (:68) — для p = 7. Для p = 5 и для всякого p >= 2 — zero_no_inverse_F5 (algebra/PrimeField.v:516), zero_no_inverse_general (:303). Closed under the global context.' });
  add({ theorem: 'fp_inv_r', file: PF, assumptions: CL, claim: F11B, note: DONE + ': сноска дополнена. ' + N_INV });
  add({ theorem: 'Fp_has_inverses', file: PF, assumptions: CL, claim: F11B, note: N_INV });
  add({ theorem: 'general_inverse_is_inv5', file: PF, assumptions: CL, claim: F11C,
    note: 'general_inverse_is_inv5 (PrimeField.v:503): forall a, 1 <= a <= 4 -> (a ^ (5 - 2)) mod 5 = inv5 a. Closed under the global context.' });
  add({ theorem: 'general_inverse_is_inv7', file: PF, assumptions: CL, claim: F11C,
    note: 'general_inverse_is_inv7 (PrimeField.v:509): forall a, 1 <= a <= 6 -> (a ^ (7 - 2)) mod 7 = inv7 a. Closed under the global context.' });
  add({ theorem: 'zero_no_inverse_general', file: PF, assumptions: CL, claim: F11D,
    note: 'zero_no_inverse_general (PrimeField.v:303): forall p b, 2 <= p -> fp_mul p 0 b <> 1. Closed under the global context.' });

  // --- сноска 12 (место 4.4) и сноска 13
  fix('Так каждый ненулевой элемент — конечного порядка, делящего $p-1$.', null,
    { theorem: 'residue_order_divides', file: PF, assumptions: CL, note: KEPT + 'вывод записан теоремой. ' + N_ORDER });
  add({ theorem: 'residue_order_divides', file: PF, assumptions: CL, claim: F12B, note: DONE + ': сноска дополнена. ' + N_ORDER });
  add({ theorem: 'Fp_field', file: PF, assumptions: CL, claim: F13A, note: DONE + ': новая сноска 13. ' + N_FIELD });
  add({ theorem: 'Field', file: 'src/stdlib/RingField.v', assumptions: CL, claim: F13A,
    note: 'Record Field (stdlib/RingField.v:54): кольцо (аддитивная группа, ассоциативное и коммутативное умножение с единицей, дистрибутивность) и обратный f_inv с законом «x не равен нулю -> x * f_inv x = 1». Условия 0 ≠ 1 в записи нет; для 𝔽_p оно доказано отдельно: Fp_nontrivial (algebra/PrimeField.v:212). Экземпляры: Q_field, QuadExt (algebra/QuadraticExtension.v), Fp_field.' });
  add({ theorem: 'fermat_little', file: EF, assumptions: CL, claim: F13A,
    note: 'Theorem fermat_little : forall p a, is_prime p -> ~ divides p a -> (a ^ (p - 1)) mod p = 1 (:174). Closed under the global context.' });
  add({ theorem: 'Fp_residues_field', file: PF, assumptions: CL, claim: F13B, note: N_RES });
  add({ theorem: 'Fp_exactly_p_classes', file: PF, assumptions: CL, claim: F13C, note: N_CLASSES });
  add({ theorem: 'order_pow_one_iff', file: PF, assumptions: CL, claim: F13D, note: N_ORDIFF });
  add({ theorem: 'residue_order_divides', file: PF, assumptions: CL, claim: F13E, note: N_ORDER });
  add({ theorem: 'F5_orders', file: PF, assumptions: CL, claim: F13F, note: N_TABLES });
  add({ theorem: 'F7_orders', file: PF, assumptions: CL, claim: F13F, note: N_TABLES });
  add({ theorem: 'F5_units_cyclic', file: PF, assumptions: CL, claim: F13F, note: N_GEN });
  add({ theorem: 'F7_units_cyclic', file: PF, assumptions: CL, claim: F13F, note: N_GEN });

  save();
}

// ================================================================ глава XI.6 (текст страницы не менялся; место 6.2)
{
  const { fix, save } = open('part11-ch06');
  on6(L('поля $¤FF_p$ (11.4);'));

  fix(L('поля $¤FF_p$ (11.4);'), 'F5_field',
    { theorem: 'Fp_field', file: PF, assumptions: CL,
      note: KEPT + 'в формализации были два простых (F5_field, F7_field — обратимость ненулевых); теперь — поле при всяком простом p. ' + N_FIELD });
  fix(L('норменные формы, $¤FF_p$'), 'F7_field',
    { theorem: 'Fp_field', file: PF, assumptions: CL,
      note: KEPT + N_FIELD + ' В записи вычетов — Fp_residues_field (:341). Норменные формы: строение единичных на этажах — norm_tower_units_ladder (algebra/NormTowerUnits.v:874).' });
  fix('ярусы, невозможности, нормы, конечные поля,', null,
    { theorem: 'Fp_field', file: PF, assumptions: CL,
      note: '«Невозможности» закрыты на шаге 3 Части XI (25.11): greek_cubics_no_root_in_tower (algebra/QuadraticTower.v:334). «Конечные поля» закрыты на шаге 5 (01.12): ' + N_FIELD + ' Нормы и степени многочленов — как сказано. Цена верна.' });
  fix('Конечные мультипликативные структуры (корни единицы, нормы $1,2,4,8$,', 'fermat7',
    { theorem: 'residue_order_divides', file: PF, assumptions: CL,
      note: KEPT + '«конечного порядка»: ' + N_ORDER + ' Поле — Fp_field (:185); нормы — norm_tower_units_ladder (algebra/NormTowerUnits.v:874).' });

  save();
}
