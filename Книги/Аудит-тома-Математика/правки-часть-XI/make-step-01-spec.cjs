// Собирает описание правок шага 1 Части XI («Поля»; места 1.1, 1.2; место 6.5 правки страницы не требует):
// глава XI.1. Формализация — src/algebra/QuadraticExtension.v, QuadraticFieldsQ.v, FieldQ23.v.
// «Было» берётся с живой страницы. Запуск: node make-step-01-spec.cjs [--no-general]
//   --no-general : сноска 11 без фразы об общей теореме (второй вариант вопроса 1).
// Итог: шаг-01-глава-XI1.txt. L() превращает «¤» в обратную косую черту.
const fs = require('fs');
const path = require('path');
const LIVE = 'C:/Users/abary/quartz-put-mudrosti/content/Библиотека/';
const DIR = 'Направления/Математика/Том Математика/11 Алгебра, поля, Галуа/';
const REL1 = DIR + '01 Поле как роль-расширение; степень как ярус.md';
const BS = String.fromCharCode(92);
const L = (s) => s.split('¤').join(BS);   // «¤» — обратная косая черта
const NO_GENERAL = process.argv.includes('--no-general');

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
  return { old };
}

const FN9 = L('[^9]: `FieldQ23.v`: $¤{1,¤sqrt2,¤sqrt3,¤sqrt6¤}$ — базис записи `E` над $ℚ$, порождает и линейно независим (`E_basis_over_Q`); `E` — поле (`E_is_field`); четыре автоморфизма попарно различны (`galois_group_four_distinct`, `GaloisDegreeQ23.v`), и других нет: всякое отображение `E` в себя, сохраняющее сложение, умножение и $ℚ$, совпадает с одним из четырёх (`galois_group_exactly_four`); свод — `degree_and_galois_order_Q23`. Закон башни для этой башни — утверждение о базисах (`tower_law_Q23`): $¤{1,¤sqrt2¤}$ — базис $ℚ[¤sqrt2]$ над $ℚ$, $¤{1,¤sqrt3¤}$ — базис `E` над $ℚ[¤sqrt2]$, четыре попарных произведения — базис `E` над $ℚ$; то же для двух квадратичных этажей над любым полем — `tower2_basis` (`QuadraticExtension.v`). Степень $4$ здесь — число элементов этого базиса; что всякий другой базис состоит из стольких же элементов, отдельно не доказывалось.');

const FN10 = L('[^10]: `IndependenceQ23.v`: `sqrt3_not_in_Qsqrt2`, опираясь на иррациональность $¤sqrt3$ и $¤sqrt6$. Из неё выведено, что запись `E` — поле: `E` есть квадратичное расширение поля $ℚ[¤sqrt2]$ по числу $3$, которое в нём не квадрат (`three_nonsquare_in_Qsqrt2`, `E_is_iterated_quadratic`, `E_is_field`; `FieldQ23.v`). Это и делает степень $4$ подлинной, а не формальной размерностью.');

const GENERAL = L(' Шаг «присоединить корень из неквадрата» доказан сразу для любого уже построенного поля: квадратичное расширение поля по неквадрату есть поле (`QuadExt`, `QuadraticExtension.v`); оба этажа башни — его применения.');
const FN11 = L('[^11]: `RingField.v`: `Record Ring` и `Record Field` с аксиомами кольца и поля; условия $0¤neq1$ в записи нет — оно доказано для каждого построенного поля. Экземпляры: $ℚ$ (`Q_field`); $ℚ[¤sqrt d]$ для всякого рационального $d$, не являющегося квадратом рационального числа (`QD_field`, `QuadraticFieldsQ.v`), — в их числе $ℚ[¤sqrt2]$, $ℚ[¤sqrt3]$, $ℚ[¤sqrt6]$, $ℚ[i]$; $ℚ[¤sqrt2,¤sqrt3]$ (`E_field`, `FieldQ23.v`).')
  + (NO_GENERAL ? '' : GENERAL)
  + L(' Аналогично `GroupTheory.v`: `Record Group` (см. также движок разрешимости главы 11.5, где абстрактная группа используется по-настоящему).');

const FN5_ADD = L(' Для всякого $d$, не являющегося квадратом рационального числа, правила пар, норма и обратный — `QuadraticFieldsQ.v`: `QD_formulas`, `QD_invertible`.');

const e1 = [];
{
  const { old } = loader(REL1);

  // 1. формула действий над парами (стр. 68–69): буква d обозначала и вторую координату, и подкоренное число
  e1.push({ old: old('(a,b)+(c,d) = (a+c,', L('  (a,b)¤cdot(c,d) = ')),
    neu: [L('(a,b)+(c,e) = (a+c,¤;b+e), ¤quad'),
          L('  (a,b)¤cdot(c,e) = (ac+d¤,be,¤;ae+bc),')] });

  // 2. место 1.1 (стр. 195–196): граница закона башни
  e1.push({ old: old('строится (конкретно — в 11.5 для', 'произвольных расширений не доказан'),
    neu: [L('строится (конкретно — в 11.5 для $ℚ[¤sqrt2,¤sqrt3]$). Общий закон башни для'),
          'произвольных расширений не доказан — только для башни из двух квадратичных этажей (над любым полем).'] });

  // 3. сноска 5: правила пар, норма и обратный для всякого d
  { const o = old('[^5]:', '[^5]:'); e1.push({ old: o, neu: [o[0] + FN5_ADD] }); }

  // 4. место 1.1: сноска 9
  { const o = old('[^9]:', '[^9]:'); e1.push({ old: o, neu: [FN9] }); }

  // 5. место 1.1: сноска 10
  { const o = old('[^10]:', '[^10]:'); e1.push({ old: o, neu: [FN10] }); }

  // 6. место 1.2: сноска 11
  { const o = old('[^11]:', '[^11]:'); e1.push({ old: o, neu: [FN11] }); }
}

const out = []; let n = 0;
out.push('@@FILE ' + REL1); for (const e of e1) { out.push('@@OLD', ...e.old, '@@NEW', ...e.neu, '@@END'); n++; }
fs.writeFileSync(path.join(__dirname, 'шаг-01-глава-XI1.txt'), out.join('\n') + '\n');
console.log('шаг-01-глава-XI1.txt: правок ' + n + (NO_GENERAL ? ' (сноска 11 без общей теоремы)' : ''));
