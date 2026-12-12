# Глава XII.3 «Группы вращений над Q: SO(2), кватернионы, SU(2)» — заметки к ведомости (01.12.2026)

Ведомость: `part12-ch03.json` — 67 ручных записей; `merge --dry` проходит без замечаний (записей 74: к ручным
инструмент добавляет 7 упоминаний файлов), список «без сверки» пуст. Вердикты ручных записей: ok — 46,
mismatch-statement — 21. Расхождений цены, имён без объявления и неверных чисел нет.

Двадцать одна запись с расхождением относится к семи местам: расхождение 1 («SU(2) — запись с аксиомами») —
5 записей; расхождение 2 («двойное накрытие — ровно 2:1», «это и есть вращение») — 5; расхождение 3 («элемент
порядка 3»: теорема об одном векторе) — 2; расхождение 4 (сноска 2: `CircleRotation.v`) — 3; расхождение 5
(кристаллографическое ограничение: теоремы о значениях следа) — 4; расхождение 6 (формула Нивена с косинусом и
$\pi$) — 1; расхождение 7 (`Record Group` для $\SO(2,ℚ)$) — 1.

Глава называет девять файлов; все прочитаны целиком: `stdlib/RationalRotationGroup.v` (144 строки, 7 `Qed`),
`stdlib/CircleRotation.v` (87, 5), `stdlib/RationalQuaternions.v` (132, 5), `gauge/SU2Group.v` (346, 29),
`geometry/QuaternionRotation.v` (176, 24), `geometry/RationalSO3.v` (97, 5), `stdlib/NivenRationalCosine.v`
(113, 12), `stdlib/CrystallographicRestriction.v` (249, 14), `stdlib/NivenGeneral.v` (209, 13). Целиком прочитаны
также два файла, добавленные при сверке Части XI, которых глава не называет: `algebra/NormTowerUnits.v` (902, 62)
и `stdlib/CrystallographicOrders.v` (754, 49). По определениям и названным теоремам — `stdlib/GroupTheory.v`,
`stdlib/PythagoreanTriples.v`, `stdlib/PythagoreanDensity.v`, `stdlib/HurwitzTower.v`, `geometry/CayleySO3.v`,
`foundation/TwoSU2OneQuaternion.v`, `analysis/Sqrt2Irrational.v`, `analysis/Sqrt3Irrational.v`.

Что снято с компилятора:

- `Print Assumptions` всех 343 объявлений двенадцати файлов (девять названных главой — 165 объявлений;
  `NormTowerUnits.v` — 88, `CrystallographicOrders.v` — 63, `GroupTheory.v` — 27) — `PA.v`, `PA.out`: все
  «Closed under the global context». Строк `Axiom`, `Parameter`, `Admitted` в этих файлах нет; в `NivenGeneral.v`
  стоят переменные раздела (`Variable s t : Z`), после закрытия раздела они — обычные аргументы теорем.
  Библиотека `Reals` не подключается;
- исходники одиннадцати файлов (девять названных и два новых) в репозитории и в собранной копии совпадают (`diff`).

Блоков кода в главе нет (инструмент: «БЛОКИ КОДА: объявлений 0»). Имён без объявления нет (34 имени, все найдены).
Чисел `Qed` и числа файлов глава не называет.

Пробные файлы лежат в `C:/Users/abary/tos-audit-build/_part12/ch03/`:

- `status.txt` — вывод `tom-status.cjs chapter 12/03`;
- `PA.v`, `PA.out` — см. выше;
- `Check.v`, `Check.out` — пробные доказательства, разделы 1–4 по местам главы. Собирается за 10 секунд: 1181 строка,
  114 `Qed`; все 49 утверждений, для которых снят `Print Assumptions`, — «Closed under the global context».
  В файле нет `Axiom`, `Parameter`, `Admitted`, библиотеки `Reals`, функциональной экстенсиональности.

В `src` и в собранной копии ничего не менялось; база связей не менялась (`merge` запускался только с `--dry`).

## Что проверить не удалось

- Отсылки к главам 12.1 («перечислила их пифагоровым деревом», «не пускала равносторонний треугольник на
  решётку», «запрещала правильный пятиугольник на $ℤ^2$»), 12.2, 12.4, 12.6 и к Частям X, XI по содержанию не
  сверялись — это предмет их ведомостей. Проверено одно: `no_rational_60` доказана через `no_rational_sqrt3`
  (`analysis/Sqrt3Irrational.v`), `no_rational_golden` — через `no_rational_sqrt5`
  (`analysis/Sqrt5Irrational.v`).
- Решётки как объекта в формализации нет. Что поворот, сохраняющий плоскую решётку, в её базисе есть
  целочисленная матрица, — чтение вне формализации (шапка `CrystallographicOrders.v` это оговаривает);
  доказать это не пробовалось.
- Целочисленные матрицы $3\times3$ конечного порядка не рассматривались. В пробном файле доказана теорема о
  порядке для рациональных ортогональных матриц $3\times3$ с определителем 1 (раздел 4).
- Что всякая матрица из $\SO(3,ℚ)$ получается сопряжением *неединичным* рациональным кватернионом (с делением
  на норму), не доказывалось. Доказано обратное для единичных: их образ — не вся $\SO(3,ℚ)$.
- Группы $\SU(2)$ как комплексных матриц $2\times2$ в формализации нет; построить её над $ℚ[i]$ и отождествить
  с единичными кватернионами не пробовалось.
- Плотность рациональных точек окружности не доказывалась (страница называет её математическим чтением).
- Углы ($120^\circ$, $72^\circ$, $2\cos\theta$) в формализации отсутствуют: тригонометрических функций и числа
  $\pi$ нет. Слова страницы об углах проверены только там, где у них есть алгебраический след (след матрицы,
  порядок, значение координаты).
- Предложенные добавления проверены как пробный файл поверх собранных модулей (`Check.v`); как файл `src` с
  записью в `_CoqProject` они не собирались.
- Английская страница и LaTeX-исходник главы не смотрелись.

Всё остальное проверено по исходнику и компилятору.

## Что стоит за разделами главы (сводка)

| раздел главы | что в названных файлах доказано в общем виде | что стоит одним вычислением или примером | чего в названных главой файлах нет |
|---|---|---|---|
| $\SO(2,ℚ)$ | замкнутость единичных пар; левая единица; обратный $(x,-y)$; тождество $(1-t^2)^2+(2t)^2=(1+t^2)^2$ при целом $t$ | удвоение $3{:}4{:}5\mapsto7{:}24{:}25$; точки $(\tfrac12,y)$ нет | ассоциативности; экземпляра записи группы; карты Кэли при рациональном $t$ (есть в `PythagoreanTriples.v`); точки $45^\circ$ как точки окружности; порядка элемента; плотности |
| кватернионы | ассоциативность, двусторонняя единица, $q\bar q=\norm{q}^2$, мультипликативность нормы, замкнутость единичных | $i^2=-1$, $ij=k$; некоммутативность на $i,j$ | записи группы; обратного единичного отдельной леммой; комплексных матриц; связи трёх записей кватернионов между собой |
| сопряжение, накрытие | сохранение нормы при $\norm{q}^2=1$; чистота образа; совпадение действий $q$ и $-q$ | $(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$: норма 1, куб $-1$, возврат вектора $(1,0,0)$ после трёх сопряжений | матрицы действия и её определителя; гомоморфизма; ядра; образа; порядка 3 как свойства действия (есть в `NormTowerUnits.v`); связи с матрицей `cyc` |
| $\SO(3,ℚ)$ | `rot_z` $(c,s)$ ортогональна и имеет определитель 1 при $c^2+s^2=1$ | `cyc`: ортогональна, определитель 1, куб равен единичной | замкнутости произведения и обратного (группы); гомоморфности и инъективности `rot_z` |
| конечные порядки | рациональное $x\in[-2,2]$, возвращающее последовательность $\tau$ к 2, — целое; $\tau_5=2$, $x\neq2$ вынуждают $x^2+x-1=0$; у $x^2+x-1$ нет рационального корня; $X_n\neq5^n$ для орбиты $3{:}4{:}5$; `niven_full` | пять возвратов $\tau$ на шагах $1,2,3,4,6$ | порядка (первого возврата), матрицы, решётки (порядок матрицы $2\times2$ — в `CrystallographicOrders.v`); матриц $3\times3$; косинуса и $\pi$ |

## Расхождение 1. «$\SU(2)$ — запись с аксиомами»: запись состоит из четырёх чисел, законы группы — отдельные теоремы (стр. 13, 71–73, 127, 131–132; сноска 3, стр. 174)

**Было:**

> (13) … кватернионы — рациональные четвёрки; $\SU(2)$ — запись с аксиомами;
>
> (71–73) Поэтому единичные кватернионы ($\norm{q}^2=1$) замкнуты относительно умножения — они образуют
> $\SU(2)\cong\Spin(3)$, оформленную в ToS как *запись* с доказанными аксиомами группы.[^3]
>
> (127) … групповые аксиомы (`Record Quaternion`); …
>
> (131–132) Группа корректна по аксиомам (замкнутость через мультипликативность нормы, единица,
> обратный-сопряжённый; `Record Quaternion` с ассоциативностью).
>
> (сноска 3) … Группа как запись — `SU2Group.v`: `Record Quaternion`, `qmul_assoc`, `qconj_involutive`,
> `is_unit`, `qnorm_mul` (норма мультипликативна) и `unit_closed` (единичные замкнуты относительно умножения).

**Проверка.** `src/gauge/SU2Group.v`:

```coq
Record Quaternion := mkQ4 {                                   (* :24 *)
  q0 : Q;  (* scalar part *)
  q1 : Q;  (* i component *)
  q2 : Q;  (* j component *)
  q3 : Q;  (* k component *)
}.

Definition is_unit (q : Quaternion) : Prop := qnorm_sq q == 1.   (* :70 *)

Lemma   qmul_id_l  : forall q, qeq (qmul qid q) q.                                   (* :101 *)
Lemma   qmul_id_r  : forall q, qeq (qmul q qid) q.                                   (* :107 *)
Theorem qmul_assoc : forall p q r, qeq (qmul (qmul p q) r) (qmul p (qmul q r)).      (* :113 *)
Lemma   qmul_conj_r : forall q, qeq (qmul q (qconj q)) (mkQ4 (qnorm_sq q) 0 0 0).    (* :120 *)
Lemma   qmul_conj_l : forall q, qeq (qmul (qconj q) q) (mkQ4 (qnorm_sq q) 0 0 0).    (* :127 *)
Theorem qnorm_mul  : forall p q, qnorm_sq (qmul p q) == qnorm_sq p * qnorm_sq q.     (* :155 *)
Theorem unit_closed : forall p q, is_unit p -> is_unit q -> is_unit (qmul p q).      (* :162 *)
```

`Print Assumptions` всех 44 объявлений файла: Closed under the global context. Названные сноской имена существуют,
их утверждения верны и относятся ко всем кватернионам.

Четыре наблюдения.

1. Запись `Quaternion` — четыре рациональных поля. Полей-законов в ней нет; условие единичности — отдельный
   предикат `is_unit`, а не часть записи. Группа записью не оформлена.
2. Законы доказаны отдельными теоремами. Сноска называет ассоциативность, инволютивность сопряжения,
   мультипликативность нормы и замкнутость; единица (`qmul_id_l`, `qmul_id_r`) и обратный в ней не названы.
   Обратный единичного кватерниона отдельной леммой не записан: есть $q\bar q=(\norm{q}^2,0,0,0)$
   (`qmul_conj_r`, `qmul_conj_l`), из чего при $\norm{q}^2=1$ он следует одним шагом. Свод `su2_group_summary`
   (`:302`) — конъюнкция восьми утверждений о всех кватернионах.
3. Комплексных матриц $2\times2$ в формализации нет: «$\SU(2)$» здесь — имя для единичных кватернионов.
   Определение `qtrace` (`:67`, комментарий «Trace (as 2×2 matrix)») — число $2q_0$.
4. Глава пользуется тремя объявлениями кватернионов: запись `Quaternion` (`gauge/SU2Group.v`), запись `H`
   (`geometry/QuaternionRotation.v`) и норма `qnorm4` четырёх чисел (`stdlib/RationalQuaternions.v`). Теоремой они
   между собой не связаны. Для записи `H` свод законов одной теоремой есть с Части XI:
   `unit_quaternions_form_group` (`algebra/NormTowerUnits.v:500`) — замкнутость, ассоциативность, единица,
   двусторонний обратный через сопряжение.

**В чём расхождение.** Страница называет записью с аксиомами группы запись из четырёх чисел; законы группы
доказаны отдельными теоремами, а записи группы для единичных кватернионов в формализации нет.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом и без изменения существующих файлов: в
`stdlib/GroupTheory.v` есть общая запись `Group` (`:30`: носитель, равенство, операция, единица, обратный и
восемь полей-законов). Экземпляр для единичных кватернионов строится на носителе
`{ q : Quaternion | is_unit q }`. Набросок проверен (`Check.v`, раздел 2; Closed under the global context):

```coq
(* обратный единичного кватерниона — сопряжённый *)
Lemma su2_inv_l : forall q : SU2Group.Quaternion, SU2Group.is_unit q ->
  SU2Group.qeq (SU2Group.qmul (SU2Group.qconj q) q) SU2Group.qid.

Definition SU2pt : Type := { q : SU2Group.Quaternion | SU2Group.is_unit q }.

Definition SU2_Group : Group :=
  mkGroup SU2pt su2_eq su2_op su2_id su2_inv
    (fun a => SU2Group.qeq_refl _)
    (fun a b => SU2Group.qeq_sym _ _)
    (fun a b c => SU2Group.qeq_trans _ _ _)
    (fun a a' b b' => su2_qmul_compat _ _ _ _)
    (fun a a' => su2_qconj_compat _ _)
    (fun a b c => SU2Group.qmul_assoc _ _ _)
    (fun a => SU2Group.qmul_id_l _)
    (fun a => su2_inv_l _ (proj2_sig a)).

Theorem SU2_Group_not_commutative :
  exists a b : g_carrier SU2_Group,
    ~ g_eq SU2_Group (g_op SU2_Group a b) (g_op SU2_Group b a).

(* три объявления кватернионов — одно умножение, одно сопряжение, одна норма *)
Definition toH (q : SU2Group.Quaternion) : H :=
  mkH (SU2Group.q0 q) (SU2Group.q1 q) (SU2Group.q2 q) (SU2Group.q3 q).

Theorem quaternion_records_agree : forall p q : SU2Group.Quaternion,
  Heq (toH (SU2Group.qmul p q)) (Hmul (toH p) (toH q))
  /\ Heq (toH (SU2Group.qconj q)) (Hconj (toH q))
  /\ Hnorm2 (toH q) == SU2Group.qnorm_sq q
  /\ RationalQuaternions.qnorm4 (SU2Group.q0 q) (SU2Group.q1 q) (SU2Group.q2 q) (SU2Group.q3 q)
     == SU2Group.qnorm_sq q
  /\ (SU2Group.is_unit q <-> Hunit (toH q)).
```

Здесь `su2_op` — `qmul` с доказательством `unit_closed`, `su2_id` — `qid` с `qid_is_unit`, `su2_inv` — `qconj` с
`qconj_is_unit`; согласованность умножения и сопряжения с равенством `qeq` (`su2_qmul_compat`,
`su2_qconj_compat`) доказана там же. Добавления предлагается внести одним новым файлом вместе с добавлениями
расхождений 2, 3, 5 и 7 — например, `src/geometry/RotationGroupsQ.v`. После этого слова страницы «запись с
доказанными аксиомами группы» верны с именем `SU2_Group`; в таблице и в «Корректности» вместо
`Record Quaternion` достаточно назвать `SU2_Group`.

**(б) Поправить слова** (если формализацию не дополнять).

Стр. 13:

> … кватернионы — рациональные четвёрки; $\SU(2)$ — единичные кватернионы с доказанными законами группы;

Стр. 71–73:

> Поэтому единичные кватернионы ($\norm{q}^2=1$) замкнуты относительно умножения — они образуют
> $\SU(2)\cong\Spin(3)$: в ToS кватернион оформлен как *запись* из четырёх рациональных чисел, а законы группы
> доказаны теоремами.[^3]

Стр. 127: вместо «групповые аксиомы (`Record Quaternion`)» —

> групповые законы (теоремы о `Record Quaternion`)

Стр. 131–132:

> **Корректность.** Группа корректна по аксиомам (замкнутость через мультипликативность нормы, единица,
> обратный-сопряжённый; ассоциативность — `qmul_assoc`).

Сноска 3:

> [^3]: Скалярное тождество — `euler_four_square` (`RationalQuaternions.v`). Кватернион как запись из четырёх
> рациональных чисел — `SU2Group.v`: `Record Quaternion`; законы — теоремы `qmul_assoc`, `qmul_id_l`,
> `qmul_id_r`, `qmul_conj_r` ($q\bar q=\norm{q}^2$), `qconj_involutive`, `qnorm_mul` (норма мультипликативна);
> единичность — предикат `is_unit`; `unit_closed` (единичные замкнуты относительно умножения). Тот же свод одной
> теоремой для записи `H` — `unit_quaternions_form_group` (`algebra/NormTowerUnits.v`). $\SU(2)$ здесь — имя
> группы единичных кватернионов; комплексных матриц в формализации нет.

## Расхождение 2. «Двойное накрытие $\SU(2)\to\SO(3)$ — ровно $2{:}1$» и «это и есть вращение»: доказаны изометрия и совпадение действий $q$ и $-q$ (стр. 15, 78, 80–81, 132–133, 154–155; сноски 4, 5)

**Было:**

> (15) «двойное накрытие» $\SU(2)\to\SO(3)$ — конкретное $2{:}1$ роль-отображение: единичный кватернион и
> противоположный задают *одно* вращение;
>
> (75–78) … отображение $v\mapsto q v \bar q$ переводит вектор в вектор той же длины: мультипликативность нормы
> даёт $\norm{q v\bar q}^2=\norm{q}^4\norm{v}^2=\norm{v}^2$ при $\norm{q}^2=1$. Это и есть вращение —
> Element-доказательство, без матриц и без $\cos/\sin$.[^4]
>
> (80–81) И вот ключевое: $q$ и $-q$ задают *одно и то же* вращение, ведь $(-q) v \overline{(-q)} = q v \bar q$.
> Это *двойное накрытие* $\SU(2)\to\SO(3)$ — ровно $2{:}1$.[^5]
>
> (132–133) Накрытие корректно как $2{:}1$ отображение.
>
> (154–155) … единичные из которых образуют $\SU(2)$ и накрывают $\SO(3)$ *вдвое* ($q$ и $-q$ — одно вращение).

**Проверка.** `src/geometry/QuaternionRotation.v`:

```coq
Definition conjugate_action (q v : H) : H := Hmul (Hmul q v) (Hconj q).            (* :131 *)

Theorem conjugate_action_pure : forall q x y z,                                     (* :134 *)
  hw (conjugate_action q (pureH x y z)) == 0.

Theorem rotation_scales_norm : forall q v,                                          (* :139 *)
  Hnorm2 (conjugate_action q v) == Hnorm2 q * (Hnorm2 q * Hnorm2 v).

Theorem rotation_preserves_norm : forall q v,                                       (* :144 *)
  Hnorm2 q == 1 -> Hnorm2 (conjugate_action q v) == Hnorm2 v.

Theorem double_cover : forall q v,                                                  (* :151 *)
  Heq (conjugate_action (Hneg q) v) (conjugate_action q v).
```

`Print Assumptions` всех четырёх: Closed under the global context. Формулы сносок 4 и 5 с утверждениями
совпадают; цена «0 аксиом» названа верно.

Три наблюдения.

1. *«Это и есть вращение».* Доказаны сохранение нормы и чистота образа, то есть изометрия пространства векторов.
   Вращение — изометрия с определителем 1; отражение $v\mapsto-v$ тоже сохраняет норму и чистоту. Матрицы действия
   и её определителя в файле нет, и отличить вращение от отражения названные теоремы не могут. (Классический довод
   о связности группы над $ℚ$ недоступен; нужен счёт определителя.)
2. *«Ровно $2{:}1$».* `double_cover` даёт одну сторону: $q$ и $-q$ действуют одинаково. Что два единичных
   кватерниона с одним действием равны или противоположны, в названных файлах не доказано. Нет и гомоморфизма
   (действие произведения есть композиция действий), и самого отображения в матрицы $\SO(3,ℚ)$. Шапка
   `algebra/NormTowerUnits.v` (`:66–68`) прямо относит это к недоказанному: «NOT claimed: … the reading of unit
   quaternions as the double cover of SO(3) beyond the conjugation action used here».
3. *«Накрывают $\SO(3)$».* Над $ℚ$ отображение единичных кватернионов в $\SO(3,ℚ)$ не сюръективно. Поворот на
   четверть оборота вокруг оси $z$ — матрица `rot_z 0 1` — лежит в $\SO(3,ℚ)$, но не получается ни из какого
   единичного рационального кватерниона: потребовалось бы $w^2=\tfrac12$. Он получается из неединичного
   кватерниона $(1,0,0,1)$ нормы 2. Причина — удвоение угла: кватернион оси $z$ с координатами $(w,0,0,z)$
   действует как квадрат точки $(w,z)$ в $\SO(2,ℚ)$, а точка $(0,1)$ квадратом рациональной точки не является.
   Всё это доказано в пробном файле (см. ниже).

**В чём расхождение.** Доказано, что сопряжение единичным кватернионом сохраняет длину и что $q$ и $-q$ действуют
одинаково; что это действие — вращение из $\SO(3,ℚ)$, что других совпадений нет и что отображение есть
гомоморфизм, в названных файлах не доказано, а всю $\SO(3,ℚ)$ единичные рациональные кватернионы не накрывают.

**(а) Довести формализацию до слов главы.** Для всего, кроме сюръективности, — возможно, без аксиом и без
изменения существующих файлов. Набросок проверен (`Check.v`, раздел 3; все утверждения — Closed under the global
context):

```coq
(* матрица сопряжения кватернионом q *)
Definition Rq (q : H) : M3 :=
  mkM3 (hw q*hw q + hx q*hx q - hy q*hy q - hz q*hz q)
       (2 * (hx q*hy q - hw q*hz q))
       (2 * (hx q*hz q + hw q*hy q))
       (2 * (hx q*hy q + hw q*hz q))
       (hw q*hw q - hx q*hx q + hy q*hy q - hz q*hz q)
       (2 * (hy q*hz q - hw q*hx q))
       (2 * (hx q*hz q - hw q*hy q))
       (2 * (hy q*hz q + hw q*hx q))
       (hw q*hw q - hx q*hx q - hy q*hy q + hz q*hz q).

Definition SO3Q (A : M3) : Prop := orthogonal A /\ Mdet A == 1.

(* сопряжение на векторах есть умножение на матрицу Rq q — для всякого q *)
Theorem conjugation_is_matrix : forall (q : H) (x y z : Q),
  Heq (conjugate_action q (pureH x y z)) (Mvec (Rq q) x y z).

Theorem Rq_gram : forall q : H,
  Meq (Mmul (Mtrans (Rq q)) (Rq q)) (Mscale (Hnorm2 q * Hnorm2 q) Mid).
Theorem Rq_det : forall q : H, Mdet (Rq q) == Hnorm2 q * Hnorm2 q * Hnorm2 q.

(* при единичном q это вращение: ортогональность И определитель 1 *)
Theorem Rq_SO3Q : forall q : H, Hunit q -> SO3Q (Rq q).

(* гомоморфизм *)
Theorem Rq_mul : forall p q : H, Meq (Rq (Hmul p q)) (Mmul (Rq p) (Rq q)).
Theorem Rq_neg : forall q : H, Meq (Rq (Hneg q)) (Rq q).

(* ядро и слой: «ровно 2:1» *)
Theorem Rq_kernel : forall q : H, Hunit q -> Meq (Rq q) Mid ->
  Heq q Hone \/ Heq q (Hneg Hone).
Theorem Rq_fibre : forall p q : H, Hunit p -> Hunit q -> Meq (Rq p) (Rq q) ->
  Heq p q \/ Heq p (Hneg q).

(* SO(3,Q) — группа: экземпляр записи Group; обратный — транспонированная матрица *)
Lemma SO3Q_mul_closed : forall A B : M3, SO3Q A -> SO3Q B -> SO3Q (Mmul A B).
Lemma SO3Q_transpose  : forall A : M3, SO3Q A -> SO3Q (Mtrans A).
Definition SO3Q_Group : Group := mkGroup SO3pt … .
```

Ход: `conjugation_is_matrix`, `Rq_gram`, `Rq_det`, `Rq_mul` — тождества колец (тактика `ring`); ядро — из
диагонали матрицы и условия единичности ($y^2+z^2=0$, $x^2+z^2=0$, $w^2=1$); слой — из ядра, гомоморфизма и
обратного через сопряжение (`unit_quaternions_form_group`). Двусторонний обратный в $\SO(3,ℚ)$ получен через
присоединённую матрицу: при определителе 1 транспонированная равна присоединённой (`SO3Q_adj`).

Сюръективность довести нельзя: она над $ℚ$ неверна. Контрпример доказан там же:

```coq
Theorem quarter_turn_in_SO3Q : SO3Q (rot_z 0 1).

Theorem quarter_turn_not_covered :
  ~ (exists q : H, Hunit q /\ Meq (Rq q) (rot_z 0 1)).

Theorem quarter_turn_from_nonunit :
  Hnorm2 (mkH 1 0 0 1) == 2 /\ Meq (Rq (mkH 1 0 0 1)) (Mscale 2 (rot_z 0 1)).

(* кватернион оси z поворачивает на удвоенный угол *)
Theorem Rq_axis_z_is_square : forall w z : Q, unit2 (w, z) ->
  Meq (Rq (mkH w 0 0 z))
      (rot_z (fst (rcompose (w, z) (w, z))) (snd (rcompose (w, z) (w, z)))).
```

Доводится более слабое, но содержательное: отображение единичных рациональных кватернионов в $\SO(3,ℚ)$ есть
гомоморфизм со слоями ровно из двух элементов — «$2{:}1$ на свой образ», — а образ есть собственная часть
$\SO(3,ℚ)$. После такого добавления слова «это и есть вращение» и «ровно $2{:}1$» получают теоремы
(`Rq_SO3Q`, `Rq_fibre`); слова «накрывают $\SO(3)$» требуют оговорки об образе при любом пути.

**(б) Поправить слова.**

Если добавления пункта (а) внесены, правятся два места.

Стр. 80–81:

> Это *двойное накрытие* $\SU(2)\to\SO(3)$ — ровно $2{:}1$ на свой образ: два единичных кватерниона дают одно
> вращение, только когда они равны или противоположны. Над $ℚ$ образ — не вся $\SO(3,ℚ)$: поворот на $90^\circ$
> вокруг оси потребовал бы кватерниона с $\tfrac{\sqrt2}{2}$ и получается лишь из неединичного кватерниона
> $(1,0,0,1)$.[^5]

Стр. 154–155:

> … единичные из которых образуют $\SU(2)$ и отображаются в $\SO(3)$ *два к одному* ($q$ и $-q$ — одно
> вращение).

Если формализацию не дополнять:

Стр. 15:

> «двойное накрытие» $\SU(2)\to\SO(3)$ — конкретное роль-отображение: единичный кватернион и противоположный
> задают *одно* вращение;

Стр. 78:

> Это изометрия пространства векторов — Element-доказательство, без матриц и без $\cos/\sin$; что она сохраняет
> и ориентацию, то есть является вращением, — математическое чтение.[^4]

Стр. 80–81:

> И вот ключевое: $q$ и $-q$ задают *одно и то же* вращение, ведь $(-q) v \overline{(-q)} = q v \bar q$. Это
> формализованная сторона *двойного накрытия* $\SU(2)\to\SO(3)$; что других совпадений нет ($2{:}1$) —
> математическое чтение. Над $ℚ$ накрывается не вся $\SO(3,ℚ)$: поворот на $90^\circ$ вокруг оси потребовал бы
> кватерниона с $\tfrac{\sqrt2}{2}$.[^5]

Стр. 132–133:

> Накрытие корректно как отображение, склеивающее $q$ и $-q$.

Стр. 154–155 — как выше.

## Расхождение 3. «Поворот на $120^\circ$ вокруг оси $(1,1,1)$ — элемент порядка 3»: названная теорема говорит об одном векторе (стр. 82–83; сноска 6, стр. 177)

**Было:**

> (81–85) Конкретный свидетель — единичный кватернион $(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$: его куб равен
> $-1$, а сопряжение им есть поворот на $120^\circ$ вокруг оси $(1,1,1)$ — элемент *порядка 3* группы
> $\SO(3,ℚ)$. На матричной стороне это циклическая перестановочная матрица: ортогональная, с определителем $1$ и
> кубом $=I$.[^6]
>
> (сноска 6) `QuaternionRotation.v`: `qhalf_cube` ($q^3=-1$), `rotation_order3`. Матричная сторона —
> `RationalSO3.v` (0 аксиом): `cyc` …

**Проверка.** `src/geometry/QuaternionRotation.v:169–176`:

```coq
(* ★ the conjugation action has ORDER 3: three turns return the axis to itself
   (this is the `cyc` order-3 rotation of RationalSO3.v, quaternion-side) *)
Theorem rotation_order3 :
  Heq (conjugate_action qhalf
        (conjugate_action qhalf
          (conjugate_action qhalf (pureH 1 0 0))))
      (pureH 1 0 0).
Proof. unfold Heq. repeat split; vm_compute; reflexivity. Qed.
```

`Print Assumptions rotation_order3`: Closed under the global context.

Утверждение — вычисление для одного вектора $(1,0,0)$. Порядок 3 означает: три сопряжения возвращают *всякий*
вектор, а одно — нет; этого теорема не утверждает. Нет в названных файлах и неподвижности оси $(1,1,1)$, и
того, что «на матричной стороне это» та же матрица `cyc`: связь кватерниона с матрицей стоит комментарием в
обоих файлах (`QuaternionRotation.v:170`, `RationalSO3.v:13–15`, `:86`). Сами свойства `cyc` — ортогональность,
определитель 1, куб — доказаны (`cyc_orthogonal`, `cyc_det`, `cyc_order3`); цена «0 аксиом» верна.

С Части XI полное утверждение есть в файле, которого глава не называет, — `src/algebra/NormTowerUnits.v`:

```coq
Theorem qhalf_action_formula : forall w x y z : Q,                                  (* :539 *)
  Heq (conjugate_action qhalf (mkH w x y z)) (mkH w z x y).

Theorem qhalf_rotation_has_order_3 :                                                (* :571 *)
  Hunit qhalf
  /\ (forall v : H,
        Heq (conjugate_action qhalf (conjugate_action qhalf (conjugate_action qhalf v))) v)
  /\ ~ Heq (conjugate_action qhalf qi) qi.
```

Обе — Closed under the global context.

**В чём расхождение.** Названная теорема говорит о возврате одного вектора после трёх сопряжений; порядок 3,
неподвижность оси и совпадение с матрицей `cyc` ею не утверждаются.

**(а) Довести формализацию до слов главы.** Порядок 3 уже доказан (`qhalf_rotation_has_order_3`); достаточно
назвать его в сноске. Остальное проверено в пробном файле (`Check.v`, разделы 3.4 и 4; Closed under the global
context):

```coq
Theorem Rq_qhalf_is_cyc : Meq (Rq qhalf) cyc.
Theorem qhalf_fixes_axis : Heq (conjugate_action qhalf (pureH 1 1 1)) (pureH 1 1 1).
Theorem qhalf_action_is_cyc : forall x y z : Q,
  Heq (conjugate_action qhalf (pureH x y z)) (Mvec cyc x y z).
(* порядок матрицы cyc — ровно 3 (первый возврат к единичной) *)
Theorem SO3Q_orders_realized :
  Morder Mid 1 /\ Morder half_turn_z 2 /\ Morder cyc 3
  /\ Morder (rot_z 0 1) 4 /\ Morder sixth_turn_111 6.
```

После этого слова страницы верны без правки основного текста.

**(б) Поправить слова** — сноска 6 (её первая часть):

> [^6]: `QuaternionRotation.v`: `qhalf_cube` ($q^3=-1$), `rotation_order3` (три сопряжения возвращают вектор
> $(1,0,0)$); порядок ровно 3 и формула действия — `qhalf_rotation_has_order_3`, `qhalf_action_formula`
> (сопряжение переставляет координаты циклически) в `algebra/NormTowerUnits.v`. Матричная сторона — …

Если добавления пункта (а) внесены, после слов «Матричная сторона» можно назвать `Rq_qhalf_is_cyc`.

## Расхождение 4. Сноска 2: `sqrt2_rotation_role_limit` есть иррациональность $\sqrt2$, а `rotation_third` и `rotation_quarter` — равенства $3\cdot\tfrac13=1$ и $4\cdot\tfrac14=1$ (стр. 173; к стр. 49–54)

**Было:**

> [^2]: `RationalRotationGroup.v`: `no_rational_60` ($\nexists y\inℚ:\ (\tfrac12)^2+y^2=1$). `CircleRotation.v`:
> `sqrt2_rotation_role_limit` ($45^\circ$ нерационален); зато `rotation_third`/`rotation_quarter` — повороты на
> $1/3$ и $1/4$ оборота возвращаются за конечное число шагов.

**Проверка.** `src/stdlib/CircleRotation.v`:

```coq
Lemma rotation_third : inject_Z 3 * (1 # 3) == 1.               (* :48 *)
Proof. reflexivity. Qed.

Lemma rotation_quarter : inject_Z 4 * (1 # 4) == 1.             (* :52 *)
Proof. reflexivity. Qed.

Theorem sqrt2_rotation_role_limit : ~ (exists r : Q, r * r == 2).   (* :69 *)
Proof. exact sqrt2_not_in_Q. Qed.
```

`Print Assumptions` всех трёх: Closed under the global context. Первая половина сноски (`no_rational_60`) верна:
формула страницы совпадает с утверждением.

Три наблюдения.

1. `sqrt2_rotation_role_limit` дословно есть `sqrt2_not_in_Q`. О точке окружности под углом $45^\circ$
   (уравнение $c^2+c^2=1$) в утверждении ничего нет; оно следует одним шагом, но не записано.
2. `rotation_third` и `rotation_quarter` — равенства рациональных чисел, доказанные вычислением. Поворота, орбиты
   и возврата в утверждениях нет.
3. Файл `CircleRotation.v` говорит о другой модели: поворот есть сдвиг $x\mapsto x+\alpha$, угол $\alpha$ — доля
   оборота (шапка файла, `:13`). В этой модели `sqrt2_rotation_role_limit` читается как «поворот на $\sqrt2$
   оборота», а $45^\circ=\tfrac18$ оборота — рациональный угол с конечной орбитой. Раздел же главы говорит о
   группе *точек* $(c,s)$. В ней четверть оборота есть — точка $(0,1)$, — а трети оборота нет: точка
   $(-\tfrac12,y)$ требует $y^2=\tfrac34$, ту же $\sqrt3$. Слово сноски «зато» соединяет утверждения о разных
   предметах.

**В чём расхождение.** Первая из трёх теорем — иррациональность $\sqrt2$ без точки окружности, две другие —
равенства $3\cdot\tfrac13=1$ и $4\cdot\tfrac14=1$; о поворотах группы $\SO(2,ℚ)$ они не говорят, а поворота на
треть оборота в этой группе нет.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом. Набросок проверен (`Check.v`, разделы
1.4–1.7; все утверждения — Closed under the global context):

```coq
Theorem no_rational_45 : ~ (exists c : Q, c*c + c*c == 1).
Proof.
  intros [c H]. apply sqrt2_not_in_Q. exists (2 * c).
  assert (E : (2*c) * (2*c) == 2 * (c*c + c*c)) by ring.
  rewrite E, H. ring.
Qed.

Theorem no_rational_120 : ~ (exists y : Q, (- (1#2)) * (- (1#2)) + y*y == 1).

(* степени точки и порядок: первый возврат к (1, 0) *)
Fixpoint rpow (z : Q * Q) (n : nat) : Q * Q :=
  match n with O => (1, 0) | S k => rcompose z (rpow z k) end.
Definition rorder (z : Q * Q) (n : nat) : Prop :=
  (1 <= n)%nat /\ peq (rpow z n) (1, 0)
  /\ forall k : nat, (1 <= k)%nat -> (k < n)%nat -> ~ peq (rpow z k) (1, 0).

(* элемент конечного порядка в SO(2,Q) — одна из четырёх точек *)
Theorem SO2Q_finite_order_points : forall z : Q * Q, unit2 z ->
  (exists n : nat, (1 <= n)%nat /\ peq (rpow z n) (1, 0)) ->
  peq z (1, 0) \/ peq z (- (1), 0) \/ peq z (0, 1) \/ peq z (0, - (1)).

(* порядок элемента группы SO(2,Q) — ровно 1, 2 или 4 *)
Theorem SO2Q_orders_exactly : forall n : nat,
  (exists z : Q * Q, unit2 z /\ rorder z n) <-> (n = 1 \/ n = 2 \/ n = 4)%nat.

(* четверть оборота в группе есть, трети — нет *)
Theorem turn_fractions_in_SO2Q :
  rorder (0, 1) 4
  /\ ~ (exists z : Q * Q, unit2 z /\ rorder z 3)
  /\ ~ (exists y : Q, (- (1#2)) * (- (1#2)) + y*y == 1).

(* общий вид лемм rotation_third и rotation_quarter (угол как доля оборота) *)
Lemma rational_angle_returns : forall (p : Z) (q : positive),
  inject_Z (Zpos q) * (p # q) == inject_Z p.
```

Ход `SO2Q_finite_order_points`: удвоенная первая координата степени точки есть последовательность следов,
$2\,\mathrm{fst}(z^n)=\tau_n(2\,\mathrm{fst}\,z)$ (`rpow_tau`); возврат к $(1,0)$ даёт $\tau_n=2$, и по
`closing_trace_values` (`CrystallographicOrders.v:158`) $2x\in\{-2,-1,0,1,2\}$; значения $x=\pm\tfrac12$
исключает `no_rational_sqrt3`. После такого добавления сноска получает утверждения о самой группе.

**(б) Поправить слова** (если формализацию не дополнять):

> [^2]: `RationalRotationGroup.v`: `no_rational_60` ($\nexists y\inℚ:\ (\tfrac12)^2+y^2=1$). Точка под углом
> $45^\circ$ потребовала бы $c^2+c^2=1$, то есть $\sqrt2\inℚ$; иррациональность $\sqrt2$ —
> `sqrt2_rotation_role_limit` (`CircleRotation.v`). В том же файле угол понимается как доля оборота:
> `rotation_third`/`rotation_quarter` — равенства $3\cdot\tfrac13=1$ и $4\cdot\tfrac14=1$ (за $3$ и $4$ шага
> набирается целый оборот). В группе точек $\SO(2,ℚ)$ четверть оборота есть — точка $(0,1)$, — а трети оборота
> нет: ей нужна та же $\sqrt3$.

Если добавления пункта (а) внесены, вместо последнего предложения можно назвать `no_rational_45`,
`turn_fractions_in_SO2Q` и `SO2Q_orders_exactly` (порядки элементов $\SO(2,ℚ)$ — ровно $1,2,4$).

## Расхождение 5. Кристаллографическое ограничение: названные теоремы говорят о значениях рационального следа; теоремы о порядке лежат в файле, которого глава не называет (стр. 16, 95–98, 103–105; сноска 8, стр. 179)

**Было:**

> (16) … решётку сохраняют лишь вращения порядков $1,2,3,4,6$ — ось $5$ запрещена (кристаллографическое
> ограничение);
>
> (95–98) Ответ — знаменитое *кристаллографическое ограничение*: только $1,2,3,4,6$. Общий следовой
> (Нивеновский) механизм исключает все прочие порядки; запрет оси $5$ выделен отдельно как «золотая» обструкция.
>
> (103–105) Для оси $5$ нужен след $2\cos72^\circ=\tfrac{\sqrt5-1}{2}$ — корень уравнения $x^2+x-1=0$, у
> которого *нет рационального решения*. Поэтому пятая ось несовместима с решёткой.[^8]
>
> (сноска 8) `CrystallographicRestriction.v`: следовая рекурсия `tau_rec`, `order5_forces_golden`,
> `no_rational_golden` ($\nexists x\inℚ:\ x^2+x-1=0$), `no_rational_order5` и `realizable_orders` ($1,2,3,4,6$
> реализуемы). …

**Проверка.** `src/stdlib/CrystallographicRestriction.v`:

```coq
Fixpoint tau (x : Q) (k : nat) : Q :=                                            (* :55 *)
  match k with
  | O => 2
  | S k' => match k' with O => x | S j => x * tau x k' - tau x j end
  end.

Lemma order5_forces_golden : forall x : Q,                                        (* :89 *)
  tau x 5 == 2 -> ~ (x == 2) -> x*x + x - 1 == 0.
Lemma no_rational_golden : ~ (exists x : Q, x*x + x - 1 == 0).                    (* :105 *)
Theorem no_rational_order5 : ~ (exists x : Q, tau x 5 == 2 /\ ~ (x == 2)).        (* :117 *)

Theorem realizable_orders :                                                       (* :129 *)
  tau 2 1 == 2 /\ tau (-2) 2 == 2 /\ tau (-1) 3 == 2 /\ tau 0 4 == 2 /\ tau 1 6 == 2.

Theorem crystallographic_restriction : forall (x : Q) (s t : Z),                  (* :196 *)
  inject_Z s == x * inject_Z t -> (Z.gcd s t = 1)%Z -> (0 < t)%Z ->
  -2 <= x -> x <= 2 ->
  (exists n, (1 <= n)%nat /\ tau x n == 2) ->
  x == -2 \/ x == -1 \/ x == 0 \/ x == 1 \/ x == 2.
```

`Print Assumptions` всех 15 объявлений файла: Closed under the global context.

Это то же место, что разобрано в ведомости главы XI.3 (расхождение 1); здесь оно касается другой страницы.
Коротко:

1. Предмет всех теорем файла — рациональное число $x$ и последовательность $\tau$. Матрицы, решётки и поворота в
   файле нет; что $\tau_k$ есть след $k$-й степени матрицы, сказано в комментариях.
2. Порядок (первый возврат) в файле не определён. `realizable_orders` — пять вычислений о возврате на шагах
   $1,2,3,4,6$; возврат на шаге $n$ порядка не даёт: $\tau_n(2)=2$ при всяком $n$, $\tau_6(-1)=2$
   (`closing_is_not_order`, `CrystallographicOrders.v:253`).
3. «Общий механизм», исключающий прочие порядки, — теорема `crystallographic_restriction`, которой сноска не
   называет; её заключение — о значении $x$, а границы $-2\le x\le2$ стоят посылками.

С Части XI теоремы о порядке есть в `src/stdlib/CrystallographicOrders.v` (все — Closed under the global
context):

```coq
Theorem tau_is_trace_of_power : forall A : M2Z, M_det A = 1 ->                    (* :717 *)
  forall k : nat, (tau (inject_Z (M_tr A)) k == inject_Z (M_tr (M_pow A k)))%Q.

Theorem integer_matrix_orders_exactly : forall n : nat,                           (* :679 *)
  (exists A : M2Z, M_order A n) <-> (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.

Corollary no_integer_matrix_of_order_5 : ~ (exists A : M2Z, M_order A 5).         (* :689 *)

Theorem trace_orders_exactly : forall n : nat,                                    (* :239 *)
  (exists x : Q, trace_order x n) <-> (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.

Theorem golden_trace_order_5 : …   (* :283 — значение (√5 − 1)/2 в Q[√5] имеет порядок следа 5 *)
```

Глава этого файла не называет. Теоремы — о целочисленных матрицах $2\times2$; глава же говорит и об «оси»
(стр. 16, 97, 103), и о матрице из $\SO(3,ℚ)$ со следом $1+2\cos\theta$ (стр. 107–110), а шапка
`CrystallographicRestriction.v` озаглавлена «SO(3,ℚ): a finite-order rational rotation has order ∈ {1,2,3,4,6}».
Теоремы о порядке матрицы $3\times3$ в `src` нет (шапка `CrystallographicOrders.v`: «NOT claimed: … matrices of
size 3x3»).

**В чём расхождение.** Названные сноской теоремы говорят о рациональном числе и рекуррентной последовательности;
утверждения о порядке поворота среди них нет, а теоремы о порядке (для целочисленных матриц $2\times2$) лежат в
файле, которого глава не называет.

**(а) Довести формализацию до слов главы.** Для плоской решётки формализация уже доведена: достаточно назвать в
сноске `tau_is_trace_of_power`, `integer_matrix_orders_exactly`, `no_integer_matrix_of_order_5`. Для
пространственного случая — рациональных поворотов из $\SO(3,ℚ)$ — теорема доказывается без аксиом. Набросок
проверен (`Check.v`, раздел 4; все утверждения — Closed under the global context):

```coq
Fixpoint Mpow (A : M3) (n : nat) : M3 :=
  match n with O => Mid | S k => Mmul A (Mpow A k) end.
Definition Mtr (A : M3) : Q := a11 A + a22 A + a33 A.

(* след степени рационального поворота: tr(A^k) − 1 = tau (tr A − 1) k *)
Theorem SO3Q_trace_tau : forall A : M3, SO3Q A -> forall k : nat,
  Mtr (Mpow A k) - 1 == tau (Mtr A - 1) k.

(* порядок матрицы: первый номер возврата к единичной *)
Definition Morder (A : M3) (n : nat) : Prop :=
  (1 <= n)%nat /\ Meq (Mpow A n) Mid
  /\ forall k : nat, (1 <= k)%nat -> (k < n)%nat -> ~ Meq (Mpow A k) Mid.

(* порядок рационального поворота есть порядок его следа *)
Theorem SO3Q_order_is_trace_order : forall A : M3, SO3Q A -> forall n : nat,
  Morder A n <-> CrystallographicOrders.trace_order (Mtr A - 1) n.

(* порядок рационального поворота в SO(3,Q) — ровно 1, 2, 3, 4 или 6 *)
Theorem SO3Q_orders_exactly : forall n : nat,
  (exists A : M3, SO3Q A /\ Morder A n) <-> (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 6)%nat.

Corollary SO3Q_no_order_5 : ~ (exists A : M3, SO3Q A /\ Morder A 5).
```

Ход: под следом верно тождество Кэли–Гамильтона
$\operatorname{tr}(A^3P)=\operatorname{tr}A\cdot\operatorname{tr}(A^2P)-c_2\operatorname{tr}(AP)+\det A\cdot\operatorname{tr}P$
(`tr_cayley_hamilton`, тактика `ring`); в $\SO(3,ℚ)$ второй коэффициент равен следу, так как транспонированная
матрица есть присоединённая (`SO3Q_c2`); отсюда рекуррента для следов степеней и формула `SO3Q_trace_tau`.
Ортогональная матрица со следом 3 единична (`SO3Q_trace3_id`), поэтому $A^k=I$ равносильно $\tau_k=2$, и порядок
матрицы совпадает с порядком следа; дальше — `trace_orders_exactly`. Порядки предъявлены матрицами: единичной,
поворотом на пол-оборота вокруг оси $z$, `cyc`, `rot_z 0 1` и рациональным поворотом на шестую часть оборота
вокруг оси $(1,1,1)$ — матрицей $\tfrac13\begin{pmatrix}2&-1&2\\2&2&-1\\-1&2&2\end{pmatrix}$
(`SO3Q_orders_realized`). У последней ось $(1,1,1)$ неподвижна, квадрат равен `cyc`, и получается она из
неединичного кватерниона $(3,1,1,1)$ нормы 12 (`sixth_turn_111_facts`).

Вместе с `SO2Q_orders_exactly` (расхождение 4) это даёт теоремой и замечание стр. 107–110: в $\SO(2,ℚ)$ порядки
элементов — ровно $1,2,4$, в $\SO(3,ℚ)$ — ровно $1,2,3,4,6$.

После названия существующих теорем слова страницы о решётке верны в чтении «симметрия плоской решётки в её
базисе есть целочисленная матрица» (само это чтение остаётся вне формализации).

**(б) Поправить слова.** Основной текст (стр. 16, 93–119) — классический довод, его править не нужно; меняется
сноска 8:

> [^8]: `CrystallographicRestriction.v`: следовая рекурсия `tau_rec` ($\tau_0=2$, $\tau_1=x$,
> $\tau_{k+2}=x\,\tau_{k+1}-\tau_k$), `order5_forces_golden` ($\tau_5=2$ при $x\neq2$ вынуждает $x^2+x-1=0$),
> `no_rational_golden` ($\nexists x\inℚ:\ x^2+x-1=0$), `no_rational_order5` и `realizable_orders` (значения
> $2,-2,-1,0,1$ возвращают последовательность к $2$ на шагах $1,2,3,4,6$). О порядке матрицы —
> `CrystallographicOrders.v`: `tau_is_trace_of_power` (последовательность есть след степеней целочисленной
> матрицы с определителем $1$), `integer_matrix_orders_exactly` (порядок целочисленной матрицы $2\times2$ — ровно
> один из $1,2,3,4,6$), `no_integer_matrix_of_order_5`. См. также …

Те же слова о порядках стоят в местах, где формализация не названа (стр. 117–119, 128, 136–137, 147–148,
155–158, 166–167); с новой сноской они получают опору и правки не требуют.

## Расхождение 6. «`NivenGeneral.v`: $\cos(r\pi)\inℚ\Rightarrow\cos\in\{0,\pm\tfrac12,\pm1\}$»: косинуса и $\pi$ в формализации нет (сноска 8, конец, стр. 179)

**Было:**

> См. также `NivenGeneral.v`: $\cos(r\pi)\inℚ\Rightarrow \cos\in\{0,\pm\tfrac12,\pm1\}$.

**Проверка.** `src/stdlib/NivenGeneral.v`:

```coq
Fixpoint cpair (k : nat) : Z * Z :=                               (* :47, в разделе с переменными s t : Z *)
  match k with
  | O => (2, s)
  | S j => let (a, b) := cpair j in (b, s*b - t*t*a)
  end.
Definition c (k : nat) : Z := fst (cpair k).

Theorem niven_full : forall s t,                                  (* :190 *)
  1 <= t -> Z.gcd s t = 1 -> (t = 1 -> 3 <= Z.abs s) ->
  forall q, (1 <= q)%nat ->
    c s t q <> 2 * tpow t q /\ c s t q <> - (2 * tpow t q).
```

`Print Assumptions niven_full`: Closed under the global context.

Теорема — о целочисленной последовательности $c_0=2$, $c_1=s$, $c_{k+2}=s\,c_{k+1}-t^2c_k$: если дробь $s/t$
несократима и не есть целое из $\{-2,\dots,2\}$, то $c_q\neq\pm2t^q$ при всяком $q\ge1$. Формула страницы
получается из неё чтением $2\cos\theta=s/t$, $2\cos k\theta=c_k/t^k$; косинус, число $\pi$ и «рациональный
угол» в формализации не объявлены. Теорема общая (для всякой дроби), и по содержанию это теорема Нивена в
алгебраической записи.

**В чём расхождение.** Формула страницы содержит косинус и $\pi$, которых в формализации нет; доказанное
утверждение — о целочисленной рекуррентной последовательности.

**(а) Довести формализацию до слов главы.** Дословно — нельзя: тригонометрических функций и числа $\pi$ в
формализации нет, а библиотека `Reals` не подключается. Без них теорема Нивена записывается тремя способами; два
уже есть в `src`, третий проверен в пробном файле:

- через числители — `niven_full` (см. выше);
- через возврат последовательности следов: рациональное $x$, у которого $\tau_n(x)=2$ при некотором $n\ge1$,
  есть целое из $\{-2,\dots,2\}$ — `closing_trace_values` (`CrystallographicOrders.v:158`);
- через порядок точки окружности: рациональная точка окружности конечного порядка есть одна из четырёх —
  $(\pm1,0)$, $(0,\pm1)$ — `SO2Q_finite_order_points` (`Check.v`, раздел 1.6; расхождение 4).

**(б) Поправить слова:**

> См. также `NivenGeneral.v`: теорема Нивена $\cos(r\pi)\inℚ\Rightarrow \cos\in\{0,\pm\tfrac12,\pm1\}$ в
> алгебраической записи, без косинуса и $\pi$: при несократимом $2\cos\theta=s/t$ числитель $c_k$ величины
> $2\cos k\theta=c_k/t^k$ не равен $\pm2t^k$ ни при каком $k\ge1$, кроме случаев $t=1$, $|s|\le2$
> (`niven_full`).

## Расхождение 7. «Полный `Record Group` для $\SO(2,ℚ)$ собирается как отдельный каркас»: запись `Group` есть, экземпляра для $\SO(2,ℚ)$ нет (стр. 46–47)

**Было:**

> Так рациональные повороты имеют групповые операции — замкнутость, единицу и обратный — без обращения к $ℝ$
> (полный `Record Group` для $\SO(2,ℚ)$ собирается как отдельный каркас).[^1]

**Проверка.** Запись `Group` объявлена в `src/stdlib/GroupTheory.v:30` (носитель `g_carrier`, равенство `g_eq`,
операция, единица, обратный; поля-законы: три свойства равенства, согласованность операции и обратного,
ассоциативность, левая единица, левый обратный). Экземпляры в `src` (поиск по `mkGroup` и по типу `Group`):
`Z_add_group`, `Q_add_group` (`GroupTheory.v`), `E_group` (`algebra/FieldQ23.v`), `Cb_group`
(`algebra/FieldCbrt2.v`), `Fp_group` (`algebra/PrimeField.v`), `QuadExt_group`
(`algebra/QuadraticExtension.v`), `unit_group` (`algebra/QuadraticFieldsQ.v`). Экземпляра для $\SO(2,ℚ)$ нет.
Вторая запись группы в `src` — `GroupStr` (`algebra/SolvableGroup.v:40`, законы с равенством `=`); её
экземпляры — группы перестановок (`algebra/PermutationGroups.v`), для $\SO(2,ℚ)$ экземпляра нет и у неё.

Сами слова «замкнутость, единицу и обратный» названными леммами покрыты (`rotation_compose_closed`,
`rotation_identity`, `rotation_inverse`); ассоциативности в `RationalRotationGroup.v` нет, и страница её здесь не
называет. Полный свод законов группы есть с Части XI — теорема-конъюнкция `SO2Q_group`
(`algebra/NormTowerUnits.v:279`) о матрицах $2\times2$ с ортонормированными столбцами и определителем 1, с
переходом к парам (`SO2Q_iff_unit_of_rung2`, `:181`; `rot_mul`, `:206`). Записью `Group` она не оформлена.

**В чём расхождение.** Статус: запись `Group` в формализации есть, но экземпляра её для $\SO(2,ℚ)$ нет; законы
группы собраны теоремой о матрицах, без этой записи.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом. Набросок проверен (`Check.v`, раздел 1.2;
Closed under the global context):

```coq
Definition peq (z w : Q * Q) : Prop := fst z == fst w /\ snd z == snd w.
Definition rinv (z : Q * Q) : Q * Q := (fst z, - snd z).

Definition SO2pt : Type := { z : Q * Q | unit2 z }.

Definition SO2Q_Group : Group :=
  mkGroup SO2pt so2_eq so2_op so2_id so2_inv
    (fun a => peq_refl _)
    (fun a b => peq_sym _ _)
    (fun a b c => peq_trans _ _ _)
    (fun a a' b b' => rcompose_compat _ _ _ _)
    (fun a a' => rinv_compat _ _)
    (fun a b c => rcompose_assoc _ _ _)
    (fun a => rcompose_one_l _)
    (fun a => rcompose_inv_l _ (proj2_sig a)).

Theorem SO2Q_Group_commutative : forall a b : g_carrier SO2Q_Group,
  g_eq SO2Q_Group (g_op SO2Q_Group a b) (g_op SO2Q_Group b a).

(* носитель записи — те же матрицы, что SO2Q в NormTowerUnits.v *)
Theorem SO2Q_Group_is_matrix_group : forall a b : g_carrier SO2Q_Group,
  SO2Q (rot (proj1_sig a))
  /\ Mat2_eq (rot (proj1_sig (g_op SO2Q_Group a b)))
             (Mat2_mul (rot (proj1_sig a)) (rot (proj1_sig b))).
```

Операция — `rcompose` из `RationalRotationGroup.v` с доказательством `rotation_compose_closed`; ассоциативность,
единица и обратный для `rcompose` доказаны там же (`rcompose_assoc`, `rcompose_one_l`, `rcompose_inv_l`). В том
же пробном файле по той же записи оформлены $\SU(2)$ (`SU2_Group`, расхождение 1) и $\SO(3,ℚ)$ (`SO3Q_Group`,
расхождение 2). После такого добавления слова страницы верны с именем `SO2Q_Group`.

**(б) Поправить слова** (если формализацию не дополнять):

> Так рациональные повороты имеют групповые операции — замкнутость, единицу и обратный — без обращения к $ℝ$
> (полный свод законов группы для $\SO(2,ℚ)$ — теорема `SO2Q_group` в `algebra/NormTowerUnits.v`, для матриц
> поворота).[^1]

## Сомнительные места (расхождением не являются)

1. **Сноска 1, «полная $t\inℚ$ — математическое чтение».** Для названного файла оговорка точна:
   `cayley_on_circle` — тождество при целом $t$. Но страница отстала от формализации в скромную сторону: полное
   рациональное семейство машинно проверено в `stdlib/PythagoreanTriples.v` —
   `param_on_circle : forall t : Q, on_circle (px t) (py t)` (`:89`), закон сложения параметра
   `param_group_law` (`:180`), недостижимость точки $(-1,0)$ — `px_ne_neg1` (`:205`); все — Closed under the
   global context. Полноты карты (всякая рациональная точка окружности, кроме $(-1,0)$, есть образ рационального
   $t$) в файлах о параметризации (`PythagoreanTriples.v`, `PythagoreanDensity.v`, `ConicDuality.v`,
   `RationalSphere.v`) поиском не найдено; она доказана в пробном файле: `cayley_complete`,
   `cayley_misses_minus_one` (раздел 1.3), параметр $t=y/(1+x)$. Оговорку сноски можно заменить ссылкой на
   `param_on_circle`.
2. **Стр. 93–94 и сноска 7, «почти все её элементы — бесконечного порядка».** Сноска честно называет доказанное:
   орбита $3{:}4{:}5$ не возвращается. Два замечания. Первое: `infinite_order_345` говорит о целочисленной
   рекурренции `XY`, с умножением группы `rcompose` она теоремой не связана; связь доказана в пробном файле —
   `rpow_345_numerators` ($X_n$, $Y_n$ суть числители $n$-й степени точки $(\tfrac35,\tfrac45)$) и
   `rot_345_infinite_order` (раздел 1.5). Второе: «почти все» в названном файле стоит на одном примере, а шапка
   `NivenRationalCosine.v` говорит «only the four Z₄ points {±1,±i} have it» без теоремы; теорема —
   `SO2Q_finite_order_points` (расхождение 4): конечный порядок имеют ровно четыре точки. Слово «плотна» на
   стр. 93 стоит без оговорки, сделанной на стр. 49–50 («математическое чтение»).
3. **Сноска 6, «семейство `rot_z` вкладывает $\SO(2,ℚ)\subset\SO(3,ℚ)$».** `rot_z` — определение; что образ точки
   окружности ортогонален и имеет определитель 1, доказано (`rot_z_orthogonal`, `:73`; `rot_z_det`, `:80`), но
   сноска этих имён не называет. Что произведение переходит в произведение и что отображение инъективно, в файле
   не записано; доказано в пробном файле: `rot_z_SO3Q`, `rot_z_mul`, `rot_z_injective` (раздел 3.6).
4. **Стр. 83, 110, 129, «группа $\SO(3,ℚ)$».** В `RationalSO3.v` объявлены предикат `orthogonal` и определитель
   `Mdet`; замкнутости произведения и обратного нет, и шапка файла это оговаривает («general
   orthogonal-times-orthogonal closure … is buildable but not assembled here»). Формализованной группой страница
   $\SO(3,ℚ)$ не называет. Группа собрана в пробном файле: `SO3Q_mul_closed`, `SO3Q_transpose`, `SO3Q_Group`
   (раздел 3.2).
5. **Три объявления кватернионов.** Глава ссылается на `Quaternion` (`gauge/SU2Group.v`), `H`
   (`geometry/QuaternionRotation.v`) и `qnorm4` (`stdlib/RationalQuaternions.v`); четвёртое, `Quat`, стоит в
   `foundation/TwoSU2OneQuaternion.v` (там одноимённая `double_cover`). Умножения и нормы совпадают по формулам,
   но теоремой это не закреплено; закреплено в пробном файле (`quaternion_records_agree`, раздел 2.2).
6. **Стр. 19–22 и 129, «конечные подгруппы», «элементы и порядки конечных групп».** Подгрупп в названных файлах
   нет; утверждения — об отдельных элементах и их порядках. Формализованным это место страница не называет.
7. **Сноска 5, «оборот на $2\pi$ меняет знак кватерниона, оборот на $4\pi$ — возвращает его».** Слова о физике —
   чтение. Формальный след на свидетеле главы есть: три поворота на треть оборота дают $q^3=-1$ (`qhalf_cube`),
   шесть — $q^6=1$ (`qhalf_pow6`, `algebra/NormTowerUnits.v:529`); сам кватернион $(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$
   как элемент группы имеет порядок 6, его поворот — порядок 3.
8. **Стр. 100–102, «$2\cos\theta\inℤ\cap[-2,2]$».** Классический довод с косинусом; в формализации границу даёт
   не косинус, а конечность порядка: `sl2z_finite_order_trace` (`CrystallographicOrders.v:382`),
   `tau_closing_bound` (`:143`). В файле сноски 8 границы — посылки теоремы.
9. **Углы.** «Поворот на $120^\circ$» (стр. 83), «$2\cos72^\circ$» (стр. 103), «$\sin120^\circ$» (стр. 110) —
   чтение. Алгебраический след: след матрицы `cyc` равен 0; значение $\tfrac{\sqrt5-1}{2}$ в $ℚ[\sqrt5]$ имеет
   порядок следа 5 (`golden_trace_order_5`, `CrystallographicOrders.v:283`); ось $(1,1,1)$ неподвижна
   (`qhalf_fixes_axis`, пробный файл).
10. **Стр. 107–110, «здесь нет противоречия с §12.3.2».** Содержание замечания доказывается парой теорем
    пробного файла: порядки элементов $\SO(2,ℚ)$ — ровно $1,2,4$ (`SO2Q_orders_exactly`), порядки элементов
    $\SO(3,ℚ)$ — ровно $1,2,3,4,6$ (`SO3Q_orders_exactly`).
11. **«Ось 5» в трёх моделях.** Запрет пятого порядка доказан: для целочисленных матриц $2\times2$ —
    `no_integer_matrix_of_order_5` (`CrystallographicOrders.v:689`); для рациональных кватернионов —
    `no_rational_quaternion_of_order5`, `rational_quaternion_pow5_one` (`NormTowerUnits.v:656`, `:694`); для
    матриц $\SO(3,ℚ)$ — `SO3Q_no_order_5` (пробный файл). Глава называет только теорему о последовательности
    следов.
12. **`rcompose` в собственном файле.** Определение `rcompose` (`RationalRotationGroup.v:54`) в утверждениях этого
    файла не участвует: `rotation_compose_closed`, `rotation_identity`, `rotation_inverse` выписаны
    покомпонентно. Формулы совпадают с компонентами `rcompose`; расхождения нет.
13. **Одноимённые объявления.** `double_cover` — `geometry/QuaternionRotation.v:151` и
    `foundation/TwoSU2OneQuaternion.v:92`; `no_rational_golden` — `stdlib/CrystallographicRestriction.v:105`
    ($x^2+x-1=0$) и `stdlib/GoldenFibonacci.v:137` ($q^2=q+1$); `qi`, `qj`, `qk` — в `gauge/SU2Group.v` и в
    `geometry/QuaternionRotation.v`; `on_circle` — в трёх файлах (`geometry/ManifoldAsLimit.v` — от пары,
    `geometry/RationalSO3.v` и `stdlib/PythagoreanTriples.v` — от двух чисел); `M3`, `Meq`, `Mmul`,
    `orthogonal` — в `geometry/RationalSO3.v` и в `geometry/CayleySO3.v`. Глава всюду называет файл, путаницы
    нет.
14. **Стр. 160–164, анонс главы 12.4.** Не оценивался (предмет ведомости 12.4). Замечено одно, полезное для
    неё: числитель отображения Кэли `cay_num x y z` (`geometry/CayleySO3.v:74`) поэлементно совпадает с матрицей
    сопряжения неединичным кватернионом $(1,x,y,z)$ — `cayley_numerator_is_Rq` (пробный файл, раздел 3.7).
    Пример того файла `cay_num 1 0 0 = 2·rot90x` — тот же случай, что четверть оборота в расхождении 2: поворот
    есть в $\SO(3,ℚ)$, но единичным рациональным кватернионом не задаётся.

## Вне главы (к исходникам, не к странице)

- `gauge/SU2Group.v`: шапка и итоговый комментарий называют «~30 Qed», в файле 29 строк `Qed.`. Комментарий к
  `su2_group_summary` «Conjugate gives inverse for unit quaternions» стоит при утверждении
  $q\bar q=(\norm{q}^2,0,0,0)$ о всех кватернионах.
- `geometry/QuaternionRotation.v`: комментарий к `rotation_order3` — «the conjugation action has ORDER 3»,
  к `qhalf_cube` — «so the rotation it induces has order 3»; утверждения — о возврате одного вектора и о кубе
  кватерниона.
- `geometry/RationalSO3.v`: шапка — «the rotation of the rational unit quaternion (½,½,½,½) … the SAME
  element» — теоремой не подкреплено; комментарий `:66` ссылается на файл `CayleyMap.v`, которого в `src` нет
  (есть `geometry/CayleySO3.v`).
- `stdlib/RationalRotationGroup.v`: шапка говорит «form a GROUP», «countable, dense», «each rational t
  parametrizes one»; ассоциативности, плотности и рационального $t$ в файле нет. Комментарий к `cayley_on_circle`
  — «the dense Cayley chart». Итоговая `rotation_group_synthesis` — конъюнкция четырёх утверждений файла.
- `stdlib/CircleRotation.v`: шапка — «the orbit closes iff α is rational»; орбиты и равносильности в
  утверждениях нет. Комментарий к `rational_rotations_return` — «★ The general pattern», утверждение — три
  числовых равенства. `sqrt2_rotation_role_limit` дословно повторяет `sqrt2_not_in_Q`.
- `stdlib/CrystallographicRestriction.v`: заголовок шапки — «SO(3,ℚ): a finite-order rational rotation has order
  ∈ {1,2,3,4,6}», комментарий к `no_rational_order5` — «No rational rotation has order 5»; утверждения — о
  последовательности $\tau$.
- `stdlib/NivenRationalCosine.v`: шапка — «only the four Z₄ points {±1,±i} have it» — теоремы об этом в файле
  нет.
- `stdlib/NivenGeneral.v`: шапка — «Niven's theorem, FULL: cos(rπ)∈ℚ ⟹ cos∈{0,±½,±1}»; утверждения — о
  целочисленной последовательности.
- `foundation/TwoSU2OneQuaternion.v` (не назван главой; замечен из-за одноимённой `double_cover`): «след» и
  «определитель матрицы $2\times2$» объявлены числами (`M_trace q := 2 * qw q`, `M_det q := qnorm q`, `:108–109`),
  матрицы в файле нет; лемма `M_det_is_norm` (`:113`) повторяет определение.
- `foundation/GeneralHermitianCayley.v` (не назван главой; замечен при поиске слова «dense»): лемма
  `cayley_dense_in_UN` (`:239`) по имени и комментарию говорит о плотности в $U(N)$, а утверждает равенство
  $N(N+1)/2+N(N-1)/2=N^2$ натуральных чисел.
- К правилам сборки. В пробном файле цели из девяти равенств `==` (матрицы $3\times3$) расщеплялись явной
  цепочкой `split; [ | split; [ | … ] ]`, а не `repeat split` (см. замечание в заметках главы XI.4): весь
  `Check.v` собирается за 10 секунд. Ещё одно наблюдение для раздела «Rocq 9.0.1 Quirks»: запись
  `rewrite !L1, !L2` для двух взаимно порождающих переписываний (здесь — леммы о первой и второй координате
  произведения пар) оставляет непереписанные вхождения, и `ring` затем отвечает «not a valid ring equation»;
  надёжнее `repeat (rewrite L1 || rewrite L2)`.
