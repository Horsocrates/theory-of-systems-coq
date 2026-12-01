# Глава XI.4 «Группы симметрии над Q; норменные формы; конечные поля» — заметки к ведомости (23–24.11.2026)

Ведомость: `part11-ch04.json` — 60 ручных записей, автоматических нет; `merge --dry` проходит без замечаний,
список «без сверки» пуст. Вердикты: ok — 54, mismatch-statement — 6. Расхождений цены, имён без объявления и
неверных чисел нет.

Шесть записей с расхождением относятся к четырём местам: расхождение 1 (сноска 9, «этаж 2 есть SO(2,ℚ)») —
1 запись; расхождение 2 (сноска 9, «вентиль»: матрица не названа, разрешимость относится к другому свойству) —
2 записи; расхождение 3 (стр. 76–77, замкнутость единичных в размерности 1) — 1 запись; расхождение 4
(стр. 97–100, «за делитель $p-1$ шагов») — 2 записи.

Глава называет шесть файлов: `stdlib/RationalQuaternions.v` (132 строки, 5 `Qed`), `stdlib/HurwitzTower.v`
(146, 6), `foundation/NormFormTowerBridge.v` (125, 5), `foundation/GapPythagoreanBoundary.v` (188, 11),
`algebra/FiniteFieldFp.v` (77, 6), `stdlib/CliffordField.v` (191, 7). Все шесть прочитаны целиком. Целиком
прочитаны также файлы, которых глава не называет, но в которых лежит относящееся к её словам:
`geometry/QuaternionRotation.v` (176, 24), `numbertheory/EulerFermat.v` (268, 14),
`stdlib/RationalRotationGroup.v` (144, 7). По определениям и названным теоремам — 
`foundation/DiscriminantCompleteEigenvalue.v`, `foundation/H1ConstructivityDecidable.v`,
`stdlib/GoldenFibonacci.v`, `stdlib/CrystallographicRestriction.v`, `stdlib/CliffordCeiling.v`,
`stdlib/EisensteinMUB.v`, `process/ProcessGaussianQ.v`, `numbertheory/ChineseRemainder.v`,
`numbertheory/EulerTheorem.v`.

Что снято с компилятора:

- `Print Assumptions` всех 193 объявлений одиннадцати файлов (шесть названных главой и
  `QuaternionRotation.v`, `EulerFermat.v`, `RationalRotationGroup.v`, `CliffordCeiling.v`, `EisensteinMUB.v`) —
  `PA.v`, `PA.out`: все «Closed under the global context». Строк `Axiom`, `Parameter`, `Hypothesis`, `Admitted`
  в этих файлах нет; библиотека `Reals` не подключается;
- отдельно — `mod_inverse_exists`, `euler_theorem`, `decide_elementZ`, `decide_rational_eigenvalue_Z`,
  `no_rational_golden` (оба одноимённых объявления), `pm1`: «Closed under the global context»;
- исходники четырнадцати файлов в репозитории и в собранной копии совпадают (`diff`).

Блоков кода в главе нет (инструмент: «БЛОКИ КОДА: объявлений 0»). Имён без объявления нет (22 имени, все найдены).

Пробные файлы лежат в `C:/Users/abary/tos-audit-build/_part11/ch04/`:

- `status.txt` — вывод `tom-status.cjs chapter 11/04`;
- `PA.v`, `PA.out` — см. выше;
- `Check.v`, `Check.out` — пробные доказательства, разделы 1–7 по местам главы. Собирается за 35 секунд:
  70 `Qed`; все 31 утверждение, для которых снят `Print Assumptions`, — «Closed under the global context».
  В файле нет `Axiom`, `Parameter`, `Admitted`, библиотеки `Reals`, функциональной экстенсиональности.

В `src` и в собранной копии ничего не менялось; база связей не менялась (`merge` запускался только с `--dry`).

## Что проверить не удалось

- Отсылки к Главам 11.1, 11.3 и 11.5 по содержанию не сверялись — это предмет их ведомостей. Об анонсе Главы
  11.5 (стр. 157–161: «настоящее соответствие Галуа», «неразрешимость квинтики через настоящий движок
  производного ряда») проверено только, что файлы `algebra/GaloisQ23.v` и `algebra/QuinticUnsolvable.v` есть;
  шапка второго сама говорит, что машинно проверены порождение $S_5$ транспозицией и пятициклом и арифметика
  многочлена, а связь с радикалами приводится ссылкой. Оценка этих слов — в ведомости Главы 11.5.
- Теорема Гурвица (исключительность размерностей $1,2,4,8$) в формализации отсутствует, и глава это говорит.
  Доказать её или хотя бы отсутствие тождества трёх квадратов в пробном файле не пробовалось.
- Совпадает ли умножение, стоящее в `eight_square`, с какой-либо стандартной таблицей умножения октонионов,
  по таблице не сверялось. Проверены свойства этого умножения (раздел 6 пробного файла): двусторонняя единица,
  мультипликативность нормы, обратный через сопряжение, альтернативность, тождество Муфанг, неассоциативность.
  Что такими свойствами алгебра октонионов определяется однозначно, — классический факт, в формализации его нет.
- Слова шапки `GapPythagoreanBoundary.v` о том, что матрицы взяты «дословно из физических файлов» (графен, БКШ),
  с этими файлами не сверялись: страница на них не ссылается.
- Цикличность $\FF_p^{\times}$ при всяком простом $p$ не доказывалась (страница называет её рамкой); в пробном
  файле она проверена для $p=5$ и $p=7$.
- В пробном файле доказано, что рационального кватерниона с поворотом порядка 5 нет. Полный перечень порядков,
  достижимых рациональными кватернионами, не строился.
- Предложенные добавления проверены как пробный файл поверх собранных модулей (`Check.v`); как файлы `src` с
  записью в `_CoqProject` они не собирались.
- Английская страница и LaTeX-исходник главы не смотрелись.

Всё остальное проверено по исходнику и компилятору.

## Что стоит за разделами главы (сводка)

| раздел главы | что в `.v` доказано в общем виде | что стоит одним вычислением или примером | чего в названных главой файлах нет |
|---|---|---|---|
| корни из единицы | — (в главе не названо) | $i^2=-1$ на парах рациональных (`CliffordField.v`) | $i^4=1$ (есть в `CliffordCeiling.v`), $\omega^3=1$ (есть в `EisensteinMUB.v`), законов поля |
| кватернионы | тождество четырёх квадратов; замкнутость единичных | норма $(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$ равна 1 | порядка 3 как свойства поворота (частично есть в `QuaternionRotation.v`); шага «порядок 5 вынуждает $x^2=x+1$»; законов группы (есть в `QuaternionRotation.v`) |
| башня $1,2,4,8$ | четыре тождества для всех рациональных; замкнутость в размерностях 2, 4, 8 | тройка $3{:}4{:}5$ | замкнутости в размерности 1; неассоциативности и тождества Муфанг; исключительности |
| «мост» и «вентиль» (сноска 9) | замкнутость единичных пар; собственное значение матрицы $\begin{pmatrix}\varepsilon&\delta\\ \delta&-\varepsilon\end{pmatrix}$ рационально $\Leftrightarrow$ $\varepsilon^2+\delta^2$ — квадрат | тройка $3{:}4{:}5$ ($\varepsilon=4$, $\delta=3$) | группы $\mathrm{SO}(2,ℚ)$ как объекта; окружности в утверждениях о матрице; связи разрешимости с собственным значением |
| конечные поля | операции `fp_add`, `fp_mul` при всяком $p$ (определения) | обратимость ненулевых и $a^{p-1}\equiv1$ для $p=5,7$ (перебор) | понятия порядка элемента; законов поля; всякого простого $p$ (малая теорема Ферма и обратный по модулю есть в `numbertheory/`) |

## Расхождение 1. «Этаж размерности 2 *есть* $\mathrm{SO}(2,ℚ)$»: теорема утверждает замкнутость и повторяет лемму другого файла (сноска 9, стр. 177)

**Было:**

> Мост к группам вращений: `foundation/NormFormTowerBridge.v` (5 Qed, 0 аксиом) — этаж размерности 2 норменной
> башни *есть* рациональная окружность $\mathrm{SO}(2,ℚ)$ (`n2_rung_is_SO2Q_closure`), с конкретной тройкой
> $3{:}4{:}5$ ($(\tfrac35)^2+(\tfrac45)^2=1$, `unit_345_n2`) и замкнутостью единичных кватернионов этажа 4
> (`unit_quaternion_closed`).

**Проверка.** `src/foundation/NormFormTowerBridge.v:60`:

```coq
Theorem n2_rung_is_SO2Q_closure : forall x1 y1 x2 y2 : Q,
  x1*x1 + y1*y1 == 1 -> x2*x2 + y2*y2 == 1 ->
  (x1*x2 - y1*y2)*(x1*x2 - y1*y2) + (x1*y2 + y1*x2)*(x1*y2 + y1*x2) == 1.
Proof.
  intros x1 y1 x2 y2 H1 H2.
  rewrite (two_square x1 y1 x2 y2), H1, H2. ring.
Qed.
```

`Print Assumptions n2_rung_is_SO2Q_closure`: Closed under the global context. Число «5 Qed» и цена «0 аксиом»
названы верно.

Утверждение говорит одно: произведение двух единичных пар снова единично. То же утверждение, слово в слово,
стоит в `src/stdlib/RationalRotationGroup.v:64` (`rotation_compose_closed`): в пробном файле лемма
`bridge_statement_is_rotation_compose_closed` с утверждением «моста» доказывается одной командой
`exact rotation_compose_closed`. Сам исходник это отмечает в комментарии (`:56–59`: «This is exactly
RationalRotationGroup.rotation_compose_closed, here derived from the Hurwitz rung»).

Файл подключает `stdlib.RationalRotationGroup` (`:48`), но ни одно его объявление (`rcompose`,
`rotation_compose_closed`, `rotation_identity`, `rotation_inverse`) в доказательствах и утверждениях файла не
используется: имена встречаются только в комментариях (поиск). Группы $\mathrm{SO}(2,ℚ)$ как объекта в
формализации нет — ни в этом файле, ни в `RationalRotationGroup.v`; там рациональный поворот есть пара $(x,y)$
с $x^2+y^2=1$, а матриц нет. Итоговая теорема файла `norm_form_tower_bridge` (`:110`) — конъюнкция четырёх
утверждений: двух замкнутостей и двух вычисленных равенств.

Слово страницы «есть» при этом верно по устройству определений: единичные элементы этажа 2 — это в точности
пары с $x^2+y^2=1$, а умножение этажа — та же формула, что `rcompose`. Но это совпадение формул, а не
утверждение теоремы.

**В чём расхождение.** Названная теорема доказывает замкнутость единичных пар относительно умножения и повторяет
уже доказанную лемму; отождествления этажа 2 с группой поворотов в ней нет.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом и без изменения существующих файлов: объявить
$\mathrm{SO}(2,ℚ)$ как матрицы $2\times2$ с ортонормированными столбцами и определителем 1 и доказать, что это в
точности матрицы умножения на единичные элементы этажа 2, а умножение этажа есть умножение матриц. Набросок
проверен (`Check.v`, раздел 4; оба утверждения — Closed under the global context). Предлагается новый файл,
например `src/foundation/NormFormRung2SO2.v`:

```coq
(* SO(2,Q) как матрицы [[a b][c d]]: столбцы ортонормированы, определитель 1 *)
Definition is_SO2Q (a b c d : Q) : Prop :=
  a*a + c*c == 1 /\ b*b + d*d == 1 /\ a*b + c*d == 0 /\ a*d - b*c == 1.

(* матрица лежит в SO(2,Q) <-> она есть матрица умножения на единичный
   элемент (x,y) этажа 2: [[x, -y],[y, x]], x^2 + y^2 = 1 *)
Theorem SO2Q_iff_unit_of_rung2 : forall a b c d : Q,
  is_SO2Q a b c d <-> (a*a + c*c == 1 /\ d == a /\ b == - c).
Proof.
  intros a b c d. unfold is_SO2Q. split.
  - intros [H1 [H2 [H3 H4]]].
    assert (Ed : a - d == d * ((a*a + c*c) - 1) - a * ((a*d - b*c) - 1) - c * (a*b + c*d)) by ring.
    rewrite H1, H3, H4 in Ed.
    assert (Eb : b + c == a * (a*b + c*d) - c * ((a*d - b*c) - 1) - b * ((a*a + c*c) - 1))
      by ring.
    rewrite H1, H3, H4 in Eb.
    split; [ exact H1 | ]. split.
    + assert (Z1 : d * (1 - 1) - a * (1 - 1) - c * 0 == 0) by ring. lra.
    + assert (Z2 : a * 0 - c * (1 - 1) - b * (1 - 1) == 0) by ring. lra.
  - intros [H1 [Hd Hb]]. rewrite Hd, Hb.
    split; [ exact H1 | ].
    split; [ assert (E : - c * - c + a * a == a*a + c*c) by ring; rewrite E; exact H1 | ].
    split; [ ring | ].
    assert (E : a * a - - c * c == a*a + c*c) by ring. rewrite E. exact H1.
Qed.

(* произведение этажа 2 (rcompose) есть произведение матриц поворота:
   [[x1,-y1],[y1,x1]] * [[x2,-y2],[y2,x2]] = [[fst p, - snd p],[snd p, fst p]] *)
Theorem rung2_product_is_matrix_product : forall x1 y1 x2 y2 : Q,
  x1 * x2 + (- y1) * y2 == fst (rcompose (x1, y1) (x2, y2)) /\
  x1 * (- y2) + (- y1) * x2 == - snd (rcompose (x1, y1) (x2, y2)) /\
  y1 * x2 + x1 * y2 == snd (rcompose (x1, y1) (x2, y2)) /\
  y1 * (- y2) + x1 * x2 == fst (rcompose (x1, y1) (x2, y2)).
Proof.
  intros. unfold rcompose; cbn [fst snd].
  split; [ | split; [ | split ] ]; ring.
Qed.
```

После такого добавления слова страницы верны; достаточно назвать рядом с `n2_rung_is_SO2Q_closure` имя
`SO2Q_iff_unit_of_rung2`. Число «5 Qed» относится к прежнему файлу и не меняется.

**(б) Поправить слова** (если формализацию не дополнять) — см. общий текст сноски 9 в конце расхождения 2.

## Расхождение 2. «Вентиль попадания на окружность»: матрица не названа, окружности в утверждениях нет, а разрешимость относится к другому свойству (сноска 9, стр. 177)

**Было:**

> Алгебраический *вентиль* попадания на эту окружность — `foundation/GapPythagoreanBoundary.v` (11 Qed,
> 0 аксиом): рациональность собственного значения $\Leftrightarrow$ пифагорейство $\Leftrightarrow$ дискриминант
> есть полный квадрат (`gap_element_iff_pythagorean`, `gap_element_iff_disc_square`), разрешимо над $ℤ$
> (`gap_element_decidable_Z`); та же тройка $3{:}4{:}5$ (`bcs_345_element`). Машинно проверено, 0 аксиом.

**Проверка.** `src/foundation/GapPythagoreanBoundary.v`:

```coq
Definition gap_tr     (eps del : Q) : Q := eps + (- eps).                      (* :66 *)
Definition gap_det    (eps del : Q) : Q := eps * (- eps) - del * del.          (* :67 *)
Definition gap_normsq (eps del : Q) : Q := eps * eps + del * del.              (* :68 *)

Theorem gap_element_iff_pythagorean : forall eps del,                          (* :98 *)
  has_rat_eig (gap_tr eps del) (gap_det eps del)
  <-> (exists g, g * g == gap_normsq eps del).

Corollary gap_element_iff_disc_square : forall eps del,                        (* :109 *)
  has_rat_eig (gap_tr eps del) (gap_det eps del)
  <-> disc_is_square_Q (gap_tr eps del) (gap_det eps del).

Definition gap_disc_Z (eps del : Z) : Z := (4 * (eps * eps + del * del))%Z.    (* :119 *)

Corollary gap_element_decidable_Z : forall eps del : Z,                        (* :123 *)
  { ElementZ (gap_disc_Z eps del) } + { ~ ElementZ (gap_disc_Z eps del) }.
Proof. intros eps del. exact (decide_elementZ (gap_disc_Z eps del)). Qed.
```

Здесь `has_rat_eig t e := exists x : Q, x * x - t * x + e == 0`
(`foundation/DiscriminantCompleteEigenvalue.v:46–47`), `ElementZ D := exists r : Q, r * r == inject_Z D`
(`foundation/H1ConstructivityDecidable.v:55`). `Print Assumptions` всех четырёх: Closed under the global
context. Число «11 Qed» и цена «0 аксиом» названы верно.

Три наблюдения.

1. Теоремы говорят о бесследовой симметричной матрице $\begin{pmatrix}\varepsilon&\delta\\ \delta&-\varepsilon\end{pmatrix}$,
   заданной следом и определителем; «пифагорейство» в утверждении — «$\varepsilon^2+\delta^2$ есть квадрат
   рационального числа». Страница не называет ни матрицы, ни того, что значит «пифагорейство».
2. Окружность $x^2+y^2=1$, на которую «попадают», в утверждениях файла не встречается; о ней говорят только
   комментарии.
3. `gap_element_decidable_Z` есть лемма `decide_elementZ`, применённая к числу $4(\varepsilon^2+\delta^2)$:
   разрешимо, является ли это целое число квадратом рационального. Число `gap_disc_Z` объявлено отдельно и с
   матрицей никакой теоремой не связано: что его «элементность» равносильна рациональности собственного
   значения, сказано в комментарии (`:121–122`), но не доказано. В соседнем файле общая разрешимость записана
   как раз о собственном значении (`decide_rational_eigenvalue_Z`, `DiscriminantCompleteEigenvalue.v:90`), но к
   матрице из этого файла она не применена.

Утверждения верны; недостаёт двух связок, обе доказываются.

**В чём расхождение.** Страница говорит о «собственном значении», не называя матрицы, и о «попадании на
окружность», которой в теоремах нет; а названное следствие о разрешимости говорит о свойстве отдельно
объявленного числа, связь которого с собственным значением в файле не доказана.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом; добавления — в тот же новый файл, что в
расхождении 1, или в отдельный. Набросок проверен (`Check.v`, раздел 5; все четыре утверждения — Closed under
the global context):

```coq
Lemma gap_disc_Z_bridge : forall eps del : Z,
  discQ (gap_tr (inject_Z eps) (inject_Z del)) (gap_det (inject_Z eps) (inject_Z del))
  == inject_Z (gap_disc_Z eps del).
Proof.
  intros eps del. rewrite gap_disc_value. unfold gap_normsq, gap_disc_Z.
  rewrite inject_Z_mult, inject_Z_plus, !inject_Z_mult. reflexivity.
Qed.

(* для целых (eps, del): рациональное собственное значение есть <-> ElementZ (4(eps^2+del^2)) *)
Theorem gap_eig_iff_elementZ : forall eps del : Z,
  has_rat_eig (gap_tr (inject_Z eps) (inject_Z del)) (gap_det (inject_Z eps) (inject_Z del))
  <-> ElementZ (gap_disc_Z eps del).
Proof.
  intros eps del. rewrite rational_eigenvalue_iff_disc_square.
  unfold disc_is_square_Q, ElementZ. split.
  - intros [s Hs]. exists s. rewrite Hs. apply gap_disc_Z_bridge.
  - intros [r Hr]. exists r. rewrite Hr. symmetry. apply gap_disc_Z_bridge.
Qed.

(* разрешимость самого вопроса о собственном значении *)
Corollary gap_eig_decidable_Z : forall eps del : Z,
  { has_rat_eig (gap_tr (inject_Z eps) (inject_Z del)) (gap_det (inject_Z eps) (inject_Z del)) }
  + { ~ has_rat_eig (gap_tr (inject_Z eps) (inject_Z del)) (gap_det (inject_Z eps) (inject_Z del)) }.
Proof.
  intros eps del. destruct (gap_element_decidable_Z eps del) as [HE | HN].
  - left. apply (proj2 (gap_eig_iff_elementZ eps del)). exact HE.
  - right. intro Heig. apply HN. apply (proj1 (gap_eig_iff_elementZ eps del)). exact Heig.
Qed.

(* «вентиль попадания на окружность» буквально: при (eps, del) <> (0, 0) рациональное
   собственное значение есть <-> направление (eps, del) нормируется в рациональную
   точку окружности x^2 + y^2 = 1 *)
Theorem gap_eig_iff_rational_circle_point : forall eps del : Q,
  ~ (eps == 0 /\ del == 0) ->
  (has_rat_eig (gap_tr eps del) (gap_det eps del)
   <-> exists g : Q, ~ g == 0 /\ (eps / g) * (eps / g) + (del / g) * (del / g) == 1).
```

Доказательство последней теоремы — в `Check.v` (строки 368–391): в одну сторону берётся $g$ с
$g^2=\varepsilon^2+\delta^2$, оно ненулевое, так как сумма квадратов положительна; в другую — равенство
умножается на $g^2$. После такого добавления слова «вентиль попадания на эту окружность» и «разрешимо над $ℤ$»
получают опору; на странице остаётся назвать матрицу.

**(б) Поправить слова** (сноска 9 целиком, с учётом расхождения 1; если формализацию не дополнять):

> Мост к группам вращений: `foundation/NormFormTowerBridge.v` (5 Qed, 0 аксиом) — единичные элементы этажа
> размерности 2 норменной башни суть точки рациональной окружности $x^2+y^2=1$, то есть
> $\mathrm{SO}(2,ℚ)$, и из тождества двух квадратов выведен закон её замыкания (`n2_rung_is_SO2Q_closure`; то же
> утверждение, что `rotation_compose_closed` в `stdlib/RationalRotationGroup.v`), с конкретной тройкой
> $3{:}4{:}5$ ($(\tfrac35)^2+(\tfrac45)^2=1$, `unit_345_n2`) и замкнутостью единичных кватернионов этажа 4
> (`unit_quaternion_closed`). Алгебраический *вентиль* попадания на эту окружность —
> `foundation/GapPythagoreanBoundary.v` (11 Qed, 0 аксиом): для бесследовой симметричной матрицы
> $\begin{pmatrix}\varepsilon&\delta\\ \delta&-\varepsilon\end{pmatrix}$ рациональность собственного значения
> $\Leftrightarrow$ пифагорейство ($\varepsilon^2+\delta^2$ есть квадрат рационального числа) $\Leftrightarrow$
> дискриминант есть полный квадрат (`gap_element_iff_pythagorean`, `gap_element_iff_disc_square`); для целых
> $\varepsilon,\delta$ разрешимо, является ли дискриминант $4(\varepsilon^2+\delta^2)$ квадратом рационального
> числа (`gap_element_decidable_Z`); та же тройка $3{:}4{:}5$ (`bcs_345_element`). Машинно проверено, 0 аксиом.

Если добавления пункта (а) внесены, вместо слов «разрешимо, является ли дискриминант … квадратом» можно
оставить авторское «разрешимо над $ℤ$» с именем `gap_eig_decidable_Z`, а после слов «попадания на эту
окружность» назвать `gap_eig_iff_rational_circle_point`.

## Расхождение 3. «Замкнутость единичных в $1,2,4,8$»: для размерности 1 объявления нет (стр. 76–77)

**Было:**

> Честная оговорка о ярусах формализации. Репозиторий доказывает, что башня *существует* — четыре тождества и
> замкнутость единичных в $1,2,4,8$.

**Проверка.** Замкнутость единичных записана теоремами:

- размерность 8 — `unit_octonion_closed` (`stdlib/HurwitzTower.v:98`);
- размерность 4 — `unit_quaternion_closed` (`stdlib/RationalQuaternions.v:76`; одноимённая —
  `foundation/NormFormTowerBridge.v:74`);
- размерность 2 — `n2_rung_is_SO2Q_closure` (`foundation/NormFormTowerBridge.v:60`) и `rotation_compose_closed`
  (`stdlib/RationalRotationGroup.v:64`); в `HurwitzTower.v` её нет;
- размерность 1 — объявления нет. Поиск по `src` утверждений вида «$a^2=1$, $b^2=1$ влечёт $(ab)^2=1$» ничего не
  дал; ближайшее — `pm1` (`stdlib/BellTsirelson.v:59`: `x * x == 1 -> x == 1 \/ x == -(1)`), оно о другом.

Сводная теорема `hurwitz_tower_synthesis` (`HurwitzTower.v:132`) содержит три тождества — для $n=1,2,4$; восьмого
в ней нет.

**В чём расхождение.** Страница называет доказанной замкнутость во всех четырёх размерностях; для размерности 1
такой теоремы в формализации нет, хотя она следует из `one_square` одной строкой.

**(а) Довести формализацию до слов главы.** Возможно; проверено (`Check.v`, раздел 4, Closed under the global
context):

```coq
Lemma unit_one_closed : forall a b : Q, a*a == 1 -> b*b == 1 -> (a*b)*(a*b) == 1.
Proof. intros a b Ha Hb. rewrite (one_square a b), Ha, Hb. ring. Qed.
```

Лемму естественно поместить в тот же новый файл, что и добавления расхождения 1. После этого слова страницы
верны без правки.

**(б) Поправить слова.**

> Честная оговорка о ярусах формализации. Репозиторий доказывает, что башня *существует* — четыре тождества и
> замкнутость единичных в размерностях $2,4,8$ (в размерности $1$ она следует из тождества сразу).

## Расхождение 4. «Возвращается к единице за делитель $p-1$ шагов»: доказан возврат за $p-1$ шагов; порядка элемента в формализации нет (стр. 97–100)

**Было:**

> Классически она циклическая порядка $p-1$; формальный же слой доказывает более скромный, но достаточный факт:
> каждый ненулевой элемент возвращается к единице за делитель $p-1$ шагов — это *малая теорема Ферма*. Для
> $p=5$ это $a^4\equiv1$, для $p=7$ — $a^6\equiv1$.[^12]

**Проверка.** `src/algebra/FiniteFieldFp.v`:

```coq
Theorem fermat5 : forall a, 1 <= a <= 4 -> (a ^ 4) mod 5 = 1.     (* :53 *)
Theorem fermat7 : forall a, 1 <= a <= 6 -> (a ^ 6) mod 7 = 1.     (* :59 *)
```

`Print Assumptions`: Closed under the global context. Обе теоремы доказаны перебором вычетов и говорят одно:
показатель $p-1$ возвращает элемент к единице. О наименьшем таком показателе (порядке элемента) и о его
делимости в файле ничего нет; понятие порядка в `src` не объявлено (поиск по именам с `order`, `ord`,
`primitive_root` среди объявлений о вычетах ничего не дал). Сноска 12 подаёт делимость как вывод («Так каждый
ненулевой элемент — конечного порядка, делящего $p-1$») — вывод верен, но сделан на странице, а не в
формализации.

Вне файлов главы малая теорема Ферма доказана для всякого простого $p$:
`fermat_little : forall p a, is_prime p -> ~ divides p a -> (a ^ (p - 1)) mod p = 1`
(`src/numbertheory/EulerFermat.v:174`, Closed under the global context). Страница о ней не знает.

**В чём расхождение.** Страница говорит, что формальный слой доказывает возврат к единице «за делитель $p-1$
шагов»; доказан возврат ровно за $p-1$ шагов, а утверждения о порядке и его делимости в формализации нет.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом, и сразу для всякого простого $p$ — из уже
доказанной `fermat_little`. Набросок проверен (`Check.v`, разделы 7.2 и 7.5; все утверждения — Closed under the
global context). Предлагается новый файл, например `src/algebra/FiniteFieldOrder.v`:

```coq
(* k — порядок a по модулю p: наименьший положительный показатель с a^k = 1 *)
Definition is_order (p a k : nat) : Prop :=
  1 <= k /\ (a ^ k) mod p = 1 /\ forall j, 1 <= j < k -> (a ^ j) mod p <> 1.

Theorem F5_orders_divide : forall a, 1 <= a <= 4 -> exists k, is_order 5 a k /\ Nat.divide k 4.
Theorem F7_orders_divide : forall a, 1 <= a <= 6 -> exists k, is_order 7 a k /\ Nat.divide k 6.

Lemma pow_mul_mod_one : forall p a k, 2 <= p -> (a ^ k) mod p = 1 ->
  forall q, (a ^ (k * q)) mod p = 1.
Proof.
  intros p a k Hp Hk q. induction q as [ | q IH ].
  - rewrite Nat.mul_0_r. simpl. apply Nat.mod_small. lia.
  - replace (k * S q) with (k + k * q) by lia.
    rewrite Nat.pow_add_r. rewrite Nat.Div0.mul_mod. rewrite Hk, IH.
    simpl. apply Nat.mod_small. lia.
Qed.

(* порядок делит p-1 — для всякого простого p *)
Theorem order_divides_p_minus_1 : forall p a k,
  is_prime p -> ~ divides p a -> is_order p a k -> Nat.divide k (p - 1).
Proof.
  intros p a k Hp Hpa [Hk1 [Hk Hmin]].
  assert (Hp2 : 2 <= p) by (destruct Hp; lia).
  pose proof (fermat_little p a Hp Hpa) as HF.
  pose proof (Nat.div_mod_eq (p - 1) k) as Hdm.
  set (q := (p - 1) / k) in *. set (r := (p - 1) mod k) in *.
  assert (Hr : r < k) by (unfold r; apply Nat.mod_upper_bound; lia).
  rewrite Hdm in HF. rewrite Nat.pow_add_r in HF.
  rewrite Nat.Div0.mul_mod in HF.
  rewrite (pow_mul_mod_one p a k Hp2 Hk q) in HF.
  rewrite Nat.mul_1_l in HF. rewrite Nat.Div0.mod_mod in HF.
  destruct r as [ | r' ] eqn:Er.
  - exists q. lia.
  - exfalso. apply (Hmin (S r')); [ lia | exact HF ].
Qed.

(* у всякого ненулевого вычета по простому модулю порядок есть, и он делит p-1 *)
Corollary residue_order_divides : forall p a,
  is_prime p -> 1 <= a <= p - 1 ->
  exists k, is_order p a k /\ Nat.divide k (p - 1).
```

Порядки вычислены: в $\FF_5$ — 1, 4, 4, 2 для $a=1,2,3,4$; в $\FF_7$ — 1, 3, 6, 3, 6, 2 для $a=1,\dots,6$.
Существование порядка в общем случае получено поиском наименьшего свидетеля среди показателей $1,\dots,p-1$
(лемма `least_pos_witness`, `Check.v`, строки 731–747); полные доказательства — там же. После такого добавления
слова страницы верны без правки; в сноску 12 достаточно добавить имена `F5_orders_divide`, `F7_orders_divide`,
`residue_order_divides`.

**(б) Поправить слова** (если формализацию не дополнять).

Стр. 97–100:

> Классически она циклическая порядка $p-1$; формальный же слой доказывает более скромный, но достаточный факт:
> каждый ненулевой элемент возвращается к единице за $p-1$ шагов — это *малая теорема Ферма*; отсюда его
> порядок делит $p-1$. Для $p=5$ это $a^4\equiv1$, для $p=7$ — $a^6\equiv1$.[^12]

Сноска 12 (конец):

> … в `FiniteFieldFp.v`; для всякого простого $p$ — `fermat_little` (`numbertheory/EulerFermat.v`). Так каждый
> ненулевой элемент — конечного порядка, делящего $p-1$ (вывод из теоремы; отдельной теоремой о порядке он не
> записан).

## Сомнительные места (расхождением не являются)

1. **Стр. 15–16 против стр. 71–73.** Во вступлении сказано: «элементы единичной нормы образуют группу — но лишь
   в размерностях $1,2,4,8$»; ниже страница сама уточняет, что в размерности 8 это петля Муфанг, а не группа.
   Формализации это место не касается; две фразы страницы расходятся между собой.
2. **Сноска 1, «поле-носители строятся».** В названном `CliffordField.v` поле $ℚ[i]$ — это пары рациональных с
   одним умножением (`GQ`, `gmul`, `:136–141`), доказаны $i^2=-1$ (`gi_sq`) и $\sqrt2\notinℚ[i]$
   (`no_gaussian_sqrt2`); сложения и законов поля там нет. Равенство $i^4=1$ и точный порядок 4 доказаны в
   соседнем `stdlib/CliffordCeiling.v` (`gi_order4`, `:94`; `gi_not_invol`, `:98`); кольцевые законы $ℚ[i]$ — в
   `process/ProcessGaussianQ.v` (`qi_mul_comm`, `qi_mul_assoc`, `qi_distrib`, `qi_norm2_mul`); $\omega^3=1$,
   $\omega\ne1$ — в `stdlib/EisensteinMUB.v` (`omega_is_element`, `:67`). Страница говорит «напр.» и
   формализованными $i^4=1$, $\omega^3=1$ не называет, хотя могла бы — с этими именами.
3. **Стр. 42–43 и сноска 2, поворот порядка 3.** Сноска честно говорит, что названная теорема даёт только
   единичную норму. При этом само чтение частично формализовано в файле, которого глава не называет:
   `geometry/QuaternionRotation.v` — `qhalf_cube` (`:166`, $q^3=-1$), `rotation_order3` (`:171`, три сопряжения
   возвращают вектор $(1,0,0)$), `double_cover` (`:151`). В пробном файле (раздел 1) доказано полное
   утверждение: сопряжение кватернионом $(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$ переставляет координаты
   циклически, $(w,x,y,z)\mapsto(w,z,x,y)$ (`qhalf_action_formula`), три поворота возвращают всякий вектор, а
   один — нет (`qhalf_rotation_has_order_3`). Сам кватернион как элемент имеет порядок 6: $q^3=-1$, $q^6=1$.
4. **Стр. 43–45 и сноска 3, «порядок 5 … вынуждает золотую величину».** Теорема `order5_rotation_role_limit`
   утверждает только отсутствие рационального корня $x^2=x+1$ и доказана ссылкой на `no_rational_golden`; о
   кватернионах в ней ничего нет. Шага «порядок 5 вынуждает эту величину» для кватернионов в `src` нет (для
   следа плоского поворота он есть: `order5_forces_golden`, `stdlib/CrystallographicRestriction.v:89`). Сноска 3
   это оговаривает («здесь не строится»), поэтому запись — ok. Шаг доказывается (`Check.v`, раздел 2, Closed
   under the global context): векторная часть $q^5$ равна $(5a^4-10a^2n+n^2)\,v$, где $a$ — скалярная часть,
   $n=|v|^2$; отсюда

   ```coq
   Theorem order5_quaternion_forces_golden : forall q : H,
     hx (Hpow5 q) == 0 -> hy (Hpow5 q) == 0 -> hz (Hpow5 q) == 0 ->
     ~ (hx q == 0 /\ hy q == 0 /\ hz q == 0) ->
     exists g : Q, g * g == g + 1.

   Theorem no_rational_quaternion_of_order5 : forall q : H,
     hx (Hpow5 q) == 0 -> hy (Hpow5 q) == 0 -> hz (Hpow5 q) == 0 ->
     hx q == 0 /\ hy q == 0 /\ hz q == 0.

   Theorem rational_quaternion_pow5_one : forall q : H, Heq (Hpow5 q) Hone -> Heq q Hone.
   ```

   то есть рациональный кватернион, пятая степень которого — скаляр, сам скаляр (его поворот тождествен), и
   элемента порядка 5 среди рациональных кватернионов нет. С таким добавлением слова страницы «он вынуждает
   золотую величину» получили бы теорему, а оговорка сноски 3 стала бы не нужна.
5. **Стр. 71, «образуют группу».** В названных главой файлах о кватернионах доказана только замкнутость
   единичных; сноска 8 так и говорит. Остальные законы есть в `geometry/QuaternionRotation.v`: ассоциативность
   (`Hmul_assoc`, `:96`), единица (`:99`, `:102`), $a\bar a=|a|^2$ (`Hmul_conj_eq_norm`, `:92`),
   мультипликативность нормы (`Hnorm2_mult`, `:82`). Одной теоремой это собрано в пробном файле
   (`unit_quaternions_form_group`, раздел 3: замкнутость, ассоциативность, единица, двусторонний обратный).
6. **Стр. 71–73 и сноска 8, «петля Муфанг».** Неассоциативность и тождество Муфанг в `src` теоремами не
   записаны: это комментарии `HurwitzTower.v` (`:10–11`, `:95–97`), и страница говорит «отмечает». Для
   умножения, стоящего в `eight_square`, оба факта доказаны в пробном файле (раздел 6, Closed under the global
   context): $(e_2e_3)e_5=e_8$, а $e_2(e_3e_5)=-e_8$ (`octonion_not_associative`); $z(x(zy))=((zx)z)y$
   (`O_moufang`); свод `unit_octonions_moufang_loop` — замкнутость, единица, обратный через сопряжение,
   тождество Муфанг и отсутствие ассоциативности на единичных элементах. Доказательство тождества Муфанг —
   тактика `ring` на восьми координатах, около 25 секунд.
7. **Стр. 68, «(октонионы)».** Умножения октонионов как объекта в `HurwitzTower.v` нет: есть восемь билинейных
   форм внутри утверждения `eight_square`. Что они задают умножение с единицей, альтернативное и
   неассоциативное, проверено в пробном файле (см. п. 6).
8. **Сноска 11, «для нуля обратного нет».** Теорема названа верно, но она о $p=7$; для $p=5$ такого объявления
   нет. В пробном файле: `zero_no_inverse_F5` и `zero_no_inverse_general` (для всякого $p\ge2$). Там же
   `inv5_in_range` (обратный лежит в $1..4$; для $p=7$ это `inv7_in_range` в самом файле).
9. **Стр. 100–101, «$\FF_p$ как поле теперь построено».** Построены операции по модулю и доказана обратимость
   ненулевых для $p=5,7$; законы поля не доказаны. Страница говорит это сама следующим абзацем (стр. 103–107),
   поэтому запись — ok.
10. **Стр. 103–107 и 138–141, «общее $\FF_p$ … не формализованы».** Для файлов главы это верно, но страница
    отстала от формализации в скромную сторону. В слое теории чисел доказаны: малая теорема Ферма для всякого
    простого (`fermat_little`, `numbertheory/EulerFermat.v:174`), существование обратного по модулю $m\ge2$ для
    взаимно простого числа (`mod_inverse_exists`, `numbertheory/ChineseRemainder.v:50`), теорема Эйлера
    (`euler_theorem`, `numbertheory/EulerTheorem.v:160`) — все без аксиом. Теоремы «$\FF_p$ — поле» и законов
    для `fp_add`, `fp_mul` в `src` нет. Они доказываются (`Check.v`, разделы 7.4 и 7.6, Closed under the global
    context): `Fp_has_inverses : forall p, is_prime p -> has_inverses p (fun a => (a ^ (p - 2)) mod p)` и свод
    `Fp_is_field` — для всякого простого $p$ вычеты с `fp_add`, `fp_mul` замкнуты, сложение и умножение
    коммутативны и ассоциативны, есть нуль, единица, противоположный, дистрибутивность, $0\ne1$, у всякого
    ненулевого есть ненулевой обратный $a^{p-2}\bmod p$, у нуля обратного нет. Общий обратный совпадает с
    таблицами страницы (`general_inverse_is_inv5`, `general_inverse_is_inv7`). Если это внести в `src`,
    оговорку стр. 103–107 можно заменить ссылкой на теорему; если не вносить — в оговорке стоит назвать
    `fermat_little`.
11. **Стр. 98, 110, 131, «цикличность — классическая рамка».** Для $p=5$ и $p=7$ цикличность проверяется
    вычислением (`Check.v`, раздел 7.3): всякий ненулевой вычет по модулю 5 есть степень двойки
    (`F5_units_cyclic`), по модулю 7 — степень тройки (`F7_units_cyclic`).
12. **Одноимённые объявления.** `unit_quaternion_closed` объявлена дважды (`stdlib/RationalQuaternions.v:76` —
    через `qnorm4`; `foundation/NormFormTowerBridge.v:74` — суммой квадратов, с другим порядком слагаемых в
    координатах); страница называет оба файла, каждый в своей сноске, путаницы нет. `no_rational_golden`
    объявлена дважды с разными утверждениями (`GoldenFibonacci.v:137` — $q^2=q+1$;
    `CrystallographicRestriction.v:105` — $x^2+x-1=0$); `gi_sq`, `GQ`, `gmul` — в `CliffordField.v` и в
    `CliffordCeiling.v`.
13. **Обозначение нормы.** На странице $\norm{z}=a^2+b^2$ — сумма квадратов, не корень из неё; так же устроена
    `qnorm4`. Расхождения нет.
14. **Стр. 157–161, анонс Главы 11.5.** См. раздел «Что проверить не удалось».

## Вне главы (к исходникам, не к странице)

- `algebra/FiniteFieldFp.v`: шапка называет «7 Qed», в файле шесть строк `Qed.`.
- `stdlib/HurwitzTower.v`: шапка и комментарий к итоговой теореме говорят «EXACTLY n = 1, 2, 4, 8», «ONLY
  these», «terminates at dimension 8» — утверждений об исключительности в файле нет. Комментарий к
  `hurwitz_tower_synthesis` (`:129–131`) называет $n=1,2,4,8$, а утверждение содержит три тождества ($n=1,2,4$).
- `stdlib/RationalQuaternions.v`: имена `order3_rational_quaternion` и `order5_rotation_role_limit` говорят о
  порядке поворота, утверждения — о норме одного кватерниона и об отсутствии рационального корня $x^2=x+1$;
  комментарий `:100–102` («So no rational quaternion realises it») в файле не доказан.
- `foundation/NormFormTowerBridge.v`: шапка говорит «LITERAL identification of each Hurwitz rung with the
  rational-rotation closure law»; подключённый `RationalRotationGroup.v` в доказательствах не используется;
  итоговая теорема — конъюнкция четырёх утверждений.
- `foundation/GapPythagoreanBoundary.v:121–122`: комментарий «ElementZ Δ ⟺ … ⟺ gap rational» теоремой не
  подкреплён (см. расхождение 2).
- `geometry/QuaternionRotation.v`: комментарий к `rotation_order3` говорит «the conjugation action has ORDER
  3», утверждение — о возврате одного вектора $(1,0,0)$ после трёх сопряжений.
- `numbertheory/EulerFermat.v`: шапка, строка «Status: the multiplicative group of residues mod p has order
  p-1» — утверждения о порядке группы в файле нет; доказано $a^{p-1}\equiv1$.
- К правилам сборки. Первая сборка пробного файла была остановлена вручную: процесс компилятора занял около
  22 ГБ памяти. Причина — `repeat split` на цели из нескольких равенств `==` с большими термами (четыре–шесть
  вложенных произведений кватернионов): после разбора конъюнкции `split` применяется к самому равенству `Qeq` и
  пытается свести обе его части. Замена на явное расщепление (`split; [ | split; [ | split ] ]`) снимает это:
  весь `Check.v` собирается за 35 секунд. В `src` тот же приём стоит на малых термах (`QuaternionRotation.v`)
  и там безвреден; для раздела «Rocq 9.0.1 Quirks» в `CLAUDE.md` это второй случай к уже записанному о
  `repeat split`.
