# Глава XI.2 «Алгебраическое число как роль-предел; минимальный многочлен» — заметки к ведомости (23.11.2026)

Ведомость: `part11-ch02.json` — 47 ручных записей + 8 автоматических (упоминания файлов); `merge --dry` проходит
без замечаний, список «без сверки» пуст. Вердикты ручных записей: ok — 41, mismatch-statement — 6 (с
автоматическими: ok — 49). Расхождений цены, имён без объявления и неверных чисел нет.

Шесть записей с расхождением относятся к двум местам: расхождение 1 («ярус» — стр. 172, 154 и первая половина
записи к стр. 109), расхождение 2 («квадратичная башня» — стр. 104, 105, 131 и вторая половина записи к стр. 109).

Глава называет десять файлов; все прочитаны (целиком — `algebra/FieldExtension.v`, `algebra/RationalRootTest.v`,
`stdlib/CubicRoleLimit.v`, `stdlib/GoldenFibonacci.v`, `stdlib/ContinuedFractions.v`, `stdlib/MetallicRatios.v`,
`stdlib/AngleTrisection.v`, `analysis/Sqrt2Irrational.v`; у `analysis/Sqrt3Irrational.v` и
`analysis/Sqrt5Irrational.v` — шапка, список объявлений, леммы о делимости, спуск и итоговые теоремы). Счёт `Qed`
по `grep -c 'Qed\.'`: 6, 19, 10, 20, 9, 6, 6, 14, 8, 8 (в порядке вывода `tom-status`); строк `Axiom`,
`Parameter`, `Admitted` в них нет. Все 23 имени главы найдены, каждое — «Closed under the global context».
Исходники в репозитории и в собранной копии совпадают (`diff -q`). Числа `Qed` и числа файлов страница не называет.

Пробные файлы лежат в `C:/Users/abary/tos-audit-build/_part11/ch02/`:

- `status.txt` — вывод `tom-status.cjs chapter 11/02`;
- `Check.v` — шесть разделов по местам главы: стадии процесса и иррациональность; отношения Фибоначчи и число
  Кассини; степень списка, неприводимость и ярус; общий тест на уровне рациональных чисел и четыре частных случая
  из него; ∛2 вне всякого $ℚ[\sqrt d]$; обе стороны числа в одном утверждении. Собирается; 46 `Qed`; 28 команд
  `Print Assumptions` — все «Closed under the global context»;
- `Tower.v` — квадратичная башня над $ℚ$ произвольной высоты: ни на одном этаже нет элемента с кубом 2; то же для
  всякого кубического уравнения с рациональными коэффициентами без рационального корня, в частности для трёх
  уравнений греческих задач. Собирается; 14 `Qed`; 9 команд `Print Assumptions` — все «Closed under the global
  context».

В пробных файлах нет `Axiom`, `Parameter`, `Admitted`, библиотеки `Reals`, функциональной экстенсиональности. В
`src` и в собранной копии ничего не менялось; база связей не менялась (`merge` запускался только с `--dry`).

## Что проверить не удалось

- Отсылки к главам 11.1, 11.3 и к Частям II–IV по содержанию не сверялись — это предмет их ведомостей. Сверены
  только адреса: Часть II — «Натуральные числа», Часть III — «От натуральных к рациональным», Часть IV —
  «Процессные действительные числа»; глава 11.1 — «Поле как роль-расширение; степень как ярус», глава 11.3 —
  «Конструктивность как достижимость степенью 2; греческие невозможности».
- Классические сведения, которых в формализации нет и которые страница формализованными не называет, не
  проверялись: что цепная дробь $[1;1,1,…]$ сходится медленнее всех; что $\pi$ и $e$ трансцендентны; что построение
  циркулем и линейкой не выводит из квадратичной башни; что $2\cos 20°$ и $2\cos(2\pi/7)$ суть корни уравнений
  $y^3-3y-1=0$ и $y^3+y^2-2y-1=0$ (в `AngleTrisection.v` это стоит в комментариях, тригонометрии в `src` для этого
  нет).
- Слова сноски 5 об истории («прежнего теста, который в репозитории был только для куба») проверены только по
  датам добавления файлов (`git log`): см. сомнительное место 7.
- В пробном файле `Tower.v` не доказано, что посылка этажа `not_square_ratio` равносильна словам «$d$ не есть
  квадрат» (для поля это так; в записи `Dom` обратного элемента нет), и не построен пример башни выше одного
  этажа; этаж $ℚ[\sqrt2]$ построен (`Qsqrt2_is_tower`).
- Английская страница и LaTeX-исходник главы не смотрелись.

Всё остальное проверено по исходнику и компилятору.

## Расхождение 1. «$\sqrt[3]2$ — ярус 3»: лемма о длине списка; неприводимость в формализации не определена; тест задаёт ярус только при степенях 2 и 3 (стр. 172, 109–111, 154–156)

**Было:**

> (172, сноска 3) `FieldExtension.v`: `sqrt2_poly`${}=x^2-2$, `cbrt2_poly`${}=x^3-2$ (как списки коэффициентов),
> `eval_poly`, `is_root`, `poly_degree`; `ext_degree_cbrt2_is_3` ($\sqrt[3]2$ — ярус 3).
>
> (109–111) *Общая лемма Гаусса — одно правило вместо многих спусков: корень $n$-й степени из целого есть целое или
> иррациональное. Оно разом решает иррациональность и фиксирует ярус ($\sqrt[3]2$ — ярус 3, недостижимый
> квадратичной башней).*
>
> (154–156) Общая лемма Гаусса дала единый критерий иррациональности и яруса вместо россыпи отдельных спусков,
> обобщив прежний кубический тест на любую степень.

**Проверка.** `src/algebra/FieldExtension.v`:

```coq
Definition poly_degree (p : list Q) : nat := pred (length p).          (* :32 *)
Definition cbrt2_poly : list Q := [-(2); 0; 0; 1].                     (* :133 *)
Definition ext_degree_cbrt2 : nat := poly_degree cbrt2_poly.           (* :159 *)
Lemma ext_degree_cbrt2_is_3 : ext_degree_cbrt2 = 3%nat.                (* :161 *)
Proof. reflexivity. Qed.
```

`Print Assumptions ext_degree_cbrt2_is_3`: Closed under the global context.

Утверждение леммы: длина списка из четырёх коэффициентов без единицы равна 3. Что это значит, показано в пробном
файле (`Check.v`, раздел 3.1; все три — Closed under the global context):

```coq
Lemma poly_degree_any_four : forall a b c d : Q, poly_degree [a; b; c; d] = 3%nat.
Lemma degree3_list_with_rational_root :
  poly_degree [0; 0; 0; 1] = 3%nat /\ is_root [0; 0; 0; 1] 0.
Lemma poly_degree_trailing_zero :
  poly_degree [-(2); 0; 1; 0] = 3%nat /\
  forall x : Q, eval_poly [-(2); 0; 1; 0] x == eval_poly sqrt2_poly x.
```

То есть «степень 3» получает всякий список из четырёх коэффициентов — и многочлен $x^3$ с рациональным корнем, и
тот же $x^2-2$, записанный с нулевым старшим коэффициентом. О числе $\sqrt[3]2$, о минимальности многочлена и о
расширении $ℚ(\sqrt[3]2)$ лемма не говорит; имя `ext_degree_cbrt2` («степень расширения») дано степени списка по
определению.

Остальное в `src`:

- понятий неприводимости и минимального многочлена нет (поиск по объявлениям: `irreduc`, `minimal_poly`,
  `min_poly`); шапка `FieldExtension.v` называет «irreducibility» среди ролей, в файле его нет;
- отсутствие рационального корня у $x^3-2$ доказано — `cbrt2_irrational` (`stdlib/CubicRoleLimit.v:172`), — но с
  `cbrt2_poly` и `is_root` теоремой не связано: `FieldExtension.v` не подключён ни одним файлом `src`;
- шаг «для кубика отсутствие рационального корня равносильно неприводимости» (стр. 101–102) нигде не записан;
- из общего теста `nth_root_integer_or_irrational` ни иррациональность $\sqrt[3]2$, ни ярус в `src` не выведены.

Страница это отчасти оговаривает сама: «в формальном слое (`FieldExtension.v`) многочлен задан как *опорный* и его
степень *вычислена*, а *минимальность* читается отдельными леммами» (стр. 74–77), и рассуждение на стр. 99–102
подано как рассуждение. Поэтому записи к стр. 67, 74, 77, 99 стоят с вердиктом ok. Расхождение — в трёх местах,
где сказано больше: сноска 3 толкует лемму о длине списка как «$\sqrt[3]2$ — ярус 3»; стр. 109–111 говорят, что
правило «фиксирует ярус»; стр. 154–156 называют лемму «единым критерием … яруса … на любую степень».

Последнее неверно и по существу: при степени 4 отсутствие рационального корня яруса не задаёт. Пробный файл
(`Check.v`, раздел 3.5; Closed under the global context):

```coq
Theorem quartic_no_root_but_reducible :
  (forall x : Q, ~ is_root [-(4); 0; 0; 0; 1] x) /\ reducible_Q [-(4); 0; 0; 0; 1].
```

Многочлен $x^4-4$ не имеет рационального корня (корень четвёртой степени из 4 иррационален, и тест это говорит), но
разлагается на $(x^2-2)(x^2+2)$: число $\sqrt[4]4=\sqrt2$ имеет ярус 2, а не 4.

**В чём расхождение.** Лемма, названная в сноске опорой слов «$\sqrt[3]2$ — ярус 3», утверждает только длину
списка коэффициентов; неприводимость $x^3-2$ в формализации не доказана и не определена, а общий тест задаёт ярус
лишь при степенях 2 и 3.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом и без изменения существующих файлов: новым файлом
(например, `src/algebra/MinimalPolynomialDegree.v`), подключающим `FieldExtension.v`, `RationalRootTest.v`,
`Sqrt2Irrational.v`, `CubicRoleLimit.v`. Набросок проверен (`Check.v`, разделы 3.2–3.5 и 4). Определения:

```coq
Fixpoint poly_mul (p q : list Q) : list Q :=
  match p with
  | [] => []
  | a :: p' => poly_add (poly_scale a q) (0 :: poly_mul p' q)
  end.

(* Старший коэффициент не нуль: тогда poly_degree есть степень многочлена. *)
Definition lead_nz (p : list Q) : Prop := ~ (last p 0 == 0).

(* p = f * g как списки коэффициентов, оба сомножителя степени не ниже первой. *)
Definition reducible_Q (p : list Q) : Prop :=
  exists f g : list Q,
    lead_nz f /\ lead_nz g /\ (1 <= poly_degree f)%nat /\ (1 <= poly_degree g)%nat /\
    Forall2 Qeq p (poly_mul f g).

Definition irreducible_Q (p : list Q) : Prop :=
  lead_nz p /\ (1 <= poly_degree p)%nat /\ ~ reducible_Q p.
```

Утверждения (все — Closed under the global context):

```coq
(* связь опорных многочленов с теоремами об иррациональности *)
Theorem sqrt2_poly_no_root : forall x : Q, ~ is_root sqrt2_poly x.
Theorem cbrt2_poly_no_root : forall x : Q, ~ is_root cbrt2_poly x.
Proof.
  intros x H. unfold is_root in H. rewrite cbrt2_poly_at_x in H.
  apply cbrt2_irrational. exists x.
  assert (E : x * x * x == (x * x * x - 2) + 2) by ring. rewrite E, H. ring.
Qed.

(* степени сомножителей складываются, значения перемножаются *)
Lemma factor_degrees : forall p f g : list Q,
  (1 <= poly_degree f)%nat -> (1 <= poly_degree g)%nat -> Forall2 Qeq p (poly_mul f g) ->
  (poly_degree f + poly_degree g = poly_degree p)%nat /\
  forall x : Q, eval_poly p x == eval_poly f x * eval_poly g x.

(* многочлен степени 2 или 3 без рационального корня неприводим *)
Theorem no_root_irreducible_deg23 : forall p : list Q,
  (poly_degree p = 2 \/ poly_degree p = 3)%nat -> lead_nz p ->
  (forall x : Q, ~ is_root p x) -> irreducible_Q p.
Proof.
  intros p Hdeg Hlead Hnr. split; [ exact Hlead | ]. split; [ lia | ].
  intros [f [g [Hf [Hg [Hdf [Hdg HF]]]]]].
  destruct (factor_degrees p f g Hdf Hdg HF) as [Hsum Hfac].
  assert (Hlin : (poly_degree f = 1 \/ poly_degree g = 1)%nat) by lia.
  destruct Hlin as [H1 | H1].
  - destruct f as [ | b [ | a [ | c f' ] ] ]; unfold poly_degree in H1; simpl in H1; try lia.
    unfold lead_nz in Hf. simpl in Hf.
    apply (Hnr (- b / a)). unfold is_root. rewrite Hfac.
    rewrite (linear_has_root b a Hf). ring.
  - destruct g as [ | b [ | a [ | c g' ] ] ]; unfold poly_degree in H1; simpl in H1; try lia.
    unfold lead_nz in Hg. simpl in Hg.
    apply (Hnr (- b / a)). unfold is_root. rewrite Hfac.
    rewrite (linear_has_root b a Hg). ring.
Qed.

(* слова страницы, стр. 101–102 и 77–78 *)
Theorem cubic_irreducible_iff_no_root : forall c0 c1 c2 c3 : Q, ~ c3 == 0 ->
  (irreducible_Q [c0; c1; c2; c3] <-> forall x : Q, ~ is_root [c0; c1; c2; c3] x).
Theorem quadratic_irreducible_iff_no_root : forall c0 c1 c2 : Q, ~ c2 == 0 ->
  (irreducible_Q [c0; c1; c2] <-> forall x : Q, ~ is_root [c0; c1; c2] x).

(* ярус: x^2 - 2 и x^3 - 2 неприводимы над Q, степени 2 и 3 *)
Theorem sqrt2_poly_irreducible : irreducible_Q sqrt2_poly /\ poly_degree sqrt2_poly = 2%nat.
Theorem cbrt2_poly_irreducible : irreducible_Q cbrt2_poly /\ poly_degree cbrt2_poly = 3%nat.

(* общий тест на уровне рациональных чисел, выведен из nth_root_integer_or_irrational *)
Theorem Q_nth_root_integer : forall (r : Q) (m : Z) (k : nat),
  qpow r (S k) == inject_Z m -> exists z : Z, r == inject_Z z /\ zpow z (S k) = m.

(* четыре случая страницы из ОДНОГО правила, без отдельных спусков *)
Theorem sqrt2_from_test : forall r : Q, ~ (r * r == 2).
Theorem sqrt3_from_test : forall r : Q, ~ (r * r == 3).
Theorem sqrt5_from_test : forall r : Q, ~ (r * r == 5).
Theorem cbrt2_from_test : forall r : Q, ~ (r * r * r == 2).
```

С этим дополнением цепочка страницы «тест ⟹ у $x^3-2$ нет рационального корня ⟹ (кубик) неприводим ⟹ степень 3»
записана теоремами, и сноска 3 может ссылаться на `cbrt2_poly_irreducible`. Чего дополнение не даёт: общего
критерия яруса при степени выше третьей — его нет по существу (контрпример `quartic_no_root_but_reducible`), так
что слова стр. 154–156 нужно поправить и при дополненной формализации. Ярус как число координат расширения (в
смысле главы 11.1) для $ℚ(\sqrt[3]2)$ в `src` не построен: записи из трёх координат с правилом $t^3=2$ нет;
неприводимость $x^3-2$ есть то утверждение, из которого это число следует.

**(б) Поправить слова** (если формализацию не дополнять).

Стр. 172, сноска 3:

> `FieldExtension.v`: `sqrt2_poly`${}=x^2-2$, `cbrt2_poly`${}=x^3-2$ (как списки коэффициентов), `eval_poly`,
> `is_root`, `poly_degree`; `ext_degree_cbrt2_is_3` (степень списка коэффициентов $x^3-2$ равна 3; минимальность
> этим не доказывается — она читается через отсутствие рационального корня, `cbrt2_irrational`).

Стр. 109–111 (вторая половина — к расхождению 2):

> *Общая лемма Гаусса — одно правило вместо многих спусков: корень $n$-й степени из целого есть целое или
> иррациональное. Оно разом решает иррациональность, а при степенях 2 и 3 задаёт и ярус ($\sqrt[3]2$ — ярус 3; в
> формализации доказано, что $\sqrt[3]2$ нет ни в $ℚ$, ни в $ℚ[\sqrt2]$).*

Стр. 154–156 (нужно и при дополненной формализации):

> Общая лемма Гаусса дала единый критерий иррациональности вместо россыпи отдельных спусков, обобщив прежний
> кубический тест на любую степень; при степенях 2 и 3 тот же критерий задаёт и ярус.

Если формализация дополнена, сноска 3 принимает вид:

> `FieldExtension.v`: `sqrt2_poly`${}=x^2-2$, `cbrt2_poly`${}=x^3-2$ (как списки коэффициентов), `eval_poly`,
> `is_root`, `poly_degree`; `ext_degree_cbrt2_is_3` (степень списка равна 3). Неприводимость $x^3-2$ над $ℚ$ —
> `cbrt2_poly_irreducible` (`algebra/MinimalPolynomialDegree.v`): $\sqrt[3]2$ — ярус 3.

Места, которые править не нужно: стр. 67–68 (степени списков названы верно), стр. 74–78 и 99–102 (страница сама
называет это математическим чтением и рассуждением).

## Расхождение 2. «Недостижимо квадратичной башней»: доказан один этаж — $\sqrt[3]2\notinℚ[\sqrt2]$; теоремы о башне и о невозможности построений в формализации нет (стр. 104–107, 109–111, 131–132)

**Было:**

> (104–105) Если $\sqrt[3]2$ — ярус 3, то оно недостижимо квадратичной башней (ярусами вида $2^k$): доказано, что
> $\sqrt[3]2\notinℚ[\sqrt2]$.[^6]
>
> (105–107) Удвоение куба, трисекция угла, гептагон — всё это попытки закрыть *кубический* процесс *квадратичными*
> средствами; невозможность тут — теорема о ярусе (правило теста), а не нехватка инструментов. Это — тема следующей
> главы.
>
> (109–111) …фиксирует ярус ($\sqrt[3]2$ — ярус 3, недостижимый квадратичной башней).
>
> (131–132) Степень — ярус, сразу дающий препятствие (ярус 3 vs квадратичная башня).

**Проверка.** `src/stdlib/CubicRoleLimit.v:211`:

```coq
Definition RQ : Type := (Q * Q)%type.        (* a + b√2 *)
Definition rmul (z w : RQ) : RQ :=
  (fst z * fst w + 2 * (snd z * snd w), fst z * snd w + snd z * fst w).
Theorem cbrt2_not_in_Qsqrt2 : ~ (exists x : RQ, req (rcube x) (2, 0)).
```

`Print Assumptions cbrt2_not_in_Qsqrt2`: Closed under the global context. Сноска 6 пересказывает теорему точно.

Доказан один этаж над одним числом: в $ℚ[\sqrt2]$ нет элемента с кубом 2. В `src` нет:

- того же для $ℚ[\sqrt d]$ с другим $d$ (поиск: `cbrt2_not_in`, `not_in_Qsqrt`);
- утверждения о башне $ℚ\subset ℚ[\sqrt{d_1}]\subset ℚ[\sqrt{d_1}][\sqrt{d_2}]\subset…$ (поиск по объявлениям со
  словом `tower`: к делу относятся только `tower_law_concrete` в `FieldExtension.v:166` — равенство `(3 * 2 =
  6)%nat` — и `tower_law` в `GaloisDegreeQ23.v:70` для одного расширения $ℚ[\sqrt2,\sqrt3]$);
- общего закона умножения степеней, на который опирается довод «ярус 3 не делит $2^k$»;
- понятия построимого числа (поиск `constructible`: `stdlib/ConstructiblePolygons.v` — пятиугольник в
  $ℚ[\sqrt5]$, без общего определения).

Для трёх греческих задач в `src` доказано отсутствие рационального корня у трёх кубических уравнений
(`stdlib/AngleTrisection.v:161`):

```coq
Theorem greek_impossibilities :
  ~ (exists r : Q, r * r * r == 2)
  /\ ~ (exists q : Q, q * q * q == 3 * q + 1)
  /\ ~ (exists q : Q, q * q * q == - (q * q) + 2 * q + 1).
```

`Print Assumptions`: Closed under the global context. Это утверждения об иррациональности; о построениях и о
башне в них нет ни слова.

**В чём расхождение.** Слова «доказано» на стр. 104–105 стоят при утверждении о всякой квадратичной башне, а
доказан один этаж над $\sqrt2$; на стр. 105–107 невозможность трёх построений названа теоремой, а в формализации
для них доказано только отсутствие рационального корня.

**(а) Довести формализацию до слов главы.** Возможно, без аксиом и без изменения существующих файлов: новым
файлом (например, `src/algebra/QuadraticTowerCubic.v`). Набросок проверен целиком — `Tower.v` (14 `Qed`; все
утверждения — Closed under the global context). Устройство:

```coq
(* область целостности с равенством-отношением *)
Record Dom : Type := mkDom {
  car : Type; c0 : car; c1 : car;
  cadd : car -> car -> car; cmul : car -> car -> car; csub : car -> car -> car; copp : car -> car;
  ceq : car -> car -> Prop;
  c_sth : Equivalence ceq;
  c_ext : ring_eq_ext cadd cmul copp ceq;
  c_rth : ring_theory c0 c1 cadd cmul csub copp ceq;
  c_int : forall x y : car, ceq (cmul x y) c0 -> ceq x c0 \/ ceq y c0 }.

Definition has_cbrt2 (F : Dom) : Prop :=
  exists c : car F, ceq F (cmul F c (cmul F c c)) (cadd F (c1 F) (c1 F)).

(* F[√d] на парах: (a, b)(c, e) = (ac + d·be, ae + bc) *)
(* d не есть отношение квадратов в F: a^2 = d b^2 только при b = 0 *)
Definition not_square_ratio : Prop :=
  forall a b : K, a *k a =k d *k (b *k b) -> b =k k0.

(* тогда F[√d] — область целостности *)
Lemma q_int : not_square_ratio ->
  forall x y : K * K, qeq (qmul x y) q0 -> qeq x q0 \/ qeq y q0.

(* шаг башни: элемент с кубом 2 в F[√d] даёт элемент с кубом 2 в F *)
Theorem cube_root_descends : forall z : K * K,
  qeq (qmul z (qmul z z)) (qadd q1 q1) ->
  exists c : K, c *k (c *k c) =k k1 +k k1.
Proof.
  intros [a b] [Hre Him].
  unfold qmul, qadd, q1 in Hre, Him. cbn [fst snd] in Hre, Him.
  set (k3 := k1 +k k1 +k k1).
  assert (Hprod : b *k (k3 *k (a *k a) +k d *k (b *k b)) =k k0).
  { match type of Him with ceq _ ?L _ => transitivity L end;
      [ unfold k3; ring | rewrite Him; ring ]. }
  destruct (c_int F _ _ Hprod) as [Hb | Hs].
  - exists a.
    match type of Hre with ceq _ ?L _ => transitivity L end; [ rewrite Hb; ring | exact Hre ].
  - exists (-k (a +k a)).
    match type of Hre with ceq _ ?L _ =>
      transitivity (L +k -k (k3 *k a) *k (k3 *k (a *k a) +k d *k (b *k b)))
    end; [ unfold k3; ring | rewrite Hre, Hs; ring ].
Qed.
```

Довод шага: из $(a+b\sqrt d)^3=2$ следует $b(3a^2+db^2)=0$; при $b=0$ имеем $a^3=2$, иначе $3a^2+db^2=0$ и тогда
$(-2a)^3=2$. В обоих случаях элемент с кубом 2 есть уже в $F$. Башня и итог:

```coq
Definition Qdom : Dom :=
  mkDom Q 0%Q 1%Q Qplus Qmult Qminus Qopp Qeq Q_Setoid Qext Qsrt Qmult_integral.

Inductive QTower : Dom -> Prop :=
| QT_base : QTower Qdom
| QT_ext  : forall (F : Dom) (d : car F) (Hns : not_square_ratio F d),
              QTower F -> QTower (quadDom F d Hns).

(* ни на одном этаже никакой квадратичной башни над Q нет элемента с кубом 2 *)
Theorem no_cbrt2_in_quadratic_tower : forall F : Dom, QTower F -> ~ has_cbrt2 F.
Proof.
  intros F HT. induction HT as [ | F d Hns HT IH ].
  - intros [c Hc]. apply cbrt2_irrational. exists c.
    cbn in Hc. rewrite <- Hc. ring.
  - intro H. apply IH. exact (quad_step F d Hns H).
Qed.
```

Тот же шаг для всякого кубического уравнения (если корень $a+b\sqrt d$ лежит в $F[\sqrt d]$, то в $F$ лежит либо
$a$, либо третий корень $-(p+2a)$) и следствие для трёх греческих уравнений:

```coq
Theorem cubic_root_descends : forall (p q r : K) (z : K * K),
  qeq (qadd (qadd (qadd (qmul z (qmul z z)) (qmul (p, k0) (qmul z z))) (qmul (q, k0) z))
            (r, k0)) q0 ->
  exists c : K, c *k (c *k c) +k p *k (c *k c) +k q *k c +k r =k k0.

(* башня вместе с вложением Q в этаж *)
Inductive QTowerE : forall F : Dom, (Q -> car F) -> Prop :=
| QTE_base : QTowerE Qdom (fun x => x)
| QTE_ext  : forall (F : Dom) (e : Q -> car F) (d : car F) (Hns : not_square_ratio F d),
               QTowerE F e -> QTowerE (quadDom F d Hns) (fun x => (e x, c0 F)).

(* кубическое уравнение с рациональными коэффициентами без рационального корня не имеет
   корня ни на одном этаже никакой квадратичной башни над Q *)
Theorem cubic_no_root_in_tower : forall (F : Dom) (e : Q -> car F), QTowerE F e ->
  forall p q r : Q,
    (forall x : Q, ~ (x * (x * x) + p * (x * x) + q * x + r == 0)%Q) ->
    forall z : car F, ~ ceq F (cubic_val F (e p) (e q) (e r) z) (c0 F).

(* x^3 - 2, y^3 - 3y - 1, y^3 + y^2 - 2y - 1 *)
Theorem greek_cubics_not_in_tower : forall (F : Dom) (e : Q -> car F), QTowerE F e ->
  (forall z : car F, ~ ceq F (cubic_val F (e 0%Q) (e 0%Q) (e (-(2))%Q) z) (c0 F)) /\
  (forall z : car F, ~ ceq F (cubic_val F (e 0%Q) (e (-(3))%Q) (e (-(1))%Q) z) (c0 F)) /\
  (forall z : car F, ~ ceq F (cubic_val F (e 1%Q) (e (-(2))%Q) (e (-(1))%Q) z) (c0 F)).
```

Посылка этажа выполнима — пример есть (`two_not_square_ratio : not_square_ratio Qdom 2%Q`, из
`no_rational_sqrt2`; `Qsqrt2_is_tower : QTower Qsqrt2Dom`; `Qsqrt2_is_towerE`), так что теоремы не пусты; теорема
страницы `cbrt2_not_in_Qsqrt2` получается как первый этаж (`no_cbrt2_in_Qsqrt2_again`). Отдельно, без посылки на
$d$, для первого этажа над любым рациональным $d$ (`Check.v`, раздел 5):

```coq
Theorem cbrt2_not_in_any_Qsqrt : forall (d : Q) (x : Q * Q), ~ req (dcube d x) (2, 0).
```

Что это дополнение даёт и чего не даёт. Даёт: слова «$\sqrt[3]2$ недостижимо квадратичной башней» становятся
теоремой (`no_cbrt2_in_quadratic_tower`), и для трёх греческих уравнений доказано, что корня нет ни на одном этаже
(`greek_cubics_not_in_tower`), — без закона умножения степеней, прямым шагом спуска корня на этаж ниже. Не даёт:
связи с геометрией. Что построение циркулем и линейкой остаётся в квадратичной башне и что $2\cos 20°$,
$2\cos(2\pi/7)$ суть корни названных уравнений — классические сведения, в `src` их нет. Поэтому и при дополненной
формализации точное содержание теоремы — «ни одно из трёх кубических уравнений не имеет корня в квадратичной башне
над $ℚ$», а не «построение невозможно». Согласовать с главой 11.3, где это предмет главы.

**(б) Поправить слова** (если формализацию не дополнять).

Стр. 104–105:

> Если $\sqrt[3]2$ — ярус 3, то оно недостижимо квадратичной башней (ярусами вида $2^k$); в формализации доказан
> первый этаж: $\sqrt[3]2\notinℚ[\sqrt2]$.[^6]

Стр. 105–107:

> Удвоение куба, трисекция угла, гептагон — всё это попытки закрыть *кубический* процесс *квадратичными*
> средствами; невозможность тут — утверждение о ярусе (правило теста), а не нехватка инструментов; в формализации
> для трёх задач доказано отсутствие рационального корня у кубического уравнения. Это — тема следующей главы.

Стр. 109–111 — текст дан в расхождении 1.

Стр. 131–132:

> Степень — ярус, дающий препятствие (ярус 3 vs квадратичная башня; доказан первый этаж — $\sqrt[3]2\notinℚ[\sqrt2]$).

Если формализация дополнена, слова страницы остаются, к ним добавляются имена:

> (104–105) Если $\sqrt[3]2$ — ярус 3, то оно недостижимо квадратичной башней (ярусами вида $2^k$): доказано, что
> $\sqrt[3]2$ нет ни на одном этаже квадратичной башни над $ℚ$ (`no_cbrt2_in_quadratic_tower`), в частности
> $\sqrt[3]2\notinℚ[\sqrt2]$.[^6]
>
> (105–107) Удвоение куба, трисекция угла, гептагон — всё это попытки закрыть *кубический* процесс *квадратичными*
> средствами; невозможность тут — теорема о ярусе (правило теста), а не нехватка инструментов: ни одно из трёх
> кубических уравнений не имеет корня ни на одном этаже квадратичной башни над $ℚ$
> (`greek_cubics_not_in_tower`). Это — тема следующей главы.

Стр. 158–161 («Греческие невозможности окажутся … теоремами о ярусе») — анонс главы 11.3; отдельной записью не
оформлен, правится вместе с ней.

## Сомнительные места (расхождением не являются)

1. **«Части II–IV» (стр. 10, 36, 124).** Тип `RealProcess` введён в Части IV (глава IV.2), процессы для $\sqrt2$
   — в главе III.4 (`src/Sqrt2Processes.v`); Часть II — «Натуральные числа», процессная сторона в ней затронута
   один раз (отступление о $0{,}999…$ в главе II.1 с отсылкой вперёд, к Части IV). Тем же диапазоном «Части II–IV»
   пользуются главы IV.6 и 11.1, так что это принятое в томе обозначение блока. Если нужна точность: «теория
   вещественных Частей III–IV».
2. **Стр. 29–30, «несократимая дробь $p/q$».** Спуск в `Sqrt2Irrational.v` несократимости не использует:
   `descent_to_zero` (`:146`) идёт сильной индукцией по $|p|+|q|$ для любой пары, а итог `sqrt2_irrational_Z`
   (`:182`) требует только $q\neq0$. Слова страницы описывают тот же спуск; оговорка «несократимая» лишняя, но
   неверной фразу не делает.
3. **Стр. 43–45 и сноска 2, `golden_never_exact`.** Теорема говорит о числе Кассини $F_{n+1}^2-F_nF_{n+2}\neq0$,
   а не прямо о равенстве $x^2=x+1$. Это одно и то же: число Кассини есть числитель разности $x^2-x-1$ при
   $x=F_{n+1}/F_n$ (`Check.v`: `fib_ratio_not_phi`, `fib_ratio_defect` — $(x^2-x-1)\cdot F_{n+1}^2=(-1)^{n+1}$).
   Теорема `cf_phi_never_reached` получена применением `no_rational_golden` к рациональному значению подходящей
   дроби — она следствие иррациональности, а не отдельного свойства цепной дроби.
4. **Стр. 41–43, «Оно есть предел отношений …», «самой медленно сходящейся из всех».** Сходимость отношений
   Фибоначчи в названных файлах не доказана (есть проверки на первых членах в `stdlib/CFMatrixProduct.v`,
   `stdlib/PerronFrobenius.v`); слова о самой медленной сходимости не формализованы нигде. Страница
   формализованными их не называет. Что процесс отношений подчиняется правилу $x^2=x+1$ со всякой точностью и ни на
   одной стадии его не закрывает, доказано в пробном файле (`fib_ratio_tends_to_golden_rule`,
   `fib_ratio_never_closes`); условие Коши для этого процесса в наброске не доказано (следует из
   $|x_{n+1}-x_n|=1/(F_{n+1}F_{n+2})$).
5. **Сноска 2, `golden_ratio_irrational` и `no_rational_golden`.** Это одно утверждение под двумя именами
   (`MetallicRatios.v:96–97`: `Proof. exact no_rational_golden. Qed.`); объявлений `no_rational_golden` два
   (`GoldenFibonacci.v:137` и `CrystallographicRestriction.v:105`), глава называет первый файл.
6. **Стр. 90, название «лемма Гаусса».** Классическая лемма Гаусса о делимости: если $a$ делит $bc$ и $a$ взаимно
   просто с $b$, то $a$ делит $c$ (в стандартной библиотеке — `Gauss`). Утверждение страницы («$x$ делит $y^n$,
   $x$ и $y$ взаимно просты ⟹ $x=\pm1$») — её следствие; в `RationalRootTest.v` оно выведено через `rel_prime_mult`.
   Страница формулировку приводит полностью, так что читатель видит, что именно доказано.
7. **Сноска 5 и стр. 155–156, «прежнего теста, который в репозитории был только для куба».** Лемма вида
   «взаимно просто и делит степень ⟹ единица» до `RationalRootTest.v` действительно была только для куба
   (`coprime_div_cube_unit`). Но тест чистой степени для любого показателя есть ещё в `stdlib/GeneralRoot.v`
   (`reduced_kth_power_integer`, `:93`: `0 < b -> Z.gcd a b = 1 -> zpow a (S k) = n * zpow b (S k) -> b = 1` — то
   же, что `nth_root_integer_or_irrational`); по `git log` этот файл добавлен 04.06.2026 коммитом `73663dc`, за
   три минуты до `RationalRootTest.v` (`bd5515c`). Сейчас в `src` две параллельные общие теоремы.
8. **Стр. 89–99, «покрывающее все эти случаи сразу», «единый критерий».** В `src` четыре случая ($\sqrt2$,
   $\sqrt3$, $\sqrt5$, $\sqrt[3]2$) доказаны отдельными спусками и из `nth_root_integer_or_irrational` не выведены;
   сама теорема записана для несократимой дроби над целыми, вида для рациональных чисел в файле нет. Вывод
   проверен в пробном файле: `Q_nth_root_integer` и четыре следствия `…_from_test`. Тест для произвольного
   целочисленного многочлена (числитель делит свободный член, знаменатель — старший коэффициент) в `src` есть —
   `foundation/H1AlgebraicElement.v`, `rational_root_criterion`; для приведённого многочлена —
   `foundation/MonicRationalRoot.v`, `rational_root_monic_is_integer`. Страница говорит о случае чистой степени и
   формулирует его точно; заголовок «Общий рациональный корневой тест» относится к общности по степени $n$.
9. **Стр. 123–127, «Корректность».** Общего определения «алгебраической роли» (процесс Коши и правило, которому
   подчиняется предел) в `src` нет. Для $\sqrt2$ его частный случай записан: `gives_sqrt2` в `Sqrt2Processes.v`
   (`:127`). В `src` правило-список (`sqrt2_poly`) и процесс теоремой не связаны; в пробном файле связь записана
   (`sq_to_2_iff_root_of_sqrt2_poly`) и собрано утверждение обеих сторон для $\sqrt2$ — `sqrt2_algebraic_role`:
   процесс Коши, подчиняется правилу $x^2-2$, правило неприводимо и степени 2, ни одна стадия его не закрывает.
   Для $\sqrt[3]2$ процесса приближений в `src` нет.
10. **Стр. 129–130, «теоремы о процессах».** Теоремы об иррациональности сформулированы для всех рациональных
    чисел (`forall r : Q`, `~ exists r : Q`), процесс в их утверждениях не участвует; о стадиях процесса прямо
    говорят только `golden_never_exact` и `cf_phi_never_reached`. Чтение «свойство процесса» получается
    немедленно: стадия процесса `nat -> Q` есть рациональное число (`Check.v`: `no_stage_closes_sqrt2`,
    `no_stage_closes_cbrt2`).
11. **Стр. 138–140, «общий разбор неприводимости — рациональным корневым тестом».** Верно при степенях 2 и 3; при
    степени 4 отсутствие рационального корня неприводимости не даёт (`quartic_no_root_but_reducible`). Если
    уточнять: «разбор неприводимости при степенях 2 и 3 — рациональным корневым тестом».
12. **Таблица E/R/R (стр. 117–121).** Пометки «L5», «L4», «L1 + P4» — обозначения слоёв разбора, а не цена
    теорем: у всех 23 имён главы `Print Assumptions` даёт «Closed under the global context».
13. **Стр. 67–68 и сноска 3, `poly_degree`.** `poly_degree` — длина списка без единицы; степенью многочлена она
    является, когда последний коэффициент не нуль. Для `sqrt2_poly` и `cbrt2_poly` это так. Равенство «степень
    правила = ярус» в `FieldExtension.v` стоит по определению (`ext_degree_sqrt2 := poly_degree sqrt2_poly`).
14. **Стр. 71–74 и сноска 4, трансцендентные числа.** Трансцендентность $\pi$ и $e$ приведена как известное; в
    `src` доказаны иррациональность процесса для $e$ (`foundation/EulerProcessRoleLimit.v`) и оценка приближений
    для числа Лиувилля (`foundation/LiouvilleBeyondAlgebraic.v`), трансцендентность не доказана нигде. Страница
    это оговаривает дважды (сноска 4, стр. 140–142).

## Вне главы (замечено в исходниках, страницы не касается)

- `src/algebra/RationalRootTest.v`: шапка называет «7 Qed», в файле 6.
- `src/algebra/FieldExtension.v`: шапка называет «irreducibility» среди ролей и правило «extension degree = poly
  deg» — неприводимости в файле нет, а «степень расширения» есть степень списка по определению; комментарий `:152`
  «Extension degree of Q(sqrt(2))/Q is 2, matching minimal polynomial degree» стоит над определением; лемма
  `tower_law_concrete` (`:166`) под комментарием «Tower law» есть равенство `(3 * 2 = 6)%nat`. Файл не подключён
  ни одним файлом `src`.
- `src/stdlib/CubicRoleLimit.v`: шапка говорит «not reachable by ANY quadratic extension (∛2 ∉ ℚ[√2])» и «the
  cube cannot be doubled by ruler and compass because ∛2 is not constructible» — доказаны $\sqrt[3]2\notinℚ$ и
  $\sqrt[3]2\notinℚ[\sqrt2]$; `delian_tier_synthesis` — конъюнкция трёх уже доказанных утверждений.
- `src/stdlib/AngleTrisection.v`: комментарии над `trisection_no_rational` и `heptagon_no_rational` говорят «60°
  cannot be trisected by ruler and compass», «the heptagon is not constructible» — доказано отсутствие
  рационального корня; что $2\cos20°$ и $2\cos(2\pi/7)$ — корни этих уравнений, стоит только в комментариях.
- `src/stdlib/ContinuedFractions.v`: шапка называет среди правил «Lagrange (periodic ⟺ quadratic irrational,
  finite ⟺ rational)» и говорит «TERMINATES ⟺ the number is rational» — таких теорем в файле нет; есть
  определитель соседних подходящих дробей, положительность знаменателей, связь с числами Фибоначчи, один пример
  конечной дроби и `cf_phi_never_reached`.
- `src/stdlib/GeneralRoot.v` и `src/algebra/RationalRootTest.v` объявляют каждый свои `zpow` и `rel_prime_zpow`
  (порядок аргументов разный) и доказывают одну и ту же теорему о чистой степени; при совместном подключении имена
  нужно писать с именем модуля.
- `src/analysis/Sqrt2Irrational.v`: шапка описывает стратегию как «contradiction with coprimality (or descent on
  |p|+|q|)» — в файле спуск; взаимная простота не используется.
